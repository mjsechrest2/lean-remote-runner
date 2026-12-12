import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.Rat.strongBSD.R1 of The Birch and Swinnerton-Dyer (BSD) Conjecture — strongBSD
-- Splits Strong BSD over ℚ into three classical components:
--   H1: Weak BSD over ℚ (meromorphic continuation and analytic rank = algebraic rank).
--   H2: Finiteness of the Tate-Shafarevich group Ш(E) for every elliptic curve over ℚ.
--   H3: Leading Taylor coefficient formula at s = 1 (trailing coefficient equals bsdQuotient E).

namespace OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    WeierstrassCurve.Affine.NumberField.WeakBSD E

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite E.tateShafarevich

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
    Finite E.tateShafarevich →
    meromorphicTrailingCoeffAt L 1 = WeierstrassCurve.Affine.NumberField.bsdQuotient E

theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.Rat.strongBSD := by
  intro h1 h2 h3 E hE
  obtain ⟨L, hL, hOrd⟩ := h1 E
  have hFin : Finite E.tateShafarevich := h2 E
  exact ⟨L, hL, hOrd, hFin, h3 E L hL hOrd hFin⟩

end OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1
