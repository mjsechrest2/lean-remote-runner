import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- Case `r 118 = true` of `R2.H2`. -/
def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = true →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 118) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

/-- Case `r 118 = false` of `R2.H2`. -/
def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = true →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 118) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 r h74 h83 h108 h112 hmid h3 h15
  cases h118 : r (Fin.ofNat 217 118)
  · exact h2 r h74 h83 h118 h108 h112 hmid h3 h15
  · exact h1 r h74 h83 h118 h108 h112 hmid h3 h15

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
