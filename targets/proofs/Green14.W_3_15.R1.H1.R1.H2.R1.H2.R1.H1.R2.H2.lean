import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR : Nat := 0x2000000000000000000000000011000000004000000000000000000
def rootB : Nat := 0xe000000800000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 108 ∨ x.val = 112 ∨ x.val = 217 ∨ x.val ∈ ([74] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 112) ∨ x.val ∈ ([83] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed_root : ClosedState 218 (rootR, rootB) :=
(br 118
(br 122
(br 88
(br 82
(k 5 12 0x46463c3cb30ad35d96fb18ef718f2118f1f196ff44ca9414a1)
(br 87
(k 6 12 0x1378391ebf2e4ff46c9f186c713f6398631cc32fcff479364c9531521a7fa424c93e8b97e4d9862d73342cf330e0ecb1969d)
(br 80
(k 6 18 0x87a4685b5c8b61cac4f60e4fc3445ad45fbbc39acc2cd86f317eff17f1717e8bc4c9590759a1a7fa468bc545aa62829669909746d132ce0e91956829ef03)
(br 137
(k 6 13 0x3fcb921e4dbecb54147db0c5f9fecb1967fbcc7ba0a79996b32d279c6c22ead30d7e658bf32d6648c642ad0d2e4b345a371521a4ca0e7f9529396aef)
(br 138
(k 7 18 0x35c5fa4648a2e8dc2d0727d03116469ae8f93e8697f0f20e4c57eff07b464916598eab2a4b5246909e65998e8ca1e55a06c30ab2fe4a819feb9172548c72fd1727cb33fca92e60e9716a61966549e65c9229b)
(br 97
(k 6 13 0x23e36659665497ed73dc6ba1e459ee5984191a54b5cb963c1c87997032065aa0e7da1e54bcc156d73da0659a1623d7241d032fcb97b9e71f12179a3297)
(br 90
(k 2 2 0x41d19)
(br 84
(k 4 8 0x17e559fec7274fb234f3)
(br 121
(k 5 10 0x3db2cc740c4b93a25c8d77a368ba067fc3c269965caac31e06839f6b3)
(br 89
(k 5 12 0x48482c6c994649b20a8693317274ad2fc559728dc2c65a0f0313e4d996fb)
(k 7 19 0x4948693e8f8be4b936fb31c48cbf27c9b8cb2c2567b65c1c65a366388d9ec9747e324d8cb8b93a3ec65c653e31c9d8795d17c8f55c2c4593623645a468526690a46499ec9b6592b434b590d8391e7b48c9145d1f25d1b2649b858714e92346c9b274cb5588d9364eaad1741e1f050a0a464883385936839f67b65c0c4f87b2ad9641d8e818c723505869173fd0d2ad038584ec65deb9)))))))))))
(br 87
(br 97
(k 4 12 0x10f86a3ca31e651c1ccf48c9f32cf731ca9)
(br 131
(k 6 15 0x5d2b4859fe5a88593ecb8dc5cb3172f70aa6797ec724ef3216598a0ab4992cd7e5a98eef17e67c54638bf31cf346a2aa9166529ee779528d9e6a10ad869667b9de63952509e69d1e691a36829ef0f)
(br 80
(k 5 12 0x21a549fe77afcb52cccf27c5a94677a0a79a6467a74a5)
(br 84
(k 4 7 0xa195677afc3ce2ac72945f9231d5324892f05)
(br 138
(k 6 12 0x1172724c9228b91785b2c15685ce4c745d96b909935da6b524a5a9ae51afc659a66bb3c639368b97eb321f0d)
(br 78
(k 6 13 0x498b3699570b2e42ce72484b38c8ad8b8ad868cb85a1e55bec22596639465a99eff1f6879fe85956f7196639666ba16f313e8596aef)
(br 133
(k 6 15 0x46c8d27da6cb47cb92fc35cad2e4bf92c5c6597263c34638d33de36b322e55ad45996a224a1c5cb392bcc5f98d2b4bf92a1aef10d3ee32ff)
(k 7 19 0x25c878ca524d91a55a4682bec87b1c2e5f6b30ad6798f0d1264c9725598ebf121434995694a598d78b9565fb2c919238d91e51a1e4653926517528466428b922869364cb2cf75686d32d7eff0cf0bf59c644b94659a368cc5df645ca33ddfe2fcf735c4fcff7d9ee991ef1787956b518e3fc9b658cb46e2e34d465a9666bbcc909324d98e2e61a2acd78796a28cb531d7e599eeef))))))))
(br 86
(br 134
(br 78
(k 3 7 0x94b2cb342c8f46d0f)
(br 76
(k 5 9 0x1f63fcbf2aa2ca93bd1f23c45952559de44a3e8d)
(br 89
(k 4 9 0x2ac9f47c9b42cd30d7096631b2fd19)
(br 131
(k 5 12 0x13f04b1b25d0326c51b3cef43c81a2e459528d9464ad3e7fa1e77a351f)
(k 7 19 0x7d842312067d8955950d1b19f17067bed033d9034ba360f68d936634fa2ecb11ab91493edfe8d8ff46d1b132428b8d38992e11a47956679a67b25d177d9aebf292468cf34d1b8c8972acb940d368b94346d174fc3c49d432ad7e5c9368199689c2c43da67da2ea1a368591aa90cb8c91a47a42489ae498d74fd2e8d91b2fd3e5649333d368ba1e8995285bbc5fa171f)))))
(br 95
(k 7 15 0x2e4c1c5c484997d9de23d66659a71312f24e4277a2e899eeff242779665c8b389aacd712119e64c952624667cbda6559df0f22e599fe699530b0cf2d6268b9ae87a165c95634d2f1f216599f665a3e8ba1f07)
(br 131
(k 7 19 0x8d9fd033cd2365cac92c5c9d1252e62ea322f0b2eaa519e48a168f94a81bdca91965abbc7b8c98d9368ba16779253ed52529e6b3256599de54a067f96a529e628d1742cf392c4ca68a90964a52a650f)
(br 139
(k 7 18 0x2ccf725e91a4a48b3c3dcef2449947d9e65c4c2cd967bc2ca50c92959e79c0c59aa44990323c9127493465133ecf35185f4f94a7b952ff1267799654ae4325232449f3bd96599ee549fe970d290681bed9f0f)
(br 135
(k 6 14 0x1a647a14679a69ca272b2a4f313e679e71919e09f7da4e4ba466ba3e89b3e42b524ab912654bbc699268f92e7fa4703)
(br 137
(k 6 19 0x1a67f9eeab065d0d2567a4d1f25d1b2651925681a6c90a8c7b91e81ae465a950b2a45a946ef3cc4793a4989d2463e4ba364c92546c9b3bc978c90325c43a6d5633df652a1679996b3)
(k 7 16 0xfb28cb3264a911f2f2166493a4dad4a516a4cd1f485a64b996166939464bad51f81b3cf311f26ca54953795b5c9084bc7e063de3646d322d4f74d92151881b3c713cc69b2d3a1ecc90ea3db2d3e27cfb2654a324cb274a56b8cb4ad198591b48552ff0c94649d2d6363251b274a348606106b34950385952ef1fe3ed0367952b9)))))))
(br 82
(br 135
(k 5 16 0x1394952746de6819ee8fa2e82952559367fb1ccf)
(br 139
(k 4 10 0x5d51535ca13ccc72e4a9264ff)
(k 7 19 0x26c7f88ad05054e4859bd96ab27ccf19632e065498e4fa26b9006ce60689830b1cab2e42a6d324cb96393e8f28d1385952b320b072064da26858cb34d1f4849326ca32ad0b44d66549aefb12e599ae6390b69952f315644c932a64aef06d32a6420b3b7f92577a3e4e5367b99e32c46a0a67b1cef5c865bec799726592f8f93e519367dc2d05598b932cfb3ce271909925d9ea1)))
(br 84
(br 80
(k 7 14 0x92bdcd74350b2cc5ca568ba2686a17071a6a6c0c698d742972ff11e3fd1744cab2e652f312535cff3dcbf28e525a972ef08f2acb99296a2e50330cb517e86b4e531521a839de55a0a5a855a172540cb5a8c3c9d)
(br 138
(k 7 19 0x47cab26c86b5c993fd131af0f13f63a3442d0f6bad435c854ac9349d1f23c914350f2358f073bcb911a28cb36bb0c6b9fe5c9de63a1655afc949de1a68d324699ae2d4b33260e0d9ca5c5fa168197317)
(br 78
(k 2 3 0x10721517)
(br 139
(k 5 12 0x1265a9f6b344d0f3dd050ff7d9de599eebf24ac740cb9)
(br 119
(k 5 13 0x21b1b21b1f25d0b127929fe4ba1a23d0d40d67072fc59a1681c4c9cc3c59a366bbdc9ca34b5)
(k 7 15 0x2ada62d536f724ad70ab3ed924bc3492a1b0b094b5d0b5abfc5aa1e2145a9ee829f69b2cd8707146b91ae82ab25aa428fa165992730cd72d5465c87b2cc7b9a685c164a10afb47c972e42e50f2d51f25df689a173f2ccff83afc5ca3e2cc972e6066b90523cb940e1e5f925434ab8585fa169f972a37f925435052070f2fe0ec716a3fd366ba1642d133ecb959859c960ef3))))))
(br 92
(br 138
(k 6 14 0x9ba36519970744cff097799fe67b1c679ff0f0f66390687a4a61afc1086795aac679367f99633d56638cf3fccb2acc710c0c67967171470d)
(br 134
(k 5 9 0xc3196618727f28c8cc2cab2cc46482e253a51a167795620d665d)
(k 7 17 0x4e4832cc9f24e40c9b6596acf43cf32366587d9868f91ecf32c6591eb33de5627b3981c1c4d91b40d2344cab28d0b41c8dbed96879eeff20667a3e32d2e7f9ee51893a0d0525d1f2cd1b26ccf8c89d3dd1f26ccf40cff87b1c41c3fd3e87a3f0b6396abf1465999667a265096a5f91b19eff41c9d44ca12fe52ef1ee5f9e6216599f72bc492746cf331d0f2850541e4b17)))
(br 80
(br 138
(k 6 12 0x993cd1b434929aebf256b51ae51a1e79c1c6794664c0c46d1334c9f42c839e72b5a97e6bb0c45946799866b8c92fd1330cf383acc7799e7fa1e819e717)
(k 7 13 0x34c678fb22e1aa30f727e2f2513e82a4e8ba1e7bc1c3fda68998641519244d34ae4aab081b0d178d8c38389319c833ee265190333e1e43cf75fad461a2651841e568ca2f295abcc2750d558d7518d787a0679bbc09703265de4f9f640cd74959e61845ce64bb5cfb12927cf744e06cf192c33ce0e28d0d699292ad7eb3))
(br 89
(br 137
(k 5 9 0x28cc397c0c7dafc67a165fc1cf30bf5aa2e4e946ef16a8b93a619a6f7)
(br 121
(k 6 16 0xb4b251f2649b27cef04d91649a2e5a98e4c92d924e93f0322a30c2c83bec24b0b41d3120c8925d1922cd7264fb64a8c2d50b779aeab)
(br 125
(k 6 17 0x46cf72649b30cbf23661ad47ba748d9ee47a3e8b889489324d9865a8b69753a5fc1c5fa8c6193a6997f0d1870b1ee8697eab)
(br 95
(k 2 2 0x1071eec9)
(br 90
(k 5 10 0x2368bc0c679a64992e4dc54c32468d9468b9de30e2b071a661c2c47986ab)
(k 7 16 0xa341cab34c4851b30c9724d4126e067784b28c9b35e164160e55ce446dae6399e8b95649a3e4b9861564fa0acf264a34349b11526a52409064d92e86b1cc381873464c72368f98f037791b4550d32c7b98e4b1033dd05639964da8cc32ae1625ea0a464993e7b09f30e064b90349c5448e7a4898e499871b2644ca6c25c2c659324dc14858ea4f91e67932f71292649f4360627e36859ee82a8e0ec9))))))
(br 137
(k 6 13 0x1324d9870d3dc42d193edfe46d0b3ed366197e7b93aab22e3247bb4d0b2fd36b524a8387d4357eef1967f9def3)
(br 95
(k 6 13 0xd733c45d0510a6427dde6b9f661c1c7d9fe083a530d3d996fb9389727d1930e2a4545d45e16639ee28cc31f677c94f731d56c9)
(br 90
(k 7 16 0xd333c4f4f347e2e4b867275a667bfcf730c4b83b6189fc6e568b99f0507997d464ea3e67845b0d173de570722e90a2b0f1e68bc2c81882a64c322b2b6b91b7b903519035044bc85192749f454fb8790385861b5cf713f0383a6c324ff2ad9e879e6ef)
(k 7 17 0x3fc8dc3c3c93649a3e4b9ee519df0342d0533c3d9e66599e518fb859eec30cb3ce0632cc735c9ec6c972651528ccf435fe2471b25cff236819e67f99e86a6e1e14661a468693649b5ccf40c4591e8fa1ab3c3cf37d87995347d153fcc795b5c3ba6ca4a3663c34c328c86bee160cf1b7b8479ff1b47c97464a1a329f1264b90d35d8e4fa070f10f3b9ff0b3dddec9))))))))))))
(br 119
(br 87
(br 131
(k 7 20 0x42c6731c42d2e63acc554ce63967230ff454c76593331e16bf07524b672659659a364d98e79b345faa4639665fc243356663a12f70416594a2fc99396127bac4334a33ccb959ad4454a32956632d0b3357e464bf2f4e5589531716a9f232798f332ccd5998e54a743cc93c8c97264439e70b24b172744c99b0928d96264f3274a32e5667b9228d87fa32cb244f74f8f354a850f)
(br 84
(k 6 13 0x2cc56c8c5fa1a7294b0b2c48f9662acb92cd8e72bcc6391e5fa7acd0ad4699a59c6c5c97e52bfd172745997ea1)
(br 95
(k 6 16 0x32cb515a8792e4c9365aa225999afb16a5c97a72ac42b4993ed965abfd09146554a32ccf741a1e5aa127d8ff2d55a32cff3dccd4bc2c589fe7d966849ee49a17171ca588e53ecb143e4a5a99aa1)
(br 80
(k 6 15 0xba6693e72c645551945cf3659721dd1945d094f9462b2cb28d570b11942ca36599a5abec6bbdc9192e4eac258a330d1232963251bfd0f)
(br 127
(k 7 17 0xcf1915a3395694a4284c6c991e612906558ab5c9331515a9b236479294899a4ca3e84a2b172328b93a66a7c2e62a56c3449e4684a428b9324e93686a8c5193e27ca34259a7dc2c8d93652a12129552951b275e651a1a729234350b5cb1cb5)
(br 88
(k 6 15 0x21d172e49f8ab2ce5132659364f9cafb0479324ea36f36393f0f1724c9f67298e65a2e4e8b9395172f61a4fc2c43a166392e4f9caa5132f7236658cb8594a4f9ee72c24b5)
(br 78
(k 6 12 0xcb31d0f35c32d2e639ae87c345a97a2d5467ba1e63c2c5e8ba8695a659ef09246878938c96aab097222a5a4287659ae35e16879434d49b45d0f8690d26d0f2d4f755beccd)
(br 102
(k 5 12 0x79a331713746cfb3de3279c2c21ca38cc549f4248c9eeb511e4ca330f)
(br 123
(k 5 12 0x2cd171af231ae72bec63a868b93f0f11a4793231e324da2e4f96a5189355c2d09)
(br 125
(k 6 14 0x10f394ad25d0b45cb511e8695a4d92e4fa165aaf491a4a8d8a525d1b24511242678c8978693246c998b8ab2650d51a16cb2428d9468597ab3)
(k 7 14 0x559af231271926c22acb919331723259a8c9f43c22acb264c728d1a5e8bd8c847a22bd394a54851b2661ef313b46c9b454f331d966b8bd26c9f559463cc8331d670917a63a462e49b264a531c9f87863a2a5e93e8ba1f19848659272513e72a96b92f4a398ea3425570b21610942d024dc650f5e9cab5)))))))))))
(br 84
(br 134
(k 7 20 0x48566485268f91b40dcac924a5c9ae8d91b40cb98fa2a898c92e51385aaca3242ff19211a64aacb39191145e16bf1925f9468a9727fc1c8d9262cd11479fe4ce1642cff559ae51972fb242b11666794623622324ff2e60e6b58e58a5c64a7448d1b3ee4a5ca0e8195a4ba2f0f07d22cbf396529092255a6c4550f9291a4b93a2acb943c9147e52a1)
(br 95
(k 6 11 0x59c4c8a95a7bc2c92ac428e52fb2d45a9ff2113658c3c5190eab22a899ca63a16265172d64293a4b11)
(br 88
(k 2 2 0x2aca5)
(br 80
(k 5 12 0xcf324b3092b24f34556651c1c46c7383b34ff2d4919f68b9fe559ee64a750f)
(br 135
(k 5 11 0xc9236478c9859ee2654a83a228a89726c9d3dcd75cb1d17)
(br 78
(k 2 3 0x20a42c9)
(k 7 16 0x33d1712585a06b331c8888d79897324a38189926ead454a52e51328e17230d726d72649254449b40cf34562632503859462367ba2b0b444cf63aac8d9555698e24ec733d1744e4a33d254445ca06c742e4707047ace0e08f3dc1d2147c979eb34a084dab5216498e66bfc8895a28d112e490ab59e6499a72ad45699a42c92c5d665a8b588946529ca15a5194b1b15b297f9295c8c933466acca339606fb)))))))
(br 95
(br 135
(k 5 15 0x1f68b933250459025ca25f68ac450931c8895a8b9724fc2c56ad4973343f99266a8507)
(br 136
(k 7 15 0x3dc9732c67932a31729b45cc7242b324265c2c90a164c9664d98e65aac83a564fd0749ccf91996908b3485268bb9433dee8397a4d8e58b92185ad4494994849732e1672c5495a16559968695a72a7ca694d42eaa5e91332e7a8a98f09)
(br 85
(k 6 13 0x6597b2344c9f2e4639268c9324fa8c1927965bfc4949f3fccb90c2c65c2445a4efb26c5693285a62599365098ef7)
(br 133
(k 7 16 0x12509f49c1ccb126c718e7fa327d89f5e942a317a3d9464ca267d915869624f942b32327bc2427c972662a4ae5eb50ff4592e4c9964fa0e485467bab427d46658cb13650a8d132d441e32ad999eeb91f67b97317)
(br 80
(k 6 15 0x9392e8b9626693ecb1ca66a8c6593eff13149ca348c7291b1925d9641d665893f0d043cbd17334993fcb127ca36596a59c249393e5899a4c9468b99e5a966fb24af7)
(br 92
(k 6 15 0x434ff1164ba4667bec22e32b12f49b267172271527cb522a45e669193629b1924c9b45df689a8c83bdc58946c7)
(br 125
(k 6 15 0x89a4a435125993e6792f4ba2e7bab4bd3345347b2ccf748c973987b2cc9b25d7a66a8c7f9eeb12a659a86b5)
(k 7 17 0x19a40a8c9e89f998ff91a4a4992e4d9190759391a4cc3428e1b2548c0cc7b86a3292c849f10e679464fa5c67a4e91a427fa4a4f94649c9f8c9331756b2c4b99e518bd45d0791acc0975994666ca626f724e31e328a9092b6424364a31d27919368b93e41d662ccf789ac483872bfd0933e26b5))))))))
(br 90
(br 88
(k 3 4 0x4250f3ecf7)
(br 135
(k 1 1 0x9b)
(br 80
(k 4 8 0x40d0b28ca0c1c5cc4c679e719424fb)
(br 138
(k 5 11 0x27cab2f4cf1378d972519e703263111af0b2068b97246d1712f3392667c64b944cf359c1d09)
(br 94
(k 5 9 0x46cf313b8d9ef11081479467ba230922e859ef1311b339268b9e64de123de2307212d7)
(br 102
(k 5 9 0x2628ca3e4ba27212724fa0625ccf518439464f90bb7c660e4e4f78b851c85e6b3)
(br 125
(k 6 11 0x28c9b274ad444e525e9e92e7f93a2ac9f8891b23e322369325cd78b864c64559ae47a751789b3c45d1342e4215b5919c9347c88a468f9571345cb967946b3)
(k 7 13 0x9713e26e624ec85172e4e52227f93e48d3d25c9d15689a471181888c8c7bc648993f1751b3c989e6159484b948e06cf8884526cb940cf38984f9ae56bdcb951823c9b27e32c928e161cc9726d1b2171740c9f84acc8d88d9cb3b8c8499fe56a8c9f2065193a8bc459f07))))))))
(br 135
(k 7 21 0x324b925c92972a52649d4548a9730b4245ca428d93284c448db94aaa1a8493a8a897649ca9b45c4564a10b88a465ea42f32ad1b22a7ba654a10a4cc2d362e4d74e88a85911647a4e5ea0e4a5c92ef323246c6caaa64a558825e3292a46b127499838a692e5295672bcd1b26cf784a1a2750b2228fd54b1434ab8191f0b248a3685c950d3dd036491966b1c9f)
(br 88
(br 82
(k 5 10 0x1431b45b2c46b1c599427dc2c50c2463bdc6397272c0d13)
(br 139
(k 4 8 0xd7116cb1965e9f689a16b93dce5)
(br 123
(k 4 9 0x59d044ba3e8dc6485a3ec72e4a140d09)
(br 125
(k 4 7 0x11685956cb2f427e425ec0ce5)
(br 131
(k 6 18 0x13349d0d2f5065c92ec712eb346c9b12e59a749f44c25d0b6396681a272323691a324ea16a104bb1c9b2b4cb46c9f285138cc24e5)
(br 94
(k 5 7 0x2370d40c8cc548da062ae2b0b10b59c4c559af09)
(k 7 17 0x1e68f855c8d97192325591e31e42488832ad2619d2f152649b27c65956a144c63a624f642899cb0318e5692e7f972486468c8cb4d82158eab25cb940d3a4653e50a270d1e64ca4650d0d35d228fa427f93f4cce523c9948d1f3fd1a4b8973fd3a8188d93e79aac6393f1926d0d2748d93a86a32a1658a13fd1b3945092e559371527d1340d730b155465425587988d47a1a48a428f92f1935d8f09)))))))
(br 92
(br 80
(k 6 12 0x46caec5ca5196175f672c644669b1544cab28c4f9cb0d12e86a327d9465583544daf0b1168b92e859172cd3a8194640d9f072baf7)
(br 123
(k 5 13 0xab45cd709345cb3679ae8593e2ce2683a3c5995aa3394c7)
(br 125
(k 7 18 0x46423645d651949a464bc349b08f48c9347d966794b171370323e7993635c9e8b89891e4bb2c9b81c4424d1767c4c16c6f25c9d43596a32f48894686a3624ca572acc4b8415197a59aac46513999570b)
(k 7 15 0x1132cca3394569968b93f51a264fa227fc2c799158191519e5697a63c0d1388881ccccb39546454ff28e1a40d1926d1744d0d2f5661f617231163cd0d6399e4fa2615a9720667a6d1b4550d45d0b44cd791a346b92e16765904bd51897232a344e1a2b27fa5ca385aac5293e8995a9195f42c46a3c9d45d0d2b49f44c63c44ff1365197a57e9a86a268595a7fc8d2f07))))
(br 80
(k 7 23 0x1cc4593ecf35c9fc251323289a127dc2cf7048a95964e87286a4e94b198489899606899464559e4a5092069192e489277342d19264a38691b3cc8d99b37098c94cd4a63679c8d0b24c9712667c54990aaa4a52b950e22d9e499e7191152963717274818999ba3279a7c1d4e24ca2e4ec24918f67993a49a06859328aa2f1311967a8e0e1ed09264a340dee2271b40c4ca270d3dca342df6b3)
(br 94
(br 125
(k 5 11 0x1069727517324a512e81b34a342cf321a499e6889ee85a2e4ea26d7)
(br 85
(k 6 12 0xc720648cf71128649a324bc348c907150d7a1a7c3dc97274f359c4c86a324992e8a9eea33fc20e2a4f95a7f9ae5d4ff1664ea1a7f99343a5a2618e6495d0314a59a4dee51c2d09)
(k 7 16 0xc911527e0641cf38d9ae84a2e465178994ab331c25e32a311984a368894a1fe89b25aead048c6cd74449d2471345ca35998f0d19246d034349d45d132956663897518b327cff849034351141d132947fb5d5b0b08cc1d0935cad47c9327d035993a2268891e5193e4e99ab34b98ef7)))
(br 102
(k 7 19 0x1cc9745d37649168f9971927ca31e651c2cf733c3d91e8489da5285a4a7b23d0927e36425468b9e68ac1c7b8f342d2e33c8b424f38da2e51c4c909228493e89a167bc0ca51534851944e36494977b93651a06fb)
(br 123
(k 7 16 0x49b3c2b5036488324cc7529364f94612f1cc9332bec4cb24978b87d9ca6531d3a6b8495f64ca0ca335c4ba2ec989889b2616b311e4f9ae2771b27d9263a225188db24cf49aac42c9f5695688c243249746c9928c9b4249f2956707)
(br 125
(br 89
(k 7 18 0x10d494934649f26f1b23c9b28e993cc54d2327d23170934de36909198f8877293e4b9e64c9198ba22ad15649a2e7991767a744891e46c994649b2ad9e8bc4c479328b9264f89127d9679a9464c2c8ba16a3)
(k 7 17 0x11e7988b9ec6d191ae40d17212069b47c436429d44c39b949f42c27d238ca2249d114dcab35d2e25d1f27d257289747c998b88ba5ccf46cff869210e244c6493c5d232451f3fcab444329131b4e8469ca489ae88a24972750d5189f2751f25e0648e1619f191126792f48e3646d370d19e9193a79a4f1709f869370308b47d193fd564da2f1342d92ad))
(br 131
(k 7 20 0x10309f2527f93e59aa8cf24e1a33c59264a53fcf38b89122f0d3cd3a2470d51851a2f3346c99444ff85b2c252cf8d843c6cf34d91e46d034a419a6e4607fa5c6ccb859034991940d2e494f34c88f2662e40d1b265175693a8a903465154f84ba4a9192679b249945d15899173cc369ca972449331c9f2641d66f1945511849195194ab3)
(br 89
(br 132
(k 6 16 0x710e28b2449723649c5c8b9371f264c742c9f0f332d924e93e8688f27cc78da2e8ac644b9364c885b251545aac4ba064ca2f13444a3156a5)
(br 133
(k 6 17 0x2d71b92a4240cd7499038f92e48493568c72ce8f48cab24ccb8ca2ec90e54fd568ba751510326c9347cd7265928aa7c4bc4c0998aa424d9ca81b1d1355a94a3)
(k 7 19 0x15d116479124ca464d98e7325c2ac976599ead15a399064ba748da7c23c872b489264cf22d312751148ce71712e67c4d15232569368aa26f312f26e368fa424f9ca484ab6592e1970d2d72125c6595667c7c9f988194fe8fb24972655a19eab4ea2a3262703232a318e33e06a5)))
(br 86
(k 7 13 0xd709193bfc4664e4da13110ab35e127fa369d1fe88a8c8cc5c8b932cf2ce19e4684c0c25d43918ff24e3240d194f9464ed1148e2f0d2064851f264ff91a324ea2e50d465ae1b0b24e3384293aab3ce364fc9f25e122369347c9f25cff12eab8688925c9f46c1fc9d94a429192ecf8184ba4a91a3e4ca127fb2e2e25c4b9364cb3d17898ada1279b2e16c9)
(k 7 16 0x9bd0c9347c9735ca1bfc3ce8649a3e4b9470b42491a424890b9292732d1526d21128e5464a349a3e4b9254651f8d8e54c99e246f326ccf81a12a5040d2ea19264cb2e1a4356f21a7f91e6bd0c6599e93206799af1f8d92124c49a370d4e8cf24e321af434653e22c9f8489733e26262f33fccb35c971ae65a3e819ff1b46481a7d0944e16c9))))))))))))))))
(br 90
(br 88
(k 7 18 0x26e7894275afc8dc846997e20ec34791b34d3a466162fd0b34dd687907549e305119839ee13e4294257c6da64857aff1ae789d672bcc26e3635ca93fe0e232bf758d779c4c26c9f3fe0e46d0744cbf3fc50bccf76bc243ee0e212d779898b5e3675c5c98884a0a579e2eb83a2e10b45e3731414af3c5ae54c542f9094c6364ea1e78aad03)
(br 132
(br 129
(k 4 9 0x75a2a8da26c3264c9394ad)
(br 85
(k 5 13 0x1232cc56c7d132749f39487b4cf722269bcca32bd15)
(br 136
(k 4 8 0x2fd0514b95947551664f9d687a16ad27515)
(br 138
(k 3 5 0x5f9e666c6517)
(br 130
(k 3 5 0xaf3fcbf2327ba8d1b)
(br 117
(k 6 11 0x4f51b264c32f49ba327997b1728449a3e879324dab4ff1553dcbd9e9462b49b41c972be32898c32649b28c9f2f56669a16bf)
(k 7 19 0x48c64c7c4ba1e69c4ca32bc85891b4cc397afc8ba1e5f95e35d87072922268b9ff0734d7ebd1eecd04b9e672c1c4bc4ca4a75172bdae4a4c3334972649493e56a6c95a324091e91a424ca3e4dc4d172744ca2ea17b8c9274a1335462fccd28e161cda63cd1728ccd34cbf654619a65fa576517e519a685d357ab3)))))))
(br 130
(br 136
(k 6 14 0x44d0745cf71f64651e3eca38b95226e2657ae48b9364f9e27592b54afc7b91e838f18995e3ed46548c32add6b309b44e7b03394994550f)
(br 131
(br 78
(k 4 9 0x2be72cf1499595e51b0c61c3ceb324ff)
(k 7 22 0x22f3d7dafd1322e50a3257b3c91a36899ee8591b44d0b8ba8c4e5153c59ea92327fa2a7ba16eb32435c9dae52342e368f92e578bf4c8bf8c936544f18b91b53d6d4662a0f6579cacf2e5422e4cf26d178984ca36c9454b9758cf2fd153dd132e5460f6bea3cf11e3492e51542d5233caf2fd0b7dacc4e4d742d2333d1f3249b4565622aeb46ca926ccf59a267b94657b0c4accfa49cb0f))
(k 7 20 0x33cd31468999f2f069a3e5e47def3d1ee4da267298622f2f44c23c8d8d9464b93645e273d6b942548a13dca92726d4648567bec7d952729ee85abe558d72cd46b90c32acb933df6af0c91525599242b3cd37dbac518649368bcf5ae44d1f3dda657a06ff1392649b284b94bca32bdaef11496bc3c6b9f67fa16549e24f532bf)))
(br 131
(br 84
(k 7 20 0x33cd724c9730ca344c175eea11664d9929fc5495c44899665c8b946e2a8895aeb1133c4c935cad94a227b9119fc3ca4c2c1cc8f4451595946858a346d134451542d66cd2925697233c838aa2220d42878a6ca51166c0c56a22284a330d119ebec9fbfc5c99230ceb3c4c92b6528899a878d74450b7b9fe7dbcc819d66697e2fceb336228ac5ce5)
(br 135
(k 6 19 0x93959ca4ca3e758eb899722f62a24c97264ad3ad3ebf0935f9aeaf324cf13e5ca468f93278c0cf32328aa5679a066495ec30f18cb34604759af5546c9d94a067b9caa1)
(br 80
(k 7 19 0x8da46499e25ccad172bd19083619268d99e6b8972bcf19fa2e8cc541e32b45caf4662a9f27a8c92b4662b1322e5c986a322e8ac2c95a16ff1068ac0c6ba62579fe1667a1ec8345e32fb1434dd192bca36199a7dbcc204e2859e6e5)
(br 97
(k 7 18 0xeb24e469928fc8c59c6ccf192aaa745ec645ca32679371526e5e8d75992e4d9378a93a67c442cc8d2751b6b99f1308f5997e5cc2ca327e8d93666a56678313dc9597a67c6c9b1069d59a1651bec51abc64a2a8893a22a9f5cc0ca0a3288a2a25c9b899464549f42d9a579f6f3)
(br 121
(k 5 13 0x1295250b6697a4ea2a579ca56accb91668ba2613e46a3e8995f618a97a48d153ecbd88a16d7)
(br 94
(k 6 14 0x759268b92eb34644f92e59a3623dae8cc54af11575a8c45517759af130d759a628c8eb35d3e8b93a23e2a89c446ba26ff1114fa2e578af3ddae146eb59bed03)
(br 127
(k 4 6 0x454eb17e75a2666cace5)
(br 102
(k 6 14 0x1f685a467b99e8bcacaf17e10eeb22c972be7e33ceb94a2a4a5158b8cf3dc9b888c945488a2a91b3e0622a97a3291a2ecf8993111e3dc65f6b3)
(br 129
(k 5 12 0x51a3e47d1748d665c8b32569322d271e2a348d17888b98a88aa2f4b899cacf)
(br 87
(k 5 7 0x5248ac5ce522e4ea2a4fc4442dcaf722a5c9eeeb)
(k 7 16 0xa339428e5e4d9ee8889891a47a2a93a7cf79592b45e2645e16bf2267bb3c4fe368b8f733d3f45e3222cd733d1b2364b93675ae5198a89fa365cc6467c56262365fb3ceb24c9d27d0b2e5ca27e7ba464993f8f89348e268ca2a8bafccf889291924ccfc8ac5c9d13e34b9467c448b9367293a8ac4cb951acc2e57e4e99e2fcb93ae528b89f24d23324cf25d1b264b9275171e28bc2d66518c946c9d42dcafb)))))))))))
(br 84
(k 7 17 0x454a13fcb92acc322a509668597261c7c2172f5f986679a6559173c5214550f42dfe81851ca51543cc32ad9266c4c25c9b35cb278a365191b284c98791b5598628ca12ccc33ad7e2e5fe12ecf35cb340cc3334bf1474990bec42d1544ca16b8d3878b97f8b97899a819d6f320640dee46e1e2e5d65353d40dfe619e664b945c91319e3dcf5ee3c61e858fb42dd625ca343cc342e062e5e644dca66a2b11)
(br 133
(k 7 24 0x11b65d0f3cd17274e552515232fb44c8aa844c5136ba4272c44a312352513395ae30e328887b51bdc69a2a7ba2251986af22e485ae89a2244d56518fb34ca37bacc5250f6baf40f24ea2a8997b216b95e5097272bfccd3c4eb14623c89946619ee66c64b9889314843895e47c64b945c3dcd759a4651a428f9728bc4d5a2572f7f8bd2850f3fcc32e5d63fcc369afd03)
(br 136
(br 114
(k 5 13 0xcf5850f2bc8c96661a4257a3e4d94687a2ebf40cf3)
(br 121
(k 5 12 0xf12cc9f2bca325cfb3dc3d95ebd05ccddae57a2a66a1ec340ceb)
(br 89
(k 7 19 0x15552cba95e9199f1f26c4c5232bd9f1b1e290a465fa64499d68d9371915eb923e5f8bdaec5c4c62e4da744b93641c4ca32ac16956668a59e28ba428f92e51ab4cd27ceb26d7e5c97a61bdc2e48b804cd0b4ab30ca33adf7030cf9097ad7)
(k 7 17 0x35c117475f9ae4d8cf558d71264fafe424c4d717e6bcf62e24255ab53a2749b2ad212bd86486263ad46fb0725f95eaba7a23e7893ebf33e42f709f12e8bc3ca32bdf68aa263ec9b45d314550f6baf49495647a464ca3652c9b28c9c9873112e55987135cc0c41a1e4fa2e8a946cd))))
(br 114
(k 7 16 0xeb5696689b4c94a3e9095e8b8d7a1afcab284c312e8ca2e5096655a8c5750f485ae619463acb947c9f2bd1728d7ef711b45d5a44d1b26cf7519d657a1e2367b8899eea398b5cbf43e42ff19e69c0c6994289a0675bccc9)
(br 121
(k 6 17 0x22e95bfc2e5176b986fb07b30c9d455ae30e568bc4c7b9f689a8430caf7d8d745e2650a8c61a270f22e4fa928aaf45249928c9d90a324da2e7dacc44c999e8a32cc9726e524ea2a5cbc503334eb)
(br 92
(k 6 14 0x11525c9d284bf33c95bacaf22e03a9dab44ac9f44c6156942bf8cbec3ed2347d1726c7d936898bf26cc31956c3c51b0c67acc789175f8ad35cbf94986f712f4ad2346c55c4d5a51a2b03)
(br 117
(k 6 12 0x1ef1b1fe8d8d39592f8b99951a26559e2ad2364e92e6695689986509e2b31432913223e8999e69cacaf2cc59d0d5abf)
(br 127
(k 7 17 0xd333cab275178da2633d1345c34d2326e36a39e8a39491b25d135562a5ea1ed7146bf21e46cd72f27b25df65f90f17e648932649b3dbee564653e17ed33de2e3ec973dc713c53a2372112e7bc5d4645c90a8e26ad08d936ad45c9f28cbd7d9567babd03)
(br 95
(k 5 15 0x4f99efb2bc6791e8fa3251acc1a6ad48c9b284cd1324b99a4d9430f1331744cbd2bcc32cdf72f)
(k 7 24 0x2ad55186484bd8d9a64bcd34a61ef71ee8da2643ca1a5e46ade94a4647a371923281c7c24d1b90a464b9a713232479264bc5c8b9139ea1e99679e246d1726d0f12134d1756ca5ae27c99508d71ae899568f6188bb5ca140d4615525cc26b93250b3cc328d5e4f57a6691944c81a2e8991b44d0348e3ead22e89a64f12569ca2e81926899e2cd284568ad20d1f4ac8b4c97a4d942518a37bb4c67b0d66fb))))))))))))))
(br 88
(br 132
(br 82
(k 3 6 0x6a7eb2c974550f)
(br 126
(k 3 7 0x1352bd3d3dcbd3ccc7)
(br 123
(k 5 8 0xad2fc59c1c8fbfd0540d1705995b4d83956829a719)
(br 87
(k 5 10 0x32cd71968f98675c2ce5186659af072f4174ab30e3272bcc9f)
(br 138
(k 6 19 0x1072ad0534c35e46488bf499134163e8d9324d8eb54d3e8b956cb1aec742c13ecb8c8d750a1672bfc31cd744d96839caf32322cd42c329b03232bd)
(br 121
(k 5 13 0x22d138cb2cd727cab22ea143c6b95650acc559072cd424d9a675a1ec340ce5)
(br 99
(k 5 15 0xcb2370f0399ed968cc2c8cacc86c0cc32f42fc9d35d964b9868b9ca8d9325e93e81a1f07)
(br 97
(k 5 14 0x9b2acb346c51d3723d066b92e8d8d7879370742ce540cd3)
(br 114
(k 4 6 0x75a2f2f08b9e9ae8bc1d05)
(k 7 20 0x1194cc9f21d272349947c86a2c9345cd721a3ad1756cbc2aad33d92327c86a56459324e88726542909268dbfd172aa4f93705758d789b2c75a328b93e1fed33ad7597a36bd28665a364c93a4da2e5450f4fa26509d70b22e89c0c4bd7e6b8bf35ceb8594281acc1ff0d2f49912f22d2395a2ecb5fa366b8cb5993a48c5ec65364653e32d1b45e268189f44cd745c4fa2e6bafd4235e1f07))))))))))
(br 126
(br 82
(k 6 18 0x105244ad83a3e4e48b2449f8a93641c83d45032362e2e4732461679942cb1a6fb008c5cf311a50cf596af18ef71971343ca9)
(br 87
(k 5 12 0x12e4cbec8a87dab24e48317838d35f986cb0a9b2cbd83bfc7d97af31f661bdc6198ea9)
(br 80
(k 6 15 0x2fd0f10f7da0678c2c45c9f43c8d47c972ccd35fb948596649a3e2fd8625642a168b97e9f65c1c6199672bcc3d9e232cf389a0eff10520e82cac9f25d1f45cff43cd35f98679bdc4f96699)
(br 101
(k 7 14 0x8b9f6699e2bf17e8ba7c27d1740e0f151a64d9868ba070b0d33ed7f1313eb32acaa9725f92b46e4a4ed1b22a8dcad032168dc8cbaa371f45c9d83b1c63bccaa92746e5662e2e488834f93a4d88f46c78a7c9b45c9d0f65caad058f9074550b899e6ff)
(k 7 20 0x45ce54148f48c9722e4fa4c9b24ad35f88290547ae4d36189b30d5225c932a422ce530e7ebf34d6611659afd035585f93a34c53413c57afb13145cd35f9722e48d27c972651f30e0e236262e61e1076357e82d05525e95af717269a06f30f13dca941d7eff041a3e8daccc343cbd7b9fec7)))))
(br 129
(k 7 17 0x42c849d42c4fc35fecb2cc65d2f454f365c1c2425ca4648e3eff65c14f73943ad151228aa5e0e7ba0a859a665b0c1041db38829e23310661accb943e1a4c51546d178390d46d7a799eec71964ba0e759667d9ef131f683a1e859fe31d07a695a759caa5186729e6759a6a9)
(br 84
(k 7 16 0x34cb34546991f2511b4849d25dae7887892e4eb5e1ec730c5fa1e6186192e579364cafdf70710b8388db0c9b1e230f1abf07b5f9f661accb58b348561416830b34ce592bdc22b072acf75fbac838d708582a2a8998f073dd7eff07b0555520e87b1e4af31a68691a4e8d3415667b872966fb25ed33dcff5f9d717047b5e4aa5)
(br 82
(br 137
(k 3 4 0x122799d6cb)
(br 117
(k 5 15 0x488f3579364e49d86a569664fc652124d1f27b1b2862e4ad558a972cb)
(br 123
(k 4 6 0x2b4971ca3cc85972b32be0ec7)
(br 125
(k 5 14 0x22cb39088c9e669c94ad2cc9347ca141e2e85972cb)
(br 130
(k 6 14 0x57a2a5cb2c9726ce509b9591e47d1b23431d5e8c9664993e6d4549b65c1c4552127c932370735c9b9cbfd0f09f2cc732bc8d4551f639fed3)
(k 7 17 0xaac7799361b5422349127caf0b39c95acb26e3223279b2ca0b5c9b8a92548c9f87c1c8ca4e9092e8f966236364d94246469943258b8c718f1948c9127ca10b69727f1b1ae9b0cb69c5e2a11a8fa368ba424f942cb57a1e78c2c18e69c6c9b42d9631e421192e49747c1ac745e2a12746e324862b395794287bfc9ca42e5))))))
(br 135
(br 121
(k 4 7 0x186509feb92b4f111a4b93e9193ac7)
(br 97
(k 6 16 0x10544ca12f472c54ab1254adae758d747c6c7d9ee919254887b8f73ac5305498f731ceb8f923244f74b87dc96363dcc73ae321c5361d72b3dd42434bd35c9b8a92b89c1c7d98eaf1aed3)
(br 117
(k 6 15 0x4351926cf67b883c649726ce54fa2a8288c923264fb2f4e5a1ab5057f88aa268cc1cff3dd4269a163c52747d2342c8b55afc5f97aaf)
(br 127
(k 5 10 0x4651527c90a2b132844ca870d236ab23705236c7236af)
(br 87
(k 4 7 0x83b5cc720e789053dc6bcbcf141d7e99)
(br 130
(k 5 14 0x8daac93274f125d1508549cf744d0d3c49b27c8f929cabf2e507)
(k 7 17 0x9b25c937db5c3d9437b9e24b94d4dafc4d89746d1eb917f171729d45425d7e8aa7c5c893246ab26d7e2ad2369a2b130a6bed1f27cd34548f92972a11ae69a2e4e9e25cb1c06f2e55723928d34951b8c9192e5368b93a256d78a8fb4553e2e5430b125454d35f84c91f2547c9745c9d454b92fd8e15abf2649b86b9407127d2624d1f27d36bf7d98f07)))))))
(br 121
(br 97
(k 5 15 0x95c552144c9d46c9b6b99672c2c909365cbec3eccb8ca2b07196eb196af)
(br 117
(k 4 10 0x41c5795a2ea8ac5c9d7fa26cb22ed32ace5)
(br 127
(k 6 15 0xcb1972114198a324c937153dc65c4c8aa84e5045b2eaa5ac5c9e33f8a919908d741d3e4ba364c88b8b93a7b9cac712122a83c5cab26c9f6588ab2d425e9eeaf)
(k 7 15 0x59c5c45517275af071212e5ae41e2e4e91926e2b0b0cb6bc4c20f172cd96a11212649b2cd1b275132e616ab12541cb96bbdc27c9125d2146cab274b32e44949d4f956479665c9e28bb2e1622a9da5e429969190725106469964f92f1922b172760ec718ee50cb27c998b9ca32ca13961631c7d9e32525c9918f3f18e4993e4b9f71726c9d1724ea84e58386bc1c9b45ca1395eeaf))))
(br 123
(br 97
(k 4 8 0x2aca1166509365fc1caf2e4d3)
(br 117
(k 3 7 0x10b2cd2141cab34cbd)
(br 87
(k 3 5 0x48c21cfb83a3cff)
(br 127
(k 3 6 0x2365c95a5eb5cbf)
(br 114
(k 6 13 0x19120f414845cc142cd8f1b25e92a649b45c909f69d04eae52147c972ccbf26e8256a7c5264b1320aa1)
(k 7 17 0x22d564ae468f9a6156698fe59b5c8f828fb49c8f28632484d38593623ca18b88f47d1734cf14fc94232ad46e164951b25e2644d3646e2e4eaf44b8bf47966b906990e47a365992725274b92d64793a8d9570b6bb1c1bd7e8d9f621d2f24a8cc8d1f10e9325c56bed1b2e5662fcb94d93a31d3e17e8d97b252762609f92cacb92754307))))))
(br 114
(k 7 21 0x24d3325d1b2ac82acc41c8395b254849f2cc9747c45c5c9b34df626d174560abf0f6919224ba36c715659882a468ba428f9724b93e55b5d8f0b23631d722864993e5cc357e22e6bafd1b2660e2fd07898bf274d3508568fe63ae616ff12f262959164693659823c851fd3320c9b22d0d4aec3314162a524fb8f89f2e55a455ab89c1d7eeb0bf31e0e4cabc1fcc71f6899a6858d9d6c3)
(br 127
(br 87
(k 6 21 0x1374d47f4bda645a462ec8430c5c992750d759194352146c9cc5c9926e2a48c4183b2c65a844650d4849b46c992e49f6594275c2c2eafcbd)
(br 99
(k 7 14 0x489eeaa6b919083246767b8fb2c8c9271b06bc8c912471f415970d13148c913c51f24d968dc2c2332736a364b9e3170aac8d969d23e46a3622e2e4ea1ab92f44652735d1542c9147c9f46d172759707)
(br 94
(k 5 9 0x42d55464f11d6a1bed172871346c4b8d726d1744d7f07)
(br 131
(k 6 11 0x48c91136759ec9308b5f9970d1e3171969d2329fa2e78c542fcf18285f95a1a4ea2a9f44c21519435966b93a8aa26a1)
(br 133
(k 5 14 0x5552310d69a866595678afcb91969b1233c5969d1731517eeb22aa199713132959f6759aea1)
(k 7 14 0x11f17f1920a085b5c651b2ad972108f2b5965fc5c4851765a745acbf909371513f25e0a32cb98c8cb2fd364662e23298b2d3a32c9926e2a9f0cb90a2e8ac4c6597213e8bb2e321fcb925d178a8cb45e26a10d322c9735d7e32d1f26d055ca2e24289b2d3a1a65cb2e2a485312a24bafcb94553e22a89b2d430d))))))
(br 117
(br 87
(k 6 16 0x1f66187f21c8b2349b2660e21c8d47c8f28f23284994562e4eb2c9189f23d0d8b93ab942cbf2acbd)
(k 7 14 0x2f486895bed078c843c1e2a59afc32e320bf78d1c5e99717868f18aa7c7d91783c4c48c972cd7e8ba264e917276323c62aa112320c4b9369f5fa2e27cb94e93741c5f8fe4b9e2b98a85ca2e9f24649c973ecb94fafc9d50c145541948f43ab57e10a4d972bf45c34cbf154f86155abf899430b116ab106244932f48c97b1546c48c2c41b2e0e559a6c3))
(br 87
(k 7 17 0x12323c8b89a8f97250a325fb2c4799635c9b8a93e22b17508d361c2c6585f882cb26420c161a4e5753c435c352650b6592678c6c6592f191969f8b863882cb4e85f9364ca328586320b2e2a32d153c49d04b0d2fd4231d87071254551b6b986bd)
(br 130
(br 92
(k 6 15 0x13927c8c9e315274c326d0d44c1bc8d23d1545cfe4e53a4b97e49d1b2931747c972fe1625c9d42e2686956d71168c956ae93a4da2e59a26fb)
(br 125
(k 6 13 0x196bf0aad725cd30c32adae8fc6c559a65fa6490acc9b10d5fc5ca4a324d92e558a4b5d1747cab65a746bc4c2fd1630e364ea268b966a1)
(k 7 20 0x25d2746d1745427c8d2fd1724d1b658834ca268a9864849b12127e4b1b274a145d13455af0b21a4ad2325c9d2851f618c348c9b2749f8d8932fc9d78a268ba2a095b1c8799c9463a1aa8c9c858aa8d1275f9af230aab30fe85c6c8dc7c59c649b4545558e8da2a555424d9669f27a1166fa8a1699a2b1718e4f9868ba746ba328ac4d9707)))
(br 99
(k 7 19 0x8c9334c49d24b6b978913c64e46a4265e4655859d563e5a5198ba36cb264bd30c23cb392a424f9724b97e1271feab25485324948d8b9234acbf2452125cab27e2ad7091bc49125d6661a364f93a0aa8ac9c97a1a8a90d115161351af148c495268aa16b30b392a44aaa2b1909f42ec686c7d1b1af172759707)
(br 131
(br 97
(k 4 8 0x25c4892f2712245c6c32e1a9d44cb31af15)
(k 7 22 0x12b5f9af2f48c59c2c6596685a369347c59a3e9904bd16cb35cb35f91e9192235c8f1e2659670b46d264fe3e4b9330d13349c8d47ccb5fc648d93292a329b24a2fe33171316ba749388da2e5fbc5af151065f865bc4bf4be1a8c91b35cbf85a2e4e9192f62a9f22e46d17275af13046cfe8ca2e5fa7d964e865a4e6d215ae22c5fa7cd78a8b348d1727e4cc549d46626a1))
(br 97
(k 5 9 0x2369097e8992e4d942d70fe4b9664d9a632d7f0b)
(br 133
(k 7 18 0x1214549d45c55a5659a424da362aa86aad238f88d8bb2c9396678a624ccb392a4222e3224e7f8f8872cd2e4d89923d2147c9732e2e35c9726e2a55afc90933243411497e484cb8b93946c9b2accb78a2a9f24a658977d93655855b4d2325cb3455af1324a558d747cfb44cf11a68fa364f9f67f27596a112e4e9562accb35c9b45d132cdf6b9)
(k 7 17 0x2fc8d9fc972642ad961164cab456bc48f26cb327c975f8d322c9726e3215a47a3e4b996bf17e9f0cb4fc662e0f148c9145e1a4bb5c9b4e87f25cab156bf4644bc5c9b2cd7225cab12e8d956d78984fafd130cb1662ed727542fb))))))))))))))))))
(br 86
(br 132
(br 134
(br 76
(k 4 8 0x2cc6b8fe4dc4d0319307394ab)
(k 7 17 0x3fc8f47d0fa1afc75b2c24d966bc5c9d2325597e5ea7c32cbd7fa8c91aaa2fe1e4bb2421c8b9d6932bd1b6589792e8d95ecb3ad462fd1b35cc92bd3e5ea1f070eb65c0c8b97e21c913ac9327c659af1746cbd2760e81acc3ac917f9564ba365194d25ca32bdae59a0632ceb43c54d0327caf65a1f55838af72a6c918cb4851724d7e35d928d93651891a424e94649a2ed726d665ea0713))
(br 129
(k 4 10 0xce4fa2e758a59d63e89a22cb2acf7)
(br 78
(k 5 9 0x45cb342ceb13e27d2e89c64ab44455bfc4992e859e6899ae879eec9)
(br 131
(k 5 11 0xeb0978cb2c8b9ca4f946759ae2653b4a62687afc9ea328d9324f9963fc253ce2e87b24c294af7)
(br 100
(k 6 18 0x2148f49c8d24de6659ed1747c3dd7f1926ca8a7ca309748c8d24ca34849947d176b9364f5ef1317e2ab2b3d97a3cd2e8d93235d364f87151bfd0f2ab0b)
(br 117
(k 5 15 0x15e46d3f1944d1104292e57946ff23cd313eb0aacb33de322ac55c8ca347cd332e2685afcbd)
(k 7 17 0x24d172ac4b91e90a2c55a3e519268bb2c919268faf44ba2e8895e27caf65946f30d34457e79c3ca516679a42888fd8fa3235d368b8cb2ad0f4f865a3e90b5c9b446264655e5191b464f345ca37293727d4b0b17a658cb2f63e25657b2e324da2e1d4fd2ad0f4f946107192acfd529caff08d28d0b2bc8c9fe87d0d115f94af7)))))))
(br 134
(br 135
(k 7 15 0xbf1235fa324ebac3ad7f13075a4c972bc7592e8cafdf6cf17e6792e4c8bf25c9b7893aab17e6442bcb975d25132a686ff09326c8f2f4ab7d9fe8c92944cab35d3a2a4bd3c60ec920e759564b9cb030cf5f9923ad367293a2bdfe55a06d3069a149746c991a6c91724792e72a75f64be0e788bd264e55792726d4340dfe9f0929e272a246491a759728c95e6bb3df67f92f17)
(br 127
(br 79
(k 6 12 0x5bc8f50ccb26d171ae908b923e3e8b92e9d1ae5fa8649d96a33943950b5f9970740c44972466fa4e8cb3a9caaf)
(k 7 18 0x4492e4c9ae4999ebf2669b17a459224e95283a2eeb17e67c4c899d69092e23d1744d925c8eb5ea8c22d7e72c2c3ed9212e32ccd1a479218f9221ed214d87daa53a8c93f61e2672b4c49d7e4d93a5eaac3a8eb42d132ae3d9d685a276590b2c7591e48a5e6594d4be424992e32ce583921395323ac8f244d332c1933d463953632cd38b8eb394d34e8bf34c9b274cb396163ad52af0876597a729a703))
(br 129
(k 6 13 0x8f25ca924c649531f2647da4688a3f1b08d48493264c97da7ca3394d30fe47a428f93e889cab309d48cb346d925ca3e7299647d537597b07)
(br 92
(br 131
(k 6 14 0x21cbd12bb284a8d2cb190cb7890b094a94697b1b0a92f6ea9b19e9297b1145c8ca7424de267a328f92e4d97a5fa2e9f09f6597a8d93a54a2eeb2464d92e8da2e54a22137658ca8c3ad7ee5)
(k 7 20 0x45ca90765f93a49a229295291a2ed706bc95e22bd1a3c5463ad1e2fc893ae463c48f3aca327d2e3ae3672893afe324d9193c4eb25ccb4462e4e95212e919d672afe261468db5c9b55bec9293f91a368c8a98f92e3c6224da2e7293a65892a3e65a2ebf8994655c2c468bf8c91b234a94d956cf))
(br 100
(br 131
(k 6 13 0x24a9f97a8d9549727e49d238d91e599e24b97aa326c9f8d78d9324dc2c4ba2e44a7433df6599258d932a9)
(k 7 19 0xa331a972349345c8f48c9947c9d07fb592321cd335c8d449662243b91259afe4250ccb558cb11265b5e360d7459553222d178c9362fccb03d9665e9a65578a2c9b898894ebec658b322c976b93e4d86ba5e262ad3a2fd470b15b15c932364cbc4fb6baa4ae87f35c3f9326b91a919cc8f548932248f27ccb4e8a932e2e8ca265597ecf))
(br 120
(br 84
(k 3 5 0x15735c9928cd3)
(br 131
(k 7 17 0x8d4948f48c5ea4457865afceb85a4c65c7c5fc5d1b0eb42d1747d7e9915e8d9329f0e248a227597a4ca6cba8fe57a4a478cb919228ba3e4b94742d3e4c93688acc9d12f2f4bf4fa2e47a46489264ba1624775599368893aa3)
(k 7 20 0x48abc939114ba468d8b334cab48d1f46e264d8eb42c9d57b2c4bc937d9ae579664be222242cdf6659d655a664a4785590e95a2475ababaa4a991f6b390a3e6992e3ac6125c994f87da26328b8eb45cd332e162aaeb4bd115eafc4b95e4d93a599d60ab6b9d6bf8985fbed1b3ac9b274b32ae16a3)))
(br 131
(br 84
(k 3 4 0xaa7299e8d)
(br 81
(k 6 12 0x24d2525c279226b92ecb2ccbd3ac5ec5c9d11a1d63333d1b2f6322f4cf8b93a9f17e65922889668d9ca4d93b0b)
(k 7 13 0x9312675c9c75af4b346c59a865e9af2309124e488eceb24d965ec6424ceb35d963ad0b8da6c46a4a72c5c33c67c9d1b2cd969d2226791a2fa8599ecb2f6329f1263499e12e699388b24d1733df6758612149333d3e1972745ceb27d3224d2333dae20ccb13ed73ed1f48c30a3e4fa651145e163ad1735d66bf)))
(br 133
(k 7 22 0x444579941ecca4695e559d647955919215987dcbd2e484d749c97445232ae3ebf1114b966b5a36cb0eb444935fc649b24b172aa57a368ba229d11a598fb8c9d68b93a9f1312cd176588b23d2124c46b5ccd9a72347cb332c9896690a2e975fc4c7593649da64e956a329a49d2e899664da36579468bb9415d4935d1aa9)
(br 84
(k 3 7 0x479d66795e699328d)
(br 81
(k 5 18 0x13e91a524592669a4a47996bf2bceb2cc9b11a88c5c49a75131ae4ea22ab)
(br 89
(k 4 6 0x464c0c6ceb233172aa75c4ce5)
(br 137
(k 5 11 0xab23c679af2324492a22469a7211d69325e9717b1b08d459569926c9d)
(k 7 20 0x8933c7f4445799422c9f5fa345ea222bccb2513e5797a8f127579af2311e9117e1164fafd1b211965364e69a4a479d6930cf94a9a889d691922196889d68d90a5c1951a72c6c4691657a468d87599e5527d7e990d34b9273acd35791672867afd1a1851e8d9221a695916bf2f51b9092615e754fc649b12e75a7e67a362fd3288c5c7599e389228d8eb8ba229d1ae6792e8d93a4c936ab)))))))))))))
(br 129
(br 133
(k 1 1 0x117)
(br 135
(k 4 14 0x87419fa4694a933ad172acc934cf33c4e5)
(br 117
(k 5 12 0x13a4b99e8b94a79b2cbd2aca939447d13444f32cd9721)
(br 94
(k 0 0 0x0)
(br 92
(k 5 11 0x445134394a799464fc1c4fbfcab0ca24ccb3f83d93e529ee834b95255a46cf)
(k 7 19 0x2749148ca5484ab264439264c9527e9a6290872cd1b4ad232349934a89b4c9b90aaac928ce51212fa469929194aa1c7c3290a4692e7ea422cd931309f275f7111668d93f17264e5156a3679e2cb2223f4524c93e2748da3f4d45d927299b4bc51b3cbaa7c32c5d130e2c965c1c27cab65bcc34c662253e4da2e4c94a33d1734e26ff))))))
(br 135
(br 137
(k 7 19 0xff32435d2949c8f92a3245afc1128f92f3f5f8cf3dc67c6642fb26c9d24e91a3e4b9fea51fe4daa447a46908c946c99559364e94ad341c69916939264a63247a468f9fa4ba0ee524e479e291a3e7292e12e8b2ad7e2ad9e83ae4116549a6bf92a32528bf34dee464ab47de283bacf3)
(br 100
(k 7 21 0x1262bf214ac8b558d79391e152554c8ab8f9a6fb0d325d57490f749c8b47df66999e4bc641528f9a6cf3c5197da6c7d9a71711767a929d1354bd172fcd323cf124c789fc698d32ad3b197da7c24d1725d7e4e9a63ed3e4d9d678c2c2fcd38cbfc75c1cf3)
(br 121
(k 3 5 0x27c7769956bd)
(br 105
(k 5 10 0x294af2250b3dd1b45cff1ee3fd268f89385a2efb2326ba2e7293e1ec9f45ccf979fabf)
(br 117
(k 7 23 0x90a7c8711e8b25d27444af3951f33d0b0af22d1b23d273dc9192a4226ecf23d268f92e54d327f84b91693a228f95ebf8c8f133c994d846952cf2662e2a53a33d4a1168f9febf2755623c874ac9749d1f2a4af3fdcafb125464f72bd7f07)
(k 7 18 0xaf45c1ed26bf0de3291a8b92e8f92b45cf74951f8c9ae5fb3c679caa513624d7f0b12e47a4a91a3625d724c93a678f11131922d235f87e9f72552cf725c8f47d2146c4ba228fae49927435c9345afe16ab0935f99f0715e4ba364c93635d3a4f952464e5858bf2749f559faff))))))
(br 131
(br 121
(k 6 11 0x9b28c8b9f6cb1ee2524ca16c94467e7dacc1364ea272942cb96baa45c996759fe7b952af15e094eb24d0b44c9993966e5)
(br 100
(k 7 19 0x35c9712691a527f97a25e679269197b2542cac24c5f2263675a32919328f97a5f8bf9ec5c8ca742a91b23c9b518559491b48c932f63267acc2f6ee2f5234293245cbd948bd8c8bd4d93b1327e59a368b8959666bcbc9333c75c9c9948d1b47c4a6924c9363af0b131d68f97f1792aa48d9374d932615528991b3fcbd3ec9d8c9e30b02fdd49d4f652f7)
(br 117
(k 6 16 0x4949593a11a519268d936e58c9257da2e46626cb10a4b96672878cbc9f10e5ec9c8f47e4a444b38c9327b85c86a479467b264b38995e222b385afca6a4a7baa4ff)
(br 95
(br 123
(k 5 9 0x932324b9e24f952b319e4f9faa311a8ca22549e30b0deaf)
(k 7 18 0x4ad2947cff2712549a3e67becb30d7918f69711691966991169391a8f99667c6418d2e8c93267c5c9f07286a4ccc597130b9729e22ccf18b8e52e6265ea8c7d8b391a3e789328baa45989348df665a2e32e324f92732d46444f154c2c21cd724a9344478c7c9925df621d968b8659af257e9172a4b33f51f25cd732e16af25667a2e4f95e549caff))
(br 94
(k 4 9 0x3192e8da46889fe8b9eefb)
(br 123
(k 4 6 0xfb28ca93f4d71f65199eb9)
(br 89
(k 5 10 0x1e33946c99294fb45c524d7439265194a8bbf51312b55519445f6899aecf)
(k 7 15 0x3f4cf2948c8e64e93f370fd4693b1b2652b0fd3951a8ca3e27b294b9194f9324ec5c7293e45d2528c9933e467dc444653a8d94695a2e7fc2c4bc4c1fd3ef122e7f99e8f87ea5cd74ac92c5c9d46e46275e225cd726cff4ac4664a7fc5ca97d872a32cb89865bec9d889413c4d72a5461fa9f25d1b44d113c4ff22254a467fb5e16b9))))))))
(br 100
(br 127
(k 7 20 0x3dc3dd7e4d9a67317e4d9a6baa151f25ccf0894acbd5588b234cb464694acbd4da3e4c9ef1b2ea7b9a7171d64b89b25cf734a748b85f90a7c32d168f99e4b9ee2329eaae364c9364ea2f1315f5d64235ceb2f6365762e45d213c53e7b88da7b2145e26a30f735d1309b5d90c2c5767a3ed8594aa48983b8d95d4c9465493d2362e7b9d6f3)
(br 121
(k 4 9 0x146549962cd232a4a34a5ee8ba16d7)
(br 123
(k 5 12 0x4854334d0b2ce2ccbd28c9f8ca26789ae4661645d52fb1e2499328f8cf48c993ac9f7da16bf)
(k 7 16 0x494bf11665acc938d28f48c4597e9397a5991e930fe65a645fc7c429166b91a21529479e29197b1b1a66ba8c9d12f45cb34851f5fa364d91723c9f4a4ab47c8da259f191d64ca4655a3e22ca32f48d23cd332c896b9363ad1734d9e45d3b1324a4e818d1e4d9649d89aa493a3635d6690a323ed3635d3a35c9b898bf549e2465d70b))))
(br 117
(br 95
(k 7 15 0x5c91e4b96690cbc919671f26693a3e919a667c643c64a33e42918ab4c96633e3269c4c93952599a6a316947c5ca36264948f33d1f25e32549a65ebdc9291e9192e8f9a615659c84b98cc2c859a6af11144ca378b2c0d397c852733c8f25cf72bcab42e32ff)
(k 7 15 0x2ac889172352548d1b2963245e2655bec679268889f13e932471f25c8c926a58b9114c91751a26788af44de6cb22eb30f728c78c5d137daf434d272752b2ea4eafa9f3ccf165a165589aa4e8da2e235466993ecb42ca92ae427b9caff))
(br 121
(k 7 18 0x2168891e918fd4891190a3e5992e02a4ba4685a3eab899ee8bb5ca0a564b9468b93a85952b93944451726cd322e3d94a5c92e899370b2cdaecb2d68f88925d1b2649d2ce2e24e9e9f6789326b972c2936cb8892547c972649d2cc59c6d117e9254649b45c9d3f51128e167b952af0b98d89746c998b88bb2d3a7b8bd32e262e546464a322e4d9e2cb3dd5e549caff)
(br 120
(br 95
(k 7 15 0xa32665ca5e54c951149d1f34c8f25c49a3e6989347c9f888938c9665188925ca9264d78b845946892cd5645c5ec655e4c4af65bec2aafd2aca345e62889172ae3265952242479472f3f4b32a5a70b1255593e8f92e4c9538b95e2cb43859a654bdc4b9527b8d745c909327e9566ba2e8b3de62ff)
(k 6 13 0x47c9746c9d22d133fc8891a93a468f93e7baaca309f56caf6152b1edfe4852725689bfe168887fa244f9469746cba8f655a650b2cdf65cb2c7fa2e899eebd))
(br 127
(k 7 18 0x11b2249347d2b27d17274fd22e559facf09b2acb927daebd0d333ca34d5fa90a3e4b9328c8d34ae2e4f8cf7dafc6b9721f626c845ebf4995f8909fabf519cb0b17e1fabf46aa447cd33ec468ab7d92669c6e4254d272e51b3f51f274998b8fd2647b2953e4c51b4ad178987726c9d2949f4ae16cb0cf24ca5908fb2f4b98d88ca3ecb2fc972662e484d34e865c849926d3e2324dc8616729527e9eeaf)
(br 95
(br 123
(k 7 19 0x595569391e909272547c9734ccf2867e9724bad2468b91266797a93a4269c94978cc4c28df659a423f5a68f92e4cc5c929a67ea7c7ead246946d70ab89a469091349a3e4c8553951a19e4b84d33d2591b94bd47e325c8cf8b93f111f6af0abc891a444d38ca2e25cd3465664852725d5f0b1a6a9)
(k 7 19 0x13c8521c892348f49c51a5659c94d345c9947c97266698a334e4e8f92b2352522e4647d66909266792f224b3484d747ccf2646bb4e2e4c4892cd1732d2324e949672147ccf25c991124b9669095667c64d38984bccd214651f264ab27c55a8e22fb172478b995a428f93e4b8fd59a3234e2e559172acb334d470b09497251a3d2144517265f61ae8f85aa42cd218ca223ed1932c69c5e16af))
(br 94
(k 7 17 0x3dc4993f1728d1315588a2e4cd112232723c57a45232cd2126c55a22919365cc7c88a4257a5c90c6d1785847a229591293aac459a6fb1f70b48d21282a1c7c93116b945e261671142cd31a67ec4deed7)
(br 123
(k 6 12 0x94a4655a224d93b7d2222572548c9b4452257c64d728ca908d2949f4448f20c9b7d9564fd112bc656b946b9)
(br 84
(k 3 5 0x33df68b946b9)
(br 133
(k 6 13 0x2bd1348cab47c9746c90966236364c936484a52651b4649b578b946c992762e3ed192ce2245d462cc9345c99899113ec4f9f7674849326d1b2e49944d56cb)
(k 7 15 0x141264a31ca8b946d304993e69c663690a2e46c8ca232148c9f26e3e46e265549f4c95624269abc9319e72bf5111594e4e534e4a0d3579273d46a324fc5c67926559fa889198ba745584693a8cc851767c4d964d4cf3f46bc4454efa4692733e331706546d1772937135c94122e46d118c9568989f4e9a659b2d46fb))))))))))))))))
(br 94
(br 132
(k 6 15 0x8f454c7292f33fc9f1e64fabd0b057bad1331e0ebf1ae5f946869a675883b5cbf28d15434d342ceba6acc44d75a09fefd40c5faea81c44a5)
(br 134
(br 136
(k 6 17 0x9326dae22c9126c9746e16ab2cd1727410a479268bafc9d3ca7c90bc45fa364d98625e3a9368bafcc32adf6a31670313347d21246168da068b9e2c71d66198e47abd19)
(k 7 20 0x11e02bcfc8b23cc326caf34e5ebf51becc711e13657cbc9292641b4d470b23e7d9aeb3136619665ca1e5783ca7c8b17e6babc26caf5fa8cb33c478b25f70704fafcb383861c1d460929869f2cc9b5fa37078592930d5eeb1d68a972649a7030c734caf5f8b92bc5f93aa30c951a46489728f95ec783bfc7d9a6898d3518f1878d335d132e566194b944d0f759ff17))
(br 127
(k 7 19 0x455e64788b94a8f9eed34f97287a26d713e147137e992bf17eab1394551b6b8fd3dd7f0b2bc1aef342d722fcb93cd3e6485fb1d462fd5f07098c557e4e94aeb09f4a5ae5fa1645ceb35cf38394a2fd5efb1d631d1383a1e7e9ee55b3503)
(br 129
(k 6 11 0x3dcd33f4789236194a4446530e7b0709f0fd7da2a89c1cf73cd8612651a2e8dbf515444f763a16b9)
(br 117
(k 7 15 0x27c8513ea388afca51e266acc0aba39ee3dcd385a2aa343d7e599e7130657b92e27e363ee2225e2e4ea2625643cbc25d27519e29f357133dd7e17e4899a5992efb3cd862e61e1729f274f724a788b322d2726e2abf30e1652c1c88a1e2fcc3518bf30df6af)
(br 125
(br 92
(k 7 20 0x43d230ab24dfa4fa32bf1fa7bb0c7b90f48dae9d45c9590e8b912919ee92a364989b3dd1727d7e3dc896193b1108b91e9f5fa36579e6a310f3dd3a4d9468bc4c92a465f986263114ba324da2e2749b45e267b84fa26bf2acaf3cd470b0f65793e48d1b6b9863cd3a3f62e25e2227e4da22c32bd47071eeb3116a512e98a268ca22f1)
(br 87
(k 5 10 0x45ca33dcbf11e4fb5c8896651a1e78bcc6b9173dccd2fd670b0bf45cd7479464f94a799e307)
(br 131
(k 5 11 0x2566493e324f1518a330e228bafcf312ed743ca5)
(br 89
(k 6 11 0x11744c3f49f5f9868f0fd30c9f44d7f113244848f25cfd3c6521e264bdda6a31fa2fe22649470b0f17ba94f3)
(k 7 20 0x495233cd210f6479927990e9392e949867b92648a471346c8b92e61a7c3f64a89a369093e8ba9490925485172449b3253e27c9145c9b52c2c45a364d93e529314b93330d1b42c937ea1e8bc4432461a2f290c9949a725518879167b23d1f44cf127ca345e221132514647cd730cd3aa90f23e4b0b45c4594713445fabf)))))
(br 126
(br 95
(k 6 18 0x69a2f0f127989ee92a3e6991e6195e4ba2a8bc2c57acc1ec8323c9342d168f9664b9252e5ee699468ba231309b2bd17859668985c91343cc33a95f257bc1c92a2257b34f1)
(k 7 17 0x23625cf742e268a9365792747cb924caf46d11455139b855cac186ab95a3e4e92f0b099aacaf2e64b1b08525c9149cc3275571345d1187b5c30e1f073c44951f244c325e164fd318d91b2749f57a2e494b89e62a2564893e44a2a45a2e57c2d662ba48aad1b2cd1543c598951789b4ccd))
(br 120
(k 3 3 0x44483afcd3)
(br 87
(k 4 5 0x34c47966444f78fb5c25e3235d7e3ce1f07)
(br 131
(k 7 16 0x2751b45c494973cdee3de365c9158c93a8bacc9293a0be59d95257b91779a7c6b94b7ba364ea2e464bf26d1b45d73131ae59879a2f194fc4445e3259893a4a4b98e4dafcb3275eea309fbccd75c9930f10f6ba265999aa5)
(br 102
(k 3 5 0x44cab2cc89c44c9)
(br 133
(k 7 19 0x485232449b47cb925d562367bc952124492a424da4d1f2e4974f8d324d1f2e62e4ea26d70f67bafc1ec8f25c91484f746cf36b879a324da428faae264e84792e7946cf38ac44979267b99234c9d3ce26a30f3275ae4449d45e2669946b30479e72512324c9b3dc84970f33d9671f13659c54909368ac6c47c4d1727daea5)
(k 6 13 0x9712e6724cb327c9d07b2cd1727cc788afc4bae447b24d32264e992a30929264ba3c9f6ba944949d2471134daef3)))))))))))))
(br 92
(br 134
(br 135
(k 6 14 0xeb48c61b3c9746d051d682a749f394459368ab1c94b5c759cb031d661a2e20ec34ea2a4f91b898d72a60a30d1b5598e81a3cff)
(br 137
(k 6 12 0xcb0a947c94418cf47cf1759af111116b9d6a31af0b1d623f114799624a88b5d4635e16ab1968b93a8aa165499e519d6b340cff)
(br 127
(k 6 13 0x454d722a4d93a8cc1c93a2a729ae41c9d49a8d052a24999eaf2a44f9466baac679d61fe5e6589f8a8cf578af09e8295e795089d35d8e284cb17e6b9969385952558843aa566b9ca5d)
(br 129
(k 5 9 0x13119651c8cf14150b2acbaa0a7596d4193595974e5)
(br 99
(k 6 18 0x48d172cd15444bf30ca92168a9e2598bf1bd2f20c2ea3493a769347c4fa8d1b46517275152cd96678d74558707)
(br 89
(k 6 14 0x32c5362a8f92e3da330720e2ebc4839368b99f1122ea324a88952d71f6619526bc2c5094d8ca229f9e21ed116b9463c61705216509d6ab)
(br 130
(k 7 17 0x1af5d3944ba3c8da4a9b2fa2f8d7564cf2fe4a9f08ca3f4d2ea74224a69753a4db0ca688cd36ba72a8423d5e35eba13f4d3c53b1123292996758d73960e1752e395198da2e4d9e21753a5089f30c9b88a8c2a94d4e936519d65f9e30b22233c9d4794657aa433d1e8893651883395d635ce53c616ab)
(br 85
(k 6 13 0x53ccb2fd1e26e226351b24c9732d1917e6f2851139546fb17e25d19454f127d1e17ea5937513c6223ad470b)
(br 84
(k 5 11 0x14d274e51f68f28c619268d9ca6b9364e9e30b2568d8679272746d1e519368b93b111aeaf)
(br 133
(k 7 16 0xf125c99a36919ca8c93f25d1eaf1969b45c8ca3e4da3678a2e9d232929e3150f68b9caeb0cb30c5d3693a8da4649a3e4ba2e2b3258a9ca78a841d4eb284af5fa466589f4ba36729364962e8a9e21d69195ebf26e22a3)
(br 81
(k 6 18 0x6b9274f9e21ae3d95e44a4645afc8f92a364b996759368bbec6b8a13acc3499194953e464d7187258ac1c45ccb46d3e6193711)
(k 7 19 0x24a8d9ae4bb2c9f1d64ba3292a6c536329d12e2349f48c8f579360849b15e5d4ebec2bd4725d19ba8af1967da6d1547c41d971b45e4af10cb7d84588b95b2ceb8391a27d268ca463ae3e6192e0fe4592646a3ecb48cc38d8311272572847c962e26a95974e54e89ba3e61c94f18aa844697e93a4a9190e478fb30c21a5caf2fd3e0db073ed3632e2e1e27db2cc345d3b11))))))))))))
(br 135
(br 137
(k 6 11 0xe52a5aec33c43da6a479fefb0fb3fccf3d897454a547aac33cff455fb031fa61bdc67bac25d52f3)
(br 121
(k 5 12 0xf72f234af27ea92749f445031524f93a8c936c313e83becff)
(br 127
(k 3 4 0x3f5033accf)
(br 129
(k 5 10 0x11ec319e63a72548c78a86798eb695329a49cb0742d05)
(br 117
(k 5 9 0x22283a0ac32950b2225593e41d8667a0a52a167b)
(k 7 18 0x57a2c175fa88a4d1f27e9746d1926c47c5c1ed9e9d28422a5495e9347c2c27e95bedfa13a46a3688cac4fbed1e7bb0c5493e4b9368a8a927cf61f68daa49f4792b8884799f2b7baac5f9065798b46c974548f6199e889e233d5705049afccf47d1b27c9d9592b3f491b5cfb25c82c6d190a963a6c679af1111663a3cf761c1c35e4a35cbf285152a4af23652a2a4faad054784fc960ee5))))))
(br 129
(k 7 19 0x82a529d19e91bfd1746c9b3ad1542cc32ea9ca94ab142e513d444a53f515679cb1327a8b94a7e95211644a4e8b98667cf6464f4f348cf1508cb3cd4648dcb0716f2cc9791a2a8da2e48e0ec72ca728c389a0af70fd23ceb27c54a1c9746c5492f172963ad118ba468d92f23d1b4a5053ae3e54a7451d065495713284f7678972a5133f4f76191f1e2cb30c9b2a5750cf9cd960efb)
(br 117
(br 127
(k 6 13 0x2fc7f19ea90bca2d971719683a744e62f1522e3f93a5f94a9f2328b94254a8c67aac9a9164993a52bcd0b11583b94f7)
(br 121
(k 4 12 0x61c65152852e579364ea2688b2cab)
(br 123
(k 5 8 0x25d132ac88a0e8595ebf1528894a57850a22c3294af1ca8cb3)
(br 85
(k 4 8 0x3950b30ca546d1128cb3)
(br 89
(k 5 15 0x7892644a227f27497464a54fc1c22b2f25d1b2760e3ee2e88abd1312e4ea3665b0ca9)
(br 133
(k 2 2 0x45ce5)
(br 87
(k 5 14 0x4151b3927c8f4662e45c677294641cfb46d198893a78b2cbf)
(k 7 16 0xe545d1b30cf117e4fa3c72830cf6bf5493e4b9368c93a8b8938989752c1c91854cace58d8978c93612ecb3c62e4653a20e4bc64f18a8679e2cb0c345cf165a5c9d4f883574e548d1925d1b3ec9b4549d89c1414a7b24d1b464c31e29f958cb3c62e4ad174e830d39829e28bc1e2a33cbf26e2711232394f1839368b8c34e8e512661c1c9b8aa228991726d4aa3))))))))
(br 121
(br 127
(k 6 13 0x11b0d763c549b1971722e509369d3dc65a2f130c7275aea911948d176392e549364ea27071134a4fd3edaea30c745cfd2ac9b659467babce5)
(br 131
(k 7 24 0x126578d72bc872956621d1ef142c294832358f1947ce5063d24f78ca5c579ee196c78ca7c9b232394cb92c5c5963278a7431ccb26e4a11e978cc548ba164ea468c8a55d49d5993626e2a7bc446bc4c9293a91a1649cf12cd1544d96a10e545d5e4ba226bbec4fce527caf24d1145d0b2cc9d63a8c8ca226b9f68a946c3057c9516919253dcd748c9d639867d9caa9)
(br 125
(k 6 14 0x12544457a471744c8ba524ba745792e89c2c72a3e6b8af35d278b86b91647a1c9348cb322f1f3c53a89a22cb2368992e85996c3)
(k 7 20 0x29411246b1c9d47ca12cc529664fa3f1546c977891526d961e27bb5e2661bf4639ee8ba2a5492b45e4a8f92e9189f47c9726d9612e65b5e2661c4444d1145c9d2852330daea304a0a32a62a61bf495c444588b4ba468f8f78d9468ac4ccb6baac63986899ae518d73c5570b1ee8fa1645c25e464eaba4d957111333c65e8aa226bc2d96af))))
(br 127
(br 125
(k 6 13 0x49ce513e8f119a6b2c9b27317136af20ea944c9197e8c9364645d8b94289a8c5197e53596ab3c50b)
(br 87
(k 5 14 0x47c8d27d1b639194ed2346e2e51893a373967b2d0b2aca9394f7)
(k 7 21 0x10521c894a52346493638c5c1cd748d1f8d87ecac8b5087f47d272fd9e31d198b88ca47271e2919af1b1aecf1aea118e8d833174e845a3683b1c45c5ccf8aa26cb14a4da2e5f92735d3e1e4fd3dc98a2e4d9eef18da2650a8c46ca151b943aa2a6b86b9fb0747c97275193d89b35e56728e550a267b8728fa8ca364e9eec751c2c44cbf5186bc55498599ea91133f4199ee54a8c9f42dae5f996ab)))
(br 123
(k 7 13 0x8f13ea34444fc2c1bdf62364fcac89acd1e57b3c22d1e3946f26ca951a2223ca38989f15288a3e16bf2262b9ca4693e8884fbec46c4cb34451e35ce5285113c54646c9f28cf1444b38595eab0fd59a1623c9c9666ba8c9d0a3859369f4460e13ea326ca95f99ec72467d8ea8887dc64fd46c4b85a4d9530b44dca41d8ec3)
(br 125
(br 87
(k 7 21 0x32cfd1661124591b1b395276591e919268f92e8cc5c7e94f52493c662e4da748c9ca5982ccce91b2e3e2cd2e4d49391acb23d1947ce58b89733ca135d2323cb3142fd46d3a4d9530502ad9647a1c9372936bf1fa4649d2fe2f11332a0a4659a8c48d964d94635e2e54a2259c2c174937294b59a366793632c49c6cb38b9493c467c649b4e8cb4f843c9519216b3274cf50a221fa888a46ba4d4707)
(br 85
(k 5 11 0x15c8d27c5f9366793e7b2266793e5fa3d1123e72b2c13e4992f356ba22a326689a225fc2cb3)
(br 84
(k 6 11 0x9717b92afc9b12e5fc5c3d91f13137110f650a268894ab335e4acba899cac32224da0e4994a59a8c619364e9ca6b94a599e30b)
(br 133
(k 6 13 0x12e47a329f26c459872b45c6ba568b93678a745fa4649a3e78a324e986a117e4d9e313186b34443a99672a2259986a3)
(br 95
(k 6 12 0x10e93a3e91c9491a3e4fcacc31464ba464da0e8fc645192667a3e4bc5c6591748d46395424dc146189b23c9343a2f1318711)
(br 81
(k 4 9 0xa5b5c9b4d4b6c5ca11cb13444b3)
(k 7 15 0x8d48c9322d1f14b8d91623d2e61c1c33d2f190f69b11a4f9ae938b3458a4a4ecb4b8cf27e33170c333c9335e0e41ccb2332f8d93613f3546d2913f192971f41e2e9d0cf12722cc392a468fcae0e41e3227d1f25c9fc1e2e10792a32cb72a8433daf1313348d164b87ec1c6ba2e3625e324d88b25d1f464e58b90735c839cb1b26aa4a371726d3a89c149588f8b9362568ba468392e4db3d3a8999711)))))))
(br 114
(br 107
(k 7 17 0x12e459428d93e8b95e27c8318e3d9fa579268f8c56624cfd45ca15193b052fc7e845d260a8a87b5e49d24d1b45d1541cb351c4c2364792657a4e91c1d1f25cfd45e0a32d1724caf3f49d50956899530b)
(k 7 16 0x105125225272950f2320a9312e5992342d274393f1f26225d671913f1b13792a0a8fa32919668da849193621e3e8da7457a3e9192650a364ec5c5292e4e93e8d95e4d942a31334394a4594d938a58f8b322d268d92e24a75294975088b47c978b89f46c8b2bd1725c9b285471515f28d2f13))
(br 131
(br 87
(k 7 15 0x12f31d9e4992e4dacd0b18e998f1599268f92e32c8f24e368cc5c9f98e33e324162e9d0bec14973c62f150aba2a4e92e8cc5c9b18efd65a7c1fa5c66e5fa464ba324ec5d96a12666b98e47c446b926a3)
(br 84
(k 5 9 0x49a8c9d31d232fcc342c1eca1444a559837cad1b26d133f586cf)
(br 89
(k 7 19 0x2ca729f92f0527c1eccb24c8f42d8e4b93ef11168f9fa9f947414fd4fde31b1e31926c4189f23d0b7892e8cc5c27e6f8da2e4da741064bce462b687b0d4fd23c9f25d0b415e28c9362fb0525e2f1513a52891a171b20a4ba171527f176b84eb2d1767a8430cf148c9345d0b6b99f131194153f25d1726c9f78c444f942a3)
(br 81
(k 5 13 0x1232fcf11291a94a4ba464ea328da2a4d8a525c9d4649ba4b2c899192851544d9717)
(k 7 17 0x12325d1913e8dc7cbf12e7ec544fa0a5f9fa8cd2452a524bc893c4bfb3a468d90533e3e18e45a4a9b2962b2b1268ca3e6793f172468ca3e8d9e29d2324789f2c2b2a7656c312546d1f48d194549763a2e31d2325d3a6184e94a919274992f052fdaf0b13a8bc4c61a1632ca520a8b8a8cb4f84eb2cf18ba844999e1e32b4d84991a8aa2e6bb1ccf4ad3e45d3a13b2b618789872b35e1632c9b2fcc345e2711)))))
(k 7 15 0x256599268893a8b8479429746c9d33d179b8a95f9175198625d150cb45954cf2364fd172b45c7ea749fa3e65a2e67a4b1128e0a524c320a3f9239ccacb346c23e0a5fc5c82a744dd0548cb395c549595eab167130ab2ce57112a616d7)))))))))))
(br 132
(br 82
(k 5 10 0xcd23e898c7818997f8994461615e50c65e62651131e0e4f4f37eb2d0f)
(br 134
(k 7 21 0x4ec9922c8d23cd7484ff44c9f10a30e5693a2a46a464f8ff4b91543e3e41e328ba266994632c8728dcaa131c4e8519a66bbfd9675aac4c8d743d3aaf40c2ace22770744c9f648eb30c9f44cab265420ea8dc1d13464d327c9d285463257e2855eb3)
(br 117
(k 7 19 0x3951b28c9b30c9d44423446a2a9ba3ca33fd0f2bc9e845b0d0f32d1941513479a64f9fe7bcad0b50956bf40c8b87112e47d1b24ce24d987192650312f2bc999b8971c632a12529d2c224d1e4ec4c9f9864c93657bdd1183a16558a327a50cbd112ad7eb3)
(br 95
(k 7 13 0x2ad191862568b94672b5dfaa1146c918e90a164d8c73263ecb1ee618e53f4cd27cd734293a3ec343cf750c1c90a1e6191730ccd50abc2ad428898e41d1142caf28495b25eeb31fa658ff85929599eed3)
(br 123
(k 4 6 0x324c744450834d56c92be7ad7)
(br 89
(k 7 19 0x232c730c3cd175093a25e2a6394688b5c3946a31d1b26e324ca0632c7146c9b40d9a25d3a3262e4f8cd3ce2a25c8aa46669267293a8d9c4994651707130d2f135086399a81b249f51a23071266b9073cd3288a0aaf040b2ca0c8ca3508a18291385a225598efd1fa2ae2651a0627ad740cc739592d3)
(k 6 16 0x256489264da2a4fc64fd40cf3394d3324c308acad428892b2564fcf50f6498ed723e3cc3530c6ba2261c7c27e6e4e93623266cf51b28c9d454d78b98e889870734d96af)))))))
(br 87
(br 127
(br 123
(k 0 0 0x0)
(br 121
(k 4 10 0x908cd274a14562e63a0e7eb2ce5)
(br 95
(k 5 9 0xcd26c8315275a1e72cbc729e25499a63c1c33483a39f687c2cab18e549cafd)
(k 7 20 0x8d840a7a41ce64206146cc720d1b398b93213990c651723cf12659a10e5599b194e8a52732126cf18a8cd14d31d19529e3050753354a4ea7b1b264336724c93b1726cab13521d274859a4893678c553e22b173c54219e949a64f9331524275a761a23663a2b174344562ea1276f18391b26ccf454639368ac1dfa2649b11b5293a4da427dc650d3f4a185b2ce5))))
(br 117
(br 121
(k 4 12 0x8c93e4e9e26191527cf183b2ca343ca92acd3)
(k 7 20 0x242175e2cb0234e533d199c933171ca8a89f48cb3265158bc1596a51f63ee3e8b878b2ce54ea2a464994fa841cb196589093233c9982a2acb52c443ed4a50a2a45cc367a8d0f19ea92ad0b21e3ed1e618e52cca32aca950afc4ba36869e211e4bc54fb618813ee2e85840b2d3e3c4e54e8c3548bf8784ca2a88a8f1713e46a3e99a365092e4ca054b0711e519865299ef7))
(br 121
(k 7 19 0xcb19672c94294a147c8fc5d96fb24a4f4e527c994554a4e9af1118ea343c444d363aa406a90957193f4fb274cd658cb50a2251a1e31d530b08b9328a94a6bc450b659f6b31faf7117274f1658cd27465a7d8e13a4fb1d46878c754c1c4e9423f472876fb8fa0e549a651a1e639eec3)
(br 123
(k 6 10 0x334444fd3959e46e3e7db5c6384c952cf335670712e598a32ce4618f2523cab28e16284cd43e0ebf17ec3)
(br 97
(k 6 15 0x9393ea1335194448f28cbf43c484fd2431f2fdf687c2c4663e519fa679a6e52a41224fb2cbf43d4246d494448f2fd6654c1cc7)
(br 95
(k 6 14 0xd311e909e24d92e8896682bec49523484976b8d32cdf64da2e78a230b09747ca32cdca3c5194161e464a32accb43616a11124ba224db34394cd50936789ae21ca1335f6126d73ee1707)
(br 125
(br 114
(k 5 9 0x1173f53d1571927c4b94a8c946a11294395686a747eacc19d424ea2f07)
(k 7 19 0x338a54f933211274648f3349d3f51f34e73171398b89cc6d218f92e4d93214acb26e3232d3e45c9b335194eacc2324cac6cb4f99aa112545d9654c444851728596a343c6589f50a1e54c3449d0d45cfd14286acd1165c2c3f89f7ea1646e2e88a1a46d0d29286899529365499ab3122a167a1f0709d908a34852323ccf1a6a12762e78a222754b83a1ad7))
(br 131
(br 84
(k 2 3 0x6bc8d0b)
(br 133
(k 6 13 0x9d27d1111b21c9f0de350f2995295121d1b26ccd31d3a868b321a78d64d70b335dca6722b1722e8a9e2fd3349d5085299a6f51887454b335e22cb)
(br 134
(k 5 9 0x48c5664a46ccf4562ecb1968d89db2cc78c91b24d3646d3e50a750f)
(k 7 16 0x27cceaacdc9b13ec72523f4cd50a3e4fa368a98e6bc5c41942464918b99a63a364da74aaa2e9ea4a639326693a8ac44f125e7892620ccf8ca2e4c8cf26d9a464933353a4f89f4fc6692e8ac5d19196e52754288acc679664988f48d1924e2e4c89f45ccf66889197194e8cd8a84ca2e4eb2dca4bc8d9fa48a2a78b2ccd508669668a9e2cb88a8d0f))))
(k 7 18 0x45cb33c6323f48aa4e91922518764cc9427e3f192431b23e7ea4a51a428da2b175289f28d2f3c4fd509172861acb25e5989b484a93964a86a2a8ba224f84793e6d48d1545c5ed1732a84599ca50a466393a4fa364c9368bc7d0d44596d7105282a93964a86a2278c3ccd)))))))))
(br 121
(br 97
(k 7 18 0x9491a48a4a4e9254851f26c64c6c9f2761642ccb25d1526c5199647a17137ea22d713a7b88ca4a4793665b249d26e4f9964ea32a12a51335d1159a1f071427eade42c9126ca31d90b54b4ce512e4da228799a1564da0e4eb5d52599cafb)
(br 125
(k 4 15 0xa09fe91a531342d2b2a49b32d0f334e52ccd3)
(br 126
(k 5 9 0x88a164eb5d0f2924ea2285aa50339488a1615672b1d0344d96b3)
(br 89
(br 131
(k 7 20 0x4ba4627f29819ee52d1526e918c92635d3635e2e4c87f25d033dd9ac92741e28f3dd924c93a659af0b09d42cf7669ae9f0d748c9b32c7291e91a2e4da5d924ec4c9fa2692a327293a8a93ea1196729aea525281936729424c9ae22650a16f166a8c495925093a6ba2252aa44951148d177892e519964e9154948f2452308f72c64933dc9d276cd2168ba9496c7)
(k 5 9 0x22292a06c73244e94a509465493125d1732e220f71ab24cb2751127e16d7))
(k 6 11 0x12b4bd0b83a232508b28e42699151bc909367b7fa164c51125d1b2750b27d8e42d1140c7f9cac9659d6ab)))))
(br 117
(br 97
(k 7 16 0x9733c81aac09ac9d1f25445f61467bc94419f71143e0a3ec3aa1e6493e22d0f1bcac970fb9491147d273ed0aa921a4fa8cf7838a9334f72ac8ca2b1143e16bf20e6792b3ed42cb041a5ecd24cd29c4cb25d154349d4444b90d4e92688c0e0e7b952b3)
(br 89
(br 123
(k 6 12 0xc934c9909946c9364a27072fc46d1e69aac4993a8993254a84444cd34d7f0b2364c9427d97ea310724cae4f952a5)
(br 85
(k 1 1 0x137)
(br 95
(k 5 12 0x454974855747cd326cfb4149f9f651d9a5092e889ca4d9a686a7c8aa1a2a5423250578a230b)
(br 131
(br 134
(k 2 2 0x1429f)
(br 133
(k 5 12 0x4dc4086d3793e8f3c49347c4c51e8fc6c991064b94278aa44f93289a6c7892ecd)
(k 7 20 0x95c95193949340c4393e8f9ca49a3c0d67128c83224912531f3948f33a5c789469b2644b827d1e45997258b8419f69fa068f25c9b8fa368a83ee5e8727c9b46d158cb34499368ba746590627c5522d1b4551ea50a986f47c834ac993964a8a9467892ec94793a88aa49792f1310ea98cb265034fa84369ca4989f4792e8a8933ee324d89d454a53ece525d9705)))
(k 4 8 0x99464932850320a8c93286942cb3350b)))))
(br 95
(br 123
(k 4 8 0x2849f15311147071530b216c934cff)
(br 131
(k 7 15 0x9925e4c9e2871fe8f0ff1f0f139932658cb26a7c9704322c97235ca78c6421e5e4fa3e47e330f1254f9f67fb346490f130c98a9f665a1a8899aa30959ca4da267b9784a51a4d93251c3515335fea913e47a3e08d41525aa92e834fd526499b0b)
(br 127
(k 5 8 0x23267c850d34c52d23414c995a849095250a1672cbcab)
(k 7 18 0x20d2b26c8b44c971164dc44a3a26a109f4848f92a230f027d56334ab1a68754c953243c9b47d13264cd2ad1927e2272867c351f335960ff2751bec23e4a4b9ca22d254352325ca95093f484fb51849ca365a4aa18c8a34d850c662a4651525ca326d3e25e998784ca327b27c9b5588d48c9b2ac97394994550f88851c951569c1451d1526c29284519a721929253349f4651588a1f0b))))
(k 0 0 0x0))))
(br 97
(br 123
(k 7 16 0x1ec5493e3349f4657eab17e668a98da84d3324444ab33cd3548c95f91350a8c2a42a49fa4a32bf558bf236a9509a664c3c2fcd3909ca66c2c2857e2fd1134d530513a5fc1c3f525444d354a0ac7216889ae8998e4e485a26649af3f31e0e19f1b156d717e72c4cc71af1118f07236c93dacc2230759a16729a703)
(br 126
(k 7 20 0x44ea643e5265cace533c95a2681822a45a26a123c9b3edaf2b40d11879038592b6993172aac5094646c4b936ab275f628e1688a06a9116b08cb48d1f3ee5289a164ad0333d530721e5195288b1c4b89d445ae859ca8198e5490548c812447db34a124d0b24666b2c4ea1663c6c3d93e85a6d13454d72fc5faa60eb3)
(br 89
(k 7 16 0x7f26ca125ce532488b5c47c2cc72a42a4e54398e64c0c334959ae39992a142c35d4265a749f8d92f46d1f26c7125c3252ecb33e0635c9b42ccf898a3caccb192284933265266c0d0b7d8654562246ccf5497f07)
(br 99
(k 3 5 0x11128c2f92642a16a9)
(br 131
(k 6 11 0xcb10f334e643d1e85a2c9393e8588f679f68f9930d0d76493688a8c256cf26d7e89846c832fdae8b4284da2282a4e8aa370d51886b5ca344ccd85a06a9)
(k 7 18 0x48d0b9293694996fb334cf34c859466599a12665c35f64550b87a8450a3e8aa1e4fa2210b1b25c434cb4148f27497285ae66a8d112224bc3df646d0d22687a74a12fd1117e51bee1646d0569aac444889a624a69c35112849326daea37d886c6ca385aa42859666a1f03))))))
(br 95
(br 123
(br 127
(k 3 6 0xa91468799e69a6313)
(br 100
(k 4 10 0x82a32b31ca5992e4c93e78a8cc742d0f)
(br 131
(k 6 14 0x3eca12327e93e8f92e5483db3c9f25d1f264e550a2224c973c626b30e52cc97264f150a8cc70f13355224cb32a5430b)
(k 7 18 0x4a434d1f130fb94c3c43c930993f5f72b394a31a71733542265532512554c44c70992a4e54849347e261ec8f879364f8226a72b33ce52347dc8c931f69b47c948cf48c9347e4b0f7ea2263aac6386bc95524954278c2c4aca345e4a7895263c1482a2e6998e20c9f31c8b98ea913e69932a1928d727e221faa127cc7518cd146a13c616414a131dcab3))))
(br 126
(br 105
(k 5 12 0x1f713059ca4cb7da46499ca7fa2b170ca47a4649a3e519ff0b24a8f93f7da26919ff0f)
(br 89
(k 4 11 0x6699e6ba2b0719f134450b153052acc7)
(k 7 18 0x22f07093caca33951f25c9f83a851133c3c59632d157f9152a4cf6ba2287c4c7f92554a0a3fcd72a54287a230b09316d9fc5ccb27d2325d1f44cb6a8ce550899a2c9b42ccd5484d99aa94c62211145c9926de247a468399a8b67a0afb19a8992b47c46a228faa5ae1ed1328ccb48d1f334cf27e0550a8991a9190f8f9424c936a9445f624cc73eccb44ca344616ab)))
(br 127
(k 7 15 0x334cf24e44e42436465599a509e24f9f685a8c4849328e3278b1cd3192668cb34ccd4c8cb23c971964b9af212324b9e2c744c93a424b9f6899e2cd284d3518c722a82a34f10d347e468a99a7d9e299548c927cc772cbc1aefb45ccd25d16659921964bc35173c48b9e2a1334c7232a48a124e1a89c2d460852661a8fa4e78a2e66bed0b31d5307)
(br 125
(br 131
(k 7 18 0x2168b24d1948d1f27c973351709e479968b9ca3c5268290d45c975099aa30cd324a39facd1133c6792b23d168f92e4f99b0f051cbd333d90e468b38291e23cb34ca3e4b90d21c8948ca16792b2247f26c97878cf8b8872ce2249d1748d1126d1f25cd78599aa9)
(br 84
(k 7 17 0x324d70919ae8b8690d90a3e4d966991325196633cb3899299192728e428f9362cd4214659bc52147ca18b8f123e1f2511e1ee468fa1e5193311334519324d96688aac64a4ae51662cd1735c9b43e4a8899b0b)
(br 105
(k 5 11 0x24ecb28c6ba4d1f33cb326493a3e67a2659c646b8cb92c5c2664b0f)
(br 89
(k 4 8 0x5193e829cb25444ab2427299f4b)
(k 7 15 0x32c8ba468f93e991966699267c4c4bb9432d1649a464f85d4b8f127c8d23c9345e330d089cd48b4c996ab1e2b685348e4a4799621b2f32c8d26e42728979e30d25ccb5099a25d838b90d45c86a332532c8d24c8f4fa8c51c4465a3e4f92e6b887a2c9f32d560f68ba4a6592f0d192ab26d4688c2c3793665842ccf48d1f44d0b2526d561170d35c3db949f25c869aea345ccf50a2305)))))
(br 131
(k 7 21 0x2350572a2c9910f2725d2347c3261b19267173349f27e8a93e889ca67acc19eb2a5e4c91b0d22b173c41ce6693a2e78a8497334c727d9611ee53c517899132ccc72860a88a8d0f11731d1144d462cd11435af0b16650946878b33c59ea9)
(k 6 14 0x25d2f47c55a3e6992ea924e8aa2269c14698ab34d1527d3278a230f123246a12a49f45cb318e8f92a22494a30092664aa969c2c88b9421d3e46a568b91e8fa428298e51b2ccd))))))
(br 123
(br 127
(k 4 9 0x24e6218e9595282c6d0f42d92ab)
(br 89
(br 126
(k 4 8 0x32a26cf14a51a365499e50b5c6798e8994307)
(br 131
(k 7 20 0x48ca924c444c72248b48d9e6525c9eb2433d3f92a94648cf9192f192568192e9b19e9d27c464a52649d6793713006b2524e96712949940d9ea118f0b11b26d9e4fa1652a8c648712650b509268f92e25e325293720c972650b4f9364e87b27d0b51a230524a9199a52932889238c936fb)
(k 6 17 0xa325c9b274a544c5589ca4b05334bbc451e4c9a64951134e324d925204933c49f2a4998b8572649f528993262650b3ce51469283e92672b1c9f28e0a2a49f888a9394ab44616d7)))
(k 5 10 0x2a50f42d056b9cb1b09334c42d1b33c954a649464f90b34cf128c41d1ba0c9552c7)))
(br 126
(br 89
(k 7 19 0x25e8fb4c933949d2449b25ca91524492249a2a72aad1127ca114a9bc4cf118e8ba2a899425191f28d17445ae18f2522a63a368bb5d0344ca3444f18599acb12525ea52752332c9326d1b265132a49f2ad9e72bec2944da2a54b3ccb14967a74972651727c4ba2a8d9964fa8d137894228ca545d13858cb285136b8c72649b4549d146a12a60a27c46c9f81936cf42df707)
(k 6 17 0x24ce54c525265154451b3c4a30ff0f31f3c4976994688a949591293a2a51a468d9e24f99a42c47d4b31335fe0f134d2b33cc60672a22cb27e4ea3678aa4cf))
(br 89
(br 125
(br 114
(k 2 2 0x27d0b)
(br 85
(k 3 7 0x4e9929f434a933537)
(br 133
(k 1 1 0xd3)
(br 131
(k 6 19 0x10d47d172ee4ad1726ca92444da06896494a4ca464992b26e3e4f92b26d2347d9a8c891335192950521d423353b1b13e40c934651f48c9f8d92e4c9468889f24d1728d3a8299acb)
(k 7 19 0x7f2644b93a8ca1a4cb2c8f95269a464791f9099a0ce498f6cd48c9b2648327ca98884d63691a4249936878c8cb1224593e65a22919266d4850326e0a24a98a22819e24fa3c51d169193e9924d1f3351934e2e197174852324491c7c9f34c9b2a53a11691b2464aa49b93e9309f48e37174651126c43b4e1a324a9334a3c6cd32651926ca99368baaaa58983d93e78a1b03264a933542cf)))))
(br 131
(br 129
(k 7 19 0x66a9ac92a48f2449d24c6797d63a364883527b8f23c975493a49c35111553959265a64919264b93a9b45d130c725d2945d13336631521a789324da7c94a94439e221d3e4c93a21a97ca51722f1522b1f274a5265132a59ea115225248c3497649313c5114c9368b93a26248b3d178a8734f891cbc975094aa3)
(br 134
(k 7 23 0x9f26c82b3c91922858988fa95a2e45d0b6b98e7f0d73fa4443a3d2347c65a4e364b83950b929fc974f8d748d051cd3233d178c848c933d9331b25d054db243c59ea111b246a1c648aa524792e8ca0a63c5c4793282bc59250a16a34442ee6f286364ea221e2aaa649d395aea9)
(br 84
(k 5 13 0x46d232651513d8d91c3d99a6f2848a86f39c5c63a748dc4d1129452834bc4e544532d7)
(br 81
(k 6 19 0x8f9288f729aecf3c6364bb24a511b48d9e4bc649f12923e364952378a331727409d2959e7335e367891b8ac144bc448d936889e28b93b1306bb3d2f8ba0a1cdca4ea844fa224ea270b)
(br 136
(k 4 7 0x3351544ca524a91b3c63b5c9f)
(br 80
(k 6 16 0x2641228594a459e29193289b5c9d8db2c24a98a52d7336568ba464994a8f9328c93a4ad4b33626cf)
(k 7 22 0x3c5223fc9531224d748c24b3b4a4d73c4896793d9191f1b25c18ecf23cfe9326446d233c58e65b34949228a8c75959ea5072b263646cc729597191af0b24608124d9f5342c8f32c998d92e23ccb66867d4d4a8cc5c8ca2e9d0929026f6399e48d0b09e494e643a3e78a56919ae65c6c972649b649194ea2b05196499ca9b8ce6688e3792e9f11b45ce52750b6b99f13)))))))
(k 7 16 0x9945d112a4a32364ba2e518f16499e8aa23051964651f2ac9d3c41ed924b9468b93a6595678c358e484a531ccbc6c4ec5d0d44c728e64593e89a65112aaa96bc2c50898a2e508ae91a74996798e1cc915290572864c14a5444ab89847a46909268f93e69a228712f4449d4860a2631b484936492e27546262c98a9e269996c786c0c8ba26cd)))
(br 85
(br 99
(k 7 19 0x24cc925d1511192bc49d0a5324934564a49d1146c978f91b25d054553e7293b0b3fca3232aa94a7893e6697d1ac98b5c5354a4ec7c9f19a3350682926519129191a4163f2711a8593e98c6c99454f17f87b25d2311542d1b33cc60640c91d0c9346511394a386b2ccf)
(br 102
(k 0 0 0x0)
(br 133
(k 5 15 0x48c7325c9126cfb4951b2369192e54ad289a0b152848d95272bfd0f3c465a8d03)
(k 7 17 0x4aca925d1528d0d20a8a92b434a98dc4c2648f24d1508a50c164a4e9ff0f27c49c4b25c9148c998f94627d1b33d2b10e48a2a4c93703435fe24482942d74649b206454a3a0bfe2651dcacb116434ff1054a50d6bc849347e3621a8b8983fe36cb24e324d882c850d244a113ecb518d72649d54a06089a52cf24dae8cc9503879cafb))))
(k 5 9 0x12543d0d46c4993a8f92f0b21687c1c7fa3e5289946c5c87c4492a1a49592839fef1))))))))))))))))))
(br 122
(br 128
(br 86
(br 126
(k 4 10 0x2342e51ebf282b324446a949cc7ca93cc9d)
(br 87
(k 6 17 0x2fc8db8cef26c9d27c8da8c71c3c5fbdca09529cc1c6a9ee77a6aff26af317f1726a879caf9143879ca7f9467b922cf10f3fda67797e7b88d478bf2363648c64a5)
(br 137
(k 6 15 0x1aa8da168193ad333c5751f43d9e8cad4f9232bf26ac90cf9ca645f99e192cf8b94a5a85ab3cbf355567c93ab33cd07)
(br 82
(k 5 11 0x47d1727c6aa2f0b1c70f19e87c1c719df03166f319f19394f9)
(br 78
(k 3 4 0x2e4a92ccd5)
(br 139
(k 6 15 0xe341cef1267f9decf1c67793248926324bf47c9125dee2fcf7355318d94133d3e8c82986361244b52a4e3518c938e0683accf920ef3)
(br 113
(k 4 10 0x12717e69a731b12e77a070f0d6ff354f32e4f9)
(br 121
(k 4 7 0x25cab27c4c96a54a1683accf9)
(br 124
(k 3 4 0x16a5f9decf)
(br 89
(k 7 12 0x12712548e4e4d9aacf23624f1b42d7e67946ef246498ef244978fa3672936244933259ef70a0ad63e8d92f4f91b8c93633d466ac0c0eb27699ee184a90f68a8d8649225499e7bc95de1cd364f89f519ab07)
(k 7 15 0x5f935325fe7b8ff8c91f46cc94db4c7ba6aa312b246e532495c6c2d53e919aa5fa643d8d58fc647fa6da70f19eef0bf25d0f26da677aa47297e48cd3246cf325ee2fdde1a68f16a6a97f1f25d1b1ca6aa6447c648fa6cef878cf2fdfeab19e2fd232449b42c974ada633c9126cf725cef51a1e3bcbf6485151a499327ba1e4db4cef54c1c83a1687891a3e24e624f9ee8c946b53559f03)))))))))))
(br 87
(br 103
(k 6 16 0x3549930c4c91aa1394a514a5c9073f4b992c2c639ca52aacd70ab4c972b51665a9aef922e7c9ca5a9ae971427b9566b9f261926a30da4896b1920e8c937151726392252a2eff)
(br 82
(k 4 8 0x284a9414e538cd723c519526a9ca599e6fd)
(br 126
(k 7 20 0x23e479268dcad1722e4bb0c6ab1c7192e2258e5ca7469b9492c2c69a366198eab1e672aa4549ca85b5c8d956859a663afc699ef07246699258595279acc22d8e2a50b5f9e69b22e979664fa0e2fcd751d42549072fd8655923151e649616729ee35e0e2fcf33958648a36a3)
(br 81
(k 6 12 0xf30d34ec2c9a972ab11a4e9724fc1c5f9aeef0e335d7ef717e6a9eeff0b391923236167bb9450b0c1a661ad51b15166779aec7)
(br 123
(k 5 10 0x25c8bb0ce50da4b9cabf35cc741c1b52791a0e5cad493942549ca47acd19)
(br 138
(k 6 14 0x46d1935c6bb4c7997eb911727d1aa13950f17ea91ae5f9ca87aac7992b699de4fa1f071f27191b4649b45d0f2e57eff21e839ca38ca13951ec30f32febac7)
(br 107
(k 5 10 0x23c85afcb539447c3c4e96b052366393a4fc1c79acc5492e4da2e59be4ef)
(br 114
(k 4 9 0x2d64ad32ccf92a4b930cab)
(k 7 16 0x2e45a92ec338d052564ac9b69a2f0f11f45d865c91a30c9b2e53a274b94fc2c4651f79861b4e1e85aac4ba0a6996aff186a912585a324d8a9464b97191b4649b2d4b945d0b7f8ff55afc2850f9593a4ad6a4e4973cca94158610f2d5f2d35fc1c2e4bf0e69a559aa1bd1727ca92e4ab4eb1c858f383a0a3cc4ea8485a3ebf41cf98dacc2758e45ca931d7e3ce0e46d665a90f2d5f2ef)))))))))
(br 95
(br 119
(k 7 16 0x284648a325cc92d542e316a64acc8dc3c8a96a87be4cf1c65a9925c96667c2c6a9424f9c60c3232471b27cc95999e46e161c6a187a641ed313fe360862e4fe2a5c942284b57c93185a1e639224baa4649327c9368a9156796663a1613552489feab)
(br 85
(k 6 15 0x354142a987a2651a0a64cd485a2671966f92e414667a27237bb9421616899ca6ab1c7197263993151c685a2b191f2ff)
(br 124
(k 6 18 0xb324e8d9324fa0a4f6266191b3961e59a8445a4a82942489c68f92e61935879368ba2651966a9236619ae7fa3e4b99e899668791343cb354c548a9cab5)
(br 89
(k 7 16 0x12327e366392730d9e69c1c33dfa8d93661a2e4f96a45cc3929930b0d325d1327cc783b9445c9b8d9a68998e4f992839caf71021ed0b649aa1b54261953052364b9a622d1b414a14c9175a54d518afc6e2a1926d4f91b24daa7ea16e32368591e369ab19)
(br 138
(k 5 8 0x28461c5c34dfe898ff879faa912f26f1b25d0f8b9fee311771a26549a6c7)
(br 126
(k 6 13 0x1366793eb92365ca6a6189124d1f31c9f395077ba8463932619aae322e71c2c459324b9864fe2e7bb5c8da3e21cc324507879321953685a2e4d49b42ce58998ea9)
(k 7 15 0x6792e64cf5466b88d8593d33e0f172363dcd383a262361e4fe16a925e4c51333e2eff18627c8d8da324d91f8984bace5d4951926d724645a9726d5088d54b942e454c2cc9574d536b1c5c91b34c7bc65422861e31e2645cc97f91744cff859176192325d192e4a33fd6a1ecd348cc72449730d13284b928cff42d52e3)))))))
(br 126
(br 85
(k 7 14 0x3dccf28ca90f75c9426b952519c6c31ee899aa8195271accf31a66b9464ac9b3550330d1f33ca3859e6c721e24679c7c919ee71c3ce528d0b2a5869d19e639c66b923151ee729666399e719724892e9f)
(k 7 21 0x25d866a8c746ce5818c724e2a799354548d4f89192e72c3c929ee37c7ce346d17454f327c6191a45d1e8f87b499aa79a368a9cb13508f31a6933549f40d4649481c3ce528d4a26c61a7d9e19e519e66ad3434cf345d1f26cc36393e67c9616b923e2849728d1383a2a4f9c67b9ae17251bdccf38ca5919e6b30b941c3da0e81c3cf36188998681a0e52c3d8e59aa421e799a8449aca12e8d359869549aa9d))
(br 89
(br 130
(k 7 22 0x26445cff071698da46e326d1f25d0b0817b9c6919264b936aead4f92749ea16081264972ead33d5a9f24ea8c4b99e4ea84368679366d3e67aa53547b9c65194d38ca32e93a52ae46993a50a0e5c9f2a911b33dee71aac8ba3e4fa0e5c99e8db0c1cc9730d1e6a9c6509ae41ce335cb95188d9b54a14a369732530d5255b1c2d4832e4a52365594a8f30dee30e171919e83a3713)
(br 137
(k 6 13 0x13d2649d4544c9e683a8441d9e5ca8ca50e5aec2c63aa4ab0d340d5d30d9e559f279ad48394a55bdc2acba619e6c9)
(br 85
(k 6 16 0x11942c45a4a8d94225e165493a8a9ca7cbbcd7236929524d94252a166a93a8a9f24550b30c9f6bbcc8591b57d0b2a4c3799cac71ae7c986e3236f7)
(br 123
(k 6 16 0x14d8db249d0834c92ea907d31c9d2a4e351a8451ae4c309d394b991c1c8d9ae46e464992e50883819365caba4e9415749d2e546548a327cb971ad4274b938e46d3)
(br 105
(k 6 12 0x1ae63c0c8f92250a064fd4d2e59e6bc2c63aa45abe4648d525cd746cf99e93a8a91b1f33d275152a542275152e4d75198f07)
(br 113
(k 6 15 0x46c639365491e4cc5497c650b27c45d0b2a5925c9aa4e93e61a5c4c93e859724e98663952a107d274a58c952a315d649ab0311b3ce7a819865cad4f9)
(br 124
(k 2 3 0xb5354cf)
(br 90
(k 6 11 0x35d192a48d99e5093a5cbbc35ccf2e49d2a4c39ec1c48d9e6b93eae85d4e87d35d46549930309d2a6bb0b)
(br 114
(k 1 1 0x119)
(br 84
(k 5 12 0xef35c9347c9730d0b2850328c799de81d7c3bd924e97323)
(k 7 15 0x11f0f3aec646792ed7132929aa264fa22c9740e7b1718e9d14d4658e3249f479324d8176364da468fb25af1529a8da2e4e881a7ac92e62aa323e19d19639324f88dd349d27cd5264a533dde3548b33c992e46aa7b172760607d67a3719206c951a8446e4a4c9461471b3ce7a19250cf49d91c1c8c93e2649718e4fa84cf8191525d3d48e0ec323646d5d2749b919256491920d4b0b)))))))))))
(br 85
(br 99
(k 6 17 0x21649bcd1f26c1e4daa11af1544ccf13aa319e50c149abdc285253798630d3aa91ae4599eff11b354da4ea2a4d9527b99e1e606ef146e50c979a0a72864bcd0f414baa5)
(k 7 18 0x9b264e32571917271a7c9d284a5324354c34553e2a4b93266a81c3c64946d71ae5194af926a5abcc95a166b9f2ff023e7b1b47cff24c9727c9b42dae819727cbbc23e489467cb56067ba0a354b535e1e528a12e4b53bca51f2d7859927fb3c919368ca066797242cf92a48f28cb93dd86e512330cb57b8c32d59e46dfe649e713))
(br 84
(k 7 18 0xa30f951b4c0852e71946b91ae8f8f325cc94ae0e41c652e62e4e8839a6d78a8f7266261ed4235cb57c8998795d25cb98587c9e69971b0cef22e7ba9a3cc46cf3649434d3e93a8aa266194623689a3d0330e1e3254a30cb929464942879f49d838d343cf728dfec723e719465a8d35ac51a5d865289b084929428f41d1f25d173fc83c4c83ae471a94c328d8f05)
(br 82
(k 4 7 0x22d0b26d1323d050ba519ee8299ec7)
(br 92
(br 103
(k 5 9 0x8acac246a195b4c4f90f8398f0308d26e0e63c4c69bfcef29a7f96b0b)
(k 7 15 0xd530ce51ca46d3a4db1c479192758e9f23646d8f131368d8f76192f6381eec32ecf53a1174b92689bccc78a8b54fc1c2758e4f96a72a2a81a2625c9b34c34d3a7ba4c9f4560ea30c730dee8ba06719aa40c8d91ec34f8d338d6b0f12ba696a4e9ca899658189d355470b09d4ada6719aa11ec342d3e38d4230c47b4cb5355470504e93650a4c9f20b173951543d8e719aaff10eef))
(br 121
(k 5 10 0xe347d0b45c8a92e6ba2f071a69f12e4e9a630c9934e0e4f9c6a344c8bbfcef)
(br 113
(k 5 12 0x12b3e47cb4c11a9f2850f8a93a91a167fb5c42da689a1e7cc0cef)
(k 7 20 0x8b93ac334cc911b4acd30c333e2ea39e93a33d2b34e2b0709ea0a8ba2b0750c4c6991f8d92f48c9347c9744c9d4653622e959a6919268fb0c9727c35d23574bb1546469c4d4225c9b1aef727c5093ecf136c951c0c95823eba9941d864ed2f818f7326270f07dae93a26606898a151c2c85a2a28d9e234872749f28c9333d0b43da6ff1a64091af9049a3e4fa33033e59eef))))))))))))
(br 124
(br 86
(br 134
(k 6 14 0x226cb17e59982fb1271727499a4e77b3c9f2621a5493bc94a267d9464f9fe559de71b2d1f2a9368d)
(br 95
(br 85
(k 4 8 0x43c9f2ccd728265c2ce32651f)
(br 135
(k 5 13 0x2426793e60a2e931168b9324fb2d0b19689aa4af216ef2451f)
(br 137
(k 5 13 0xcf1c68f9632725d17264b0aa4ff394cb1469392e4c99e54bed0b)
(k 7 18 0x4845a96267c945486ad44c193c2c5a8b5938cf35e420e2ef35c8f33d264b96242ccb4ca2e4dcd535d3e35ccb578cb25d5307302a592246cc19392f27e425792e4c9525f49f2c4d74a4d51ab258b8693061667bec9285993e9395251a4648c6c8db2ccf35e0ee52463bca69aa8d8da2e32d3e71a160528d549626bbfc8588d548679aab3839631f))))
(br 84
(k 3 4 0x29a71a349b)
(br 135
(k 7 15 0x8d25c4bad2cf0cb7f91a9b2747f99e9f19f13141236fb26596ab2830b12141cc165a16ef12165a16af11b399fe7d93e89a1657b545794a4696291a2685982f3132609ca7faca2cb8326662b511b659ff17)
(k 7 15 0x40d2124a8da1691c1c55ad2cf1f6b4b0459a36519e64793a2361691abc81ad265b8c7da6a658cb0af7d9551aff2364d646ef216929568fa6e7d90b19d2e778ff2ad034851f27d3241c719cb2160ad42c4b34a59632c4c89338d8279ad4d592c5c4b8b551936839de71907304e33cd9633d07818ab41cf338daa354cf3ecb1598cf3cd3313)))))
(br 90
(br 119
(k 5 11 0x9f33c27d8267acc589c65fc4c19d9e4fa8c4693a50abc57bcca915283c3cab)
(br 85
(k 3 5 0x3fd031869b33cb3)
(br 138
(k 7 19 0x1259cc2cc12fce301f69a46c2d2125d7e2362e599829f44c23f4d38e7211b2f46d173053eff17ea93cc30e3e679fe59d325f8c325cbf33cda46abc3cc7da697eb10519525fbfda6619825996279a6c609e70f)
(br 135
(k 6 13 0x414c121c9d41c4b905235328988dde5363ee2ebf1a66793a82a844d92e4f8a117e4ea4289bee3660b0ca6a4282a2672aa4a69fe90ac490abcf3)
(br 127
(k 6 13 0x27ca908dd348dca5215f89f48d034d89b4eb4c8ba1658b3ce314226e724f9c68b93a5962681a8c5f8e538d1e90abcc1)
(br 88
(k 5 14 0x17e67942608bf85a2e4f93a89bec4d932549caf317e4f93ae324a60c144d9c703)
(br 87
(k 5 11 0x5f9ca23cdb07234284ba9d1a69f38c4e8a124c599c72730da65fc2c4cb3c7999ec1)
(br 113
(k 2 3 0x4fafd03)
(br 121
(k 4 7 0x27451a264ca6e7d9a707)
(br 84
(k 2 2 0x971cabf)
(br 129
(k 5 11 0x3049093234d1e6092e509370720e82ada599366093a72a7c67c4c4159ea3)
(k 7 21 0xe511b12746d2b22da70719efb47cc325cc120e4b9828d9f69ab3060c1d0b2cd7e9b11b170cf30e0e4da743ec23c7d2369b2748493c7ce525d175f85864a8f598a09cabf6093a9f2da19f0726d3b1317e4b9663e93a495294cd1f46cc32fce5186972760e8b96d274cf8289d89a8461890a373926cc3698b32fc729328b90739542609865fb3e161cabf45c9d44df6a3))))))))))))
(br 85
(br 82
(k 3 6 0x2cd052349b44d03)
(k 7 19 0xd71e68d90d415ae678af7d88d9dca33ece385b0c30ccf6b9f671acc618a34e94279b9493946659cb0311a4d942549868693a599ca899257191333ce38591544ce579a06b10a338d3e728509b4b330ce56b996bf226679ae46d622fce557a1a819a6ff28227d7e25d622fd5e7993aef105548992850b394509ca9d434d36189d4356232dfe2350d4549f44ca6aa4e54157e21a991164fafdde11ab13edaf0f))
(br 134
(br 89
(k 7 18 0x9147cd5609524b8c3508bf274c3858d751c8c41daf051058da2a4fac482b2ccf0c12c4992a4af5f89132c5f986838c33f9969f2a49d1524e97eaf284a38d99efb196678cf35d072bca9a7b4c719de8aa6c7799e9599713)
(br 81
(k 5 16 0x13e6bafc26c9999837a7c6ba4c9727ad526c9d7da2a22a9f858bf779c635dfec11054fb0d13)
(br 78
(k 4 8 0x5793e5261e1c6af27d132a636c309b46e0ac1)
(br 119
(k 5 10 0x264c890f35d1ab127cd5284999527fa1650abc50b3ce3)
(br 96
(k 6 15 0xbf26c9942ccf4548ac4c8ae4465a3e4b9ae85a267da1f050679ae87c5d965bd864d9aa8a9c64f465a7c5fa4c9726cc333d0f7d9627fabcd3)
(k 7 17 0x3d41d1f26469a3e61c6c67c551318d98a2e8ac3c879ab0500168e6ba2c3aa35054c89944cfb41498a2b0f35586a90ff6589746d364ad428a91b454ff4f8cf45c67cae2632c9b30dc62fc8f48c9117e939fe9347c972a49b45c9f455058794d4fdaeb128a2fc614692341daa30d422fda62649b45d151aaa118683c3d52186a12a5f63ec93c2d151328ab5cd3678cf27ccb43dfeaf))))))
(br 135
(k 7 18 0x25ca513e45a2e91a168393254a0a235963549f609caaf09f9a91a4e9a650a16cf29a679ca3048d415368b92145cff5793e89942529378595279931414e533c7d8714da16579e67291b2a5172bd0b3971a9d61ac4a6834e368f92e679fe72d354235cfb48d1f42d0745d13084e5549826a8699826bcd4e52355ebf14a509868195219660cdd59589e71526691a6e6a95e8ba2a2a71585a26509157993aef)
(br 119
(k 6 13 0xd744c6a9f5827f91b2313fa38519828b937374f8a367a2613e89c5616244a128d52bf2726b93d3551a508a13fce32457e3fcbf28552305e6af2469d)
(br 95
(br 127
(k 6 15 0x3048a84691691bed1f8d93238d1f41d3e899aea1097389324f9c66b982b11824d9f66a99e899af0b083a347535ca34caa434ce3a39caaf)
(br 113
(k 6 12 0x22ec124ea11af151429f44ccb22e4893e89a8c6b8e64b9424f4998b9278593e89ac48583fa649147c9742e2e51a2a89942a9)
(br 87
(k 6 13 0x8db4cb132c589966194646d15284c3368a128cd546c2c6088d499968f92e8d93224d36549a661a16fb)
(br 130
(k 5 12 0x46d0b06abee7a8dacc56636a1182d344ccb142534d546d8265a26a3242c30ea5092251986a9)
(k 7 19 0xa31217d9ae1749f51a2ac113249d1b479aa599224f92e61a3e6791b45c8ba3cd52449747c9f33cc383a2a45626a10d5a6848d35171224bc551b5094625cc14f86bd35f689c2c4cb2c4c92332cc32452147c9744c9b8388d8fe51a662e8a834cb34793651d3616a903f92249982909524c9ae6192efb33e0e1164b9524c99efb89a2a46d3e196163ec9127d96b1)))))
(br 127
(k 5 10 0x5349d27ccf1e50329448d9660ac422a354e346a94b133d9660952af)
(br 103
(k 7 19 0x34ce52428f92e4c90727d3623c9727e2e49d0385a2a25c9b4552b899cab103ee071f4e9464c93641ca3bee2e3ee168a917414a334c92962275a7274549f508699394ad4283c0d2147ccb2649b28c9cc2d15899ca27499415153958628ccb6bacc45d66589966b9822c48d1aa82a751528ccb30616274d32cc5093a69ccdf6af)
(br 88
(k 7 15 0x1690fb396068a9365984bbec79a5235e66a12cc2cc6c9b44e0ec30d727d137db2c48cfb618fb65c2c599864fb8c6593626c917d9c635ccb83871b2d3e549428994a85c147d93e7187d9c6a1455867298249c90a349d42e0aaf)
(br 89
(k 7 19 0x1524bb5c69a7d130fb0b107455a613b077d9aa89b0413a8da424d9826593254c0cf383a26859ca35e46c313a509e68b9ca85952658c31349d9187dcf5a6af13a305324d869b049926df6858d781a2635d421ae4c9aac1285465289d54c1457a2e22aaf35d86e3)
(k 7 20 0x40d1b2651742ca3454e538c719f6839964c946d704e66f0324c90a068fc1c54c8f4ad2548c9124d968fc5ce5454f31e67db8cd544e7a1f49d45c1f67a4ea364c9e681c1c9f44c4fc2ce335546c112ea69e60d59ea949b304a346c9f2363ee4717455965091b4547da9acb618a332cd3718fb394cb35c71b049c9aaa58586aa34e3132c35483ee0e4d9aecb274a138c7d88725dc669b0c65aa60aaf))))))))))))
(br 90
(br 130
(br 84
(k 7 15 0x9728cb13c4bf0f125d0b5f93689c3c5facc42cbf479e3071ef031a65897e78bfc266464ba0659a26518c383a167fc5c5f8d34d8bf8ba2678a164ad568187d5992f1f10e789267fa8418739839ee789c6b9)
(br 80
(k 6 12 0x87b0ca33c441cd761cac4c9721eca383acc6199e7b962fb23651a1ee3256ff0f72c58667a1e71c0c7190347d0f2c4fb679e25fc4c518a32c59e5f96719)
(br 135
(k 7 19 0x9f1729b304cf2ba9d3c51318691a3e8997278b8c9199eab19eff10b24d1f26c9d46cab27da6679fe60986af23638cab25d865c93a7899e34d832109b27582559e30325689a1667a064f9fe609e2b11327899e5c982bf0c34c93a57a067f9929199e6092f17)
(br 137
(k 5 10 0xa330c559033ecc359b3c699464d9f6ff2c4e33c4bf)
(br 88
(k 6 12 0x9b072651930461a568f0e29d3c435caf25d0b619364eb8c92aac8c932719e255bfc305ae789c703)
(br 120
(k 6 12 0x83a2eb325d0328c599565192ee342c8b93e6491e8390742d2347d032ad66cf20e4ba067fae497a364ba167f97267afc5c97eaf)
(br 127
(k 6 14 0x48d211a664c7c90a5c97b8c20c6d25cc16b8d7215569b45c69a7469ae49187b60b3c4b9a64f983071c64c99e7b9825c86bbeccf38e2ebf19e6097eaf)
(br 95
(k 6 10 0x28c9926cc12e4929828d923304fb47d3257c5c22caf46cc37b9367dacc1ae61a3ce3304b98bc2c46c998b89926d665058307)
(br 129
(k 6 14 0x22e7ba428f88b9ee9f48636d726c2e49b60a7445dae64b3cab0c145ccf1823ec852325c9b325ae55972a30a345dae55b8c6994313ac16b8e3325198b9272e6162e54667956b3)
(br 113
(k 6 11 0x4e4f747cab2e44c92e559a65cc849192e8c97251c5c519569d23e909ee478f751a328b9565cacd0b)
(br 89
(k 7 15 0x35c4399c933249723c91a8649a3661a649b45ccf132579724ba8c3263e4b936172f76995667bec1f5a6525ae8b8c31b49d5799e325470b1ae34c79409724bcc325d1e1cc49e36919f649a3f3d4c9213dd368b8d31a73f45d821ee57b0cd34e8c924c8f45cc32bd9e1934933d213dc972649b45cfb2e54707)
(k 6 14 0x11ec34849ea429391a6792b4860e8fc5c1ee93df6423ee2e8f92e9d1214ea6c27c9b9584fb0e2eb91366187db5e2f0b1365c98235c4dbee5635d1b8b84593b2b85986af11e8d89b2e642ab))))))))))))
(br 84
(br 135
(k 7 20 0x2fcc90b93944c9849347d36d32369299272c4c92c2c92aac48da689c1c55a43032c45ca36899214fd139189785a0672b0c9f8ff25d1f30cd33c44b96278a6d132ad0390b8c92bcc6497279bbc4b9ae35e0e589de41cff5fc54618fe49a84455c69289940cb93cd8717)
(br 80
(k 2 3 0x2d38c6d)
(br 138
(k 6 15 0x2365192e479c68f967033c45593f484f347d136997278bfc4d9864b895d361630c932e4994854623cb924ca326606899e3072c4ef1de789aebf1de85a0635dff17)
(br 139
(k 7 17 0x3ed1347c972c47bb8c32c2c21692a3e519c6d725d6689b24b92be38c9347cb91b4977d8f789a1659b0c5b592859730315a64972ef24a58932899de85992e502d9f65c9e2a338d7eff0d7619727f9caf3)
(br 119
(k 5 10 0x7fc6d132c4e33dd0b09959885a466b93271accab92b24b9)
(br 121
(k 5 11 0x8fa43031866993634cb924cb326546899cb0710769a26718d390bfcb1)
(br 127
(k 6 17 0x9b28e4248dca49b4c23da621c4c91691bec934d93f0d79fca52148cf124d465cc6c485a7130f6899a6f717e78c2c34d138daac69a270317e90b8cb1)
(br 113
(k 3 5 0xd72ad2517f1324303)
(br 120
(k 3 3 0x21c37afcab)
(br 129
(k 6 15 0x24635e3623e629092672c1c3d8ad35d664bbdc48cfb24d66909ca9907f47dae4a46525cb92b5ee9b44c2e586a311e7ba3e51a530b2acb1)
(k 7 16 0x26294956b325c4c91e264c9919264ba3655936f7236439864d92e519f64a67ebf1a615afb42d7f1306f0de4a51f91a1d7e4b8bf4d923149a6c952124ce54c8d7518e5899330551b25723256459667da4b2124c8dc7c9728d136186bacc8d30c93a4692a6461a4d1f25c56a6ca33951332617071f64ba161f48d44c9342c9739586b1)))))))))))
(br 88
(br 137
(k 5 12 0xe342c4e89726d0b71b0ccf216f319eab186559c7031ca879fe79956fb18679c54f1)
(br 138
(k 6 14 0xc31264ba364c9367fc2c79c3c8795e8cb3cf119e7faac0f348c93464cf2e932a16188d4d8c326e1655c0c9f)
(br 135
(k 6 14 0xa3abb2f45c9d15d4e95e50a468bb0c8b95e4f93a78c2c4daacaebfc8b93a4d93e7894255b8c4dd864da428c9e28b9ca4f9c655c0c5f95683bbc26cab39586f3)
(br 121
(k 5 7 0x719fe3fcef9fb5d1939445cab6b89b9f747839cac3)
(br 127
(k 5 14 0xbf394cf183032ac22d192850b304cf5f9ae1cc4ca32859e2bf4d8d78b95e55bec6093e50956e3)
(k 7 17 0xd73dc3949f09390afc394af5f9864ba6e0e30c9727c9933c6193ed78b872a2ed74e82bd0724c9f2f92e4ca331739542fb0f7619424d82ec5ce54e93e7897f0b232ab0cf45ce528616ef2564d95627ca18b8c1274c32ae16e302467183ca58677845b0d368c8cf4bd3e8b8c346c9927d421aec327c60a6ce5859e27195703))))))
(br 135
(br 80
(k 6 14 0x7d4ad1727469c548d90a4c8fa5ca7c36b3c265ca4ec1c839268fa364ea3224b5d8bb0c83c0c41d172bc9d61bcc5fbbc3d9e6819fe7b9e23cd032e4f13be2a6bb8c95a06839e6789df13)
(br 137
(k 6 13 0x264c30ca9b275152ac4e47d90a2aff13b30e42fb15647d072e59e619cb033c4699368a9e25fb8c242559929761bcc55a06ef)
(br 119
(k 5 10 0xd745ce515e8ca2e4e93ec141cb9071b04993c4ad85a0e72afcf3)
(br 121
(k 6 13 0x49460c851713f2bd86699fe8ca74608e32be2f150b91bd861cda69f1a68b992ad0c32b4fb90aac3ecd361c1c43a0e7288aa3ce526d8703)
(br 113
(k 7 17 0xc109924d1f30d1b3c55f2b24a4bc5c49a7490a2e4d973151a6258f622e8f8aa3e4b9e2579364e9729f24648c972e4c18b8f14d93a64bdc90aac6497249a36609e22649f8b8d7304ab90ab495917608c145d5a55a16ff1727895703)
(br 97
(k 7 16 0x4dc9317e9f25c8f97e4993f1b46492b249193185a329b11a4f92e8c9831712f4ad1760a746bc549b89925d1b464c90ca9b97897464c18b88bb053afb0b93ed1760c0c72a3646e46ab19e699ae4d9ee5fa47072428f9ca8c92eaf)
(br 95
(k 6 16 0x8720c8b33d252e51f48cd723c9b23e91a36729ef211fe8f9ee46c991829b3de4233c7319e4c982938bbec3051549c2c7dc1c22c9726d1f34cf141cf77d9ae24e16af)
(br 129
(k 6 14 0xcf11f485ae9b45c4d9e28ba744da2f1527c56a0e97a2efb0e53b9a678aac41c8b49d2325e428ca3e859567f89b699cab9)
(br 87
(k 6 14 0x2acff099559268dc948dc6469a6d17454c112f92a324d820d5a7f982cf46e2e4ebec67bc4559e26bbdca193e60a4707)
(k 7 18 0x121395fe4bb3c4399211a72c85252572324d1947da69b45c679368ba744b99f1508f92a428f92142d258d92f484f73fd1f8c9922759e3948f8ee734da7c6bbc47da164f9921dda6788ad24a908812148723d1f21b4c8d9a692b24976b84695a4849a49b4d3634c909c4f14ea2a2df233c51b7baac9d89369c1c7d88324d1f56a2a839e22b4873dc9cd751b39449a0e90a3e8d9cb251cb192329d455a6b9))))))))))
(br 85
(br 137
(k 6 14 0x46c8f9864b9462b6062648f49d2130d2328deecf025e72ad679c67bbfc3dc90c959efb3cc71a7a2b48d324792750b2ccb93dd1567bbcf1)
(br 119
(k 5 9 0x24d25464e53dc14739456064943cd0cb3859eecf2bcb9)
(br 120
(k 3 5 0x1034550b1ae7fb3cb9)
(br 127
(k 6 14 0x11f3951b1727192e8dc649b19e519e671a7464b5c7193d3cc9990c54395030ce72a064d275a65ca7c38e728aa364f936958b949c972749326cc972c2c67abc9095e72becf7)
(k 7 23 0x9393924d1f949ee5644d1ee61a3c999ee42a64989664290f27252a7c8cc924d1f9294923d1f8d82b683254f8cf8c91f4d8714e8d78a89b3948f46d5e51c2c47d3b42e86519ef0311a4d93a5794681bcc93a067bb8c92a16599864851f28ce346dee33d5e729e630daefb)))))
(br 80
(br 121
(k 5 13 0x839f651a26c31864993e8da32d308d91742d152ce524cb0dae4f849cf45cc560f03394ef)
(br 113
(k 5 12 0x11924e274d38d9f65c9470b44c89bdc95bfc69c0cef)
(br 119
(k 5 11 0xa326478c9453d468193f19216ff1464f9268f92f1520f132e42cd3ebf2068f92e7f93ad7)
(br 127
(k 4 6 0x20e7bb3ca993ebf34c4e69ae5)
(br 129
(k 6 16 0x4f9671b1264f92e19f3d8b9ca1aec325c499a6b394c1c67869ace76948cf8f8599762e918d327d1b4992e8c9731525e8c972f11a6619e3131ae72a322649761972a3059b4cf18d972519cb0b)
(k 7 16 0x49c36a664a8b9664e9e251c2c788af8c8b94651f25e2e5993a51a2612651a465cc5d1361bec2650644e56599ae51bdc2ccc346e564f51b3c62e26e9ca3e8dcac971a67892f3d2e62a11e4cc5d0b5f86f0b43c9f53e22b2b45c8ba74bf3c6264ac67a46789724ba373d1b4679a64ba74bf27cf75789347d1b30c78c5c4accf34cf6b328df70722e0d3a6cc60e898b327d1f33d1744cf71f4b946616e5))))))
(br 119
(br 95
(k 6 15 0x2b4e333c45c9748ca3599365c9c68a99f132366099ef70973dccf28d1624c834d9728a93f0715a25cb9237153c53e27c938b99e194813c56671a270b10b41cc1569caaf)
(br 113
(k 3 4 0x3249d2bcb9)
(br 92
(k 3 3 0x11921c56982cf)
(br 87
(k 4 8 0xda872b49f46485a331715a8ab5cff)
(br 89
(k 7 17 0x55e36908c933c973c6322753651a2b0311e8d86499f3d8f92e5693a4d9ee4851f25e2e78c4c46e4a33c259168f47d2324c978c9e23253646c933c51f35cf38b93a33cf18a87b9e291b3d463c6270b24e48cf1928f1909264b9218d89f13ecf25d463049328cf34d93d8b8c14ea2a2727b9e6594855a3262707)
(k 7 16 0x494f74ac9727ce52b51f11a4fa3f192627ba2a42a5645a0e789328fc5c9d3245193e49a3e569fe4e8a327e1628c9347e2b0310b40d47131926785199e9187d4da3ec1324e52b60648dee1153cc9760a6c9d33e16d7))))))
(br 120
(br 87
(k 5 14 0x17e519668da32fb1ae5f95a4b94659a364d93a4fa2b0717f0b19eff)
(k 7 19 0x1329195a2fb2559a3e4b9464e8ad33c9d8cbec24ebf4992e8f895b3c8dcec67c8c67c7c9f16756c5c97598c933d46146c94da2a2cc8f47d3b0709728d07242839ef47569368a9931325e126ad4562e41d9eb90e394a324d9724ea2a38d17518ad326270b1ae85a6229e45e0ea347c97139264f748cc983acd9e89973030cf6b856a4e8fbed7e46d198b93a45e2a3ec8ba2ac92750b4fa2633d1540d72ff))
(br 113
(k 7 16 0x91c7cbf32428d236b93e8f92e59a324ec5d132369fa564dd192e62e4d89926d924e879a3225d192193657c54b94f8b326cc951a267dc2c4ba3e6093a0bf92c9e168995ead1866993627c9728cbf1928c97249d665f92e5693b177d9aef709f6b860973175989f4ea2a2524eb5cb985a270323235e2e4e8609332145e2a22f295689d8992b859e62fcad4ad5eff)
(br 121
(br 127
(k 6 14 0x8f26e4391a8a95a51a7c9d2bca0a528f91e56a56909374f9f627d1f8d8c14c8fb3052127d1f8b93ad7)
(br 87
(k 5 11 0x5f494b7c8d1f242932760e8c88785b4c4a48b90a368c9cac3)
(k 7 20 0x2429b8a5a373f94851cfd1b45a4e253154691e4a5219192e454c98f9294e92928c61a748f49c8d27d1f8b932d708b25d86698b92cc9326546246d72653640ca335d3e21c931ae4fc853a72c1d130d727cc38382056d5193e47a0ed74662e24649c84e545d194e90759a26fb1ae4d92746d03395194e98226c994662a13a8389da0b5cfb395668989b2cd470b10723e23cfbba89738ca44f946d3305aead)))
(br 127
(br 87
(k 5 16 0x3ec182ad26ca37dd151b1a667abb194ace52568cc2c7dc5c69a748bc549f2164e93ef7)
(br 125
(k 7 18 0x4c92ebf27c9342c45932919212653f1b2728da57193242fe3e919824993e8593127b214ac3da34991825fa2c45ab523242959331f24e368ca6c24e83a4d7e67a3e64a331709369a1641d0b72a7449a524f9920ae609264e93f0746642304bf8ba16a309b28d1b90a2f130bdd9642486324da362b55d8995d4662e2fd135193eb9)
(br 92
(k 5 13 0x48d133dd1f27642d30ad25d2347cf734d9f0345c41c547ba2a81a8c9f19e4f97f0b)
(br 133
(k 4 11 0x455828f93a9b34ccf28c4d99f2b13664b94bf)
(k 7 22 0x4c8f69193a4f9eed7246498bf4ee362fc634fe524f843a6c8b4bd334a446a8b233049d49c931ae93c546ba731b33c5f92699a466093a8dab4aec648ca3672a7cf790b4c1f5464b93211f90b4cf746e524ae324ea2e33e2b132364191e7291794a424b93a242519ca8bab59e69851c851f2748d93a8c926d34d84d90625d169491a47a3e69a2ed78a89b2364cb4d3e4acd345e2703)))))
(br 125
(br 129
(k 7 15 0x574d31a64fb5c5649390a3e3052e8da329b0996bc5c6094b6b9369d1264ba364d92347d1b3963235e2e27d92ad03f92e8fab49930cc934d9f13129649314a4c92348f25c9f26cb944d86a3236909294849f8f9824b97233c974ea3241d3633d198b8439a68ca468f9eecf568f789946b3)
(br 87
(k 7 16 0x61a3cc124cb3c7c9f26c41982459266197e7293e4dc1c4398621cc3598bf498c32e4cf8f90715b214ba36494e54f9712fd1f30e3317274619ca41c9b97b4c30c9b3dc9f2f966a326633d2b47d7d28d25465a6618b6c5cd35fc2c4f99e6997ed7)
(br 89
(k 7 18 0x499eebf48cc933d2147cc325c4fc6c56a6c67a746199217e4b9765e8d8ad4cc5c609264b9866493e4d9724e929274b92fe4e72c2c5f89733d1e46d324d899569724ec4c3097e5ca8c93932728bf33e4a9188722ce53049f908e5498d348ccf8f92e8d9368b8cf5c93a13ef745cc946ccf6194707)
(br 92
(k 6 17 0x33cf68f93ead4ace53050b0939855a4fa3f1946c3950b5fb4c4695a9b12741d3e116ad3052e8dc5c209213960e8da2e27d829d2324da428ba8c5f95d4a5232751f25d1b466420ad271962f13)
(br 86
(k 6 14 0x27c5f92b9da4c9b13e8dc7c9706999e9f26e565fc2c33d0b3989d9851e91a3e4b937191364951b48d1f83a32c919e6bc5c698e29d09d498d32753e4d992a31a6184992751f13)
(k 7 13 0x1cabf3244b8bdc857e34c61cad212769325690c7c91a5d370707f48d866782d8e69f47c975fc5ca59369d091cdd291872b45dae5fc2c5f99267c4c7b8fa24c9f83a16648619264fc1e422dae509eb6b5e2e52c9b4653a26d3932626a3))))))
(br 129
(br 86
(k 7 15 0x2769325c274b969a6d1b11e9907bace9d982936792e8dc644649f679365ca8c4ed9f171824b9364c8cf25ca34791941cf734c9b4eacc3056649a3e8ba3624d324f936305470b0b328d1f25c9967c4c5159e4b93e5198235e3635ccf4c89f26616c9)
(br 133
(k 5 9 0x949677b99eb31ae9b2e49d19ea322a8c9ca519729f)
(br 81
(k 6 13 0x1294ec9b22e420be60b0e364f90748cc98bb5c4652367acc4a48333cb0a2c8da0e45a3d2119f2326c976bc548c93664c4cb9)
(br 137
(k 4 11 0x1a729839ee4b93264acc7ba6d171066493715)
(k 7 18 0x2649f0d35149927c8f3249325e0e60891a1c992474d47d294849f324938da32b308fb5c6bb9493839824f897c8d2920e91c849da4d1f8da329b08f33d2324d1f4649759c5c48d864fa2e30566305194da7430d1f27d2e11e4f986cf19e991931748d2124c69a366bc7c97598619924693e8fb5d368cc54419ca2524ba0ce5838d38d93e33e2e41c853062ab9)))))
(br 87
(k 7 19 0xd70ad35e4247a4b2b2427297247926b330cbf25c61c6c1ad9e4997261a8c99a36729269b45c619ae9d1a66197e8da3e6092e4c9371526e9f1ae95887599264b9868d8b324d2346cc34c97e4da2e4e8d71c459a649348cb925d193049b8a867a5f254f856b3cc351c2c5993a6193e35c6bc6c9926c6bafc576864792e4ca371727492a7e16f7)
(br 86
(br 131
(k 7 19 0x45a5672ae48f35d1f3046b97f0b216485464fa3f1b2649b45c6ba168da2e9d256c91268d92e8b9324d9931308f4a48b28c9f3264a4a4c1918c127e420c93397e90cc63e4b8bf1cdae4952321c9327e3614947a364f993254852335c90c7d3215d3646ccf27e2e4e9292749b45e26b3)
(k 7 17 0x394b347c9746c993249b2829894649ca324f4159894982b32e64649893982b38f92e12359b5e3624eb324c9b88f5056691927254c85993e46a3e4b972cf46e321924c9ccf74d9372cd1f236d72e62e35cb326d3a2832725c4b95c28d1e4bcfc949438c8a3679ae8f92f175f8e514649a3e4b9328f08767a749b326270b))
(br 131
(br 89
(br 81
(k 5 13 0x1ee72c8d2125c9f2464793f1b1829d26d172428bc54649324ba364da2e60c4cb9)
(k 7 18 0x19cc129b0b183232e4c34841870b7ba4c3de4f1f1ae970c19193e30def1b0cf35e561b64a123a4c952124e7a992364b93e2e49f7ba6c1bc7d48e3667c5c91a368fa2e4b93e9d26294a424b93e67c54a68e549cd79292b8a81fcf64648c7d90927484b9454c148cf78f872d345fc8e362fc652e5364eb4c4ec93a365fca5211866499f2324c9b25c999e93a8b89dcf62b13))
(k 7 17 0x4ace525c329728f99260a5e4992b61a169b45c649cacf121619ca4da3e3952e30e2e9d13690a2e67c548b93785a7c4d9866999e4853a8b993131ee34c9325c61ae49f9091b25cb98b84fb5c9b4e88d92e5cc5e2a32616394c332626a3))
(k 7 17 0x147a1a4a8d93a274974d94664bdc5c864b3c9330d6626e1eeb3a68fb2560827c8fa6ace3612b27e9ab30c32ccdb254c821d1e3dd9eb38c8e50c13e91a91a3e4bb5d362ccb98b8f73053a0d346d1e60a7c9325d1922e9926e2a46caec9c9b48d192e29325d3f0b36b93e8f92e5cc5d7e49449566cf2fe263dc8c9168aa464ca2ecf166bf325470b)))))))))))))))))
(br 119
(br 87
(br 131
(k 6 17 0x35c8c78c34a907fc34f1659293c449d0e165090b7b88d72952bf10e499ee4c972729464fa9a2fc9746c9f26ca35694a2531786acc49b1cf30cb79c3c9d)
(br 135
(k 7 20 0xb9484911325892e52b8c2c91e4ba3248b2c235971714365a7c494dac13c427d9663c34f71724f982789ef0b04ca2e509625fd1e2a789aa484b945cf7284da86aa42649f3c4b16597e18f215489f85972ab2864ca4a8c9e22dacb8b9357ba164950b54a1aad17223d2724cc12445cc2d1f4358e5f9ee2fcb955952e5242d721a91a16549e23055a79a6c9d)
(br 123
(k 4 12 0x22c9927c9b45c63aacb12a4f135455afc9d)
(br 79
(k 4 8 0x3c61a3fcf32c4a5859cacb12ec1)
(br 95
(k 6 13 0x24cf117317284c711b459328c93651d1b8b9e250bfc50ca13c4e3a395a2b4a359c2c7f88b265178598e50aa448aac43956599fee5)
(br 89
(k 6 12 0x1aecb2a4b93949b38c9d284a331c46e462647895a87a594632d4a2e48b204a3294ad32ce3799af0b)
(k 7 19 0x11663b2d1f25d1b2ba78c644ca6c46a364cc5c9d13a78a8471a328b93a50a8cc11566a8789aa55b2cc1a3c3419c8791a9622c99588c72e5368b93a509461c7232851b264f128d4a32de63c51b434e3265570b19663855b2cc786878b2cc7858cb79aa4ab8c27fa3e4d93a60a1a1570d65b947face8690b21697274f33c5c6ad19660852aad17274c730616d7)))))))
(br 95
(br 84
(k 7 18 0x51c912cc9709938d964bbfc1ed1531cff25d97071167192e59c5ca11164b98e264c7a3c4ca325290932489fe838e38987338d46ad0e344ca356ae44892e788e332d32598cb8b9428994646d3349517245131fea32655a5cc2c599628386589a2e509fe51972e509185a2e50907395923258e5c9c6f72264d9627b8a326ce38596663972ab16b44ca126d074398e4c4f12e4a12b61648d0b31ca1559230f)
(br 135
(k 7 21 0x59719268d9227b0962e9eec145c973c424cf131dc70d27d1544c3d9164f98e64919455c6a112e60a36499e2435c685a26ad39431d16214574c91b78a2a4fa262b44ca327898e7b7b88d13616ab2470715a23a328a9823c53e898ad869ca8386d3c556b91268590d899ca22d72559929b)
(br 85
(k 6 13 0x8b236ff18f1333c4ca8c48ccf7fa2678962ad18e5193e5696667c2c4599eb918e2cccf4ec9f284b910a9b44cc732616f71467b9fe65a16e3)
(br 92
(k 6 16 0x46c8724e2e4ba2a4f89f33dfecb38ca107986a2646e324d9c65098ea308b92e5193f5b43596899430722a4cce35693e8994663c2c4da1671bdc28ce3569424f99e8598ef1)
(br 113
(k 6 15 0x1dd63233c497264569624b93249bfc48d1656c4d1522a9f09949c9f3061ac913e5892e649fe8998e51a849098e789424c9468a93eb30c78da2a4fa266a9ff0b1425195af7)
(br 99
(k 5 10 0x163494933543549389acca322664a8465936609e2869ab073dc6a92651cd54da2a4ce1a659470b)
(br 86
(k 7 14 0x50c15cd525d9632e364c93e7fc342b867ae249b54c151c4cf72427b9324f873519334a4c93959625333264c186c1c6354b4968646e1a8b8574f90d898d559c2c32e0e24e4b9928d93251ace2659c165932985a1af1)
(k 7 16 0x7fa7c41cff4f9371b44c9911672a0e78878a4e7fd1c9f65ac448a26a132449a326a9363549f839212449928ccf3549b097245824c99e51a9a869ab079193b24f23484f124c972364ba6d1746493b54cf28e26b31aa22e8e2853e8999227ccf28d670b1235993e6a872a3658acca38983268e9326ca314658a7e16f7))))))))
(br 85
(br 135
(k 7 25 0x1648f48c914842b50338d35b3a429318f1f116971171b2650d26d1527c649c71324a14af34351b459c64fa84435928a8cb11a48a2690996f326d8ee528649a3e22d2e4da2ad706d234d73c51b47d0326d4a6491956c2c5358ea911685952819e26b996b10509228f962d535d8ef7116b912e9d)
(br 137
(k 6 15 0x28e44926919528b2650b3dd1928486a16e30973551a4e94672a0654a1a64b1c45a1a85ae431ca392972cf)
(br 113
(k 5 11 0xa69425ca2b0328c45a94459470d17279acc64972a9192f7)
(br 92
(k 3 4 0xf32b5aa8b)
(br 123
(k 5 11 0xcf28cc70ad648cf589364e93e31ccf59946256729aec72b4c9529530b)
(br 88
(k 6 12 0x1325699672b3cc71166bc346389926c9d27de30b18ea9196679ae4c8ad25cd7859364e8cb2350d8a93e50952ff)
(k 7 15 0x32c4593232e2a4d93ab328c3cb1c2471b45c34166c733d424e88db1c998a93e6a94640ca30e554d5d35cdab33254a3551b455192949d27ca378c2c39a4a4350b3cd9263aa44c93a5199e22e1a40cc933c9927d0d274f1046a323678a9616ad14133cf145a1a50d9232c9d394cf5688b31d52ff)))))))
(br 135
(br 137
(k 5 12 0x589824bbcc9b40c609ca52c545ca0ea1434c92a4f1)
(br 92
(k 6 12 0x47c97484469831526c4e983072a50d3c503060ab717a1a324e48ba068d304f18a94f40cc1294d548e0e45cad41e1a45d03304f14661641d194550b235622828d98e54a06589826ac85c6cb)
(br 88
(k 7 23 0x13e6b88f2951549a364c8f324c994d88d8b87b4e982cb28425693a0c8d989e29294a48a4260a3e11a4ebcd2e8d9ca22ca525d03304918a9aec707b304c7355970d08d31d964d8ad8b93a62d424f9e30b08f25d1b4358e72aa478bdc4195a4f9e21ecc12749747d1b284f74358ee3)
(k 6 14 0x3ce6e8da334d0f1394c19082cc868618278a0e6386ab452a429291e4b9254da064853a3ce2a50a1a18d98a4a47a3e8d9ca8ad3582c72768da2a08f85a468dd358229491a169b568ad24cc9395eed7))))
(br 84
(br 100
(k 7 21 0x31d170b3236529291e57646489268f92e529328bc2c22d1742e4a63c4c42d66a114a46a1631e530312349d3d4c9295694263c348190b40e52509c663bdc4d91e4892e46cf73c492c8ccb24c9745ca1599253dd5a858c786c1c9d89732e9621c973de46489268f89729626509e6e5)
(k 7 18 0x3c4f338cc712b63c4c4590a4ca2e5ca4650a26519e70b09d2e4ffa3c3431cb342c9d25d968b97244e461e2c7508f144cb32e4cb5194786c1c6597229e7fb2e464cd4251859c8d4a32cff355c6172cb31ca33ce17030b31dc9738d0b26d0d08d2ce532365ab4e5085a1a6f3cd17274ff28e4624af163b5c126599c6519726bbc58e569caf7))
(br 107
(k 7 14 0x9ba944ba3e4f89f3c9324da4a7bb2445c9347c97276521e321819232748d92667c96162364ba164eb2cc1869caad1964c99e4d8cb284c727dfe7b9ca48e1631d238693360ac48fa364c93667a2a5195a53c9927c24d1f6493a8a963171e24b93660ab4a3868cf26cc77b91b3cd170fb4112e50c8e16285cab3)
(br 100
(br 99
(k 6 13 0x22d2546c8f33c9b3dd1341c8d892d761686a3e206f347d2e8994319d135090d4d99e7890d44e0eb3)
(br 86
(k 6 15 0x4646593eff1294951b26ca524d03264cf599c7131436595333c99598cf4d865ccd1b47ce32662e898cb295e30b11e49a3e4f9198d88b24d364ca26609e30d05937893acc8f26c9945d1392a1b07)
(k 7 19 0x4651b42c65a3e81a26cf3dca6a36719453dcc138c9327d1b8c9360f145a2e45c8dad2789268f3de5267cf62610365a3e5d22e9925c8ba4e4fb044ba5e49a3e67c649b1326099f132861a2528fa4a5292650b94f146c9921a4c9e29b33d1723650a7d132baf785879a372529a21e4b2344c9325289a5cf724a79ada990fa67a6c8dc5ca142c6094b8b9324dc360eb3)))
(br 113
(k 6 13 0x21c9f3c4589728bc2c5193f0d0f1589726aa7491a94f310b19c9b8c9e265a0644d0b4356220cf760b1c4b94240daa58d8279acc60a16899ee7990378ab460a46ff)
(br 89
(br 123
(k 6 9 0x33cc72e448cc778c1c4b9ca5c98e67c4c839268b93e63972a108346e325c93927c9b45cb96798f0b09347c9d25d038c9e2ad)
(br 86
(k 5 12 0x10342c9346d0d2649d2171728ca524227cf332c838cb04cf)
(br 131
(k 6 13 0x4f50d42cb926467a6d1727513284679324da2681a8ca50cf44cb99e8cb44ca34b94a2751744cf1508cf45e1a8591328d0b32d8323)
(br 133
(k 6 15 0x19f4b2fa6a96291a5c5cbc49f1724ca1a8b99f132468fa8e8d9728b9324fa844e9426397231c9732c992e5aaa30d532e8ea509758926509aa8f9728d9368b93a20d4a4f88329546f3)
(k 7 16 0x122f125ce512308e97396328db049912e4851b45a749b0fa4c93672a7c489e2a512e78a8c4ca3e5058ea11e251ae47886392e78d76324da2e25cf14e99e57445a751740d42274b91cb233c5471329e4c9365c9473c62e6a93e3949b31cd551a2607f6a93b233c5430d)))))
(br 99
(k 7 15 0x25cf1116a126cf728c45a748c9e3150a528c9b3dd1b3c633131167fc34cf40c1c51a21433a3c972e6063c60e197194e89d25d033c6267b895a4d1f25d1b3fc99a7465a068d9225c9ff1523279c4e1651e1a7299eb10a5274fa6a97265867ac506c1)
(br 101
(br 88
(k 6 12 0x9fb3c1d2315b1907b78a324c99e9b2331707d78a744788d49d1b7fa0e4f9728bc548d93a8b9ab0d2068d9321fccf4da1a8b8f14e9e652c2c8b93ec1)
(k 7 12 0x465073fc6791a799821468b8192328cc13960eb912f494913fe0e2349733e4660903a1ab47f972568909222e60e9715a8d9325ca8d1591a944589f394ff5c8d52349746c41a75233c55b0d232839fe45d03274ff5c84ce53430de6a9330d45c9d04d91a324ec0d5a1435697323529e70b))
(k 6 15 0x232a31826a916b9232789aa4f9cab11425c8c12c633130f75ac9f9c94a27d1329452a3e4ea27234b846a4a529828fa272b434e527d035889b5cc2c4d972589fe28e46ad))))))))))))
(br 130
(br 84
(br 82
(k 6 13 0x1233dbdcab08d579924d94659859abe0ecb1c6579fe8b96622e4b9b51e51824e9a9c9b60e78b1c4cc9926d173ecda78c0c6388f2ac71811a69f6cb368211967278c2cb9)
(br 81
(k 3 5 0x1f430d1b39324b9)
(br 80
(k 5 10 0x30c8787b2bcb3354f18db8c6a88db0ce32acb39cbdc869e28dc0c7197eff)
(br 100
(k 6 16 0x4351ec708523e36929964fe46434cb85847d463e4b89731e2655afc3f956fb1c64d41ecf636f70cb25e7a4953d3e8998693d435368b93d89a17070ab34e7a0fa99869e2ff)
(br 95
(k 7 16 0x43b8cff071c8d1f3c61e991477fa6c25cb971c5c7f92325d1b87c4c21522fb24678aac86c2c9187d2e64af712147c97a3a1e2429190687d1d32638f131e2e899ee496170708323e8eb3089b8c9b34d326595683a16c3)
(br 127
(k 5 9 0x9091b4ea1a55a0678b4c264c6559f647b2c65a2e589ee81956c7)
(br 99
(k 6 16 0x7b40d1f25c38d1e6aa0665c6c9b45c8da1a4da7425e0669c4c819c6c324a619aa4da2e30ce3292d326d6638e2678c2c59996af22657aac6196644d9649c1c8d9664da3e5c93a8ba06579476a956f7)
(k 7 14 0x32cb13c53513a869564b9624d9c62e44359661b4d17878b9788cb2c4c32649b45c61accf12ae16af1333ecf15792e898b59f6af65891abd8615ecb2c44192ec344d670713a5987f2e483decab237172bcd342c699c65c9263f92e8395e859673961bdc718c32c5ef03))))))))
(br 89
(br 82
(k 7 23 0x31c9348c2145caf33c9f2aca12e46991b32c732bd1e4c9365197250bec48a46648993e8992251f24523a69f67b86d5b6361b4cb47e324f936141939f75d8b84c9f4c9519425cc2c13e5cc96baf10b9c688f049e4a79284c9a6b1cda78c1c8ba4649a168fa324d91b2bc3ea8d8e5c94255b8c6399e22e8cc6cab3eccf65973030919287ab12da8194219f3d839727d96313)
(br 81
(k 7 14 0x494553049d44ca1272649430b192868c92650d8b9426998ed72e467972d519227d328c9368b8c13c62633c99508a0b1daa5cc0c6aa2e57942898c93561681bec6093a324978c8cf4d89f1f4cf8b8c985891a760e33cfb3254263863ce4c926d173ee065cbdc4f917648d54ca324d9ae4e897936c93561a5095e8598ee3)
(br 113
(k 6 20 0x21d1f24cc35152525cd30bf45a649b0e6d51ee9d1e30b2366aa847baac12325434d54793255986b140c57a9ab91162bc9f42cab40d4258b5ca9a36c7)
(br 95
(k 7 23 0xfe49c9d2108da7e4e8ba271f34c972849926ccf242789a660a1a4c8cf8b8993c54233e2663c1c48d2147cc78d9a64f99ed71419399e21a83c9da6465aa435f70b11663aac4ca1663a0e24c7f42d3520cc74951f23d232652126cd725d07609424849741cc769962f71426a9a67dabcae92e4d9ae4fa266a95ec3)
(br 120
(k 7 21 0x27ccf34c8f29f2311e910fb2124d1725d0d2649b13a4892658848daa8b67a2e4d9570344c83a844b93e5093a86a2e81962b909926e0e8b942559626ac2c479568191b27d1740d925cbdc1b4c9aea1a6b9965cb1c2767a869324d9ee8598eaf)
(br 123
(k 7 18 0x49b0cd323c909235251f64a646ba366491e325330b0d734d829b183172ac6bac4a10533693a69962494c12c51740d1e50956c733c2e4d79299291a3e908c94998623d2e8d8b14c8c12653613a8325c9926d3e46d1f324b163943071ae4ba0e5c9424e99eaf)
(br 88
(k 7 14 0x11610b3c9908325c9eb068e4cc5c9b132a12e4c319e55beca19968d99e50b5c20cfa4c97235c9986936354cf464c38b95633d3e89899509f70b1ae6192e545218b9364849325d3a6a99e22e959bd8e89863c6d4307)
(br 129
(k 7 17 0x5ca4222c9f509868b92b4bd2730d170f3231474ea4f212ad96cf0c336a1a49cd34e9726584e973478b9365594d434d3648ab67942c723e4b92693972869a6559176793e20d0d2e49950c2c30e369093a91a4e48a1a4f92622d0d30cc76583049f36a431b4c849a1a63992c14d8a3b049942d1f24e2e67942d7)
(br 87
(k 6 10 0x4fa4f3d4349d0e690c5c8db0ca112e4e9a66593667942fb1966399e5062e5093e868d71aa8c94263d349d8d9870b)
(k 7 15 0xcf2ac4e59e7da3661c2c18e8fa4648b04c925ccf2850d93986d7256869aa1f64223cfb24cd58d86d24c60a3d3246d360e6d74862e33c9722e4bc851b26d3a21b27265170f6379824c9268bb5ccf4f91b26d17899420cb39c6ccf6189d4351b484930fa619731f1869745c1f50d90a6d1332cd52858f07))))))))))
(br 82
(br 88
(k 3 4 0x1f4b91827f9e23d)
(br 113
(k 5 9 0x32c35946509e2b9206ab35cfb1ae859427b9e2c9)
(br 120
(k 2 3 0x8d2e4af)
(br 129
(k 7 14 0x60956234ab3259ecb182659929b1831700b5966d2e5829f136559726499ec7284678b91e9f664a8c1369192264932679b5828b97250c3c264c933c5d28c9b609730b246909268f92e67a166390b8ba1ed7)
(br 87
(k 6 12 0x9347cc734c909a65593245c8f48c9925cab7db2ca118d6587da424bb2ca136c1c34d3333cd725c9f41d1b659430f06d6092e4f9560d66f265073ed96509470b)
(k 7 16 0x90a3e4db4c9709932463a9acb3699eff06b9a68f9b5361e64251bec6b86d4fc5c93a7b13067a467d9932726449916919327d99e0deb499f2747b5c9b11e35c9b47ccf2458f4d36c2c3fc913dd2333cd318f0b47cc9264db0f1969594232cf72867a0f27db2ca344d0f42c7ab91ee638cb6499e858c733e1eab1466785d1ae9192265932899b48dc5d8307))))))
(br 88
(br 97
(k 7 19 0x5249b0634ba3665c85172846b99e7da2671caca4a5622cbf48e4223d262fe3e41d2e41ce34d87d2352547c9b30532235253049347cb97b8e325c998ba261ae8bd05430f10744ccf958479727b47d1325d1733e1e60b1c959724961e7dc2c6799647c9b25c9938d0b879f67b98eab106274c187abc43d9e4e8fb614931af176087b8d9328c88cb051746c998598e509ee5597303)
(br 96
(k 7 19 0x35c9d1213fc998693b070cb3553b0b19695c4c9093a6ac3c958979bd1b275239090d49a3e4b89d47e324c9aa13a92a468fc851b464994d89347c97264d533e2e85a26fb08f22d1b485232650f3fd962650f4350b46ccb465365449d8ba266ac0c5051b43cc741daef7)
(br 125
(k 7 18 0x12127c5fa4c5fc7c9709f24c499727b5fc6c9912147d7f19236ae9c69b0ff24d7e6b8499eebf8d9328cc5c67a7467c0c67c4c8c91b264e38b93a81a26a12067f8f6cb0935f93e4d93a65a2671c2c489167192e819964d9ee35cf746ce34e9fe898d72fc9f44d4285aac4b9fe5c99e4cd96af)
(br 129
(k 6 15 0xb91732b25c458833c52b27d232ad967b98ecf13f95c4c67a84a6a4648a4249a3e4da264b91731d9e19ecb2649b3fd3e50c3c33cf686a36d71964da2e7189733d3e6ba1f0b)
(br 107
(k 6 15 0x33c9f23642a46e325cab2649b45c65a749e93a63abc6399ea11c655c34579264d93b0715d92a1b0b)
(br 87
(k 5 9 0x5f92ee331ccb26635c1c6791a4e93e50a1e71c2c33cab659c6ff)
(k 7 16 0x12321a90a464d926434c78d87333e2e4ec1c9192e499fe46c97639964db8c83871b2c9b43657132843d92e49972639964d8cb31dfe48c9b44c9d1364e926899ee0e32cc76793531d430f2364c9427f9e24697246d8e4dbdc65936898831c4d54e89b32ccf4f9421e265c6dc611f2587c2c719ee4e8cb63a2638d42274cb33c67c4ca1878f738e16ab)))))))
(br 100
(br 96
(k 4 10 0xf744c9926ccf34c8b9750d42d03)
(br 95
(k 6 17 0xa32ac51996559268f8a332cab47e324d98667bec49e7a86a324d99f131c6c71c6678cf558659f64c98e71974c351c2c8598e50c3c51942679c66ba1e78bfc91a1678bdc434c742d13519ef07)
(k 7 17 0x11f4351b0869ed1f7fa6467c649b206c71fe4ca3263c4c4959e6b9c6a121a71c2c3fd1235e46509268f92e67a064da268598f0f126f718e8c93689a1a35d1944ca128e867bb0c6b9ee619c6434932850b40d46899fefb)))
(br 97
(br 95
(k 5 11 0x13655997411437134c4351727d7226af741d42899a685c3c33e2ed7132af)
(br 129
(k 6 11 0x9d086b058f2b2fa305269f13e63a8427c9d44daa65aaca316f659aa508cb55c3c509aa4d9a643c9f559467bc2cd7)
(br 87
(k 6 11 0x32dc69d22e7b98e67a847da8c9593e63a367b9f70b1ee5187da75970713a8b89f50a1a32e0f0f20e7d9464fb04d3)
(k 7 17 0x7b98ed726d1744cd50694ea5611a63bdce325d3e658d58b89f51846a7ccb3ece38591b8989f28d423ec9f8687ba3665a169d0f738d3a9f3547192e4fa84609ab0d87ae44ce167189733cd742cc71c64fa2686a861e7d85c98f2128cfb7baac9ea1a8989c9cc7da5ccb13e9b11e919397b98e8f996869369d09731d3ea344c7ba2651a844e49732d134d8cb4f9aa50c3d7307))))
(br 96
(br 129
(k 5 9 0x224293dcc71f69b21a4ea7d0f42c67923435064b9368d98e25d1b264d526d1342e72a3)
(br 125
(k 6 14 0xcb33d213549b1744f9129d44c0774fa47214649b2661a35d0d2e5198b86f24c9b3553a2330d85a26a313e67a56909268f92e8c92128d368397224c972fc991264b9469b868cf24d1f25d1b2fdfeaf)
(k 7 10 0x32cf713b0b10b2253b170d342cf74ec3c83a1f0d0cf34d3a5fa1b131ae275a631e168993d10b26ea30d44e0ea31ee4359632ca30da9b0da9f41e1613e6d4361eaf13a8b97e4353e484c746d5e4349d13b0744d46434d52be1e275aeff)))
(br 95
(k 7 16 0x13eb90da4b98e51a851309f5c94289bfc5c98e5093667bdc4d9e250c3c27cd35c88b24d1f25c6792f1928d4289bec27cd35c8cf28cf1509418788cc5cf17bc2c26a423fc9b86a26494f721b2333ccb44c9b879e28598eab21a25d3e3ed4227d462349f44ca1879217bc1c379a68f936789726394238d06488c746c9b32d173c61e18e71ae4a128e1617d567dabc639233fccf8ba1e85a0ed7)
(br 107
(k 3 5 0x25c4e95678996af)
(br 99
(k 6 12 0x34c4cccb4e9464da067b3dccf0a16797265abc4951f434a327d4265aac2e93386849a2d3a8b90d45d1f46dfe216935097d8991f17ccf274a143d5f07)
(br 92
(br 131
(k 7 17 0x2667db2c8f19669a4b2321b2124c3eda71f272973dc90a7a28efb8687b184fb8f92e436169b15e9199686a3e4b8af48d1f25dfe4da74484fe4b93a8b87db2c8b9fc9d67a7d132844fa8c4d91e8d95e6a90d27596899430f)
(br 123
(k 6 13 0x90b551b3fc47a42af07d8f51a42a6d1711a47a7c9d1a657a8c4693aa129a4f93a789470b11b26e9a4e9e30f)
(k 7 17 0x32c919a68daac9b1dd211f64dc0d1709ca1cd324c91bc4e346c9b65a742424db2d1b2acf1468cb4ea7c8b9f626d9f1311a4ea84819964fa8c33caf2369a46d3a45c9d2ad3e50c3c6aa3632c8b3ecf1578cb46cf14d90f3ee2e214af46d3a1033fc7a87b549d3c53e524f18994251c3445e563c49d38c8693a49a364d942719d55e23d172853e898cf8189f5194d2761f0b)))
(k 4 6 0x34d0728cf113942df6789c69d))))))))))))
(br 87
(br 97
(br 131
(k 7 17 0x1972313a4996f4e5426592e2859e85962fb142f728c25c9d3ec32ace4650a2aa93ccc71aa7d9524b8a93ecfd33e1a4c946d321a699ee59906bf22a4cc59659fa699f66095225d1b304a9919e67b89d2a4fd3dd8f0f)
(br 135
(k 7 13 0x2424f93a8ab8c8a8d520d3ea12430d242a939447cf739642bf26e4789721a8dc5ea28592f42dc65f84c99e86a7d4225c9d2849946d0b3dcbf55952fb1825593285a2e4fca131d3a3062a484fd589212c4c7549caf3106549e67d95621d7ed3)
(k 7 17 0x4bd172cca131ca3354fd26e4552342c85a4a8a95660bf63e65b8c918b385bdc72a325191b42cf720dc6bf1fa47a2a4b9564f932549465f9cad323272a1a71996678e3588cb2c4e33dd3a274cf38ccb85895c8c3aacc47a5c4bc34b1464cf5094632d0d28ce5558e532ca1548cf6997efb22a729aa4bcb138f124f982519190a49f284e51428ca36859ca54c7ca37d8c728da665956f3)))
(br 121
(br 81
(k 5 8 0x12318250bec69c2ca79f6ab18e60c1c63956e518250956639faff)
(br 127
(k 6 13 0x23e7eb4c87a2a59c8f8b93a4f94d1fca52acb134df6cb0a6becb165b04e528655865c6656c71363ed966393e60c1c41d232447d93f172a49926c9d3f4c1659c6ad)
(br 99
(k 7 18 0x699224f9aa8d93a8bc64fd3045ca4260a36494d546cb1305fa1728f3062e4e84791293a3272ae49cc84933062a59c8d93a58b8d3e23da70f0c250b5c93ab249e1687962ab1429292535491484ab46c9d284b187aa45051a4e94232e1e60c1cb3)
(br 88
(k 5 12 0x6593a55972fb454454d595c2ca122e60c3c27cc13562efd21e839aa21aa4e5)
(br 96
(k 5 8 0x2327ebec8a9fb0b22a71c3c9e9ae8ac1ca294a7eb948ca1ed5)
(br 101
(k 7 17 0x117015d167295743908e52ad2e4c85923e32165361728f3962e4e85c9c64b9365351538c9b2ae86594fc3c8b93a56966719aa23cd7274b338e5f0b1172a50b939ae59d3a2361e42d2134d4a464486fb0f35d56fb0fb2a64a0fefb2cc972a6422ccfb4ce2e4c9366b93a294e58a93e3561f07)
(k 6 15 0x23e50a3249c3d0b26c3ec51d1b1f2851523d23838979266aa4e8ca2a91c861e559fa7293a4950f3f51f23d1925ca146cab45616d3)))))))
(br 131
(br 123
(k 6 15 0x182959265c9facf256639e30b182a343c639e250a943f4e52759e5c98eb318ea911a549e2ad14551e42639cabf136d5)
(br 95
(br 125
(k 6 16 0x9347c9746ccb0be4b996b1284d31624bae50f09342cfda092e8fa36519824c9e287ab42445f37aa44c9267892e8d9a685946b309348c9145d1f46ca13692e549324da16659e2ff)
(k 7 18 0x2640d343cce1acb35ca122ef143c86ac6879e263ac44cc4cd0526919228f92e8d9a65c996509470b1a6658cb869e210c638b98e50a1ea91a66588d45e1a878cb30616ad0ad859364b9468698e7291b3c46324ca3395aeb321a50996639caff))
(br 99
(k 6 16 0xcf27425e45d05173551af1284509365c9964fa8d0f1e26794233e1ea51966a9a687c34a0a1a284d526ccb435e2b322e35526a91aaa091778bfcc1)
(br 127
(k 6 14 0x9b42c9d24d1b3c4a1454a33f47d93a8aa1678b3c0868d27ca590a2e35a1a858cf26e4f93a8dd150d45ca942df6cb046b0b294851f354a5454a13959eb115a7292ec1)
(br 89
(br 125
(k 6 22 0x1972939442d0e679e247c9523296549ca914849319f1f25d1b2649b17317242409269d25e8b93a67a7ca1196a31966791e909224e9264ba364bdfa4da2e4f94251c34c1)
(k 7 20 0xb947cd70b97ea3e90c946ba3e9ebc4971171b1e2499969919e4b9526ba6d171024b9a69d2426b92e4f5e31527c2749f67a844e93665972a309f789a6529528b93a67ab445e4669c34a594654a5e4d93a869ae274d74364652b94c1))
(br 106
(k 6 13 0x9b49d0f2471f46c87c348f25ca13f4be94b2a4b13c4d395a2e358379332345c9f2c50f86b2c69a3e6594a589e28b93a50c2cc1)
(br 86
(k 7 20 0x97a1634e465063e9291eb91aeb4b0490a5c959831b25e990cb39a6c23c732829291e48a174b25d1f265f7172d29d1968ba7c609724fa8c91c3c27d0b6584fa4a8d9a64eb2e428b94af11262359e7288d3c51b2649b34c9d43d9660c34469367288b9f68da1e31a3596a9)
(br 84
(k 5 11 0x869fa4d89746de3234548bc2c449e24592eb943cdecb)
(br 133
(k 6 14 0x48c608b9458609af2b3953651b3c5191a91a3e5092e8d99ed31626092e4ca368a9368b93a4f9e25192b45d4acb)
(k 7 19 0x4bd825c9fa49b3c7d835de32b3ed62609234ba361f66b8c7238bb2c91a3649a3e67b4c12e72bed629d1a68b983150cb274f1197177da7c21da64fa847d97260942a316235d96608cb276470f0fb6092146d173049ba5c90a651543c9f6594278a944acb96788745d1b24e4ba2f233c49b659a61e2b14ea2a0cb8bbed3e508fb2e4c1285462e4cb50cc148e1f0d))))))))))
(br 123
(br 95
(k 5 13 0x8f9f6519626bc846baa50b1266bb9472aac859c6c73c431856c2ce3499cab3)
(k 7 22 0xa53048c8c125c99878c13549728d364e95678b8ccf39452982284b92aca567c2c2958e72aa4479467890f27ca360b5c85a2e519ca13719609e2ad1562ace5878c727ca585952608c733ca97eac45098e7893a549826b9fab31264b93e24d8245922589c6788c17e935878b9244992c4f18b8d74e88bb054a33d4235d4645e162e5562b4e328d66549cafb))
(br 114
(br 127
(k 5 11 0x85a2e87bf4a3294ad304fb2a425c9b2a51f284d37d956bf)
(br 95
(k 6 16 0x11a58c8ca335c9325cb909324582919964ba3f171264ba3f1926c439aea12a4d32ac4bca934df6659570f)
(br 89
(k 5 12 0x265a64fa949b274a128ca92e4c12324e93e549a650a3efb)
(k 7 19 0x971964b95a8f99ed34649b45c9d1a660ab29f2c4a10a134d9ea32e4485824ea2a32cc147c97264fd5288fc2d3e50893589730f0fd93a3e3049b2e61a47e32519254352309f42e4ecb8b93a1826bcbd0b1968fc649b2761e50849e168ba469093e87932cb2854a434a558bec34d0f14a48932fb26c9d2e59658aa46997231ccb2a4a32e61624e8793e4eb2df6ab))))
(br 125
(br 89
(k 6 14 0x3049332ca326c5f98269bf458ca356997171969d24e8b93b0d284659a6a92949ca9634e3e8b93a549425f94b0b0ad22d0b48d192e493434a132e2ecf)
(br 96
(k 7 15 0x11915a5f9c7210a5246cb90a3267a3e5057e5049f4951f4ca171727ab125e8b97ea6c3cb1a1e8596295bf4499c65f932568e324e3242ca34d8931942e99f512b5192fc998b90b464993f56287c3485a1a4ad265692e8fa365f9322fd364849746d0b32e1e8b8a34f92f27d62ff)
(br 95
(k 5 13 0x10d0932861b0b4649b19685c5cb928c264c2549fa4d9424b9970f15a4b962ff1fe699aef1196ab)
(br 113
(k 1 1 0xa3)
(br 84
(k 4 12 0x8d435567f95a4ca2e6993a85962cb)
(k 7 18 0xf145c878894688ba4c9b8ca3ead28495a424ba3e8d9fe8c946d30ad264a38692725ca38c9ae1ad4b46c6794a47b5e2e22e869466994d3a13e47a46b9294d726556141b8c5cf133c45d1b569470d274d37e8679a7214348f46449c96971fe9946cd73f47f907170a669a7486a368c9feab878a345e16cb19e43d19245173fd962424fb2d4a32c9b27c9d2961609148d964c94acf285fab1))))))
(br 96
(k 7 14 0x8d92e24d1f25d1b294cb8794646cfd43cad28e1ae317e8c8979fa56464d58b9464f88728cb93558e38cd78791731ca35289935cb933ca327cad86c2c47c7e9af1b265c64f92b2327ec34869ae8f9aac785ac446c912b49926d7e10f86a3ebf25cad295c65199e25ca52570f858971ad2b43c9f3f562ff)
(br 127
(br 86
(k 5 13 0x34c90b3d1728c9f1164ca3667a16868869468d8b93a5050b7e95278b2c4b9e2bf)
(br 95
(k 5 11 0x34c699424bd1c459154ca3234d1b464ab4d9238b94278c3d0b172789a67ea1ec7)
(br 84
(k 5 9 0x63c5517274a538c90a2a50c3c6393a69c34659730b)
(br 133
(k 5 10 0x32ca11732b0d39999f0d0cb33e2a8793a25d3e509c632ccf3554ab1)
(k 7 20 0x26445c6495a4651c5c8c9a64ca9465916e322e719395cc54659325194a718e31e2b98aa7c719a6a108d659a70d196116479fa63b2ce325d1b5c93224c9746d364e8fd23d1b2741d31d21244998b8d338cb98a93326519275174f9422749f78c3c1991a2850d2653e116b9274a18799eab11a789325288dd1d178a93e4e8cf31ca1558cb435c606f31ce327d064eb2c4193a8c94271aae1eb1)))))
(br 95
(k 7 14 0x21a519e25cc6c499ae6999655c3c509a66a91935cd386a2e1a74778972518fd32cd545e1e31d570b21a8d855b8cd38788f4fcc72ac6ba649b45c4bbc4b922a559e30f85aa48da1e506168ca2e519e2ad0f135e362b4d724a78a651926c49a83171af1528e16b3)
(br 88
(k 6 14 0x4848da324d98e869966bb8c20cc79593e718ab48d1f24c9745c9f274e36b91f45cc7284e335e1e35ca111f0f27d4a32d530b)
(br 86
(k 6 13 0x47d1b23c9d435a68b9e23c4cf13e67c850d464a945c9d65c3cb319667a4a8c8f14da2e4e93e519192a4f1879193c4e386c2c22ecb33e1611733cd72c93aac952cb8786b9e24eb2cb934e1afd)
(br 126
(k 7 15 0x49cd718e869af1f12569a2e7884d9af674352f45c9d33cd5638939648f2e49d31ccf13e67d65970f1724e88f8a9ae2e65e38d15285461732f8786f23ca347cf1354cf22ecb52c2c6393f4bccb4ac71a7ca10ded785acc6593a6394243cb338daea9)
(br 84
(k 6 12 0x32c9294922cf1868a54c9368b93a1732345e2a50c3c6b9168b9e271a4a2657d194f18a942265253c61e296c745c9d3c61b0b)
(br 133
(k 7 19 0x6993352e32a52e51f33c99cad1726cf1274a991e6784ccbe568b9e24dc54789329f125454f195aac509724e99e8ba8c699e25c99e494f14be568b9ae4e9424f8a6c954b55c3c9798e4f9464e9c6699af0d08b479324d9e28b93a6b93e33cd506b9b4b9435a64e99f2f6584e9e265ce546b3)
(k 6 18 0x11f2ac479328f92e868b392686a3647ae49932da6485ae4da2e1bd3a3c4b98a92f34d3e132d350836a1a7893acb1a678ae41bd252449b25d1b274cf65c8d570f)))))))))))))))
(br 86
(br 121
(br 137
(k 3 4 0x32464917839fecb)
(br 113
(k 5 10 0xc16b9664fc5d0f25260c2c4eb5487ae485966ab)
(br 89
(k 4 5 0x13e64c1c85a064f9fad7)
(br 100
(k 5 8 0x42c9740ca52ac6b9968bbfc69c3c8ba4e81a1f07)
(k 7 15 0x77484e540d071fea93f4294e58393a7ea5c8b8b5a5c9f2960e55877274b9264d529422cab41cfb52a5e1e26e6ac3c9f35c9d2ae06234b14649b274ab1724bc3cd52a61627c81a6c909169d45cab09da091a8b962529566a9730f2a5fe35c6bc5c0a9ca9d294b13fdfacb2d28d9413f5fe8b91945cfd7d8d745d4645d198583f572589fe9f08e85b4e1e43d451f66b9a72183887c64fd1cdcac1)))))
(br 131
(br 100
(br 123
(k 4 8 0x10f1334d2365f91b48d1f2fc712a5f729)
(br 95
(k 6 17 0xf151c2d231669347c971f71b2651332cff06b9be929487f1a5268591e9193e8f92e4c99e7f899a174960c350f)
(k 7 17 0x594cf2363ece3291822294d2951f26d0346cde4ccac7d9e21971b47ccf92c5c35cd333c34a8c97304de4c8993eccf4d9258bacc25c7137a4a60c4c34eda4a4fb34cc159a2e4b9178d9324d93f3eccf45d462526f264c189c2c8199f0f0fb28dae4b925879258ba2623e16a91664792e8b8cb25d3e265366783793694bec33eaf175186f22f49608fb2645a5334987c341e31734e523024c93e8bcce1aff)))
(br 95
(br 123
(k 4 9 0x13b494a3a4687c8472aa50b1e2b3354c1)
(br 127
(k 6 15 0x47c69a46499aa4b8d31aa8b4cc851712e9f44c24e428b8fb3f48f54a2665a8c8b9324f9ab0d1324f9ab0b304cf)
(br 89
(k 6 17 0x49d1f25f2146d2312e4fb550d2a4d734c9911b434a978a424c9af1721abd922499ae699cafd44ca313f34cd7a0c2ccf)
(k 7 16 0x3ec9dc6d1f1a66bc943da464999e3052324d1fa0c844b8972659667c5c9f1a71324a3ec8b24c9f34cc2d06423ed1b8b8cb89a8c9ba4a8989390c3c4892e4f9ca7ea1e2374509728cf66999e8dbec9945c9f3551b0d12e25d1f28ccf354f64fa2ea0c2c3ed1744c7d9a68599687a272346aa41ec37e765e8791b1167ecbcd3868978b89334d468991f45d1385952f1))))
(br 96
(k 6 12 0x1313f513262f72ccb112e35cd3598d78b8d7274b35184b35d3e8986bc95fa25d133ec9f878d32951f26ca345d1327cb98589734dff41)
(br 127
(k 5 12 0x21a7ea267293a9713e6ba562362e5493a85a2669a1acb146cf)
(br 89
(k 5 17 0x9f49683212a49308b6bc6cd32651742c10cde9192249952729a6fd2471328ca51e269c34cf)
(br 123
(k 4 5 0x9f23491926234fd679cab9)
(br 106
(k 5 13 0x67a4c4859658a5d1b26c4ba7c8dc5ca0a741ec351324e8da2f0b13a26d2e89a16f1)
(br 84
(k 4 5 0x22e8593a226879bd2ecb)
(br 133
(k 5 14 0x25d1b29e4f9221dc9f4b9468d93246c9928d368b93a4ad172c4d752a26cb1a6cf)
(br 134
(k 6 12 0x95a369492e81b2c679f64ca6d171e27ea74b493b25d1727503659629f0cf65a8c4b9268fa36519ca24d96d3)
(k 7 17 0x19e90a4c484e535e461f66bc8d0e58a5d1b1269924635d2333e4249a3e2c4d724e068d9329b24678c5c25d9667a74679366b88d8d93232de29f08f69a368b87e9ca8d274cf65c4c13e972471726d1333d96a31966789711a4b9fa81b5d1b2653632cd333d3a19f314bd3e23e270f09144c9f2c4d70b94b9ae899628d6599ea5)))))))))))
(br 100
(br 127
(k 7 22 0xcb0d751a2c9923e8da6d2b0608d645a4e78a8c9747c9981a367bc5c95aac33e53132368f93295a2667bec42d4395a2e7ba330f13e4593287a2667b4c65a3e4f9328782550d368990f48d0344ccf11625699570d1ae8b946859564f94332c81a2e659c652e312e4d9327d893a468fa2671c35032650f69996a91f68f92e8d932899c67b8a30868b33c87a3e4b9c689b061abf)
(br 123
(k 7 16 0x22e7319e6bbec7d94395a068d9324bde220d032352b2249949c978bc2c8d88f34e53132528c94a8daac95a2e33c9746d178cc3c9893545c9f8c9ae5b4992cc9746e1645c8b8791b4a49943e2655afc4b97e91a3681a1e8b8d74cd1317e89a3681c2d1794aa434e06899ae52956e3)
(br 129
(k 7 15 0x252d711934c996792f4f936731a6ab1ae6793e34e330f19e8d9324d96678c4c67b04b39a6e31825592e8d9325993633d3e899470d073679e21e2778793627d0f6b982718d73c4e386c2c2cc65d2ca345c9b3edaea9)
(br 84
(k 5 9 0x2464bc2cfb2da47ca32363fbee1a1bc4b9ee1610491b8e26bf0cb47d7e4d92e4c616899a70f)
(br 133
(k 7 18 0x11b4ac38e824f86bca6668d91b479328f92e7da331725651aac7dc4cf109947da6719256b99e788cf8bc3c659824699e479328f92e8da32898f146cab46566bf09734e668d93246d367885f38cf12fccb4f8e31ecd326d468989927c9b3ed570d)
(br 134
(k 7 23 0x9facb5c8345c874ac894a45fa2c458f64496faca6444a348da3d232acb325e468e64791644b4c9b33c7d996919568f92e699824db8c7199f1322e49956a299632d2734cab48cb326d457da26f10cb719f68f85592e91b5d1f9d9a624cc147c972ad3e8c88b2352347c971f660b8c992ad364ec9f25d198b84bb8d3b34e270f)
(k 7 16 0x47e6a2fc9f48c992ee22d9695c6e2e899a667bec49a369790e4c94a479363f8890ec931fcc1265a634c91a62d733cc1958224cf49e4a8cbec978b92f45cbf17f233051f26ccb71a270f17e59a468da3e4c51f46d178790f899a6f1)))))))
(br 113
(br 127
(k 6 11 0x4bb4c34d72ab28cfb22e7eb5c4bcab909fabf22e3693a81b54659465f8cb44d0f28d03908cb869562fd43294d57d8fd45dae8d)
(br 89
(k 5 14 0x10d08d93e51952f192a3e4ba1b1713eb49faf72ac6993e519274a682559ab0b10b28d03a09a6c1)
(br 96
(k 5 10 0x3ecfd10f44d1f28cd3226427e8d732cfd42e0741)
(k 7 17 0x90a5c4d4cb34d7efd04ba3d7e4e997131fa89a8c09347e8289c849f3c446c9fbee43175f8fd1e2499634365c3c43d96a51e2918f144e36909268f89345d1f8793225c994f9a627c91c84932751b2c44ba6ca334d970d1174957e4f93a519258994a163525e2bf8690f6ac2c95890c8e1e8584fc3d1f2649b2750b28cd386aac949fa43d970321e48e2e5588d2c4f125c992ae1a43616d7))))
(br 120
(br 89
(k 6 19 0x27e939228f9ee4f95251a4289848c5d1328ca98d92546e3269956fb2528c9570b117465137dc34d7252cb)
(k 7 17 0xa93ec9342ca346cfd27425e54a5e427ebfd0d20642d1b2a5192748c952fb28d137f8970aa6aa7c559aa994644f93a9b13a7dc2d138796b3f50325e9192e8d89f4ca270f42e1a58b2c25e2e22f317f9177e8499a64bbeca33fe2625d621fe8ba4ca98787dcc5132c59625e8ba625192e5491727d32fb44c90ac61a1a649a3efb3dd1b2e448a1b1928c7ba7c989530f3547eb2cff85956bf))
(br 95
(br 127
(k 7 17 0x659171933c8d9ef1722ea0bf423d4665c4c3d91a8d99e8ca262651365c3c8b87b45ccb265193549f46c342661e8d93eb1132589966aa330b07b25d46658d785aa445a828c88b8791989a16ab1ca908e535d214988d8f92e4c9aa678973551b2662e25cd32361a46cd545e2646ccb44d175186d44ccf264a35591985952fb)
(br 123
(k 7 19 0x12327c9123c9334c9a916489b4cf25d1f3043692e67a3e4cc5c469a6fd030ca4fd4683064afb2ad1b8c9a71335c464cf264d535d26484d769846c849f265570f11b0b0ab9aea343cd346aa40aeab24d1f304d327c9728ccf19e7d9466992f1314725d1e55c2c899637da464ba428fc5e32549aeb3)
(br 126
(k 7 18 0xc1494cf2451f11b1b12727d1b45d1b0d1a6991412e66a72a46488235f71749a3e4b88d8d9330f0f6434e57dc4c67a3e4ba1ab112e8d93e519963d9328b88fa0c2c46aa42521539682b309f47ca3265f685966ab)
(br 85
(k 4 10 0x1ce4e6b931879321cd3e5199efb21f0b)
(br 84
(k 4 8 0x69a2e21ad335d17858fb89a1e8d)
(br 133
(k 5 12 0x33c9347d1b09746ca3354993da347dc5cb311a99c4c4699ed719e6ba370f)
(br 89
(k 5 13 0x2364fd2747e4646d0d9094649c648da428fc5c8ba428f9464ba1a69c4c9933cd7)
(br 135
(k 7 13 0xfb34d31093235f66bc845c9268f9a69f46c9908b3048d5ca36489aa8f8cf244d569c642e445a3c9924449c84d746cc17dc5c698d323d2748451ccf35e6a937d8cb8d93208ba1922fb8b810e72a43194292e6abec994fc3490a4e46a1a479224c8c18da3e6a9a713)
(k 7 16 0x519a61cc8d48d1b127219399e0c294cbd272448f2c52e3063e6a9832451f46c93a3648a3e6d2866a92247a3e58a5c9933e2e304d522cd333c46a866bc8451e4e930755a48d21e4e909626aa7c49a4265c6c9945c27cf6608d749a2ea3868d333c69c84a324d1f46c993544851a60c3626fb)))))))))
(br 126
(br 89
(k 4 7 0x6798272beca935c6b95741)
(k 7 21 0xfb8b837972698cb3f9474546b3c11ab92151f34d3e47d2e8d93233cd32e51b26536505258b89f4ea2627d1f25d1b26472c4c9d295570f252a289f34e82ff1f6196ff45c34cb132d9e72bed1328ca4c3d1b0d12944e2e7291af72a423616819524e88d29452a449740c9d45e1e2668b9524a51728ca9ba9568d8688699e55a35fed712349491c5c7f9064b9367dc3d132c682c1))
(br 89
(k 6 14 0x10d46c991f61226590e8ba1a51c0ce58cb3c27682d71328ba330b2a40a61d492a45f6275038b9cacf8c9aef7)
(br 107
(k 7 15 0x6791e45ca34e94b031366599e5053a8bc3c0971ca3da09bd964caac87a2e5190f47c9d45c8990858d0348e430f28d176588da2e589f694956cb46bfc0af4b6587f9268ba0658b2d1b0d25672a2e9289298295a064f9626f26460bed172759614a3fb2d1b0b039a5d1aa9)
(br 96
(br 134
(k 5 13 0x4bd03879168b8a1a069f24c65a5c69a6d1b45ce57d8819fecf32e161754719)
(br 129
(k 6 12 0x499168db4ccf3dc22d2f1713e27d9624d9e32e2f0f0f749a3e1ef372c52e8d9367292f8bbec22cfb45ce58cc4c7f99ea32ea33ccb28e330b)
(k 7 18 0x4fa36d3099b3d1b3fc3dd254fa464b9654da3e25d728d91b52c863224c7fb2d1b8b91b72bec48d178c9fe50517395f713072c5d1f2564ba744bc4c9f679a67f8ff34e830b04d5a6ff23d3e121699caff23cb149a3e4b89f8d87dc65ee1fe58941909cafb4da2e24c8f48c913dc9747c3fa425ca6d1b45d3a634e545cff1fe275a741858d319669a6e270f)))
(br 123
(k 6 11 0x1694648ca74ff1271711a8c93a2352b42d366ac4c8c93a89c3c85ad225ccf28cff8c93a464a347d0b2a49d898a987b4ce521e42d3e4ca4a12e4e9fe4cd0c9f4d95626d574a5aab1)
(br 84
(k 1 1 0xff)
(br 133
(k 7 10 0x1191caff19e69a7c7d9ff1307da36cb8ba8c95898a5e2e1968d957194e826ed652b2ccf4fc3c468cb46e324d8cb8b8cf46c991971726d4a4f8679727fa364d93acb51c0c1a69d28c9f679fe196ff45ca8c4ca33551b0d)
(br 134
(k 7 17 0x9d264ac89fa5e9d8c91a479366a89da5da64cbed170cb60df690a0632d1f0fe9945cd53951aff1f64c9368b9ca1fe8d9ca6a9328b98d9669a7c7d9aa1a6a4bfd1b130cf34d96a311a2753f5c89d27c8ca2e26cd54f98d960f6cb698698cb46e926aa36270f)
(br 127
(k 7 13 0x69a5ccb19667a6c4ad332659e65c3c65c5c33d178ca7425f192349326c98a64b1295969f1966793232ccf4e8cf47d2332c9946df632e2e72c4c7288ba068913acf26d96a30cf8c9ca8d93232ce534d3a5184c93658a06cb4f919394b1264cb27e1e32c9d33c9928cfb39626ab)
(br 135
(k 7 15 0x23432df669a3e42a7c122a565a5d1b1169919e042cb4ba371908d495728d89f8ca6c7d9268d9325882445539932fb3959f170cba08698de9f25c69c7e328d8fb12ecb46e2e1217db3ccb4da744f8fb4ba364c8cf1a68dcee323ed363ec9ab2d1b34d3aab20690935264909330334d9f13)
(k 6 15 0x236fb264b1196394c224d1f8b91f09765c5c99919a619652957212422363e498b1244cb48c9f4846f4e9330327e94a3e4ca431327e20c93266071711a8ca4a47b4df6cf)))))))))))))))))
(br 85
(br 121
(k 7 19 0x42cd329e4fb2c27cde859a665c9c3f53327c8ca427e9433962a396264fb0d2e638c72e54224acb32465a5d4a0cb325865298e9754c3c4589b44d92638c7508d351bfca09fe3f63631e16d70cb27d0b2a503638c732c9f44cff878c73fdaeb12267ea2a5496272a1665a4a298fd6b972b310b32dae72889a5cff294c909f44d2e64b0e1e30ccb588a96a966fb1922a4c911a8f9f721879ae85966e3)
(br 113
(k 7 14 0x4ac6593eff12e4fc3d0b40c85bec265967d8ff42cf126525879eec921681996b1172b321e86966859fe7bb5c8c9ae919233ee4222ca327cc935e1a859e23dd66bf2323dcd73266665850d34c92566a9324e992659af238783f52f0f7d84b93e5252191c3e1a85966c3)
(br 95
(br 125
(k 7 17 0x46a7c51a26679870d2e4d713248a4222cc9869364849f5ca2619673618f73c4cb35e770f0cf879466b8d509c3d9e31b434d726c50a44a332cb94fbf50b0da589429897278aa491a1a8c9364fa2665a1ee51164fa4e499324d8fd89a3285a1a679866aacc24d1f26ccb324f144e36ff)
(k 7 19 0xc71134849347d193249b2e4f187bdc6399286a3231d368a92530d3e899e251a1e5cc2c6394644ca342cc7284b97b8509b4c992aa47ba1e63992146f78db94cb13252c29a9f23266912849326d1927d0f454f144cb942ccb8dbfc32e3617c35cf736a14b932d5208b67bfca135cd5868a33551b44ccb4358e435132627fc3ccf32dca2168993ef73c4cf35566fd))
(br 97
(br 125
(k 6 13 0x32c6abdcd70d7465033992e1aecb46c9b4e9927bc3c7b92eb321e86c2c4b9ae5a61e85966a90659ce3686a06518b926d1b264a135cf787a1643d0b2cca340d52fd)
(br 123
(k 5 13 0x394355068cc4c6ac2cd3324a335c4c9aa64c3c67acc6a84c9ab0f5497259bf426552b1)
(k 7 15 0x2e5230598f8d5638679214bb2d23878c754947030a134c4b9899e9093a4b98e33c8a9e646d71aa4e9a68a8834951b3249d50a265c9464c4639cacf34cd720663a845c997153261e24a4d98e4eb5d2944ca32e5530b23e6b972b324a6b867a4a8aa422d92e50b5d0344e1e63ac46ba3e09727d970334cc726267a1672b5c91a165ca861e1af0f548659cb0358966fd)))
(br 125
(k 7 16 0xf1394d52168c91e91a4252946971164d92e898cb12e65a42499368ccd61e4d53e85b3c87a324d946549ee6ba26122d748d1926d13284a933e1a4361672b243dd2532d9e6b90d2749b3dd3b87a2617248936899327bb3ca17e867cae16549cab109f2e4cb2647ea0664bdd0d67acc28d9658992858a3869caff)
(br 123
(k 7 12 0x11b1af0f137132264d9af0b14a4d9294ea2667bf43f64aa940c216d78db2495a068c9fe7894624281b549f3fcfd3c59e72ae426d253fcc73f49f40d9e3f4f15c952b108b13a4f9626bbf4f16799263a06b3)
(br 127
(k 6 13 0x1424ba2a5199678d045099e8b22a265964d8c740d3e899ca46d422651b878d385a1ac904fa164db2ca13968233d16b90c76588b265fa2650d3962a4f8cb31e26508fd4549f18f132861e32d72b1)
(br 92
(k 4 8 0x2ccd3233030774550b27d9e819530f)
(br 88
(k 7 17 0x1324e966265135093ecf2a425d15a0b1ce519647a3e4ba1a4e932d70cb23f2325d9e8d8c76b9328c93622d3a40cc726e2a31ccf4fa265487ec951924d1f25d1b22c992069b3951519e9f8784d9668693ecf44de30b)
(k 7 21 0xcb34c2661b0b21a50b5c8699e5489949486c6d1f25c9b6ba0689a170f092a364d9264bb54a332cc9858cb08d3951b496b29093e8f936d333d1544cc98788b3c4cb86846e1ed728d25548a527d0b25285946cb50606c71166598e5488fb3e161964993667a64c76bacc26e1e7884bc3c9f284f1494274e58592e8d9e28b28dae6795227d0b32cf181a1a33ccb47d66fd))))))))))
(br 84
(br 95
(br 114
(k 7 18 0x18642a4a519ae489964b8655c93633e978b88d50bec4b8d34ed3634d428ba2b0f32449e5e11ad335c9191892cc51b8f9464b9921ed9617c972451f8b86492f5926cb18aa2621e1e5cc1c46962649f6ff131215259191e8f9fe48a264ba1e25e2e5c94264a0ef7)
(br 123
(k 6 14 0x1250c3484a191c1c30d218dc5cd71214d58646c978b9930f0b1aebc4c7236509368ba26879e30b135a39228f92e4d54263a2e71a2626e63cc50787bf47e986519e2b916228d1f43cb144cb98d9a6ff)
(br 125
(br 127
(k 4 9 0x38c90a1e65a168b962899c699)
(br 131
(k 6 15 0xf72f48ccb4851f25c65c6cd323e51996c30c960c9123d23484fe8f92e65c5c23d1f3c4973f9a6a12e497c3c93a4a47a468ba3e4b9ae4d996619730b)
(k 7 18 0x939667196247c6c9192297a141b50a28c7f47d33170c348c9b3c49745e8f1318651a6a35ca1244b13c48f86a2e1ee3e4b93626ca189966fd12e61946909e269b2c38c4ba367b978976188f9a73125d364c49732e2e1d4d350c3c3d88b4b8ea51ae4598d393a3e4b9464da2e659865c931879af0b)))
(br 127
(k 6 17 0x6591e78d3d0d25c7ec1c9aa1aa39927ea648da0f1508d1b5971728eb1064c550745e8f13284b91964ba364ca2a8b9ae50c3c899928b972234c9454a187b8c719726598f0b)
(br 126
(k 6 13 0xc70d7859238fa2a61b8c61a2e489e26b98f070ea48a3683a2b130f1454c728dc6a12e43da168aa4648a3e173234b9356b9238389291e8a922e331c9b899430f1aeb3)
(br 131
(k 7 17 0x1a6851972508723ca36b99690a3e9908797c5464b1c65c5c326668d8d74bcb19fa4248e3e4b8978b966c31971310d6998ea12e46b9a69fa428f92e4ee2a509e28998f0f24651c9131c9728da634d1725cc765a26789730b)
(k 7 16 0x10a599e246ccb1166b9fd32324d7484d325e2a5094622cc728ca125c4b9434789b8c48cd325cf61928710d719a69932d2125d86324973c5362451f14d46b4c972c4d78a821c553692ee38b915484f125cc734e2650c3c11e90942d387946b90f6459253c51e1672f4949fc8d1f4c9368b946326262968b34c8528d8631c7b30cd3658974fd1726cf187841d350d3c5730b)))))))
(br 114
(k 6 16 0xcb12ed70a54bae40d391c0d0b47c10a5cfd264266f70f1328f9fb172cdaec30caff1664bac446cb335d2f1670b45c3291a4ba265c9468bc8d0f32586f7)
(br 123
(br 100
(k 6 13 0xa13ec933c49727f3d06325e9b0345ca342c4b9e250c3cff08f1f66bacca183a2e216267f94a78a1729)
(br 89
(k 5 10 0x6993a509c66bb1cc31325c94678bec5c94678c2c619aefd)
(k 7 18 0x9728c40d1e6a9422e54645cf13549b44c9d3fcb18590b40d213551f46d13274b12860e24ce33548b9ab0f2c5fac722e638c7264ea234c746e726b931494974849347cd335c9944c7198f1787921214c70ca9b35c99247138390f4d4c710763c6d1735d4226c9935d172e546484932c49728e6b962758190f07e4ca1e83cfc7dc5cb135d0328e16c3)))
(br 100
(br 127
(k 3 6 0xfb3345cf144d0d)
(br 131
(k 7 16 0x24cf340ca323c9723e7892651a36c70b34bcf3639234b932c30c348d1f6b9e64ba071727a798b33c58e25ccb26c9961c551311e4ba2e519ae89a8459bec7991b3ed870f42c23687966c76186d26d0b23d330d)
(k 7 18 0x1f4454d3a6a6e9494291936499464bb0c53e9a4ce2a8f9c68b93678b1d131c61bcd74992e4da06196d725d1f34c9912e9b44d870f08563a4a2c331369e246c2c6189347c49a46859b49b28c459268f946b34cc349893665a16369e6fb)))
(br 97
(br 125
(k 5 12 0x28c909fa65a4c9b38c4299683c3ca12750b2c44361e5190735ca338d0b9c9fa5996297)
(br 89
(k 2 2 0xa697)
(br 129
(k 6 13 0x25c9d093638656b932d31ae4b87b4dd2324e2a8ba851332c4bac4fd1a66a92e4c9e68b8d32c53a0f64ca362a8987b50c3c6aa467e8b931cd33561e509470b)
(k 7 16 0x1a7133f4cb1232c52e4c8c711a4bdedae25c997989746ccb8b8978983da2e4ca362a4bcf313290a2ad7355a61c69735d430f1234b9ae2e4d725d2126d46235328b89735d0d4e8f389996589fa28e6f12e89c8c3552ef318ea187c1c35d0a4c9368b8d54ea2611af3519967e885264cb12e6593a8dc5c7190aa1878c732d630b))))
(br 125
(k 5 7 0x12e355fe51a1ed31ae7e88592783946975c966cb)
(br 121
(k 7 19 0x1172751319671bfca308f4692e51903698b9494e345ca1485030e33551a50a3c9711e48a426ac6c90a069d3fd1387b1c91ac424a81b4c57666819c632cd58b93b0f639630b12e819968994629a3ea4a509fe9093a489aa495964ba06d3639621314953b49b1c9747d132649b2761f07196b3)
(br 126
(k 6 12 0x42e7ef124a7fa2e83c3c859fe8b93a83c4cb128cd512e639c651a463fd0345c32a7478a2b1341e1e25cc728e1acb22e9f9173fce34fd1b275078794251b5c719aa81a2e85a46b3)
(br 127
(k 6 12 0x9b28cf132c1466a9434b99885788cb3549726c9d2851587b1c1eca565ac4659aee31326a8cb5c8f1354d744d0d2c58f0b)
(br 131
(k 7 17 0x126c7106639ae58a5c92acc99162929329b2471719663a7421499659a71508f2c67a4ec4c63a8463972a323e4b9364ca264e92f8a9430f1e2a79322e4c7264b34da2e4e89746d4f2649d8794251c34659252cd268f8b948d2e4fd4f494b33c62a4c9368b93a29a8d52a2631cd745d13509470b)
(k 7 17 0x8d7892f69b1c32e07131330cb25197154851347c972751740cd51c6a163c3c8793a2144ba2b0f3558eb11320fa6ab4cf12c4b96383eb1c973c4991329b1e3172744cc54a187c34494f120671a8513172a32c44d92e5096292a2e4ec3d8e23cb312587a464d8c74ba1a4ca2e4eb2daf0b)))))))))))
(br 113
(br 97
(br 123
(k 5 14 0x465829d27cfd2fc1ecc12751f25e1e6b9727e936b11fa8b98ea13247e93e639aeb3)
(br 125
(k 5 10 0xfd3543fa7c7991e859fa43c973cd0b285aeb1324b323624297464c98790f43616bf)
(k 7 18 0x11919627d363cd233549f8fc3c31e1e8c9964fc54bf18e45c46a36c70fd4597e978793265936484976bac489825ea27989f9c9aefd87a2aa12de8a8ea4f88d3f4a121e95a9294a2e60a428fc8d192369d26ccb58c342349d44c929268dbf58e4f9aa46c992849b44ccb5891927d132c50d5fc2c8db249189927f231ab19274a13f61a798c131ca13ccc935616b3)))
(br 121
(k 6 17 0x43982ff21e9f1729d12e8982348f4b8c1899fa8dac44ba162c521a1ae61ec735c24ca527c9d3f48c9aeb163a8444e326ba8c7f93e89a1658936d50a38cb248b9fa64bec46e32589fa7d9aab3)
(br 101
(k 7 15 0x31cbf3548ba86819aa9f1172753e609ac17260c5cd5858c9818c92750335626a31fa87a2e6a90fa18d608d973253f5a6465138790f40d1b25e2a4da2ec760a942324bb2582819ab0d1724797e2e49d3f53e24c64a3cbf42e262e4bf878c94561aff1198b9234650d266164d8b4a3286afe264e9fe8188ba4248afc4f98e499eca526c7e8ca236330b27513116b9879e2b1)
(br 95
(br 127
(k 6 14 0x14d276868d58c926b128460a3245943153f49f25ea39fb1312324c9993a424f9218ca2efb28e7e98269ae4ad9424fa328ba2a48d218998264c3d0b)
(br 89
(k 7 17 0x12322f1934cd52329f3c4649464f92291a5290a3e4b96f27727484d325cf1868699aa4ba3f2748493284f11aaa38cbec9193e6a98e78bf42de4fa3ca34849734ca18c9fa639aef7127a092534c8aa664649e3e4992e8b91b8c9f6509e2505fa264f145d3e1e2c9519ab0b)
(br 125
(k 7 15 0x24f0d3dc4bc5c24e64c34d79ac3c8dc6446a3e459265093e78a1e7e8974849122ef124cc127e1a2469491b0d484932849f3c486a424f9e2978cac4192499aa7b25c9f4843da2e50a661a58c7b48497356327e9e2a31aa69946789fa60ae4939e214658c9cd327d1935e1b0b)
(k 7 18 0x117264f75088b24cb93c4a1a3c4c46c973c51363bf497a428b9175085c9ed3e609930f236a391a5bd1f8788da528f9ab19236464c88d25e4235d26899fa4f8977889f2469124c4fc55133249923664c6427d1f3251934e6a8ac3d422c68c9ae789ab2f22a4b9ab1744d470d0d331e1a8ba1e8c93e8983e9fa469e27b2849745c789430d12e9f23250c4d6225e86b249f44cd551917305730b))))
(br 127
(k 5 8 0x44c4bc84fd1924b9467da16a5232609464ea06b908b93a7ba8c86ac582d7)
(br 89
(k 7 18 0x2826092e64a325c91946cf12651f2e62e4ec0c21e3e4b932324992e51981c5440d929f132a109f7e8c92760650a8c2648b8fec125cb928c9b274a13f5eefb12725d9249a4250a064e9367e9e20d36492ec1275ae4f9f70d126116d325d1e4adfa789364e8304c9a0a46d325d17275ae3253e13e819fb2f869421924e972c7519f70b1ae3f51935d8e5cac4d5)
(br 100
(k 5 10 0x89b1c9ec542451b44d8f1945c9918e89bdcfb081c649786a266b9ee4da16a3)
(br 106
(k 3 5 0x2949727c60a8d0f)
(br 88
(k 6 11 0x10327f214351b45ca511b8c972788c146cb92861e21e8d9ec97305fa3f51b4e897284f1274c1858c125d1f2e51b2850b89885c651346c9f3f4f12861ac7)
(k 7 16 0x11b47d0b3ec07f4ad1f4be168da2648b4d8f25087a068da26d325d1f26d8f1906563a5631c9749e1e256c78c8971951e9192231d13499238fa364cc55171fa3f5a645c938ca1a40d362461634d3a89a8c7886d3f6062851f25c9f878a3495033c517859213f5034e90345cc128e2a24d0b47c97294f140d1728e2644d1f25d031f67e9e2f709363a070f09c8f72f40d8f1512f0b28da6b9))))))))))
(br 121
(br 107
(k 7 19 0xc722c9124dfa7d87d22c91262c947c9926cfb85a2e838fd3ec4c5f67e98f1741c34d03a0a7546c112f49c912969a98a4a4b9460fb0352d0b94a364c93642d9641d3d5dccb46c9d919fab322a3d93e8ba0e3249941c9d51bfc3fd826188d8d88325d3a919428a96624d8eb1)
(br 100
(k 6 14 0x42d03394d322e8d9462325092e464da51d761689acc24b4d11523e56c32649b42d662cca1519970743cfb136ff)
(br 89
(k 5 9 0x1191174b94a6194251a470722e658d540cb14b90342ce55084ecd47b5190b3954ac7)
(br 88
(k 7 16 0xfd27d1b2744ea368a93f190e524e6e43d1b8c90f45e0e116067f88d2749745c8abf4e589a84c1045a4e7fa42819aa83b1e1e3fd2308b41c3cb92649b468ff7d8c12953e304d5898c73550785b2c285218c8fb45513839fa7282fa8503050d0c969713a509364cc1e1e60996c3)
(br 97
(k 7 14 0x518d5838c78c90304a4ad039bc1d175086091a8ac6507899fa6582bc1d1332df63f51950c6098e8d9368ca7c4b98e1a46f4da743948d3f5371312e92a0647b5463a328aa268f93a7ea06a134ca69824ec1e1eb9)
(br 96
(k 7 16 0x1031f6276427ea2a72bfc4ea3e8da2b1718f13206d510346c9f3ec99699ca32d8e31e2e31d178a8c789a9463a064da8c729fa8ba2a6a8999f69b08abf53ecb31d1744cd552c3c8a9fa899aa13e499328c9a70f2328bb1d13528c751c2c98a2a13a81a5d0b6998e2761f07)
(br 133
(k 6 15 0x24ac723d1b47cd508d3f51b639aaa126c50c5c83a364d8c749a7463a0e72845ce547b1d428d9371509d3f47b4788ca0e972749b65a7c63c4c509a64693b0309f639aaa3)
(br 135
(k 7 17 0x8b41d2548cfb24d1b47c2351b3fd8ea126cd508b50c5c4da0e7d9269d28647a4650a3e4d9cb152368b9fe0f28b9648f4849391a90a2e9724c9d24ed541c9b65a7c52a424e8fb26c9d41d966ac4c7f93e8393a639a703)
(k 7 14 0xcb46c8cb1c23d0369a468f9cb070852067ea5dfe9b18e7ea0649a7432dfe91a0e8da3e8b8851fa429ca49a3e4ba36ff4dc5481a368f936729077da7c63a467dc4c27ce53fc276327ec4c4592e8b93f0740d8ea11428a893355a6a3)))))))))
(br 100
(br 97
(k 7 15 0xc732d172cc4da724f44fadea5c35191669b44e36fb0d724d1986a2e728c131c9b22e63d2d1328424d0d63a32899424b3ece559c0c4592e89a1b0f10342ce525d1928a995991335d0b5fa1ef711b2fd663054644c8d434b36588ba8df60967da2e89ace0642d297ba1f071ee435364ca16d3)
(br 123
(k 7 16 0xa546d1f2449325c7db3d0f14ac742ca68fb44cd731e368393267a167892342cd731d0750afc8b8aea32c72649739606899427899e2273d519ae17e8c98e0fb2063272b04d73e9e35d8594d0a69ecfa85ca60eb3)
(br 127
(k 7 13 0x11743ce50994d99e4f9f672d342e937194551341c6b9a69398e4b9f6728d725cc71ae251964b98f431f71709b33c9712b4ce544e1aa301ee66fb25c8d92e8ca6717266e521a8ca4ecf266c70cf32cc725d1986c2c65a328b9f7133c546bf)
(br 129
(k 7 19 0x8d86d879cb4d197194551341ccf12748c9b25c22d43659364bcc51942d1331e1aa309693a3e489264f894b2c932959e8ba324da2645c7d25d154349b4658e252cb24ca57294247c24729a09f49926d172851383897304c711663c354641d1b44cc745ca378894c352347d1324493464609a645e5e51a7df6b3)
(br 131
(br 89
(br 125
(k 5 12 0x25e85c9d1b24e60a17230e646cc1a5a44509ca932371f1268f9424ca171732c97a3651b4ccf)
(k 7 21 0xd3394f6479832548c9598291c7c92a4c972fc24d1f9298f1b1825fa64608d324c97534fa9b11b9ec5c534e54be4e4b97e4da7c5fa36479ae4892e32c912fcd719f173c472a366097e6b932789767aa3067a8c973049124ce546cbf45e7b131464c8a32667aa142c3d9322652324d0b3c5966793653c9726ce563865a166399f1751942305a70d))
(k 7 21 0x1f68992f69cf4295969393647922899ca4c4ba698d31f69b32c698ab9a679659373186a8c7da2625c6b9f6949ca2ea464992e35c8f3ed1b173c435cfb8b91597a524d8fb32e46478fb32d2945522305267892f0d22a498d7214f124e2e9904c9ae7b23df64ba8492922cf0cf48c47a4cf125d1b86c2c8ba464d9971331d46bf))
(br 133
(k 7 15 0x939ca8c91936a2b5d28c0d724ce5929f727284f11f6789426daeacc6387da2a78d756651996bf19e32ce57d89ba4627ebf48cb38c98e4d9a6cf091a3259cbc9b5f9a6fb246699f61c653135185f91e899ca639f6a334d1b509314a49b31d1725c9347c9f33daf0d)
(k 7 20 0x14665a4e8f92f495231b4cb19649546c147c32e368facc5fc662e0af3d2349332d232649b47e266992b67bec34c973ece5a697f0f0b328d1334df687bc408b48d82509326599eb309dc9d174a48b22f192348f48c9991e919e29111691b2d7ea325e51a6c4599f1334cc691647a46a593645d2926c9323d7ed77da1f0d)))))))
(br 97
(br 95
(br 89
(k 4 9 0x2646ba428a99e7bd1c9f19f1311e8a9aee5)
(br 131
(k 6 12 0x27c6792e419aeb1284919724da8d1326e69a2f0b2428b93251a1667996fb0589430d91c3c4fa1ef7)
(br 133
(k 5 13 0x51cd744ca31f64ba3e8c99622cfb25d1f43519508974f9252651b465ee3ee2651d136a94717)
(k 7 14 0x91851b949f35e3669829a368cd1e26f71aa4c45891e4f9aee57e89f19e7f1fa90a5d1935e2e3f519264d7285460fd58a32e58989786558936e5097509324da7c8db5e1afb1fa4f92124d1f25c4849b2e4f71b2626792e9092717465155884b972fd0e6239f70d12e4c9314951b48c937bc5c8d9a67bc65134541b51533d0ad750c3c58946cb))))
(br 123
(br 89
(k 6 15 0x1031cb2124d8267932fb46448ce5609328bc4ca10fd1fa9d46d0360c2cb7926679628da4707286499438fa2e8d9fab931cd7)
(k 7 15 0x8d93667b5cd51828d9266798e8c875518a310f1b28f1733d3a0c14ec653e18e8327d0b8388528d4225e43c2d1b47c33e4b172732341cc734dfa274fd45c47cfd34cc74ea14d52851387ae431e0e4ca3640ce526446c6cfd465364dc4ba3e6399f1740d195090331cfd3ed1744d07858fd40d72b1))
(br 89
(k 6 18 0x6ab5e4ca8efb45445c9593e7f7db3c12f1d67e9704f99691926754360627e364da744fb3df70720625df6a1107919f70b394419cac712ed7)
(br 88
(br 133
(k 6 16 0x32c6bc6c639428dc0c9b24660a328d93665a7446d19478d7499824b9364ca2e83c55133f46b972e51064ba364c936728972645ca6e2a264fd4651b275430f2567290f44ce535d2efb)
(br 125
(k 7 18 0x871829347c839729708d21d216bc6c8b843b5e3690a3e7ea1a9d46441d256b99e499724ca329b04c9948d496364ba42e521a81a424699e4ba36484fd47d0d4ea324da0f0f09767c4c8d84b8fb0346c6f4bd172352524d238399e8991f24d0733e1e4ca32a1)
(k 7 15 0x237233048384e89b0745ccf91a32659830323283c4c32ca125cc126c992e60683c5440d9efd1aee52668fa468aa1a6391a48d2e8d8fd565172468ba36061ae971fa89c8e0e2072f48c932469d25d1b45d193f5430f)))
(br 92
(br 125
(k 7 15 0x7f23d031218ba5c9aa4a90c7c8bc6c6099646a371912f879ca9b2427ea3e47d0d4be1e13e60a5d1f46e2e9d19e8d9ca25e949fa8ba464da1a8fb3d3b131174352e69a266ac2c4e90d2352324d256793ea112e86a8caca42679aa9789f46d360f32123d232df1f32d0d46d3a40d2346c9f509462566acfccb859253f4cb3561f07)
(k 7 15 0x86a749f0ea4f93aa128ce511b1d4c140c419facf4e93e06d6399e8f508e527ccb519033f5ab0b0fd4348b484accbd8e72897a32c7818cf24d1b8593f484e54352f23ecf226479ca86c0c24cfdb6c2d174e86599f034f9aa206c733d430f0fd25ec725da623d2310a8fb3c3aa2f0325d4217434cf6609d53a13d4992e21a8f9ba862a4f89f518976589b25cd532d0d13a86a847e93a89a4a509aa4bc8e1f07))
(k 5 10 0x11748c9d16d25cd3435aefb1f713139919f669c2c4b9964da2a67a1a89c1cd5))))))
(br 95
(br 123
(br 92
(k 6 13 0x28451c4c7288d22d1f8b92147e368989f519aafb34c4da2e4f9827ec3c83894bf62f0b23683a16589fef1)
(br 89
(k 7 16 0x98a428ca4669bed1325cc739445ccf48c972652124ce57d8fd899e2b11fa519ca8c98ea135c6b9a64c54949ccf4849726513284d39198263c1c8d9ae63a2e4b8505266993e83d1cfb9291b31cd38c87d3f56231d4224b5d899470b)
(k 7 16 0x3f4d36099e9f09f22c9347d133c5f663ac4899177d946a10c751962d706aa4ccf26cf135df66389146c9f1fe6798e89b4d430f0f1989466087e91a479e27b28562898609429328c589424ba3678a7d138bc2c4f98258a3e4da26879e290c1c8d9364ba266382348b35d268391b22d139193e9092e4a63efb31d6211e8ca266ba2c9147c9728c9f5099ee5)))
(br 125
(br 89
(k 7 17 0x11b3943f91b49a42789a72733c9902bc353e4991b4952333d2124d6250c6467a36fd08b25d1e90926245194858227d428f93267c5c3fa8c25d624992324cc125d173c68e5199f13045ac5ca4f9e215d22909268f8874b8e527cf113e912654210e49ac4a14851f2662e519a667c1c8699e8c93621a9293291a2e49a3e78c9e8f0b)
(br 107
(k 6 13 0xb111b48d3d9892e4f64307246489e23693e3fc916096267c5c5b4f22649f24d630d10727e2e4b9824d99efd1fe7891b3fcf12653645c9750c3c919a70b)
(br 131
(k 7 19 0x7291e789ecc124c9927c9747cd504997e364bc5ccf09b32dca4f92e8f9aa27d1f8b99e69ae44bd0d46d23245ca8ba3e4b9324fa844697b4f9222e6426592e4d93269a8c4d8729cd6249d426aa770f1826aa4e24d164ba3e4c99e27cc133cf15c90d45c9927cf15088f25c9f244f12971732c9b26546ff1e2a393e6999e1466acfccb33e2f0b)
(br 133
(k 5 9 0x9732c788a1a3a44509328c93658a7c5cc4ccf0b927ccb49a2627d132854717)
(br 126
(k 7 14 0x27c8d48cd51ca8ba4660a2c60a4a78a4d1f21e72a5c9921a679e28f92f1313e8da6c49a3e6a93e395232c4d54d89b899a6b924e4d61e8f92e8b8d324d1f46e26a113e46a4a47996499e24ba2645d324d9a6a3)
(br 135
(k 7 15 0x3048f484e532c1dd164f9ca7322e9091a7f9e29347c971fe78c6c49a3e7f99e9912e67c4c4ca6c909ca8fa364f8c12c4f14da2e69ae47284bc35aa8d84fc353208b234cf86b551b25d138c84992e8b27e2ea1)
(k 7 16 0x65c9cf133c9747c7899e4c93f0d17d22d2692a424c93e78a3f1b1e2679ca4cc4c6791724cff58d164bc64679aa789324fa6c589273fc9747e3249e36788e589a2e69ae427c9125ce586a261263aa3646a4667c34e547c9744e3222c9f8ba844fa42789265c5328d860a7ce546e324d8434974f92291a32c12e4998ba26a3)))))))
(br 127
(br 114
(k 5 10 0x14110e4fae47e8c727c9147c9744cfa0f71b25d1351a84b1)
(k 7 18 0x8d932c119667a443a87e9e26ab2d3eb90c1a393e919e26a99e4ca324dac426d631326a6794658a84a393e6789f2e4cf698cf306270d078a0d3b48cc127c3c6869346c78a65131164ca269b65832d169b27d7224c7d265430f12e46d416096267b5c5c962093589f596899ae508c735d1333ccb86c2c6590d3049f5c9ae508a0b04b944d46142519724fccccb858b144ca12e58f07))
(br 89
(k 7 23 0x6791748c972468fa1a63b4d8234daa4fa2646d3f25ccf4351731cd527d4233c9f31d470709122d0e78a0e5084bd071fc8330bf49924d2747d232448aa5c86932b12848fa824cc5ccf6b843582d333c9b45d3e1be266a9470b)
(br 107
(k 5 9 0x133171153c6b631c8f25d164cb4c49a2e4fa8c4a4fe4dac4cf)
(br 131
(k 7 19 0x90a2e4da26cb0c727cf14d89f3c596b91168fa36479264b98ea11a6126259164f9229192e5c9364cb2cd3608d35088f2e4c732c9746e26a30fd304f1355960ea9b27cd55c91f31d430f078a7d1711ba393eb10793f5828ba8c4548a9826aac6670f658b925cd5284c73c5a70d11744c1fe8e8999eb9659426985ca7d470b)
(k 6 14 0x22d27234fd3952332d1599c351f3549d9252e4c78da464fd23488279ee2627e3e67932a11464fa3e4b8a3304b947e321167892ea128e2a8989f2e61a13e65a32a344cb110258c359f0b)))))))
(br 107
(br 89
(k 7 18 0x12318e8f9a6f125ce546c58a64a345c9d0a593a3ecf27c919a6a112345c99789a70d046e46d3395823c47f275967ea2e48c9347cfd45d078a9173953e45ca52659e31d4248cc131d4632ccf31e1b0325e8fa363da066593e4349122d1f4949725ec76093a50897284cf91c2c6092e8d98e4f8cf31e0648e167e9caf7)
(br 88
(br 133
(k 5 10 0x20c9746cc145c9d48c83a848b9cafb2464f98f0d)
(k 7 16 0x11b33c91a42cb47c9724672a3e4ba370309365982ff24e1ce36909fe72a4678c5c8f92249953504f148d1f83a2e196c147e3672a7478c5446a3e4bb1c49a84484a54992e7299e4d9828b8cf45ccb394499f66f4853a13692a0eb199ccf3049192e48a428ba3e7299f038a8cf50c3c609426789b294971224c93e5287d419268d9cac17dbdc4992e8d93232d1f25ce54da2e32e2a46d072751531d176093f0d))
(br 81
(k 5 11 0x1070d33cc6c9b2423cbfd1713e9d1a64f9fb150fb1f68b902932649b3cc34659fe7bb1ccf)
(br 125
(k 5 7 0x13746c8d9264ba6cff0ae1fd3e499ff1719e8b9cb0b)
(br 133
(k 6 16 0x45907253fc4599e4bc3d2326411ed33fd8e9347c1ec9d90e1e9b46ce520692a5623ccf4961e918d7c3d3649a371545c4adfb070c29f)
(k 7 20 0x1264191695a4e9cb4d1f11f1b33c92a4e6792e919ca909274952133d268fa367bc3c919268790332d2e8d99f0745c8190692a5693865a5c8323d254ad2733d07878e591939488ff33e4220c7949a3e3fc834952b1cb0f1fe87c8c931fe81c7ccf4da368bc547f88f25cc29f))))))
(br 123
(br 89
(br 126
(k 5 12 0x11741c9322d2526d13264b121689a3e4b9424e93ed339467a56c7)
(br 133
(k 6 17 0x2b74748c9125d0e51a0ed32e4f11269d19e72a7c132d3ae93a789731320e7298e5ca8423d03959ca50a2e28e95912d324d1b45ca140ce563972a50f127503959ca63982b1)
(k 7 16 0x13a49972c146ccf3c4a33944c97227c992759e72bec919f62e499678cf518933949746c993c5034da2e4ec4c4c972a119e78972609267292e8d8c124ce525d1b4d92124cc14e8cf2e4c15193e24b2339626264a3394c72e5430729a4e9ca3c4a13958eb1)))
(br 88
(k 6 13 0x8b2164ba325ca6c4fc5c27d1ea5097295197dc3c4bc4c81bfc7d91afd242529ca7e93ec10a11730330526c7)
(br 92
(k 7 19 0x20641a5cc724b1946cf11233ed1f24da631e068ca3678a6c1f669c84c747e0e8da2e9d04e92ec1355f69f1aa59cfb24a4bb3cc724d1f4651b3c536236694ec4c67a4a8ca2e356264fa844e98e4fa8c60a367893646d5d4ea2e6a89d3553e495430f1394651a4e9464fa2628cc18191b4961e78c2c6391e6a92e8d88535536087699fe8fa2ec75097d4e863c2d3e19e87c962627d4660bf4419428b9fee5)
(k 6 13 0x27291a427f92126606d339491a424992e7f9cacf2068d9f672c643fda68d9f6679cb1342c959ca8193d909268f92e8da2685c1c4e5a68ca0e7da06a3))))
(br 125
(br 89
(br 114
(k 2 3 0x4fb2cb1)
(br 133
(k 5 14 0x12725c916999e4dc1d171a665a7467a8513093b4ccb27c9383a2e8c93689a948ba8cb1)
(k 7 21 0x8cd1c8c9194394740e2e45cf13f5964db3c33cc1699964fa4633c7d90926122cf3063e4ba361a6cf3049f24d1b4c84c92e8d982d34d87eb3e2e0e64fb3cd30d31cd9e60c7c9746c9b4ec1c1732947c99a3c4c34c4388722d1722e3da471927cb96a9330367a848ba8c4f88ba462463e909724c9fa89c0d9eb120e083459fb03679a619e4ba328d9a65d4e90734d8289845a264ea3278a2ecf509470d)))
(br 88
(k 7 15 0x27e8393e9b28422cf16ac6422d364b94a8cc3c45c5c5c8973f4b94d93e9d12b4d93e22d4a83c2c4bc4c3c50f2451f2950b4bbfc85a562950b45a4a919228f9aa4f9327eb0423d9e7fa3648d213551b4e8ff8ca2e27c4991e7b276cf87860a1a9f24cd546c78a75fa24e2623c9f5291785b2ce5)
(br 96
(k 7 16 0x4948f4bd2347c9343d0b0894ec5d073f43f59e8d93121f21658cf4d92112fa6c3e32858a3a16879328cb2e2e136cf42e26a51a6859fa8b936899aaa32565c932275176593946c9941da685bfc67a36a393a1fb4746c9d42d362762e4bc9d26e0689883a7d175c5470d13e8d84fcee1e27ca548c91484990a52bc0e2e28ca58590d8ca26e5)
(br 133
(k 5 8 0x95b3c42b2c659369f44c83a568b93ea51a66aa8c65936699ff0f)
(br 127
(k 5 8 0x484cb21ed319669b54699970d27ca321a87942e5)
(br 134
(k 6 14 0x65d1c3d9ca970fd679ca12f3327d0fa3a6c0f69348d9e33d6f4b9368ca3649d2346e2e4fa744a52b45c8f2352341d9ea119f1313ea3)
(k 7 15 0x4849313632d3e90c6491a3e8d8974f86aa9a7eb3d1b27ce54dc1c7287f4fc5c8c9fa4d92346d1f83847a4649b2e2e9d1268d9353559e8f890b2d2e33c9f47c909fa308656791e973c54a33d364849a9aa46a42659caa546e2e41d1f0d39a9cafd11e69c651b45d3b0f0fd48c49a468fa949b67c4c27c972759ea120ea3)))))))
(br 89
(br 114
(k 7 22 0x1ec9949d212749128ccb25d2b46d1326d0d12e52c8c115a091267a364c91e8ca4648a3ed35293653c934e9192e542465074f823da6a5264b926c83a7d0d12567a854660c2c4e9fa528b92952383c0cb1)
(br 131
(br 96
(k 4 9 0x869fa40886c2d1e4e94663b4cb1)
(br 134
(k 4 8 0xa39467e93ecf32ca7c8cd3)
(br 133
(k 6 16 0xd5534cb0b9a0a4665a947ebc49746c9926d1724e9fa8263a2e4da741416392e6abf49d48da64c9368b99f1327c4ad9e4fa842949926c9d27e72a3)
(k 7 19 0xcf29f231256798e9124a9312b7ea06909e26592b23e90cbc90a3f2332d4ad31629718f1b029f23699268b67a641a68dc958e4b9629b1e3170cf918cf9092633e3e8d8cf639369d1968d8679969397290cbda71519e4c93681a2e9f2824796263a2e31d3a3f4912759f131256792e8d9328b8cf31d1b4e8fd1e29d8993ea111567878a949746c994549d9c93e48cf140e26a3))))
(br 133
(k 7 17 0x95cfc92a9b2725c9146d1f2743049124cfa4ea2a5ca2f0312547d2332d4a4c8c74e93624ad532cb91169d47c9945c9b95b3c45d1f2649b67a7c25a4e4ba52789721153c4d5aed1cb94393a34d9f131a65c95d31d1749d252e48ba64a7a468f98e929724cce59e4f8cf89a8449cfd32cf11428ca0678972c79ca8ca38cf4fa2651c344c93a4d9964f89388e6397260cae06b1)
(k 7 19 0xf1093484f13f4cba09f432e8f1746c43a331526cb913f1f55d8ca2a464a3a2b4f919224a5267e833d3e3e3f57263878d1e2ecf117264b92759e9f2328da2a699365c87ea3e5cb4ccb67c4c1f58e4649f264fd8ba2a19cb933e26a112744cc73f59e5ca8c459a65c9268fa264e9fa639470d))))
(br 88
(br 114
(k 3 4 0x42c9f40cc7)
(br 133
(k 7 17 0x1f52546c993048ca4c48d1f95ae481a6c4ba364c9831719663a7467a3292982499724da0e8bc546791e8ca7c5c9fa8a982a3c4c49a8465936788b926cf18a84e9e2cb33d3e24cf150c3c0ef034989b31d9e4659624ccf32e1ea50c13559610745a6cc7678c745c9d19f194fa2624d430d)
(br 134
(k 6 10 0x1192468b899545fe8d18e235724dc0c918d5bec4c5c92e9f0cb44cb987bf449a8424c9f46e6613a8db2cc709b6598fa144e06f1)
(br 126
(k 6 17 0x2e467a064eb2c95a4b1312f23284c11364ec469e293a36ff48c4d52548e829114a5c91a83a4a9333c9b45c9d13e4ee0e4d99ec16589291acb33c9b274d5899430f)
(k 7 17 0x9f2193b6748d1718e4f92645cb98a9234c99e4dbfcc10ba9e24698f1946c9947863a0c429ab2b5c9364653e32c9b5284d98e4fa0ecb2e62b0308d983197fa0e2e62a32c9b45d15306571307d2e526a113623440cf652a36c726c46b3c4194a9f1e245a751719e4fa2e5cc54c1658cb33c67a6c46c54c1899430f)))))
(br 96
(br 131
(k 6 14 0x3f49d42c8f93a4f44b926cb2649b46c65a3713528913f546d31fa6a897a46489268f92e729326abf54b0f09d3f5a6ff09f3c9470d)
(br 134
(k 5 13 0x699fe7e8de45a6c9d2327ec54419a70b13b131a61ca8d972cb2649b275173561681a26a3)
(br 133
(k 7 16 0xea9d27c7e81949146d1e7fb1d2346596232974da2e3f48325d03454ff4653e26cb945e26a52321228c93a5cb2d1333cd569a8c6393a72a4a7ea2e8a9aa1fa4b91e48a464c92b49a3672a32cb24a4192e9188349a3e72a3624a65d36329b24b173554b0f)
(br 135
(k 7 18 0x4cd272071544d25264cf48c4c99e934851b25c8aa4a91a3717395190fd48e56929ca908fd8984f99ed321d213963e18f034b8993952147e361e49918e92a469592e8993267bf4e58a8929ff4d8ca6cd511692925395fa23c6f4ea2e6aa2a40d3eb9)
(k 6 14 0x232c733d1b2649b2324ea3e34d8e4f9cab9232a32427ea36919324d99e242753f5724851b518752e62a4cca32753e2744646333d4b478989f3942767272a6d2eff)))))
(br 133
(k 7 22 0x7291e8dca4a0c951f33d233c519126a11e28ca6c67c5ca091b45a2e65a742849b48cf1958cf8b9fe72c548c9ca50a7c3949b45ccf7e93a4949350c4c8bb5427dca8ba268a9426aa8c094ff47cf16399e4b9ca509366aa2e4e867b1ce545cf18a9331968f93a50b3d3f0f13653d174e8cb6793e45cf18989f44cd551c3445a2e4e8a131e2a4f946729a703)
(br 134
(k 6 11 0x23278ccc45a2e9d2069f1e24ec4c6993ea11a63c53ea31494651b4566645d3a45d034f88b899176a9430f)
(br 114
(k 6 13 0xfd91c1c1749d3f51346d0369bfc8cc5c478a536c548983da2da6a12329f0c76993e81a2e7fa2b0f)
(br 135
(k 7 16 0x24c49d0c8f48c65a5c47c651f45c8fc6cf118e7f8ff69a0649863c0e8640e3e3fccf4ba3646d1f8ca6c6988f81a7492a3291a2e8fa36d51fa8393a1971781a7c32d2e234fd47a466788f49a3e8d9e241d233c50324c31ccf2cd0d1f0cfa1a3e9746d194d843a2d074e9ab131168193ea1)
(br 81
(k 4 5 0x3c5190ea933548193a8c9aa9f)
(br 80
(k 3 4 0x8b106ff09745c0c9f)
(br 137
(k 6 12 0x23c9347c9090663a5d1b24a46c6432d336392e679438388b81a36576329b22e45ccb83a069d272818cf839268f9e21fb073c53715)
(k 7 14 0x24c9723d1f48c919aa67b2c4851703246789ab1b1e3171a67891f46cf134e071912e499aa8f897355961fe8b818ff40e3647ccb678aebfe329b1a68f92e32e0e24d1b81a749087ea368b8189749c8f8389740e3e8b9e2272ff1fe8192e8fc1cf14dc547f91e4e89c9860640e329f))))))))))))))))))))))))))))
(br 102
(br 126
(br 132
(br 127
(k 7 18 0x2b49f2848d23c6ac3c8693ebf44427e1e8da3e2fd5e50a22cb21a50a22a30cb4450f57a9420ebf65a2273b1caac2c85a5c4b94a4694d5f90d48c9f659ce85a225198e8daac2fd2347e56f709f444d595bccbd)
(br 136
(k 5 12 0x1c6799ce7d9463cc3d1c7915995b3d43cbd31cd5)
(br 80
(k 7 16 0x2951f46e5647c972fd3ee30bf25cc363c4c5fc04959ef0b18e55b9c73c1c529e6fb1232acfb659c613e85956e332ca698f0744c929ee8095723156fb4097eb30b330de6839cf17196559667da8c59a2e8992328d330d)
(br 85
(k 7 19 0x1ee8fa462fcf64b95a52b8c4fa4a529268fb2c919234b92520cad3553648ca595bec4a64a7b9866a9f30b0af959f2f317e61a1b012f47192707b38d2730d7e79c8d1f24e9325ca542dee7c996b30b365a1a73b1c95a1a7d97a11686afccb598f3434bd63c4c5f99671a1aa3)
(br 82
(k 5 15 0x405c65692e8b93245c999194631dce7c8ad3560e265f6af0f37193614a266aaccbd)
(br 81
(k 5 13 0x24ac73e51744cd52db0d42cf311b013ec469f6bd282b3)
(br 101
(k 6 18 0x43cbf1e71747d0b46d1310f4ac8b3ccc723dc68b9f230d234951731e0e43e364d8f3568f34f92585abcb317b44cf359a16fb)
(k 7 19 0xe73ece31ce8d9ee4adf68bcd4f904693292c8c469268925d0f21a80a46435131b09747d0186a6ca692e80a7dc621e5693e39d0f4492e4db8de624a95b8cf7356167c8f72469291e4f98ee38387111e8da1c9924c9b27e83cadf6af0fb31ce757af4569f241cc32024f95a48cf730d0d31c8ae35f8874bc579ee4db0c959ee5f90e5e8a51324a6ac2c8dbcdf6b3))))))))
(br 127
(br 131
(k 5 12 0x435c678996af11565afc71af453cf16594a85b1c7198e972731311285b54cf)
(k 7 15 0x2472b32cf11c678a8c2232b28dc678abc51a26529aa32c71abe7aa911128c43d5295afdc665aac8a86f43c9928d5ee7293031c67c9e2bd42c5e91e4f87cabca344d7e27ca32bd42888cb3561e818a140d522f5132668a9cebf444f932d5617e89b8cf94bc3432d1128dc6788bf899f2739455561a21a8897ee344cf93c4cb858cb55a067bab4858ab45d0b899e2cf))
(br 86
(br 128
(k 6 18 0x8b23ca94fccf28c930cf46df7170fba2a82b30ee4d9ee0d6368b94aaf19e5794a17ee3a0c2c4991e4b9ee8b8bf3dca545d5e88c3c91afa8894650566ab0cb073cd0321a819ee79c7c9f)
(br 129
(k 4 7 0x2ace33e4f31c6529e6cb264e7)
(br 131
(k 7 17 0x7391e788075f946fb0913e51f26e1a122658bb2c7393267a7c4a48b49d1f27c9b264a332e1ae30379f70d71996679f273c3c6599e71a941d6aa7893f4b97e8b9f245c9b38d96266f145d3e5194b0b19e529e26592e4d9f219e65a3e57952653c62e4f8cf29e9726cf91e265c5c9f85848936a4a1c9f2a5c6b30bf32bdc4c94a789c713)
(br 135
(k 7 22 0x13f224cb46c9349cf123c8da4e47996af25c979e25792e4dbecf329465c5c2fca525dc69f123719e24b94a79c4d112225fb3cf90aab8c9b95a2e67a22559f30b111294f93cccaf72165491e79a364ba22e7)
(br 123
(k 5 10 0x4ad1727ca93ccf915238d1f25d1145d662955e799f265)
(br 121
(k 5 11 0x8592e88946222fb48c9b27e3e27ca526ca965abc479324b9462237b7db9c78be4ab)
(br 124
(k 2 3 0xab39ccb)
(br 133
(k 7 18 0x22c9149478a37112a51f21b3f26c2fccb26cea930a09e2af444ea9925292c5ca327c4592648a3e4bc4c22c9148d1147c975f8cb26ce324ca37dacc4951347c59cfd1732b3c8b93667a26a508b5f99611546ab)
(k 7 18 0x23e2a51123d1f32ca521a5496688a4c9b8d88fafd3239d1b4f94689b8c6595e6793b4982932d6633d1e48d2e48891a1c9332d1f888a932c599e29333e36444cf47c4499eaf4c84c9264b9e2af4d88b23ca91129333cb317e911269947c86a3e67a5c92bc62e24e4d64a91a3e489964bafe265181963688abccb47c9744c9b3c54afb0cf3c49928d7e718fb47dceab)))))))))
(br 123
(br 89
(k 7 17 0x18e499c7011232a4938d86197a5fa462efb08724e368b93e5f95257a8430cbf2949338caf2f5f7113cd0b0fb8d9c64fcbd27e223cd8e85aac40a468d97a31c9f2a4af30d425fc1cf91f663861c04fb1f69b5592b445268fa365e8c78b815294a950a167ca0e79c4c4054127cbf71901444f361a1697)
(br 124
(k 4 8 0x1226aa56ab45cbd41ce7)
(br 103
(k 4 13 0x406ea9291e48a6a8da2e859cea927d07)
(br 121
(k 5 12 0x12313e48926528af25e926ac3d134450115e61a1ea124a6aa2680a22ab)
(br 131
(k 5 12 0x37a468d8e34d92e4ca2685aa4bd294525c65fa16af)
(br 87
(k 6 14 0x2ac8892347e364c8992a4ab4d93e2471b50925404c712655a368f936618dc9f3551187b8c4492e4991e4c8bf25e1e406224d88f25d4a73bed0b)
(k 7 15 0x27d0147c9707b9fa3691a3e1ed2e89c3cc70fb30cd58792b31c931c69b8d88d47ce73551b4ca2e45cc7179619268fa36e3286260c33d9ce7da2ebf88aa44951261af4a505ebee3671a224ac5f932619ec974449b39e1e1172312ebd898e34048098692942739f64d8f6bf5494a1ec9f2f4e763aac44c9f1f64f94261c957f0b)))))))
(br 124
(k 7 18 0x1664591b234b97e2351b28ebf42e2e246c35193e186af3c61e8994a81c1c86986899aa1bcab2a50f8588144cc32630b40d66cf0c357a2e8595289bccbd11b26d8655a3e4c9e26793e2468b9328fb0e0ee7)
(br 131
(br 137
(k 5 8 0x30d0335454b2c25d4251a3678afccf1965f9176797ab3)
(br 89
(k 7 15 0x27d0b4945098f1728ca926ea512552c549f9465498e458c792a02e31168bc0c40d0d2bcc73551627e4a23ca340cd58bb3c7198e4ba0667b0c8693ebf2f44b99667a3621a479365fa377b5783a95265a44d58b8d55094632ca128c9b3554a45ca128ca532ce38184b93681b0ca538d7afb)
(br 103
(k 4 7 0x2369395247a8c85a024792254c5cd5)
(br 128
(k 3 6 0x918c7509aa81946e3)
(br 129
(k 3 4 0x18ecb3ece7)
(br 84
(k 7 19 0xc37dafc5f61a339aa9291e4dabc378af918c34dc7c5fb1c4698f1b1c699091a3597174547d88d4561647a3e8b9c6e724a918af2fd2539e161bce348ce78fa2a4ae362451b4562e63a844c94210b2457e4b9d586639c6a30fb23cd5578af31d2e3ee364d8fb4354273c3c6391aa5)
(k 7 16 0x28cfb39cd503548d0d45ca15193e6a9231aa9143c48a8df663afca509f4acc722b173ed0f3c4639f6929228d9e250a8d7ecb0bd42c8f7888b2348f5092e61a2a28e833c448d2746d1561cacc727c4951b18e47176584c942c31064f9494a48d42cf15eb8dce39d1722ecb30c73a2e61a7d4646c30e1a63b2cbf3561e1422291a4ba16519aacb52939434f132c9b38cbd2fc61c3df6af)))))))
(br 135
(br 103
(k 3 7 0x4da164ba2ea94549f)
(br 115
(k 6 21 0x8da4e479e6c742c97037389524ca529391a7991e859424ba2aaf21678af492a94495152950d3cd5e9f40d113549f92e494a9454a13554a25ca54d91f286161853e81a22ab)
(br 129
(k 3 3 0x31c63b2cfb)
(br 87
(k 7 20 0x9f454c31ab1f4444a64a80a46525294993f32cc7295e6554cb31c46d263e4b8929e41d8d88f4c93632c994f9aa29555405233549746ca93cd428885297e49c94a125d112f5e24ad1b32c639969b28495936659428ad54496b2499aa8d91597a025ea7e1a17e95c9425eaaa1202cd99695a7cbd444f185b8c958a94bc9b42d126192e4957e5083752a2245d113c5962fca132e1afb)
(k 7 20 0x3c51f46d4922e89becbd2946a8977d8f13557b0d17a21c8d49ca1354f12645b25639bed7e798973cd3e89a168894a63aac9198e2ac92a16e39f8c78d9253ed328b9aa1f73f46d175093735463c6e2646e1a8894aa918e4b97a5288f434c325ca9295564e51b2950d508a12ad1f26cbd44c97295f701)))))
(br 103
(k 6 12 0x354ab2a422cc344d2326d1726552fb051c061a4062e1470d88a2a28d174f91789c2c4067e8b93f27d0d44ca5559e2578f181885a364da1a80a1c46d1f48a1b1744d032adf6b3)
(br 115
(br 87
(k 7 20 0x284d52acf10f33c4d58d838c551b49c8d30e465092e525253cca14553220cf324c974d9464951525d4a1325191a5ea1a79c6d3e1e6509268b30d5246c8d9067993e51cf62255b8c4ae368892e444834d89aa1a54caca35097efb125284ab1329f2f5c67d9293ee225194b0b)
(k 7 15 0x9b234a33c52340cc310620c9144a2e08f47ca31c9e291508e34f92347c2363d519430d8aa22bf294294a39288331c869c68945c48a842858e71a7d115fa070b1466aa5240cc32fdc60bf48cfc972069b3cdf60f6bf40e222565e936bf8594a42c8363aac22e1a38d0d24d1f8d90d31ce34c8e33ce062fe2e46d2728c8d26c991324da06c331d561ec81b8cf3888869428bafe16529aaa9))
(br 125
(br 129
(k 0 0 0x0)
(br 87
(k 7 14 0x12529a789354063e5f9354c9371b12e4c89954d1b24ca361c5c80a4a78c2c719172ccab9ec44499118f92b25c9b5f986a910b8fa94388b347901889264ba364c9364dd565089954c348ba168d9568697ecb)
(k 7 18 0xb330d1b0fe8dc9c97a471f25c5992e7892525ca393a3f0b2645e92e7898659a3e9b11628cbd9391a4ac51a5650c064a0feb3478bd23646436162cd268f92e4cc5c8b8d593a4a4691e21b01494f1509173c566405268f8f14ba3646d324dc4c8bb2c8b9967192b38d671111e4698647d0d32c8f49d178da264ad174c9362568d47c4cc5ccb88aa40f67898665a8e4eab)))
(br 95
(br 128
(k 5 11 0x11123d0d21a494c7598bd30cd5489114992e30d3f0b1466392685c4c89a16a1166ab)
(k 7 16 0xb328c932641663948a846190d354b330cc757e5e9f1964bcc38da2b1f1264b9e251c4c8aa364ba462ccbd789966a865e5446cc717af64a5090d3c4bd25cc34fa270b1e2898f147d139ec44929254348f4563e4f4c332d154dd2323d0b436365191b47c8d23d324ad154de222648d47c8f28491454c789aa4938838fa2678966ab))
(br 87
(k 7 17 0x55a5263c8c972949c93e9bc548aa529392e4797a659aa52c44b32565ea4e9291e5998e4c93ec313e9591a9497a4ae4e65a468098e27d0128d42549871b1e2133373c50d49d1f2a542528b3354a55186f3c53e6597a24a714549932d86404a32f4f147d570b11f26c9f7191f31cf145c65a2e38e3e78a364ca86464fd1b197233c5563c62238d463c4a58591542cd531d86f3)
(k 6 12 0xcb1528aa16558ab3c64a44c9f444f3819252649b21681a36b327cc3445c63c471997038684ae7eab284c328d0315230c54a8646e3808a0a1681bc57ac7)))))))))))))
(br 124
(br 132
(br 134
(k 7 16 0x4f4c54a51783a3677936cb3ec25d1b2bc8da26716593624e2e4eab4658d53bd133150625d1b47c9b2755ab321e629ce9f05fd0df67fa2a4f97a6a966ab13556956899de6289f1cead2aeaa8d9691d51541c9f39c5f9fe8a9ceab3ca64579864f966a3)
(br 81
(k 6 16 0xcb2649b294485ff3d354b32f48da1659afc20d1542cc33157f131277d92e8d94a4da2e85a26799665ebbc7da742fe7a8a93a8594a5ea7c2fcc527ca540d1a4e96707)
(br 89
(k 6 14 0x8fbec49d864d97a6aa465ac1cab21662afc978bf32d264fa164ea2652a0e5ebbd031139abdc9196a5e9ab17)
(k 7 17 0x3ec52a5c9f3fd1b44d171e691a1e4fa2eaf40c4ddfe79a7a819aa8fa26ab09d3eca52f49b2b49f7987dab66a55b9cf7236949269193e8b95e4d50739d3d46caf7d8fb41e2662889d253d2f4d527cc5558ab7bafc7da7a6aa064f8799264b9ee712649f45c6292e9193b353555e5e9cec317e7395a818c346c73c0c9b898e777ad50b17e61a06528ab1cea52f67b15))))
(br 101
(br 134
(k 7 16 0x83ccd1b45c246fb47dde4facc4c9aa569668ba8c8d9d71317e8f9668b8b3779f689c2c48e668d8658b93685a26a9314ab23678956af3fc8da26549073ed1b26cf15798a55913314ab2a4d57f8899567fab4c530d270f17e899d66198a5995715)
(br 138
(k 6 13 0xab48c9b46d1708f46d1a4f946529feef44ceb2cc52956971d6194b39194a798ff14a7f966ab2fcef8fa273d)
(br 139
(k 5 10 0x40c5798a6196681c8c4fafc81890a5cfb3acc340e465fd150f)
(br 137
(k 5 15 0x2fcb330cc540ceb3cc2428fbfc9b3ac879d73725cab5f98a619e68196735)
(k 7 17 0x7d92328cc33149f9e8bf3c652af1f6a513e3ecef1324f98749578993bd4a295ab0f156529e2252af2ad8b0b1352ad7e52861c867aa92d212e4897f232529092254c7ca327cef9e95511b264f32bdf64f89b2bddf353c61e85ab47895262921578f17794a4f94655d4d85956b30a946c9b9a9e262bac41d3f030fba487d93e779473d4a60e87a1643ca541d8a47ca9558a93ae06ff)))))
(br 89
(br 134
(k 6 15 0x1de8d9d6d511675ab48d99eaf24e7591b2749325d137795e55a1667bec50d5af13146a98a758eb33cf13162ea30717d9de8b98a4f94646d52525273c49f56a3f07)
(br 137
(k 6 19 0x115a09525a92e75a2e6293a52bbcc341c4b952628973adde1d65492e5197aef9ebed031567998a52a06758ef295039abdc819369ea2a519ee83b3c759363dd5a5198a83a0679bc50b)
(br 123
(k 5 12 0x80a16549e2f329e7896a7993a5297a47d4f9ec1c9aab416b0745c9d2bd358da16cf19f03)
(br 103
(k 6 15 0x3c48d95eb5274a31e2ef08096b459895b0b0d58b9e24d50157bec93aac5a9225495a6192145ca947cf124493355f6558b580a2a51a1703)
(br 120
(k 5 11 0xef1de499d64f96b171273ac9f2d6630b2b4ab40cf3)
(k 7 19 0x28e2e85a3e5498aef2364f891a1657d0546549d6bf075d0d2348479a4690c7c9745e2a0a654ce4bd8093945616b52ac2fc3486a5497ab5295df0706aa4685afca5779d65aab449a728f86a94b273acc52725491b98a424992e629415194a1d5d7458b82968b27858909d64bc5d0b5690b558bd1fd1b28ca54860e0d239ce4bd4d56afb0fb27cab479d703))))))
(br 134
(k 7 18 0x30c30cfb26c7898b171f64dc2ceb5fa8c21e17a64c35f9aaab04cafd470713273a5e6aa3e302f147cef8d89123c975193e8b91787a0e85ab42b4ef2f4c57d93e30c9f51a1e859566a99eaf0c555946758ef27d0b3ad5a1e55f0110f3acab5f92f3555e62bfc75a368093646c9b8591b8795615680aaa3d5791b619fea9146514658d92f15)
(br 87
(k 7 16 0x554ad314d54048097b0b216f720e2b44ce8a9093e4849f264a58bcf50f2a507799567bb9c8f8e24f946839357b9ce42ce75fb0c26d0f97917738bf6189597e8b93a5295b3d3ce0e4d5e2fb22e809ce8d9aa859eecf)
(br 82
(k 2 3 0x3cd32c5)
(br 97
(k 7 15 0x9f20d133ec9b404f71f626e1e89c6ca31ee7da2687c1c87a2a85a26809f63eceb5151544e3651aac263132648b42dee7da4233d464f82d546fb27cf72028aaa4354fb9ac3d0b8d89f45c20d6a5492e85a2e8093e7bd14d543e0e28c9943cbd27ce73ddd6bf)
(br 121
(k 4 10 0x1324e88b2351f3ae267db14a940cbd)
(br 94
(k 5 10 0x2d50f7d9564f62627afb2d6021f6a2cc61644d0b39dee46dd6bf)
(br 106
(k 6 12 0x3de031b1de8f9f67f8a33fccf808ef3fcfb46d1f9ac4c3fd3d25cad51c5c4c5de55a7c265570f15a7f820d0146d467bcc68b0b29b07)
(br 128
(k 5 12 0x41cfb3dd1f25d3145c28e6e7d92e7bd14ad07126ccf27c46a2b1b51a0e5aa1e8595abf)
(br 123
(k 5 11 0x1fea2ad49d26c8995aa2a72ab0b58d9ce67c3d0b0b7c6d7ea940c2fd3707)
(k 7 19 0x1152449f45c89917a2a2b1b2268aa3e4b9fe3acfb27c266571b5fad47fa52459f63b9364e8b24553e7592b27d7e9caac132bf09ba657eab8dc3c4f9328d99e8ac2c859de11b4cc4e6a9eaa47782b8cf51957132867389743e62fb5f845d232a54675a3e4b9fe97c4e7aad0c509f39d33171f68bad4a95f87d98a4fafe7b0718b03)))))))))))))
(br 128
(br 86
(br 134
(k 7 18 0x12746d2328c912371325c57a26cf27445ca3bec9fa17232449744ca35fb8c919c667a3e1f649afd1f99849a1645a3ec98d9364e946ef034a3e8725ccaeb146499665a66e8f8fb28d9eab0b397a2e479499192e8f93655a265193b0919267c0cbaa4ec893342592ff08bb264a4e965495c67f92575a067796948c3c6793a81a1e449369f)
(br 135
(k 6 14 0x2664895f2b425070bf7d8af26c8f3ddc63bdd6106bf47d1738cf754a0e849562228d93685a0e7bcacef2bd6b2544d03)
(br 137
(k 5 13 0x26c49bac11b3dd967efb354a527e95946ab4242d59e84c0c3dd0767bfcf3282e3)
(br 129
(k 6 19 0x4650946c9327491a0ce32ac8cb3d1728d0b444a93acf341c88a3293a3e85a2e519de838453ac71599c659467a224f8e3759e6848e67ab50b3232fb45d1f27d0b28d9e7194a799dec9)
(br 127
(k 6 15 0x9333c9d08dbbd7e4e93eeb08f5f99ea33dc8bb8c2fe8a67c2c4adf67193a6ac24f31099e94aab17e67c1c54a3288a2e4f9927b9c6559e605421d0cfb3cd092ae7ab5)
(br 117
(k 7 18 0x59a56459233f25c43c7c7d922598f74ed268fc6c479664992e8fc6467a6c9d088c64e330a7c7799227d664ec1c839de5993a88a8c6493ea52325f93738e7e528cf28c9f4649b92c2c9da16a4aac479365593e4b92252a0e8593af3)
(br 121
(k 5 13 0x1aa489271b1aa48c5d0727c9d16a64aa44f52e54a225194a4e93e6a8a52a55e559f6e3)
(br 131
(k 5 10 0x8dacc8b95e93afc88bdc5aa2e4ea226a8a557b8c4bc8ca3f25274d545d665196b09)
(br 85
(k 5 11 0x22c9726df64e93e529c633e173f2366a92324e6788b91a228dbed7e71a172b)
(br 132
(k 6 13 0x4bc95c8c7da4c59c7c6a94a9724649a3f1b274309aa57a6d172566a8c971a7c2cce347caccae4b0b1927d92577a8cb5)
(br 113
(k 6 13 0x10e9ccbc5f9f7232749326c1bca9126549ef2525d7f17123244af2765711236225924d93a57a7c9d89f24ca98ba22a32226a92593c2c6493eb5)
(k 7 16 0x13e8ba3e48afc9726c9d25e579aa8b9ee45caf5f93a17f1b47ccf26c9d91bbc4451f5f99e54c51e82b31669347e3608bd15ee2452749636b32366794a59a4c245671f16667a5e324d91b3bcbf1dd5e4ebec2fd192bc67c5c9d27ddea32561be3e27efb1f651bbd1f8d8618c8734d8b38b8a34fad45f9253549f2949d4cddf0b))))))))))))
(br 132
(br 134
(k 6 16 0x2ad132851540c495272ad0f24c975f95e62a06fb1664298eef0e32ad0f92b24ff274246fb92a06166619df65509aaa3)
(br 85
(k 6 15 0x746d2d4c9246bf30d3d2f493a16719eeb312b30deef340c79b1c7197aff1865196ac51e67fa0715)
(br 135
(k 3 7 0x61a0e5a98e5e9df25)
(br 98
(k 4 8 0x504799424f9463ee165a98725)
(br 90
(k 7 15 0x30c8ba4a23ca18a9254f936e31ee4d93e505233249726dc6f311b3cd1938a2b131668f97e2ccbf41d1f8d93d8b8794d97a1c51927cb2a3f253dd92ef1c65e90a45ce26494261a8d0b07159c0c8da3281a267b93f0f6bd92bec38d7e85992ff)
(br 127
(k 5 9 0x28df67b9c6bf0e3518f31c64ba8ca1a68bf3894b151c6d5)
(br 95
(k 6 12 0x38c9b3bc356364b9ee77acc45cef3dd6663a7d13186215c6a11c661a8c18e6aa36e392c2c24a47d1ca13dd665794623f473dd36899defb)
(k 7 16 0x246519432545c9d3558e4f92526d0345c9d24681a2e6193b0727cd571871495ee5eacc6491722e7125e31d3645a3f253dd0322f1928479a7c51c2d66ef25e8b98e25663b8e46454ef45c8f5093e30d463561631d17274bd79abc1c5de7b88d942ef276f7929aafb))))))))
(br 134
(br 135
(k 5 14 0xbc98aa4abc759264b9c663a2a5255ea12a446cc59195263aac7d98e6ab3d03324ff)
(br 98
(k 5 13 0xef2145f95e59a8c3cc5c9d4549f44d03444c7142ff)
(br 127
(k 4 8 0x1aabf33c8899ea331cad99f0b3acab)
(br 117
(k 6 15 0x2fc8f07919e7dc4467a3c859531f38d155faacaaa7c5fc4c47a2661a8477acc5e95259ad246cb350a8d03)
(k 7 17 0x8f047b2636b3266aaa7c9d2ab1521647aa5130af42e4654992a12164fa8cab40c8d88f548c951899a4e47b5493c94a9a272324cc925ca95091b5591b166a35788b44caf67a06fb09726d253c91e4550338c4ce7e4ed55464f824cb331e6242893519c68aafd424955224c9b4948f454a32849d2a49f5783ec8b49c9347d6663c6c9d28592ef)))))
(br 127
(br 85
(k 5 10 0x3ec5fc6c95c4438e7ea343c799d687a56b542cc522a5eb1c5f98ecf)
(br 98
(k 4 8 0x444ef18e8894a79a2675a1f15)
(k 7 19 0x4651f456365e9491f65099e4bbbc479f64ba324f9c717518a34562622b4d548a32a467c5451c4e2244cf73ae1e5161617a8dbad1342c89c5cd583afc8793a8597a51a0e7d952888d547c9743d0b444f72a5075f99eaf11f4451b25688c657e445f67184fc6d19284e31c7171d68cd1475a7e2fccf24dde548e38b943153ec5fc4d1151a1e257394461664ad48893e7bbcc3564664825ca92bd42a35f9eec7)))
(br 135
(k 7 18 0x20e819226392e64a2e52a73110f2445875abacef09f1f67bcad1731ce322e8c98e71bbd7e5288f6188f54871cfc8d9367bcaca92d4c529488b1d5630c9f284a9294ef8387daaa83956629de8f5789342d1f31c8391ea91c675af4a52d446d3f4aca95f94a63aad932517a4acc727d56578af52a0e81885a2eaf27d113ec50a22a5222a981d27e5663aae4ad507bc951542d1345ca941d7e5798ecf)
(br 98
(k 7 17 0x16650c6cc341ca511b2d55661c948b942558e27b93e4d8f7839468988a94689a22ab63bcc7b8bfa293aa4a2a899462d461a32bf3dd132949d95bac5a8c74464a75c2c889ee5794a7988896abf2bca53ce4afb10748cbf59a164b8bf41d1f8d883ace2e4e9237b8bf23493275d62cd4a11a4992e799cc9d31ca55184ea8cf37dbbc7b9d67d9de2ccc72ae2b03)
(br 117
(br 121
(k 5 15 0x25645a26b52449d25c9f42c5a9125597a4ba2648a225093a6194a4f952f7)
(br 129
(k 4 11 0x2d53b44cc959c1c61c4459a94ae9f6e342cab)
(br 119
(k 7 14 0x25e8f99f2510a83c6c5999f190f69199e9b2743d91e4da47150f65999e4e88c97b1b25c9d9da7c41d7e4e966a10f62d49d2a4fb2088391a8c67a94272b38394a4e4a5518ab9671b127192949d3268b0b)
(br 85
(k 5 9 0x11f26ce322a9ba3e85af4a4acc718855e96661bdc44c9b47d7e4994a8596acf)
(br 84
(k 5 13 0x17e71cfc4bccf888cf8f92e2cc9341e364ea2a2ce268f0cf48d075f966a32950b)
(k 7 18 0x2fcc30c346e0e7ba3c2367bafc439264ba3d6648c972cc93324e34d822ace3212671a332b8aad4839ee7191b25d7a1eebec44e346c9346438e0e7ba3e8d92695c95664e92b445869f16713022e5e7bc1d1b38d135f93a38d3b59a8448d13244971c6a9c95155f91945455c912f67f252756650a8c38d7e9fc2c7da9419242c6d424d94acf))))))
(br 119
(br 95
(k 7 18 0x8599e219271b25d667bb542ae4897a93c6cf71eeb559c1c28eb3245aa83c5d1523655e0e4892e8a9c6c70f608b324c78d9ef0759885b554d2d4f731dc68aa84449364692e5a9c69393e1aab38d8cf48e2a4ce2e31c8b2d52524497508a11ccc74560ea310e51a2e4d98e4ce16af2664ba2a38d4657aa4126a16a933518a32f4818595e64952fb)
(br 90
(k 7 16 0x282f3284f727c8d93626e3e5091b22a8da3f2f284e222d1726e7ba2e45c6d1f23e8aa5d194792325d1746c79a6caf83acccf047ca13265e719c567031665499e50926838cf2a507284938d8af8c9362cc972bd198b89f33ce381a8c8ca6681992799525953392c2c08f92af4af59a16fb)
(br 87
(k 5 11 0xc748ca1455172749f18ea32a44ba3e8d9466391b28d4254a2e4ebcc859eefb)
(br 125
(k 5 13 0x23610e67a25178f92e45c8da3e325188d947191fc972a53a7b88725d17274a350a16b3)
(k 7 19 0x454d53249712e819c6a3274f722a2828f9365e8bacf52547cc747c6d922368f8c85297b1b25e2e4e9ee2469397ac9454d545e0e5760612792c648da470720e8fa3317274f7508a125d1b26c9d45c9f2954610748c9347d033cce328c9d50c6e16b311e1f5428f9454b936325454560e4e9ee46ca129a50c1c8d91f1728c8ba949bc549d42c64c0d66a9)))))
(br 90
(br 129
(k 5 12 0x2cca12ac8507ba3e4d9c51359c1cb09362e664a364da2ef7a2a2b111667da8d0b13e85952f3)
(br 131
(k 6 13 0x30c9b3cca308f4fd5e4fa4a6492746c7b9864ba6d664ce2e13f4f9868b9e6b32be2a54a26e316626d1b46626bf)
(br 121
(k 5 16 0x2564b91638a167b93eb328c8aa2e309429ba465192e4d9562be166490b25ca17d88389952e3)
(k 7 22 0x13349ca3a2a4a45d264f6464da3e4b91747e3285afc31a3246a7a92a4657b3c67a2f132acc912702faccfb8da4e50cfd7e57a464992e46e1617e57c6c4ce2e50a8c978a936549176191742e2664956e309291a5ea3f1b4783dace22092af51e8f942b325e324d8444bd4792e4d942b34f8e3558219371138e2625cab57986f7))))
(br 95
(br 131
(k 3 6 0x49646b331c61c4cc9)
(br 123
(k 6 13 0x47cc938d3b30c31e224d9867b33c9291747acc8da762cc8547c973562e2ad869f03d92e8d9371159c4c8ba324f5928f92e46e263ece361966a118e494c747986a912e25d1eaf)
(k 7 21 0x974cd15116a31173790293a46959228a98e64926494af51a224bc59c5ca312b234c32bc911ac5511478a300447a328a98e1ed46498d5431b24a50a370b09750a171314685a4a48a465092e57986a921659aac939278c9238f9268592e5791b08592eb39fc9d464ccab2bd3628caf25c4bd59497031b8b8b324c46cbd24daa519364b9567189897acca2b37174ce22495522a4c326c9344c54c5d9efb)))
(br 125
(k 6 13 0x1e4972a5032ad1e50acc2f5aac3206122919e63640e3e4ac918b91b2230348c9b0e71f30e321aa7f89881accc350b3d0b222599865199eaf1c6f3)
(br 113
(br 85
(k 4 7 0x8894279a266188b30d66f7)
(br 129
(k 4 5 0x117445453dc31ca93dd42b3)
(br 84
(k 6 14 0x1068892685937253dc4958e7b92e4dacc9ec8c79a8445d8e4da4650c551308b64a8c1fde688955454a191a26c3)
(br 133
(k 3 4 0x4452514f92a7f1b)
(br 81
(k 6 13 0x45ca54442991688c949b11e4de36282b3a2e6f939364ba22b327431c8d446368b8af4bd538ac6457a8513)
(k 7 14 0x27a9fa5663c8c8b8c722e4a49e32919364bacc47a2e4ec9b4ce4a4b93a2be3279a7c41d2324d7b6392e24f235788f2bcf34f9074dc5448cbd31d5e23d66a544c3dca58b923244938d846e7b239c90746c9325e322ccaf166a6bcd3e638528c7a0a3261accaf8aa26a11454949ec8c9b25caf59857c64f34f93715f238a8b3354af52a2711))))))
(k 7 16 0x10740cc92acaf2f44ac8b92a462166aa573f558892a52e256ab4e9425191542e0e8992545ca330d138895ec70cf25ca51e64593e52d159220c978c93611f4525e2e4e8c92a6068992b27d1340c51503388c392c1d4247c9727c91c649d285135597af7)))))))))))))
(br 86
(br 132
(br 134
(br 139
(k 4 8 0x4f438ce728c9943eaf3508fc6596ff)
(br 137
(k 4 8 0x9092e8d9debf40c77a3e81acccb)
(br 129
(k 4 15 0x1cc7f21c8f4a49b47ce3484cb28ddeb32ace7)
(k 7 18 0x935456793afc8f32d2112f4848b23c9343abc91a4255a5c3995e49a4283c6c32eaa90a3655992990c9cc9663da8c64a6c4995664a74156972bd9671a364dc3c9092e2cc972251932ce393865a1e3e4ece7878af2fd0f4849d32e36224cb4c8e346e0e24d364cc9d264e346c9b39d3e46546ef0bf25e459ce94c8d214392632e3e17ee332ce7878934851f4c93a2fccb4f946648cb39d56ff))))
(br 135
(k 7 25 0x26a9fabc8f48ca524a47a5624a95a52bf2bca590a4d1f1dea4a5d1b052d55de7fa3e8da7c8d9aa4d4fb3bd1f65c647da6c8c94b1707d906cb9aa742ab4d48ca527d1f46c9926e4b0b44c929fec922e7fb9c9aa56529e625ca57f9ceab04fd551926ce7929930704f9dee339cff4651345cc99aad48c9de13e8fa0ebf39e4a6a992f71e66a9ef11)
(br 137
(k 5 11 0xab2d52110b38d1f25cfb5fbdc92c1ce716665c0c2d6a694a365193a8586538d7eef)
(br 123
(k 6 15 0x9593e8f936889ce8b844992889ff354ea06495f62ce0e27daae30f650cd52ce568b9ce1667f9124c91e4bb8cd54fa1683afc38d665f93e4e8e34da2e4f4e381a16ef)
(br 119
(br 129
(k 5 11 0xe27da32b308f3cc79d551932c9d26d673542ce7)
(br 131
(k 5 12 0x8dacccb4648d9969b274e711b45c9d59996e31e652a8c8d9164c91e909e67395e518e75296b25)
(br 133
(k 4 9 0x4ccaf47c5fa64a33ccfb2aa1cad4e7)
(br 90
(k 5 9 0xe346d1f3fc7f9c4990e31926a8cc5c8d91e8ba327d926c9)
(br 81
(k 5 9 0x1192cd972746ca3a331726cf30733cc8f27526fb)
(k 7 21 0xf32564494a4195f3d17e7d91f250d22ccaf4393526e59becc94994b2124ae719273c7c1e673a1ca59ea5c22caf4ad29225279ea4a719ce4bcaf4acff479e63ecb328264a2ccb3fc57a3c64a4b2149a3f1b057a3690cf52538d1f1e992990fb8d95e9391b4991e32d2e2bc97738e78fc646592e73a6c286bf47cc92cd199ec5c1a50e64a7471873276364d95e739e69f))))))
(br 129
(k 4 8 0x55a22cb45cc93ecf31c6e7)
(br 127
(k 6 24 0xcb15e27a695fa3294916798f391a1c65a524ea4c57e9b1f17e79c6c1ea645edf6a527b2b27c4f5075f94b171c67d919839e6a3444a68972fe6ab50f64b93a52a2232cbf9eaac5fb248cc2ce7)
(k 7 19 0x2bc8b32d3f4ac9197f210d52be4e9313f43c7c3d94a9746c38e42a3049946b348ccb2424999683c6d7f1926c839929d1321edc664ad4484cb92c2cab39c21ca525d113550727d5e14a85a5c9f659ce64956f3))))))))
(br 134
(br 135
(k 7 18 0x13f25ca912ee341c2649f2fcf125c9d3edc6af17e4f9ceab24224d925f9568992e3252b4851b8c9aacf40c93a2607b3546cef7da3e4ba32839e2eb2468f9c6838bf8d93a5788546cd52bc974649d2ad3e898fb35606cb0cf5f9aa25efb2fccb579ceff26291922549aa7795e6592e7f8cb8c93a12ecb4f8732a4ef25cff6499e759cf17)
(br 137
(k 7 15 0x1d648a168fa2e4b966bf19e93a2e909ce4ba3611728cab45afccf6491b244972aceb33d662650b484ab244973ade2fb09b39d168d86aafd323c5468b93a27e4ec84f145ce7858e745c9771bbc6796671c0c7592e51956cb17e659ceff)
(br 127
(k 6 15 0x2fc719de24ca933d7e64893244973bd468b9aafb17e679072bccf27d470b24e88aace70992a516eb093244d57d9328f9464fa2e859c654956cb196549aa7399f03)
(br 119
(br 129
(k 5 11 0x909523ad0745acc48d0ecb1969b19e649969d27ca314649a3e8d93e719d66ac2ce7)
(br 125
(k 6 16 0x9291e679235916649c84b78932fe431b25c8db54e72369391e90922679ce4bc6451c9124ceb599ce9b09165992549ce9d166a30c990a32519aa65a2e73c2c92a368b9ce4ba324d946af)
(br 117
(k 5 14 0xa341c92acca90a945afc5a4f149d1b5f91e8f9aa9926c9d45c265178d93a6aa7c8c92ecf)
(br 131
(k 6 14 0x12312e5484f45a1cc92648db3ce7196679ce9b236679cf1716673a748d99e739366aa7c1ed3ea313225d3e5193aaf)
(k 7 19 0x33e8b2bc78c94a9439ab2347c57a6c4595e49a3f1b17e65a648da67191324ea7c12e8b2748f2bd194392638e3e6a8cb8d93215f574fc5c4593e49c8f27d5e4eb9ccf24667a363c4cb2cce78c93624ccf8b952a31666595e22ccb49a3e73845d64f132e364c849a2e3246ce7678cf264d58b8cb39caf4e93e1ec9f33c9738d172a4e72bd470b)))))
(br 129
(k 5 12 0x3f9124195691a428394685b3c21d2167936519567891685acccb)
(br 125
(br 87
(k 6 14 0x59932cf2564ae7f2319e9724cbdb9c78c6c719ce47a36789969d1354cd274852678997191264b9e23ba6c8d997172fa4ae468c9c64e9264b93638e7e73c2ca3)
(br 101
(k 3 6 0x11745a3651956bf)
(br 85
(k 4 7 0x24c7592e85b3c8da4e859c64cb9cf1)
(k 7 17 0x1ed2683a471b22e938e745d279292221d179192790873678439c73f484cf4992e1268b2674749ca9244d52652145e3622cc933e0e1268b3ac9133c978cafc8da4e8ca46909224b9d649c914449712e88b8ceb1c69b8393a4d531494bf41d1748c9b67acc2cc7b245212a49741ceb5f93aa315324ce39f93f41cd53f99e1aabf33d2e4c8a9a2ccf8c9364e87b519cf0b))))
(k 7 21 0xb4a648b2cc9146c9722e4da171939ca338c3792e28ce30918892f27ca3245970732499932459229099697a231b24c7392264c7c97117191c68fa33175f837926648c988996bf5588893a4526c4b91e9192290a3e559364eb8ccb5984b9228f93ebf274ab464a345c88bac8b95665ace1624a5fc1c932464997ee725d1b42d1945c9d57bc4cf)))))))
(br 84
(k 7 23 0xa2d2ccb43c9d35438c8f2457e499366592e2fcd532e364c92146e2e518679953a46c5928cd532e263255d494e38795e2be16fb1c62ccfb5f95e3ee7e38cbf8b9614ea1e6aa0e85bdc75a2e51a4648a3e718fb28d076793a5a55e6aa1e85b9c6a91b3dd1345d0720e4e9eecf32cd52be7aff0ca649467f96a73bcc518eb274f342d667f99703)
(br 135
(k 7 20 0x64956ae9ce79a3f350399376338cf77d93e73a0e7987d9e6b5579aa65c94929aa0e64793590a2e4992e8dbec95a2e45e4af72426ac4c8dbbd7e0fb399228f9d6bf27c7da5c9d26d1744495c4d968389313e8d9365fb2ccf41d5e0d567cd6063bdcf191d68fa26499aa27cfb3cd965589f9e75d8894a7b9ce26d8132cfb3cd172fd11578c93bcf73ad6af1)
(br 121
(k 7 17 0xf68f93e8b9470742c9d24a4ebaccb2ace712f25c44a524d92e7db2ce745c9d838cb24ca34a4a52d4e758616af11365bfc6489f719076595632df65a9ce21c9f47c8fac31b29499274f71969ec5cb4a8d0b1467bad55e1933d2d5fe81c44ef)
(br 123
(br 127
(k 3 7 0x8d9172b45d13354e3)
(br 113
(k 5 10 0x45c9f2bc5f94a57ca4b48bf1e3258b93d39e06584f139d3a899aa57a0f11)
(br 129
(k 5 13 0x1134f5f61925a9ec932945aa7d1739e32cf1ce39e224d9e2ab42cd5)
(br 87
(k 6 12 0x117889de48ce72fe324dbec5f8a539cfb26e4a465e288c2c45cb548c978cb3c9f16622d0b3ee865fc1cd5)
(br 106
(k 3 5 0x12925d074449f)
(br 131
(k 5 14 0x8597e4f992b33ec67823cceef2fc9747c9f3acc9274fb59c644ea2711)
(br 133
(k 5 11 0x9ca364f9ce19f398b8bf7596b1917e4d93e75c447daac5f9f655a2325)
(br 119
(k 6 17 0x14546d27274eb2d5233c5664951b4988d9d678a4e49acd4a48e3e4b937190599e3392a694c6c9b8cc4c9f)
(k 7 18 0x23eb345cf10695fe4a33e46759928f92e4949995a2f1327a5aa4a126cf2fd232745fc7c979f945274b546e2e0ea559264e92e8f11720d6625e8bcd656928b52751e918655296f45d224d92ecf39ca196f929122accf91a4e8d9ce5a9252251b39c8b49d265dce78f92ebf091aac9ca751b25c9b59c4e324ad1725de2fb)))))))))
(br 115
(k 7 17 0x3ac8f48c9138ca5236af3549d44ca319e8fa266a97e71c5c5fa3e4b9365288f22faf236479364bded5e28c8f47d1145ccf6a9571904d93a52a36ef3ee328896a55911929d70b22228d7e1f719444cf3555e192f133d6a11f11244fb46dd671c1c27ca38c92b4c49926ca338d566ac0c7593e8fa0e9490788888becd55789f55911264f1529921e32b3ae1671a06ff)
(br 127
(br 113
(k 2 3 0xc940d61)
(br 129
(k 4 8 0x10645c651145d1333cc9)
(br 90
(k 6 15 0x484758eb43875a7a9a9a4f1498eb8f846d1f20cd24bbad3f1913346cf147df64cd1b49e6a11f2fcee8dbee424fc44a993e8cc5c4bb2428cc97dc4c8da3e7599288aab0b1d6ab)
(br 85
(k 4 8 0x19e4bc651117e65cac9f19e65a57132230b)
(k 7 17 0x51445a0f194449d1324f9df17295130419e277b2ccf8ca2264a8c9ea2e528939274bc8b3c50eaf0935792ebf33c93a5690a0f1b8c8a54662222ccb8999224ca28f64991e489e28892e89afd46fb01d49145a3e875f9111173d47d9208945afd2e1273d47c5fcce364c8bf33d4632e2e33d3a464a3294c945c9d4f8a327d176abac7d8cb4a4a558446d075f99e4fc651132467a226abae8b0b)))))
(br 119
(br 140
(br 129
(k 5 18 0x14a839aa529394691a424da36839d6b332c37a7c9ac4c8dad50b)
(br 131
(k 6 16 0x11b49d2142e4ab326c4594a973acc90eb5999667c5c649d69d24a2ccbf33e2e9f14a4b93e274cf8b9d6a312585a469391e8b9d64d94689ad448c975997e4d93aaf)
(k 7 19 0x49c1b127439928bafc0da3d210d2b50b545a4e6491e9308749d671f33c3c52345d0e6796a52a5c5992693c6c12678a1ccf59a6c678b36599278a745f8c94592e8d96b131668d9d65aa8c49936af0c25f9168da3e7d99632d2e1cd4646d2528d6a514cb8b864a37454e88ba74a546c8d997252fd3e8989092eb332cfb2755e21d173ac65a4d1f27ca52d5e30b)))
(k 6 19 0x5f8bf26ce33dcbd2312343a4491c4c9746ca52bc355665fc5c9d27ca324a5a86a88944e8290accbf2d62e65bec6a8c264a0e4f96a529d62cd752bce394ac30b28a4f65303))
(br 129
(k 6 16 0x11116a47a2664c1c4c49d28e98a3e95a465aa2690a2f1913f4851729632937db3c32632909d65a9323baad0b22ecb)
(br 125
(br 87
(k 6 14 0x3a966871e223ce35992e65946528e32fccb28e4b111964794649ccf91a225153f8396f2fd2723cb58f8cf2952f1926c328cb8da3278c5c1a48925ccb8c9e24d9469d19633cbf26d118ca4b0b)
(br 131
(k 6 16 0x46c9b12f42c9948d7e67c4475a364d99233e43190524b94acb0eb32c9fa6252a7a9712f0b439928d93267c5c6799664a74678d23d9324dad4529364e96aa312e4e96ae3)
(k 7 17 0x8da428710e4c9971f1aa938939d6ab48e3e5a9264b9971907322d2332e3228e2238d2723daa8f92e495114cc5c49c979f91925e423c4d547c978bc4c7191132de289c2c4fd25908938ba26919228f8bf45d2e8594a6a91b4d93a244932749b2fcd562d3159875cad1722f1f35444a74a526c19e8eb342e32cf)))
(k 7 17 0x4ae4251ac2e33549986126e4a939221ee4621e3e26657cad328992544e36859335193a24693923254fd110872651b57966519932145c9d44c90c2dc64bc78a672b2cca33244b99290a3665933170cb8ba7459c2c8b90b32ce392c4c21d1338d66b575c1ccf))))))))))))
(br 123
(br 84
(k 6 15 0x43cf331caf4950740c92a0e24a7b7d96a61a167595eb31c61ec999e93f26d1746cb524a73a365aa3e8e87a0e8598e57afc92a6a819ced52065a9aaff)
(br 127
(k 6 13 0x285c6bf18a798c52fe223c61e3ccbd84a16ab1e63cdc65f871a5c9d27d0988a1e4f4bd6aa16af15652a165e9e66abac718e3579e238d564661e858e781992b522ecf)
(br 129
(k 7 20 0x27c6289f354a17198e859e6ab02ad0931dc68f888e344c9193f4531cc983a1679acc629073251142cab599e6b51ce7d90744c7b5997a55a16639aac31266186198e46cc348e7a64c1c9187b24c8f8c9defb2329591294a4e61a466393e9d45c9ec4c38a856652a166a849c44d5559cecf)
(br 103
(k 7 22 0x464c31f68c98673a22b52948c96a4faac4d98664c1caf31c28f2548c326464fc65118393f08f30e3683a5644c649797e959128dc942fcf69b48c933bdf61e2fb31e2e20e93c6483c452327c88c5cc74e87b8582196a63a3c46d1e8ba168398f118980b63271508bf30c4d5f64fa3ca131d561e25595c9f5295eb3)
(br 117
(k 7 20 0x47d31494b522e5fa3c9f08f5993e98a5d1b2649b20e71c4c9d27f0b27a5993e4c96a85aac5fa1698c3c24afb59a16a513e52b54e73cc619112751312527c9d978c49164e93f118b92e496265f98a8f598c32cd421868994283ad61e73831cbc9f3154a22e4e98b45294e78586196b1125c629c6b342d5719)
(br 119
(k 6 18 0x17a8998a4cafc8ba5e45a128993e6298e71a36b30bf928a697a5291e63a9e4eacca127e3238d1331e122cd9287c1c48e365ea0e23683a268f284bf59ad427e4a46d1e50cbf31e0eaf1f65e95ed5)
(br 125
(br 89
(k 7 18 0x3709346e324951922cab8888c8fe40a4a78c452b49cb546e3e4451f4e92e44612578989e2a3c451f424972d4af5fa3c4fcc52d62225ee323cc52d63223d092d63e4ea36579e28587b508bf46cf16494b07)
(k 7 17 0x464c342464a468487923d3f2b9113c4c3355232749b719ce4b92546cc931421f3b5f9ce4e9927b95aac5ea266aa946a8bd30d5652c2c958ab31461c5d131865598a89c961e4461673992b514261c1c8791e4ae0e30c99858932f54a7398aaf))
(br 90
(k 7 18 0x13e5789f9a93626b2b92b8c4d656bf2f4236bf95a2f1322e27d7f111ce425c63c57e18a79b0ce78884fa3ee32851113e8b942c30f6ab2be4b0f22289c2c79889a3cc35f9422464fbcdc6b323255966c917e9588126e4f98a52e7a939428fc94f14644f95e9b598e38993f888c33cd258592b8784bacd9307)
(br 89
(k 7 17 0xf32265790e55a3e8d936c727c08b3243fa4e8e8b98a8f98e4bc4d1ebf12531497789865fa3e4d4619ec8f47d9246c7b8c94a4d8c34f89731d3a4d556e311e48c7f23ca527caf31de625c47936bf899355097a85c245e93f88923314e33c6324f9253ce12246f12471947d1b274af508c33c626638e352925858c325ce346cf12959307)
(br 87
(k 6 14 0x2f491a2e61b14bf27c4c9e645cbf464c34464b0f12347d2b928f330d8a5f8894e93e8897b0942c24679b4b259597ad5286879aa43d09a996f6297e4ae1707)
(k 7 15 0xf108f8c8e335622bd232a523689c2c2f5113557e52c24264c76297e25c8c8d54649d3dcac799326aa4a61b1e2618a5f9aa38cf72526247c6425d8a38d233c57f113261e1196399c4998ae33554a46d138587b0f64d6472b30c8f98e8ca7c4ba74c918f11119445231ee4a6a9ce64c3c719ce6aa9489c2cbd84aac30ce35e94a30d9307)))))))))))
(br 132
(br 134
(br 80
(k 6 12 0x9aa649713d28d96bf324ab196518e3274a357bbd0322671946b330c628da4b9468c9235589728ce75789777a0659996fb)
(k 7 23 0x71c646a97e4c93a878a3c1d2932d1f2fd193149345473a7ca3275c6af3243d93e51a2aab2f48da3e4b97e8a93e27cc526d965e85ec64c551992ef1ce5ec0c648f64e91347c8b45c971758d97b19479466293e65accc31328c8bf3fce75591b0b2bf314cb48c8da4cab25c83a6d19274e728d5e818af39d7a28d1340cc9778ef2bc5e51e4198b25106d5275132fcab32d66fb))
(br 135
(k 7 16 0xab2bc242653155e29ec727cc338d1355c946195e91a268392671b54c915e5e66a4bd0b4d656fb09f45cc55789f5598e8889f92e8da6a8babdaa64bfc7da323cc9f4da2e89992888e32bd134acc93ce4ab508db1cc930d07929fee70ab7daf47d9553151739d5e25d6a529925e8bf32c9f98a2d9968f97e4ca324d93e5a8f32f4bf31e0e7dabe4aef)
(br 119
(br 125
(k 6 16 0x8b4be3646e3246e268f92e1c53a4dacc5aafc2ccbf92a846597ea339ca9c2c739668f92e8c9362cccb519424e91f8597eaf)
(br 94
(k 6 13 0x23c4793a529ce31c8939c73abc9f26e4af312e63c4cff12531de617e7398e52d1e26a310b030a32d64b0b)
(br 90
(k 6 14 0x990da4b892bcc977397eaf0e213e5b22d1f45c974797eb312e20cbf1068c9a56673a8c599cf130e77989f59a265f85fa27474da2e17f47519ff0712579a3689a2e8fa424fa16c919303)
(br 129
(k 3 6 0x119324e322b611c4c5)
(br 89
(k 7 19 0x7147c79a0e41a5e3cd2f24d3645a4285a3f2520e93a3e4192e85997190f3192c9c1e4a8ca849aa2a85c5c9d24a4f51e4ba1690a3e8b88b92e8f2750b8cc4c71a2a8593679a7c8dafc529368b93a509e663a8cc5)
(k 7 14 0x2651b45c65a2f1944d070f68aa2e4ba0e495073150650a8c9291b32c9b8c93e8b93a628464bf95b2c9d50865a2f19314bf274a15191b27c8dc649b45c9d31e0e46c894a485a3651c94a127e8dc85070ae50a5d1727c9b275e6af))))))
(br 125
(br 101
(k 5 14 0x24a619268fa164c93b2105792e52cf52542d2324d1344642f340cbf)
(k 7 23 0x38c48e3697a3e7393250a162ccab26b192849b42e56bf0f31cca36198a5f8b32fcc59285f9872546daa52c1c49471264ab295e647a4620e0e8f8b320d2e1268d9365596af32cd468c93a8889923d0747d232ac9325c83c4447c64c528d8620e8898614956f37397a5f8a32fe16af1c62adce62c0c41d11799565f94a6293f2fe565e8e72f4bf9a9aaff))
(br 95
(k 6 16 0x12b24c99284b531432cc7419425796a91a8d1745427d2b4a48f28c86499428daac8db246598a5a98e6ac446ac2c73af44559707)
(br 94
(k 0 0 0x0)
(br 89
(k 6 20 0x48c91942c726e4795e91c1ccb0c338a5c63c6c57a6d172745a9369e93a65c449f18e38d42a50af92c2c20ec927caf4449d71a8c48dc6c5354ab1ab03)
(k 7 17 0x1412352126c9746d17274a312e8388ba6ee361ad4a535444cc363aac659870318a5088cb550724d15718a1518a14ea1679a2207728e329ea2a4eb2c57bcd0b4455648c4ba42ab41d1742d035abfc3cca124688a172157a0624688a524fa1690c951926c9d2858e4960e285112264952746d1390ad4ab61b9c93a3692a165598ec9))))))))
(br 90
(br 135
(br 119
(k 5 10 0x45c3ee6a4cc6d0744ca9107719e68b93e4d9f6af40cc9)
(k 7 21 0x9726425de27f8af48c6292e2f5e27fbcd568bb8c7f92ebf07fa7d2325c9b5fa2e799ceeb17f131d638d5ea11d673c447fa32929e30b1e6a9226549565098a889d6c31e2509524acf38ac1c13288a1715619e271c0c85986cf11e4c8bfafe22549e68191b444f138c46d0b38d7f2145d132f4a93ccab0c338e0e67a16af92bec75a327d956819fec9))
(br 119
(br 121
(k 3 4 0x83b9c85a2623e0eb3)
(br 125
(k 4 8 0xb32265fc94bd0a35999e8197e85c64e7)
(br 129
(k 4 9 0x28c9da4d1f42d133fceb2a48d94641992b3)
(br 87
(k 5 8 0xe30c559936509ce4cc2c439ce26c45e8e7fa8d3f07)
(br 131
(k 7 16 0x4fc652549cbd25cc51ce41942a31464c92e9b45d1311948eaa8da263c5cecf3249ca16494bd7890b48d2119247a465f9471b8c88725c78b24a327cbf4d93933c5ea3c4fa8cbf8b88727cbf50897a166f31626b302aa8c9b4f9578ba469092e8d98a50b8c9599e59942739c6a9)
(k 6 12 0x11945c97315132a4e746c9392e4ca2e509524ae3689992cf19e6290646c933ad3e4da2e20e26738899d690b3d320aaa344cc98c9e30b))))))
(br 121
(k 7 20 0x11308fa26e762c4495a263162278c2cc9142a93ac6493e859468889752c27d0b315c691bc44ba1661c4423c9722d0b315d671c5c649e241a5e8a916859366289f315c6a344c92a2aa15989ea529298a8593250a2ae311e71b0d5e21662bc5f6445530708aa925098a61ace0e559930304ba26ab314a145ca941dc6ff)
(br 127
(k 6 15 0xeb4652b1d71b0a371abc1c6324ca36ab1ce8bc4c75a328ba2638d5f070eb44cc55f95f1117e78a221c4ab2fcc539ca14462a75c2c95a2ecf27288aa45f942559077185fc64a1859ce54bec71c0cc9)
(br 125
(k 6 17 0x932acc322c7b2324b95259a84598c333d1b26ceb8c88f28ccf8895262c1c718cf8c8c388849c64ab44488c9616af1194852f47c9345ca948cc344cab2859e62c0ce710b2bce72a4cebf)
(k 7 15 0x38ccf324e70e713e73c84a17199248c4951f25d3e8b98a50b8d6639e2644cbd888b339c599ce4cb8d11859250c95998b1917e8d8c946e5631447ace2f1522e4fe327898b0b0f671c4c61992e712523d2747e5661a321c44fa3d1925c43c5cc344d671125688aa5d7071ce4f83d9863c517444a9314e344d1f07599135599f03))))))
(br 127
(br 103
(k 6 22 0x1193be36434a924df63edd6455564ac47aa4a349c973c47dc849347d0723283c4c9945cd54562244cab21aa31567d9d664bc4a9858ab45cc9454a94361ebf192c740caf)
(br 121
(k 6 16 0x4acfb324889e264b1c91a22839117d93a8b89723c9348d117198e87abc4fa92bd2a50312e52a2e5ea3651a2681952ef3acd5)
(br 94
(k 7 17 0x3bcc939c8f35499abd131de6a8bf718719266a92e77afe2631cd5888779c673c4e1aa329e24cef53e1b0b266eb23646cde38d16ab10d39dd6919265595e87a268ba1645d2125caf83852a2f1141dc64bdde6abec529c703)
(br 125
(k 7 19 0x107264e313289c3448a8c0cf2123cef27672719ce24cef39e1641c83869194ae22789113bcf13157e32d171970d42e1eaf05fa2651a3622a9142a2a1686886a8d13889e287b24369928da265f94a32e1662a1e7391142cf1958592751332d52314c932e1aab14628c7986a22d5)
(br 129
(k 4 8 0xcb43450a1e8991128cf14c9114cd8a649d6ab)
(br 87
(br 131
(k 5 7 0x466471713799a22e31c646cf18ba8c44666869e2e729286a16779c6a9)
(k 7 18 0x1174ad233152713e62c6c6293e27b394851b8f83aa2e33153c49d24e15749c8f2fe82cb24c9739e2ae327a788a522e3232cc78b93a6a942a30cb464c57193a789471111e659320db1525cf14f93a738c54649d88aac45cf18cc3c419ce195178893aa4aa48a9334549f315c64e95688946264a9355193149d879cf0d04f97e71c86326a93386a224858a24245abb19434a135546878a1789530b))
(br 131
(k 6 13 0x25cc9115314973266665911434b1a328694278993173ad4627a869428dccd172931342d526aafce3)
(br 85
(k 7 18 0x11f659c64993a4b98a45c649ca7e908e31c71925d3f1511b47c97274a1324e32368b8c8a0c862b0b13f8da7a3162a788cb85c4ce718a5f93a3150b8aa2665c449098aeb1e28ac3c2fe2aa4aa4629970d)
(br 95
(k 7 20 0x1d6cb25cc5265173548a98b0d44c46596759e30f31c356323561a89a1e78c2c116e332c9325e9a0fb1911b7791e8d284c927a38c843be363a9429325d0d14264a42990e286993178a899758c74849325d0d48e2657ce731519435133562232d0d232869169392691922649c64b9ce75c544359262996a144c8aa26659ab11859e2a322e4ba42758cb8689b9ce65b8d13434c788a1e32e16a9)
(k 3 5 0x8894687b2c889930d))))))))))
(br 103
(br 129
(k 7 19 0x9327a648aea2ca18690b44cc92a41d4914549346ca9a79928b77accc33ac919925494a7892f21d1b48ca94c41be0e4393a449870d4844ae8e64a4d1f262789869592241d3a47821daa61d1cc9499233263e9094b1921a54a84a39931744c8c992ab599defb)
(br 87
(k 5 13 0x12b2249b27d27445214364a1468fa3245a43254362e4ec1c3c6728690f508f119ce74c952fb)
(br 125
(br 89
(k 6 18 0xd54ad233bd0b4349b2ad211aa19c8b4ad232462212b3391f478ca4219d264fd2b4849b4c468e8f198f919225232a5374e8675f8f124cd58b917434a950a26354a50e247c5e0e464892a4ab1d5871b)
(k 7 19 0x3249b30ceb20f251132648f64a5692a2e9198648a3e8592e83a1f110e748c73c851f24cd588a264849344e3244454d1c9b30e1e43e16ab081325138691724c9744e3224d1f44d0787a160ce61cad565284bb549d39d52a1119959228992e85952ef))
(br 97
(k 0 0 0x0)
(br 85
(k 5 11 0x46c95c2c75a171f23c9b24cc943c859268f937192cca5)
(br 117
(k 4 6 0x4892e50a8cc92322a61aef)
(br 119
(k 7 14 0x265073c486b2464b9c789ced51074f9154661651d1789942a309cc95159488b8b93a6a91723d2147c519268f93a50a7e1a354a399292a2f19106789930d91883115509e28f9373924a25a7c9cc5ca53261642c46cd583a172545c9d89acc528a144e1616689a3e4b9424eb261aa9)
(k 7 17 0x1174a48f22d27244a183a226a8a1444c923645a324b9430d85a8c6a8c73e8a54c51f2ca52cecd52532b11b47ea7232470d4848da7c919471113927cbf8da4e63a4288c664a14b533549f4851f4649d8b9173248b9430d85acd0f))))))))
(br 119
(br 121
(k 7 19 0x32c6594e1e9eabc2361e73aa51f27a9746c4f51b2a55e9915e9b0e743ca92f55f1715e9f20f131ce1169393f2557a845095e8b8a12651727e0e91a8c46d8f0320e9391a24ca145e1e9193e8fa3651b14b3)
(br 125
(br 87
(k 5 10 0x10b2f49a90646c97479464d97f194344d93a5ec3ca9)
(k 7 21 0x2cca50d546d2324d2117e4898a52a428dc4c9b32d67252f4294912f50347d1b28e379278ba4690a0649a1c9f9165ea5ca3a6cbf325661064892664a1c8d9d664966bf508bf2cd47191192465e9292e8998a909e28d9256493a4d97e09d939ec9325d1b2648dc649b25f17518c9192b35089346cc53ae1f0d1228b9424856665a1e32d4a64c2c49946e717ea9))
(br 94
(k 7 18 0x1aa4fc9d1b3c4eb2740f5467889f44ce78d8f14992e1c673d8e2e2668ba8c978ca2a64afc8d9e2c70671d681519aa46d2325d1523671c943561a8c97e8ac5c9fa37132756663c1d0f1193acf139e0ea52668b9e28d9d624c97455174f8f1504eb17f2545c519aa78c4c9d3256639c973c49d63a1e1ecf152c2c27e4a20e528ca1e4e8869861617e30c95172750f31e0e78abc4651544d413e8a5639d703)
(br 129
(k 7 20 0x4cc6c9d284a323686a0f151161174142daa4648f48c4fa628ca4e47a1acb46d1f38de21f4f122d1b49d0d27441b5542284f104fbc4e3284df4751841a4e266281b93a93a364893665a2a51a26629f60e4355275992b3)
(br 87
(br 131
(k 7 17 0x13246ca12664687106e71ce9b22a0ea4cce50e73c5c9d0d54198b0d13224b1925d1b23278c34a12ce762328ab2ce78b93a62a7c439367398abf17e20d17274a1739664cd1720d3ea31964e97f0f10e4e97e65aa4c7)
(k 7 15 0x17f2532c7393a629e239c9727445d1ca128d06264a35554739d3b45c9d4f8c50e34f93a7898ecb87c34929162c69c8cb87c95324d8659465fc962e28d2124c9726cb34f8d51236aa364d9472545c9f1665fb8c28d1b25daa8b8c88b25ccb788e747d17274c53c48322e8c93a9f31e1b0b049a0d0f32c9d2861aa9))
(br 89
(br 131
(br 84
(k 4 9 0x1213acbf32d152751328ca5)
(k 7 17 0x93c34f14844588a42ceb32e1a78a1cd521646cc71927b3561a25ec719297486334f0f147a421d4c923ccb439ab172741969178b144da3271c544ed0b32cc512726ecaf1929472fd0b32d158b8f14353a9f1e21e4d546e4a8a98b13091c95174393a6a88cbace32fd0b46cc94fa26a10bf42c9d454cb8ba8c11e759ab19455212769f0c938d1b8cc2c9b928cb3562e519158998aa5))
(k 7 15 0x53c6ac8c63a431f2751b45c9b13e8dafc46c9d4fa8c5faa45193aa11ab1311618f1b44e4a4ba32c927e8f93a759e28d95246d961eca95184ea36a326d3e1e2d5898f120ca9434cb28cbf27d42464f126cc51d6719e262d1ca9529930b))
(br 95
(br 84
(k 5 10 0x125284972451345d1b39c244e746cde87c1c4951b45d154c9962d275cc51745626519430d)
(br 81
(k 7 15 0x918eb9f8f4f146c8da6c919224d92e75c65131964ba271714b41922659264ba3638c9125d1b8a87b23519758e73ac813c52124c974653e2449f32c974662e1aa419224d9ce499e28bd1e270b18f32e168d9ce8989f928913149744e2e75c1ca1)
(k 7 14 0x8b92e9198e27d3243c9345c978c9e264c2c25d3e1aa8ca46639e51b13e49a2a6298ee3878e327d930d0f171c4c4f92e27e2e63a170704a50f92bc60e919c648c9f86a164dd2343e361cd2343e3289992eb)))
(k 5 9 0x21e73c2c1f5424b9ce42ce7454cb4c8e325e1e4e91b276270d))))))))
(br 121
(br 106
(k 6 19 0x42c2bd27b7c9410e4fa568f26e4aeb27412b4a4879292590a1e4eabc9183849c9d2850f83abc918f9074ba2625d3675a16cb3ece7)
(br 125
(k 6 12 0x12345d0f42cab13d579568797a9744ca532421ca543d1757c942a51328d86629e25e966484a542c46d0f2f63e83946e32364c946c313362946e72a55f11)
(br 129
(k 4 8 0x117599868797a649cf07)
(br 87
(br 131
(k 7 22 0x2342949f2248b47e4a4fd329192548ca59096338d365e92e2ce2e8593af10672c94a4793a8588f26c9d38d8ae712b2664a85a2a4ea846293250a164ea224862a3153ea322a45656c30cb9298b0f222a9)
(k 7 16 0x22c9945c9d11b2330c919e24d94a8d98a6388bc9d113c59626cf14449d2227892590b2cc58fc3c4564a45e82599e251c2c27e564c92b2349f52a464d925909864b9464e95228ca985921294c742e1ee713f559e288a16bd))
(br 131
(k 7 22 0x29261af41ee4a90a2e14b2545d1e8f93a5e9964ba164d8e347c9b42ccb53d1788a2a29ecb42ce34f98645c9731d155088b12f1126c3ae2e4da23152748b9c69f22ea1518eb32c794458ab324229a2e619328f936719d687864c9622a917ae7)
(k 7 16 0x1c663aac2ca8bc94972acc363acc30ce363c4c639ce61a8c61bac13ac52232129449e9e90a2ac718e7893b133ad570f11328d56599d618e51a26ab2cceb88888b8de30b19658e1e47d2539e22a918691a26909ce9e9498791539e1650956c913e7889f26d3d8891185966bd))))))
(br 115
(br 125
(br 87
(k 4 8 0x1c6929218694244569478a18398b2b)
(br 85
(k 6 15 0x2fc9338c973149d2a45f9c68198b3b0eb5fa424c68e499c64b93a2fe265298b1912b629c6529d7111d652906a324a3992e518974e936529530b)
(k 7 20 0x236c923d170f68b922719aa893ac27a2628e3675a8471aa44fceb4c513245236491a8b91e869aa48ceb47c489930d45d1350c6426e1aa3a2e719aa266594c50d38c9145d531122e4d912509530b1d623c9145c648f6a3889178c9ab0710a6aa1671a2e2448f2351744d230d4d58caf44ca26c51224d91e4451990a2e45e0e3ac86a2e89c65421c711274a1549473ad7a8198ac3)))
(br 87
(k 5 13 0x4792e5097b0f42cab2464ba3711274c52fc41a168da324f97a8b93a264bd87c1c55a16d5)
(k 7 16 0x42c28cbd45ce322e5e98b0b4461abf2950f092bae3e719266298e8c93a0ee3ad1e889c652c94c78787192e4dd150f46e165eaac9291e8d93e8fa2e8897a49626d521a5491b4462a789562264da4261a1e71a2a4ea3675aad8b030a9484bd28c51a6c27c8f4851f929870d21b1924228d1f2649b2448f54c4499a228cc4cc52564f9466a97a4948b8ba22f15f9c707)))
(br 99
(k 7 16 0xa313242cde5fabcb344c5e9921128894aaf92899142bf2f4c9858af32ca325c57a645f92f1926d0f44ca18691728d27234a548d1142c869178ca429391a8fa4685d15131852650f2f53eaf8389295f0d2846494257c1d66e32829aa1a28ca544d7b032468998a599465e992ab)
(br 125
(br 129
(k 4 9 0x3ae5e61a3e8d9e28b946b3)
(br 87
(k 7 18 0x14632e3e8b92b50c644198b0d186788ab30c9b4ae3f1111e62afc224cb86a3230d268f92e2fe364e919889368b9176297b0f127495179c93245d468897e8797b0b1324e94221a5988aa443a7a4864a8693d4fcc388859ce50d316324d92b3c62e48d0b2731945c95c6cc526d3a4ad420e4bd30d465f888b0e1e0b252c455307)
(br 131
(br 84
(k 6 11 0x236d511e71a644ba2f0b32ca127461c3c65a2e478c34b93230d3623d232449b42ce35193a52a1f11)
(br 89
(k 7 15 0x2ea929aa8d9d70d1aa1d72f479234852e8d98b190869aa714bc2c3c4d5759214b992434bf4863662c5c8b9aa51cf14351e62a748c92ea10439aa5f9168f75886bad213152e272eb8c8eb3153a71892a3c9b64c448da2e7593a7190d444eb23d9262a8c2451b8b91b444d571a946193a85946cb)
(k 6 18 0x22d193c4993251b3ae1a8b92b3261618675a424bc351b3c44fd273c48b314978698690a3265c2ca123665c5d46bf294e3)))
(br 95
(br 84
(k 6 10 0x24659a364d9d73511690a2e3ae2691a1645c4d8d936991218ba3e4b917899965591b8791f43cb338e1711)
(br 133
(k 6 16 0xd53242770d9fa4271966618f1938f18b9213c4c34d8f11ecc338e22a31273c49338c9786a3261a850f0d5879464d98686966ab0ea90a2ecb)
(br 101
(k 4 7 0xa324c9710b194452109787a2317)
(br 135
(k 5 13 0x6a9328fa424998b2546c9b44d3b28e62c448c93f25d192acc546ceb8693f25e2e32626a1)
(k 7 18 0x11b519228fc5c9b1472111795a2646c8b354f145d1324c974798a49cc545d1323cf13ac8da2661c849325c9b355462cc9735543191168992246daa62878a44919e271b2497099cc5233c59262a651912e78a6d462567898a51a32899669132445a65424952125d133c5d70d12f45e364b9c67598a12e599c71751c44759664ee3248e266291b48d2144cb3c44e33163eab)))))
(k 4 8 0x8685493689cd556c342cbd)))))
(br 120
(br 87
(k 7 16 0x12949c8b4ac91c8490c649743d0d2fd0b27451a325e88f32c9728cb3464bd2761a30a4394b25265192f49d8389f32c8f41c4f88f32ce688c6c93126bf25c83a465592e49a6c52a3649c64a12750b2f61ee3)
(br 85
(k 6 16 0x51aaa50c951b314b3465d70d32cd508f2657744ca13150b75c7ca39928994246d134c97a0994453f2532c9722265a664ba1b19284bd275c66aa0652a170f)
(br 133
(k 6 18 0xb332c575d665a0e4c62e4ea8c5993aa144cc940c1d688922499366592e83a328ba8c75946a13557e4448bbaccb5991752a0745)
(br 134
(k 6 17 0x23eeb24d4f45c408e24d97a3ac7b2ca3da0e91a324b9369171996b31d613ecb3ae0e27cbf8ba8c71932759461c5664ea8475c4c59c0c38ceb2f57f0f051c5d0725d2347d2126d03599324ea1ec9)
(k 7 17 0x8ba3611140dc68c9f42929398b651c7114fa272523294a5681a226288f7188f92c5c9d2fd6638c8ba5d131664b98a8bafd4224291b2ceb11ac524a5fc5c9d11759c0ca151c1c4d4bd5fc3c13f171aa48a324d992718eb47c960ea5)))))
(br 131
(br 84
(k 6 19 0x1110f73322a86c9497c851f2cc8f25d1b08f46d7e9926d1727486a228f9424b93b0b2224e9c7133548aa270f29503)
(br 133
(k 5 14 0x973150d27444519314c32064a4b93aa321a3d946719669f0a327d66a117e8b93a71c4cd51c6a5)
(k 7 21 0x48527434df192850327d1b26ca30c94551f4793686c944952140d926a892a06c98cc5c8ca746190327ce325cd52749b8cc451318665a1a8bb14c39964599293a364d88b49d1b1c5664a64228d2747d374843c92f3b46c9b868b35f49092ec98c88c986b388a26bf13e8891725d4628c88a7d1b44d7e6aaf4618874ee1a4ba268c90d40d7b0f09f44c8d9966a91f1731566a5)))
(k 3 3 0x30c65a1717)))))))))))))))))
(br 126
(br 128
(br 86
(br 121
(k 6 15 0x934948f3ec9b46c9d28c738973dcaf2ae46c7cfb27d1b6988d4249138c9f2228dbdd565056639d1181a26bd264a9)
(br 129
(k 5 13 0x1264fbed0b12e87936719ce559cad311341da6bd015a0acca927499)
(br 131
(k 5 12 0x33ca322e2459e739527ba1ebf0ca56541294b93de4abd1255eb8c1cebfa0acc46a7c9d)
(br 78
(k 0 0 0x0)
(br 89
(k 4 7 0xab2f44c8ea5197a38ce746c9b44c7b41)
(br 85
(k 7 18 0x23e4899e4c93e4ac9f49ccf24448c7ce5265f6bf08d8f9364c9cae708f2e49927d7ee31ee728bf4592249a3e4ba364c8cf264e54d93e888b973c3c479c68d9466791325d232449347d1b5eb4c43d7e699ce51622215268f93e8d9324d9468994a679cb0b11f7387d94646c8d0b27d1f46c993957f09)
(br 132
(k 5 14 0x8d28e1a479227d9268fa268d93ed312523dc6699268f92f4ba368b91f44e164f88d519cabf)
(br 105
(k 7 16 0x19e72c2c3b91a73c7c3eccf8f9c6971f671c6c991c639cfb5e9329b11a728fb39e7e919222fe3e3ece748c913952e2bd23246364cc5c46a7c21a72afc997da3671c4c38d7e5ca8c9899e7187b33ce50e65fabcee73926234e78fa364c8bd264e54d8bd39424caf39ce53b9230d2662e4f8cf89c3c89a2e8f92e4c8b96793ef7)
(k 7 16 0x45d2644a369291e8f94a57a224fbec1ef5328e9311a9291e579225c952a327ccf7dafc2f5061124591a67afd268f8cf4b9324d93e2bc9726d4672b9c2bc919272bc8f445268bbed7e2fd9e2fccf4fa265288d2e54672c2c235114493e52922859464d8b491b234447bc3c9325c919ee49c6c88c2c4ba7c25d1f131cea393e51ae57ee3)))))))))
(br 132
(br 82
(k 5 15 0x49d2327c9b44d1b41c939364793247c8b4949323ef649c6750956899237298151a0eb325cbd)
(br 85
(k 7 14 0x11f27d1b42c9a91b134341ed1b2449347d0b27d1257afcb313593a365193e869ee7996671a74599a6639ce31cd32cd1f46e26519e672a1657a645995e519a648d0d35cb328ce55f8b335d0b3cd276393ea1)
(br 80
(k 7 16 0x11e9728d0721693b1c91871c34f64b9238d9ae8b93e5191723ca343cc735c9f3dce78385d10b2b45c9f3ee1648cfb28c9f72afc6993a869ee49cf724ef6132869c47da2f2f47d1b42c85b8c9f35d8649d7eb318651873b0d66f320e63a3e4ba36519f672a164d56713)
(k 7 14 0x4350b0e6af10710d1326d175f98e799ce236219e4e385acc8388689a1a61b944ba16869ee4793e2bca342c35c65baa4b075f822679b54f735c910ad0566bd20e7b98e5e8838e66a92e85a364d93e729ae639e5669d))))
(br 82
(br 94
(k 7 19 0x25c71c8c914451b2831345ca0c54a32cc6b92e9392231e2e117c6cfe2a7db9c38e4a478ab19e46489264ba36505468ba26598e328c8f7dc2c19e1e8d90f2ae2a8892f2ae16af11122d233cc9b2ccb95589125c9326caf2ccf36b98e1730f73bdc8d98e0a8e7494cb071ae57b231f0224892e9f)
(br 137
(k 5 10 0x652cd1567ae44d8d75995288946c70d55c9413958eab0972acf763bcc53d72e313f41e630b)
(br 138
(k 6 15 0x12b4954288923445725493e46dae83b1c59b3c5c952a30c7284e35cc3c49d4739c9f28d0763abc6b9e635d8e51a1e579c6ab)
(br 121
(k 5 16 0x2ac5993e519eed701ab9c8f2a5664b892942e785a3625e2225d464f8b3819aa4fd562adaec7)
(br 113
(k 5 16 0x12b2cd070f687b5c41cd7509ce43d0735d1e599524ba3646ca9819364f8998892540cb35c946c7)
(br 87
(k 4 10 0x1e4e51272a48f24cf739587739aec7)
(k 7 20 0x1327d9e4739aa1264f9aecf284b33951f46c9b7d88f9268d93e5991f2cd1b23646cf16672b9c9b818fb2ce2233cd745d1b27ca1396161ed4623e8d9ee738fb27ce733b3e1eb924a67a068d9ca7b898c2ce54451f0bb0323e8d932a1599ae3961e45c99285aac70d72471b10348ce54592e4dc3ca10d77dc44a31ae7294251c2d7240cf7444cf23651b5d8eab081966cf35d0f3dca35c8f733cb32a58f07)))))))
(br 121
(br 137
(k 5 12 0xb312e9a9aa59a367bb1c2e49763c8c35e8226ed763972ab11e63b0c5497a88a364cbec9b)
(br 85
(k 7 17 0x27e4fa3649a2a4daf46ba6a47cc39593e1e5473ddceb9073986b995a84919164b936e30c346d155e93b1122a5ea8c9f93e8895e95c2c8aa162bd152e52b28d86a92167b9864fa22c740c8fa36819aa639324d93a4f87bcad4271a2231cb930e1622df6b3)
(br 89
(k 7 15 0x95c5c7393a8a9eed7125739428aa364c8a93554622606889aec708a987718f5cebd1c68da2e4f8d7274bd355cf0b11e54a068aa3e4c9ae4d95e25c9b35dc611e579ae7945622c30b926cd5618578f57a12e4d9726ab0cbd4e8bd88952fb)
(br 99
(k 6 13 0x6192691c5c929c71b444439268dc0c91a23151428a9869f246739c65193e88af449a226186192ee748cf746cb9719aea91ce34d726ba2261abcd5)
(k 7 19 0x1171ce929aa7b8e73dd3ac326c7b9af11454e30c34ea7c46cf68a9a67b9c6a31864f936519aa71c2c274a34557217249a353e48e2213eb944606bd098a2a7db9d86a911e7da367b8e72449327d1b274d571846e2e9291e4eb4c49bec9b3dc9f39d72619173dd1b47ce7274c350869916509ee73ae4c3518bd30e224951128e1630d52af)))))
(br 94
(br 131
(k 6 15 0x9d12246a7c34dc65ca8c6b9268f92e24d0b4d9157388da16d3244c347e2e4e8b9275464fabc34d2b92bdc71847c94e348869a4a49a1661b8d1b236a344cb93dcbf1eacc43dce4e98ed5)
(br 123
(k 7 14 0x8724ce746cc32744b82a63a7c7d91e4d92249a36738d37193a5ca8c4492e4e9912349f8fa3648dc60d719683358991f2449326c9f46c9d888972e54648d1134c7b27ca3639ceab11e499366ba3e8d9ce8b92523cb97d93e25d1b26c9d27e2251abc1146125cd730c3d2ae82b3)
(br 89
(k 6 11 0x42c38cff1b40d1335cc30a3309357da0661a266ba447191744cb9446165184b926559a75518669922af7da063ec9125cd7292a0c5cb924626df671a8c5192e4d9865c9570317e5595e81c2dce3d)
(br 129
(k 6 13 0xc7274d511a9f18eab04126d1b2348f354ab27d72c31c6a313335d0d4d4e35c88d4f946e70c739d7528d0d25f395c9c70b)
(br 115
(k 7 14 0xe330c8d3ecd52fc8baaa71a744b91a9f1c65c98e8a92ea30e625da66188d8a917245f6504d54f946af0394f95e51c2c7da3e4783d5c98634d3b49d2e579350553a25d1f2fc8d8a93e518392bc818598eab)
(br 125
(k 7 19 0x23e92a36619a649afce31ae9d12e489c646a7c9392b49d0d5f93e9da2291a164da3e4ba366193a2366a91a8b89aac48d2745d1130ce30e2469ec9746c9b34d7ea311742cd713a714492e8d9364f98648d0b30c9788946af)
(br 87
(k 6 17 0x244a330cd544497986468931c512116719192218663b4e3e22cc331daa4ba36126714d89da36d38b84492e8d994d54e8c326d17888d30553f0f24e979470b)
(k 7 20 0x6523497354e309b45e1e719268da168886722a74879c625d1a9f22e5ca364e91571a8c2146ba2d2723498a472523c9b07a9124c6bc7c972471b097244c76bc4424e499c6d732a749f878c71ae46a2c6982a9124d1f1ae9746c9b0a0a7649b5cca9d446265188b1ae71c948f48c9147cc325d1b26c32a749f063cc5ae719371328e16ab))))))))
(br 87
(br 123
(k 6 17 0x97509cac338c71912c71729d27c49b5c6a9ca6bc445c912a311ea92567293a7391b50a225198eab172cf25672c1c489524e9264b9367392f719ca8893e6b99e5c8cf51a0eb3)
(br 125
(k 6 13 0x38d0d4fc9728cd31264fa222fd56b90be67c9d34c8f4b9cac31233951f25c9b43c43a3e8d9571145d7e61aa4488a958c9f46d1111e729529161972b31662ac9f2cd72cf)
(br 103
(k 5 10 0x39c409164f9562acceb9132a912547d0b5c9ae4fa1e51c1cc3)
(br 131
(k 6 16 0x439264b9368f96671b4c8f22a4b96685afc9f06f46cb35f9527193ec313e619c6a318671c3c619a634c934e9724f8d787952c71a67193ad5)
(br 89
(k 6 18 0xd327ca335d111a69d10e86952639124592692a224f9468a9ae5f922274a334cb925644a1a639165f92317455112a646e71724f8e325e5e4957e8885fa649f519870b)
(br 84
(k 5 12 0x1650b46cb92849731c9d1164c93a8b9cad710f2e5c685b9c19469435328b93a72c441adc6c3)
(k 7 19 0x13e3392eb92751508322cd787a364ea8445d2531c8f35c9347d1b5c93a2654223c739aea18a93ed31c66aa8c8793e51b9448c9124d1f25d1b141509224bc549b2751127e1e73aac4ad4f49d1b494ab3692e4f91b8a806d1f9192ea14457e519cac322e50a226a8a32849f444d75c89727d86494d7444c325d7f0b)))))))
(br 95
(br 113
(br 89
(k 5 10 0x3ecaca471b34c69a7cd73dd112826a93e699430b1eeab)
(br 85
(k 6 11 0x30c9f35e1f1529a61bec7dc8ce721ea6a2a7393e91c345193e8a9ce7bc4487a266a9724f942619af0b)
(k 7 17 0x638c727c93a99ae9e830cc7959a64f91a48c3e2a126619a72b899ce4bc43c8cc325e9134c95a7c0db540da4c9746e1aa10fb86a2a899a6a316b439869398e4c91e435ce7b9156b9233de362b687184c3265273dc8f35cbac6cc789861236c323c9939cf731e2239cb935d46112879ae8b23c9130c9728df6a90a146cd3a2a4a5151339cd5889870b)))
(br 89
(br 123
(k 5 11 0x13215663cc4e58f92347c9f8d91b34e2644dae51a0ea1)
(k 7 17 0x8b92e619caa11aa8f93e3551523ea130e466bb9c2449f34d1f30c8f91686a4651a5d4247ccf26ca354861c348b2a49924cd333d1b26e2688bec46c9b7d9ae33e2688aac8d98639c7dc94c3a09aa1ec3ee7f272a49134cc325d1b1a692953171269f12f1350a22504a1355113ec9f30d570b099a093d24cc36aa2a22f1b25c63b4d424f9ce33c9f35d4707))
(br 131
(k 6 14 0x9f39c39d3663aa41a6936388b42c978b93e18ed346e26234d524a8f92f1772952a10d722d27469324b98e25ed725ce7509724f89727ce761a8c354cf91c3c34cf667986f7)
(br 85
(br 133
(k 5 14 0x12b10e6ba2cc724d1f46c7d97267a6cc327d131aea12566a9ae869ce8993e63c448698e4f986a3)
(k 7 18 0x1168d91b51936fb44c46cd77d88b47d2389a847d9ce919368fa2a3ed526a9cb110734949b44d378f92b2452733c8d47c4966293c6c8fa2661a6e46186a1738d588bdc899134ad2730df64adee1ed1e49d22498aaa2661aa4918f92b43493509368a93e186a147e462a49f2651588c3c899234448fb549f394a17b9cec7))
(br 123
(k 7 15 0x45c28d0f33e46b92464b9268fa3645d1b48c9113e973961e26e5f2e49130d1f25d1b89a84d7173111178da4a4792273a3e23d2e6b8c3172fb45e222e536237231f647923111869745e1e26e8d35d42a911b23c9f519366ba22549cec7)
(br 133
(k 7 14 0x35c9733c8f1ae7da6cc331c4d93e639866aa26b934c6392630cd347c9724df66ba2e4c517898c325d3ea12564f98e0ca9b30cc754c441ecc334ccf2661a4962e4f8a163a8c45c8f434915182f35d364f89328c9f45d1f35d42e7)
(br 84
(k 7 14 0x11735c8b11a6794728e92c8e3630e2e8f91723cd74b88f4c8c339ca326536fb31c23c97264b95198e26cc333c166eb1b28df7130a330df618651bed1f8d90d23d174c9691ce654d98e8ac446187f26c72b0d1111e997d98f0f)
(k 7 18 0x449266991afb0693ca2a3949339d154d8fb4fae491a3e48c9334c91c5c699ca8bc7c9e8e58f9ae971334598693a36929264f92e69c349393e699ae8ba468fa65f614645cfd23234c325cd347d1b35d1589a8413e9b45573111aec723e618e57d93e6b84ba5efb35c7d9aa4bc5c51cc34549345da69f31d430f))))))))
(br 123
(k 7 16 0x18e9b13e9d35ce50cf38d371318e6b9ca4ea8448c9f43e2e71b0c8b89726ce738cd769a22a319e4e9134951135c9d28ce545ccf2e58635ce72851b0cb1128d1733d8ea91a65099e718d391a2238cb599e4c946a93958644d113958eab1ae699aa6199e31cc3394cf54c1c4e9722a59e5a4a92758e45d1f2e4c744d426b89d27ce335da62e49d35cd313b13284e3558619c72335e0eb3)
(br 89
(br 125
(k 6 13 0x12b112b9264679229b1ce449370b086b9cd5619a69d0cf265ceab13255c4c45d133cc4467aa4a31aae5186e3)
(br 131
(k 6 16 0xe70f2439266ba7292ae49d27d1527a92a2a34cd763a848ba2a6797272c4c6b99ea913e5ca8c23c9325c9945cd773b0c73a068d9a62a5324d8c335cd34e9464f9aae3)
(br 113
(k 5 15 0x39cb910d739a69d0b922c9724c918aa160c773dfe1a69a849f25e5493ea31cf1124681aacd5)
(br 85
(k 6 16 0x3c9224ba2a8f9ca8d93e4d93b031416bc4c298a0a4649a36549cac727d1395a8418689c0cd73cc4447c97394b94349d81a264fb4c73a3e8199e5c9870b)
(k 7 20 0x12e6a84b8de499126b92535e3f61394f2b90934f4e5434f29d27d1523e449164793e7398630c4b93e72a1a795c82262e8d9e50d4e8d38ac0c6ba4713186bd873b0ce543606898d30932ea06174de4fb9e56a104c8cf4f9ae8a9e5cf1122a89889b54a12e4d7638e767a8c5c9414e89f33d4634e2644d42889870b125639868fa364c8a135e1a2662e89a2a25cb98894647d9ea9)))))
(br 113
(k 7 15 0x1ac30cd63ca748791a9f06b4d9ab130d38788d8a92630cd3234d589a364e8e74f8c385a8435e1e73a16fb13e6aa8c46cc761861922839732f42d364e8d731e1a48e2621e8da2683b0d4230df62e546a909f34e1e8aa266b89ac3d0b548a14450b4ac4caa44ea6cb93549f3ed86ab)
(br 131
(k 6 14 0xe742ce52467286392667a16594d88f24c9e9953a6a93e48cd345d0b3562625c9ba368bc4c44da70b2746ba7c479268da1ed550869a4c9f518a1152c32749f28dceb9)
(br 85
(k 7 19 0xf24792e9da470f1af1f26d1b0d733d2523e1e8dc54a127c47c8f4d5ae67a366a9431323e8690324b7d3c9424f84bbec6992e4f9431f43e76e71ce4f8e7298d745c4473a8c678cf928fb4792e34e4649a3e47e228d9364fa2627d4251a070b1238193e444e56b92b87872ae5151aea128dce11e4fae495a850328ea928e16c31274362628513858c388946c7)
(br 84
(k 6 9 0x12e4da2a89b3c6791b4c96339ccf518a38588b234a31f68aa16d788867a368aae49987b0c929868d89d8889330e2e89a2a1864ca2b0f28daec7)
(br 133
(k 5 11 0x8ba26c734cc335431d2e8da2e4e93e89a84619ab1113e89a8c4f9a6cf)
(br 115
(k 6 11 0xfb40cc315b6192672a7a23c93394f29d1367d91a9f186499f64f8c3234d727e3e729aa4ea8448d8631c8d4f8c34d9af111266a93ea3)
(k 7 18 0xfb18e72c7d1b2067db0c69b5434a36229261f693936499a517619033ec8f24cf29d1f69f1a64998624ce53c8cf31cc3394d54dc4c4952724cd33949748e1e30ce53ee3e48c938d9aa27c9347c91c6cd78b93a34d2327d0346e2a30c8d23c63ae67dc7c9346d17274e535626a118667a2619e4fb0df66bc4445cfb6b86998e88b5d264f9aaa3))))))))))))))))
(br 94
(br 132
(br 82
(k 4 9 0x494599410f24594657acdcf07444c7)
(br 136
(k 0 0 0x0)
(br 137
(k 6 21 0xd73ed1a589eead175a091a928f9478fb91962215268f88fb5d2e4da164e89746d0d6998eab41c24a4b93a63aadaef335435e4a1aa799f749a0acc869065598e569e6a3)
(br 89
(k 7 20 0x11b42d17274859264e92e8daac2b49d2fcd5919870d23e95a36081a5a36d39188fd2d364995e48d2e6188fd2cc325caf8b93a6a93e5192330c9d27def0721ab112735481b7a0e49a3e2b52e30e364e9a6495ee504ad51962494b18588b25d1b27556fb1ce6b962f3)
(br 106
(k 4 7 0x973e5070a327cafb4cd448d24b1)
(br 121
(k 5 13 0x27e79929825852542e3661a2e4e92525c9b2bd1b45d0b2753e4958e7fb5cb1)
(br 125
(k 7 16 0x86a0e39b9c2369292a0e579264d52e9f15e4ba4e4991e919225198292ab49192273a4a34c9347cc3578b4a9292cd4f739d3e2bc9730d360ae699ec9721b2324c9b2bd46bf0449e64b0b21ab10c39fa468f9ce1cc4295a8b24c8d47c86c8d125792e2252525c9139c9347caf4d88925d1f30caf4f93a85946ab)
(k 7 18 0x489871b15e48b4ca59ce4995e39d3e8b873abca0a7c9d8598623ed327e4495f1b0f6c730a9d27c4b9f24f93b0b55b5c4f85651a2348b4ac9ba5cca47926488858796323e3e57b4d5a106479264ba3657ab4a3a464995ea31465792f171ee9f5f8a33dd8f0714911b2460ebf31cd721a9f43da635d56859eeff21ab1))))))))
(br 123
(br 131
(k 7 14 0x18e61ae49f44c42cc369a8c28e9228cb192bec2e47da1e89a4e4aa52469cabc32975469f6ad2de58861c94b17dacc3ed5a8f9664d9232cd465798e30cb927c479665ca8c95ac4ad2be4abf1232c5723ed5a5f9465794a8596648d0f27d132ccaf9ca5cd5)
(br 89
(k 7 18 0x46cc134c2ac9f17e932e4f39289aafcb98da226095ed739c5f9234ae4a5ca1634c9f2e422dce6993e91a3649a3f2b8b89f2e54648c9b28dc6889255294922c9d2e49738d115595afb047d06925c9e64ba364d93a51a226095a589f713)
(br 137
(k 6 11 0x43c49dbcd530cb7a1e69b5c88946619aab9282b10b92b51b92a22859ae2468d93685a22519ed5652d2326d1f34cb17cafc35cb946d1792a226095a5894afb)
(br 95
(k 7 15 0x2bcb13551b15e49c5c4966a9f1aeb6c448da22579c6a313f31ca327e4a88892cd51144aaca4a4a4fa22444c346daf0b246479224f92e5796248e368ba2285ab49193e56946589c6e712371946589ceff11f23e58c95c6f9)
(k 7 17 0x48c933fcb1354c116211ee7a49724fc6d1128c7391e579fe88aac24e4aa508d4455ead24a33926609fe6ab4cf908926c8d24b1b4451f25c9d27d5619c932349147cc13fda6183258588b5790f38df21565cc9586d71ae49a36719aa91a4a73871c94b939d3e25d3521e91a3e85c95172e55e888b95183395e49b5ca31125c9866ab8c9d4455628ce728325529294955a182879572535562fb)))))
(br 125
(br 82
(k 7 14 0x47d2792abc2ccb969c5d1112e2be2222d1127d36d710e579724ba2e35c9f2e53678c3c1c69f3c5a65794639cd324c73c7c9b445670b2161bd113cd0b6b9ce35e364d9e259aac494e7578609ce71b5d0b4da2e4f857b4c9b39d460cf2548cb946c9f24c73c7c9b2528dc5d67070d79493e519567388db4cb33c51128cab98c0c34d17445af13)
(br 137
(k 7 18 0x4492f49d0f4ba468ba3ebf26c2352746cf147d234457e43d36112d748d1b444f14eae4919e25c9368da8c61bcc998a08de7990a4ba16d73c51651aac5048d47d1748c9326d1b2ad7e609e2b11ae519e30325e8591a47a4678a228f9365ca2ed51e245d0b48c9346d5a559aab3)
(br 121
(k 6 13 0x9f18285a228bb5caaa4a35d6d8893a8594660abcd5136719aa2e4e34f94657b0c38e1e28e3630d364e90f25d5a5156d5649d28e2278aac929e2b1236216919268fc949d8b89727d6260a2278956b3)
(br 89
(br 129
(k 5 13 0x970e34792e4fa370745ca312e4f9ce8bab5111e26aa1ab122e88b0cab)
(br 88
(k 5 14 0x8fa468d926619724fc1c4987b171729d2ad0d12e4ea2e8693e69c2c5c9aaf1)
(br 131
(k 6 16 0xd31e2479cee30ce9124c9b0d356a5d1b1c68da74579aa69a37172e49f216919364ba368b9724fa8c4595e789268d93e27d2e5190d52c9f25e2ebf24a8d92659d2ec3)
(k 7 19 0x13e48b8c9326d233549734cc124e5fc6c8f9414352224cd347e571721a49982699aa47d2b8ba745f91b71a8c47d7e60a2f1124e5f8914ad0d25cd38bbc439d0634e564f8e38889fabc9345cb926d870b23693931434d346cf124d7e49caf1c6577391f1e2918b849afce745cd385ab447e4e459ceab))))
(br 88
(k 7 17 0x2372f27dc6499ed0747c971164b9269b45c43d1b5f8e324e0e3050f8b93ad30915f9ce4ba2e60b0c4f88b5ac8727c9347d1726d7e23c9745c9326cc1619cf0b1164b9368d9e24e9c6ab04dd064a5c9e269abc21a9f6998703)
(br 129
(k 6 11 0x46c4f43c9d2445c91b24497a5a2e9f0d74b92b276d725d173c53ed309b2751b73aac4da0e25c8d34cd739d1b25e919268dc1d1728d72c3)
(br 86
(br 85
(k 5 9 0x2249726cf10de4492e4d9270f1131b1127892e51c44519cf0b)
(br 133
(k 6 11 0x11657a3ebf1a69726c49c5c1c9265c95e9f1ae8f9c71112338cd32bc9b9fa2e88a8c2248f5f95e8f9e220d2e2bd370f)
(br 131
(k 5 9 0x39d232bc69a5ce308b6b95e7892343cc14ba6c5f9268dc5c5fa7c698af25cb99fa2ea3)
(k 7 17 0x10a45a24a3b049b23c3d93660c8c579824793669aa29108b6b95e9315e5f93e519a69713e57a4e518608c6e7194b99291e22493abe462bcd335d2249d268f87b4dc6c305125b4e74ba46489268fa371721a919363dbc43d93e22caf24c8f245ae8f9e24b9475b5463062f1113e57a4e468bf49caf234d74991e4889d91a9f8f9e24b8bf2bc97244f1888d72e4af25cf14da2f0f))))
(br 131
(k 6 17 0x97b0d1b38c69a6c6b8ce9f13e71a8cf10d724d1f9392e8d93e8584db8d460d51b24d8673abc4f925434e75781c4af2523c8d22d2725d0b26d232c71724cb92bd46bf)
(br 85
(k 7 18 0x2248f244448ae8b0be93234c32bc970ca3d8a3afcc339c8d3995e20e464b88923d270d17e35c931269193ebf44c6c5792e869aa10a6a9cc7b8d9869b21a6aa7427cf64b93af1057246893c50a4c63e35d23244f13552e1ecf18d844abc913c4d525cc34d93b111273d92e2fe3688a8c8893a8693e7891f39c9f30d7e25d470b)
(br 120
(k 5 10 0xaf17e9746c5f95e51a369b24717088a8c9343c9b45d7e71a7c98a22d5)
(br 87
(k 7 18 0x86b5c591c6305164991a5ca252342c5bdc71f34c42dae93a3e91a2e970e748c775bd1239d2347c9393c6c8792648cc11de3669a6c21e49a16c171b0c3898626cd345cc397a74609265ca3e879c6859869f1c65f92e4e89346d1723d73111725f9a6a3)
(k 7 20 0x2fce746d2548c9338c4352e8fa4e8ba46499c688a749386bcc52549c8d39e1a2148f3552743c9a9ce9391a898d8851af3b49897afe3e6192e19d7221ad739c933553a21a87a5e2e1ae4bcc433ae49d8891b4944ea231739d829f11112e47a4b271a71748c9b39d1b5f8d371982a312e919ce718bf39ce34d88917e93444b930c88a5d1726c4db04e74f894a4e459ce469a6929369197249afd17305470b))))))))))))
(br 82
(br 137
(k 7 23 0xc712ed718e4b9f2789e70f1ae79c2c0ec8f1e41dc952b25d1f49c4bc549d9731b24cf36b9fe4d8ff26e168894663aac11e91a367c89517282d743da623ca363c1c282d331e6303045a36819ed113cdaeb3)
(br 121
(k 6 13 0x4951540c9793e48a067cc5c57a065cc6c9b1664898257a364da2ae74448591e489268f936889f2ab3fc73a224958e599152450b2e5ae43c8f3c52347c9326cf9454b3559fee3)
(br 124
(k 7 17 0x34d1592b9c19cc127c8f2be1673b5c39d2723d6642cc135ce7579268f92e23d2324a9147e3639ca5c8d1f42c9746cad4d8e747c978b8e74fc1c23f0b454e76bc3c3c95e78bfc85a2a7f91526dc6ab15a5b4ad6b95703)
(br 129
(k 6 15 0x4cc8b39c43d364fa3e39c8f47e2a39e3659a2263859a5694a4e60c8d1f2828fc5426e831b1ae9f28cc78395731)
(br 115
(k 7 14 0x2bd0b26cb9a1c95151a62bd3138e168792e45caf43e3619c8b25cb34d8a0a1f258ab5cbaa3e87a3613687d2cc19295e21f414c62a26d0f3053e28f252bc92c55470726219cde19d16ff08f25d1b2bcb345936455c6ab14392a2ac7)
(br 131
(k 6 13 0xc72bc91a3ef11232bd5a63a5c6998f1b12e4998e9b09346cc769c5d1515a9f1fe8f91547d2e4d8ff8b95ed71268a93e48c9369c3c22a57a564797251cbd230f31f0df1726da6b3)
(k 7 17 0x11b4550b28d110d39297251a3e88b1c8da2a5c94685a229f2ac3cbfcb32364bc912ce448796395e60b4ca5c6c98a231547c9712f47da64ba2255a6d178789346c9b1268dccc5591259a368a9824992e889368b45c3092e9f2be16131bae443393e719e5fed7)))))))
(br 131
(br 95
(br 127
(k 4 10 0x11b42c93354b92bd131555693ed739c46da717)
(br 115
(k 5 12 0x1252cc98916469728596691a1a2528a973632cd0b8b93ea315e45a464d9f259a3e6b972c3)
(k 7 19 0xf131c45922639f29292642c929869b31e3eb12bca398e9728e63c6c6192e57a16919724998ea312b86a3e6192e8dc5c5665e63a1628d29498af479368f92e8bc5420e62479aa4898e8da2f1324a22c9147cc724d62579f30f2264ba829291e4891343e468fa36578a344c938bab43788fc8d0b2bcb192a2e45e26b32528f92e5793687a3624caf26e1661897c94c325d175993e2ce26d7)))
(br 127
(k 6 15 0x26648a2ead2669b0458ecb924c9d38e668ba8c5ca1a60c5499a2f13146f9123699ce8a93e45a2eaf0934da2e8a9f238d15435ced70b927e2e859aac7)
(br 89
(br 97
(k 4 6 0x23e579c625c9b8aa2ee7)
(br 107
(k 6 13 0x9295a48a3f2f2bc496968d9722e58f4393b171029b23656c4d0328225648b4e4a5793a8f9414ba1623ed32bcf9275038b91f42cc14f972e7)
(k 7 15 0x4ba364d91b25cc18ba0625c8f47ce326d1b8aa2658b4c6990b5792b23e3e4b9365192b224b122c8f26d1f25e2a7192b47d0b4f9414360640ce35cb9c2972f0e77c92741379234349124e5234e3e4b93e2bc9385815d227c95e4793ee742e2e4951728286ca49f42d468994145d1343606ad)))
(br 107
(k 6 11 0x26289a16869c775262719e44ba2e4e9829f0819826f24d0b4d93e8ba26ad09c92e8d93a6f69a16af)
(br 129
(k 5 11 0x15a86a5cf9282c703d5bc638ec9344cd58793e8b946c3)
(br 115
(k 7 19 0x48c91304718fe4b46c859729711635a3e4692e4894720c91274872251b47c8d719aa5ca6c5c92e8d9ab171624ea3647be51512242a2a7cc3c21e8dc950b8a93a45d29216973055a6a972af15e8f93625ce35c946c3)
(k 7 17 0x9d22c9342c8f354af10686a5cf10d55893a8dc5c8592e9295e234f14da3e8dc54a32568d94612a2e6ac4c42d2e8795e4351b25d1324e2e42d62ad3e4439264e9aa85982029aac95621272546cc12349d26cf151a2a4f9258998622d1b35427f419293a78ac49f8788793e859e2c70998d4deaf28c9d355135c893a36869e23c4b930516af2c55ae3)))))))
(br 120
(k 7 17 0x99c3457c6c57a7486aad150d399a7d132671122a88a8c7c98f0321e819f30b1ce8793327dc622ec7898e38889f4451338d4622d5631ce738cf381ae48a90b38c859264d92e5cc5439e2e9f86845c2c9b45e268888bc351326c86a7d157c88b8788593e89a3e51a1a88b8d56bf0ad604978b95622cb9719178590d44d6245e0638de6b322a1f331444b15fbfcd5)
(br 121
(br 105
(k 6 16 0x4ac8f3e4c742e2a4ea36ab2bc3e55e61c5c8b9cf032364962e8f95e8192e4ea169f08926c9742e627cb04129268b95e4bab4ff)
(br 127
(k 3 7 0x459aa89946e335d03)
(br 129
(k 3 6 0x236abcc4f945c9d)
(br 88
(k 3 6 0x2ce7f4192b8cc1)
(k 7 19 0x26d2548d1142cd504793643e5f2547c9342d5e11b6391e6a9870f42d3e4e94688a2660b8c9291a4ba1638c52e366f23c912e49745d0b4f892c6c8d47c9742d366193ad711249e2a51a164556728cf97393e4e9412e50b1171b275ae11ba0b5ca3356268888aa27414458eab11547c9d3544592e4eb5dce1ce499c68593e88b5d56b311657972859f28b966558d742cab4d5c689923888af44e1ead)))))
(br 127
(br 88
(k 4 7 0x38ce73e429182149848b226719722b5828d)
(br 95
(k 7 18 0x38d1b2366f22d171a671c546b9170b13345ce3519af132161a7312249723ca3245168ba3e88a364353ead08934d0b45e1aaf0d78bbe4989128a95e22d1b47c9f13e51b8e667caac2f85f434d528cc7459f2e7)
(k 7 14 0xc7444e309d24e6688a169b0e369a2e9f0e369a22a314681a4687be46b91663b9c22dc6af1c691922639468aa225786bd2c699c64da1638c9b4294688c4d0339caf99aac89a16479268da1e7389f44dc621e73cbc699c686a2d1744dae0d740ce3446273355899a2ed77c845b8d5ead)))
(br 124
(br 129
(k 3 5 0x4a46193e73cc4d5)
(br 86
(k 5 13 0x4fafcb3244938db8c29c2c85c5c85a36ab0972adae4d9831311b44c9b71a8c379cf0f)
(br 88
(k 3 7 0x4cc7a6091b0d44d0f)
(br 85
(k 6 21 0x23c9d1264fc2c256c32fd0b6bc3c4cc834352b495152cd27234bf42c916ba3e1bd272451542cb34ba364d9ab131a6a31c6e7)
(k 7 14 0x28e4958691afc9b274237255fc7c919aa61a4e4b93697849a46bf2d69746c9b45d66495172fc69a4caf4fc2c18295a168a92ed36ba364dc4c5f80a70b44e4abf71a8c4351f25dae89c3c48dc66b92e34c8f30c86c8d1f25c9b59841a524591a59afc9b091a3b8d460d73cc353a11e4391ae317f1747c9723e9b3049d4fa1ee7)))))
(br 89
(br 129
(k 5 10 0xe326cb11cf310e76193e58c3513444a30e339d0b6ba1a88ab4ab)
(br 115
(k 7 19 0x24e60a3f2b12b28caf6991e9397e2fc9d2bd2791a3e4d91735d2e58c344961a9390d8b9274c5178f92e47d3658c54698d324e6b8ba7c27c95b5c9728cb18b9c6b91ae479724e92e35e2a4d97e579464f95b0b10b69916ab10d47cb925e468b956c3)
(k 7 16 0x4acb925c45d153892ebf24a30d1148ca35f88dc94d38fb8c204af6992b445230af6ba4d1726c719a688c6d7e186bf21a9746d178a93e35e2651c2c1265c9c669c2d136baac494a0cbc8f5f92688a3e2ac49c951785897a564898286a3e85a228bb5c9b89ab422c932adc6b1)))
(br 129
(k 6 17 0x69a7ec345d0d1868bc4d1146ce318e9b35486a2e71a1e9f28c7198eab1724e9c68684da2e51956b961982e708d5cac46092b47d1759dae868d7898d788946ad)
(br 88
(k 7 14 0x2ca3ebf2449d2ac929253db8c34c9f25cd539caf2e47a5fea238cb946c34aa8b9274d51edc61c6929aa8bb4c9b2acc78987b87c2c1ee460bf99a361a1a6bf899138bab40c20e647a524583ae734c2a4da27419295ac1)
(br 86
(br 133
(k 6 14 0xe52313749c8f5fa4c91c7c919268fc6c9b1ceaf0c1699cf1744427ee325cd35f9371309f71c3c4c5ae4fa3e4ba36519ceab)
(k 7 18 0xaf15e8b9830f25c9191660a4e468e78f91e4987b4f8af49d4347c8d28c8f48c9124c9f8db8c4589f2bcc18792708749d1f34e46bf1ae57a6c8f2769305257a449f718e33054621e60b4e2f0d2464991e45da64b9464dc4c45a2f11044cfc9b48d2724c8d23c9f7192e07a32c961a518a0a4a919268fa263622e220894592e93b5d1f34c4c53347ce34ad0d235af3b4452324c1ed116bc6ca326e26ab))
(br 115
(br 85
(k 6 20 0x29622cae4ae62489128fa4e38d3e52d1a4795e4bc3c429a69f93e435126ac6c4897e7183da44af929aa9b09786a749393e44895b0c912bc9291ab3b8e1e4d63e4bc541c95e40c2c4ba8cc7)
(k 7 15 0x970979aa738d84bce7259188da5f258a9154db8c57a4a1bcc32bc9d235c62be1a226366a8d78bae43b9364495e4892e4790d2bc92c55c69f21a91a2e61a8c8d88b46c8f578af35d8651afc579824cd3e435470b))
(br 85
(br 133
(k 6 19 0x15d5f93f94a2d2507b45a3d231ae18a4430c7c479a62fe46c310d6ba5d1b26c6ba74428639c71148d1635cbf92986214d3479224d9264ba37151c688a7c8fa1a499c68a97e4d95763c4caf1a6a3)
(br 81
(k 0 0 0x0)
(br 136
(k 4 8 0x1371316192249c3c9f08b4dd1347c9b27d72e3)
(br 137
(k 6 15 0x2166244a4ed731c4ac8d31daf3b48c30d272452b4edae9d112930abb5da71f1431ec8f2453b6ba5c6b8d73dc6c9b09598e48b5e769193617d264ba3715)
(k 7 19 0x24669a73150f6252e334e5630e4e1ed3b468419ed1e263299295e21a69b8cc7918d72bd27354c323d2234d3131d26266719a6c31312250a63c948f2bd231a6148f2918f92e08d43692d713b6ba26360de44b5cb92fc974d8c71872b2244adc72305fb5cf28b11661a34c8842a0a4693c9435d2792a44494d330cf246a3c86c7c6b9725fa6c69a4c978a8ac97e61b8d3f0f)))))
(br 133
(k 6 14 0x49a3e91b4ce34449b354259c649a1e9f186af22e8998691a8c24cc7355c64d849922d747cb925cc745c9b43d3e45d1126e262249746c9b28ca0a224dc555ebf)
(k 7 18 0x22e6f2368b844a2e57a751f15e6ac35a6b927c378932752730ce24789b8fa366b9aa43c45a6c43abc93355724348f28e4365f1b354a0986ac86f1e48d354c326e5f0f4f84d98e8692693a370f35d82e3097878c791a2e49a3631d366ac4c27cd722caf355c644d0f91c4489a8c061cd5174553f0d699472d68d91a5c9ab2f444c3236298e247a226ba1a6aabdc6899132bd46bf)))))))))))))))))
(br 121
(br 86
(br 129
(k 4 11 0x23e8ba2252d1126d173e6165494659932d7)
(br 135
(k 6 16 0x72a3e498e52753e1f64da12972bd4a899fe71962cb15e7f9eed304da7cb13fd96ab39c8f93e49a2e8595e58be4f1)
(br 137
(k 3 7 0x9394a7fb2cc13ece5)
(k 7 22 0x146559a67b8a38b8fb45c9347ca33c4f7888af45e16d70b9246568f92e84847c9b274e652a7c8b244b928c973dda6126b328dc62864994a919228fabcd345cb37d8f734d621a6d711a9f2bd1128cf7859cac122e889364b8e50fb88a34a526ca9578292e53e27cd7599e23c48b91769a2278d66164955671962cb0d33dc9738cc16b8d3658cb5491128cf1579caff2366ba46859ca3c4d72ace32c596f9))))
(br 127
(k 7 17 0x7d13e27d2e54a367bb5ce34444592e4fa6e69996ab1c67b9a66aa8d0f23e7ba4688a1271a1e6ab043051128cd543dc678abc8b9564adc6b112f4595681a36888f130656c711148d8e8f9968d9366a91b87a2a7190f2649b444e3354d7608659eec74455209d2a58ecb5885094aa49a3a1a225cb5ccb55c4ce5)
(br 129
(k 7 14 0x698c334cb187a7c4dd42609ce4d9868b91788a2a2528f47c4e96663a9f1b45c8bc551122e8a9869f5c859b9c9b274f13e54647c9746c991a69b1a71713659c4459bc498b1ca35287d25c63932f139c9b45cf9454c328d52d7)
(br 88
(br 120
(k 6 16 0x28523235c64ba2e6ab1c9f06591a4ba2e49a2cab3558f131c64ba2a6593e6aabc22c5ca1e4695e85b8cd3639aaa50e342c9745cd52ad8eb339c38d8e8fa364da2e7daa4f9)
(k 7 21 0x7b054a149c9e8da4891eaf27c45a46a53e49b2a48ba1e8593f1f44cc30f98da262961e6a95260b8c85917509824fa266a89f65bec619824f87cc94c144cc3659f66ac242bca944cf971a2a27d9627cd5638f969aac5591b718e732df63ecc335612b3166e518659bdc8f9566a90b43c9b275c62466593a85b1cd5899176190b43d25295ce6990f42d1b30cd572887b54cb34df63eccb4549f1a6ab3955eb9))
(br 96
(br 105
(k 6 13 0x13e7da96563ed1f2662e84b5d0f1224c9464ba12e713a4b9264f9964c8499024f9328da949d95a12c7216f73e4d5)
(br 125
(k 6 13 0x93a8d1f25c4252e51b0c95a12d72129f44c59a2e4da264ec44a512f0f1175293a59a12cb2924d91146c2ea4d1f26d0b959118b8e34253d28d8645d1165a1e2e5caaf)
(k 7 20 0x45cf9394a34247198e7b96638cf7275f2519aa84a5c8a93e6a84fa2ecb3554a579f30f24e8d8f72569192e84cf6222cd323548da23375193f24d2b283352351148c51a2c9747d1b8a8b92bd4a59d2b47c972e5152be1687b9c21caf22c934ac894a4979264ba3e8d245c64ae622625ca4e8fcac9128e222951f8ba362cd313e532859294e87f28c992cc9125caf274f9147154fa12d7)))
(br 105
(br 123
(k 3 4 0x1f248c9509)
(br 115
(k 3 5 0x11b42457a168bae49f)
(k 7 22 0x294f13950b0519132f46d0b25d8e7d849a8ccb46c9d47e2ed743cd513f5c98e92a464e9264ec45e3e78a4a4b91ecb8a8d74952331e364c9360a58ab2c9b4f94624c9931dca494c72e49d4bca38584f89fac93acb879f26aabc285251432b45c8d25d1f6ba1e6a95e7cb0c1966192ea13555f092de3e53a2172b494f125d8e46d1f2bd0b5c9468485092e4d93a7cabc92ae4e535596ab)))
(br 101
(br 125
(k 5 9 0xd712e9f23ef11176b93e88a12c32cc9189293a8987917888d78494a45d1f2cd0935cf144616af)
(br 89
(k 5 12 0x23f232ac972944bc5c63c4ce51e255c443c64e7c95e88c2c939564b9f257a226ac24c3)
(br 132
(k 3 5 0x55a847ca2ea5444d5)
(k 7 17 0x9f26c4b9aa71ab30b1af170d747d0b4693e4dc543da2e8592e8f9ca4e9366ac4c4f937110e545d2ec31ae24c9d6398672aa49590f509524e9ca6a872a5cc71ca9b274d589a222751571aac1c630c3d2e6b889a1688c3d2325d17394d72a4ab63a9487be491a3e479224f92e619258b9493943793e50986acc961e45d0f2acc33962224a719ae78892c7c8f45cc39ea85f235471a4a6aa1e63c8cd752a16af))))
(br 124
(k 5 9 0x424b35348993a85b8c8fa128d93a548a92748aa6daee743ce5)
(br 97
(br 87
(k 5 11 0x42d1525d1b2749f3dcb3444174915985721f1f11e9d2ad0b508e72649d549ca88946fb)
(k 7 16 0x8593f23d0b89a364c93651b5c21d524e9665192e28cb9246224c8ab275361731122b1b2648da2a9b0b98da75c6e711e548638ab929224ca364d53a73936a924a9f445c70f3949893e4c4fe859662e454a3e469cae735e2e39c7f42cb345d3a27d4645d0b89825ca326d724ca265f38d0b889356a85ca968595672a2e4fa5e1efb063cfd426aa22739ca1c6e7354fb4456709))
(br 99
(br 106
(k 0 0 0x0)
(br 114
(k 2 3 0x6942ca3)
(br 85
(k 5 10 0x15f1b42c9727d092164b947373c44e92654a127bc4d11)
(br 115
(k 5 15 0xa94ac8922d291331b24b0925c9b972a1274f145442d724ea7c42cf15cc3d11)
(k 7 19 0x257172171b28c9727c459252a65e4b88d25e4e4f92b8bbc478972116b90a997c962a2850b8d93a7b93ee30f29a8e32252716644a648d788b39185ca4af1498e32352e8d8f148cb325d1b5184694685ae62e4e854a4af11c72326445a5d1b24a91a37150b37892e8d9eea352c4c859527ba631125e45e4a91abc53d168da4a4e92e13a8b27d1b42c9711e9193a5092ea910678abd1171c3c59a266ba2309)))))
(k 7 15 0x284a545c8d27d2324d1b08f26e16ab15e29e57b9e16898af15f3587b8c519664ad1e4e8a347ca14f89f47e2e4d4a32cc9f25e2a49c8d25659a4f1b38d1f27c8fc5c59a6a54c56221672528d373ed1727451c56264ad1744d114561612f9aa249712f1528c9d2cc9f579eed7)))))))))))
(br 86
(br 129
(br 81
(k 6 17 0x25c8b8594449b7db041e29f48c917da264ea1a549c6cb2ac73a2ecf09f26c9d44ce36599e33e1b07182679c6b31c6919e255be422e1b0b)
(br 89
(k 6 18 0x4f962439264cb3c7d9331720e4c9371311720c9d6792f1135cab052bec992c4e567b9c459324d9ae739ca58c3469a1a5599658c2c1bd0d39ce567aa473a2652a1655be4f111141dce699f2e3)
(br 124
(k 5 11 0x13538cb12ac919569992346cb145a2e4f9c6cb1ae9195671c2ca915299916f1)
(br 96
(k 7 16 0x11733d232ce9d88b89a3e6793e8bc3d1119e95b9cb11a66799632c9b94c1c32e1e73b8c919170d1ce67a4e46e9695a3e71a1b0b1ae739858d93a35d3626e26729961af3148d1f46ce745ce521e839ae69922cb9494b26d17276224a52744c8f48c9132c9746c9d2c511869c6fb)
(br 113
(k 3 3 0xd32a47fa0ecb)
(br 131
(k 5 10 0x739ae976999e4fa26b930a54a2e6b99e4fa26cb08d514e55c9970d)
(k 7 19 0x8d274459a622c69c5cab4462621e549ce9726d1727c67937112227293619e93952973c4e526eab1312e89a22ab7d8cf25ca926c67c449f3fc58a464db9ce58689f33d0d85ae408d48d273959e6bc7d2e4d88fbed56788ab33dfe1aecf3fd1739626156cf3fd171e272a7e2235c50e9689a5c9d45cd327c6bc444fa4652ac61e21e4d9fe78d0e1a1ae88a349b5493345c9d3c4ff2c616cb)))))))
(br 85
(br 136
(k 6 16 0x72c247fa368f99e4c8d738d232651f33e2687a16bf155225aeb90bf9f91f48c91426364c9364e9c689a1e52bec4ca16739c65cbdc48996678cf27ccb275f671acc659667397ef1)
(br 123
(k 6 16 0x1331224ba3e4d9326993b1311a959f24c9a64e93f0f28c2291346c2ca539c4893e5191e8f9630909f42c9944d7e67bec329a6b3)
(br 125
(k 7 16 0x2fc9926c9583d4f93a789324dc6c4fce74592e719324d93b0d21a4d93b131ca91922498d725c5f8de7b2461a3962626a91922899ca898d93a78a8c659535f93e35cb138d2e263298d9324d93a25ce589c3ca52d28d83496285264aaa5ce78694acf25639c9338c9926c9d3c61a5299f0b24e4593e6599eb3)
(br 127
(k 7 18 0x19e5cc6c7291b5f8f9679324ec4c85972a30bf8d9a622c9733d2334c9926e267193a4f9cf0f2945c93a7c93242c9726c9d27dae739c669c34519c66997ecb2464fa3e72a364c9455049f34dad1ae698d3a0cd4a565c247388da3e4d93e4eb5ccb959a6f1)
(br 120
(k 5 12 0x5cc6c27e469333b6b9364ec4c89a467ca8c5c88b499c64e93e73c3ca51ce6994b0b)
(br 89
(k 4 8 0x1098f93acb33c67b9c6788b5fc2ce3)
(br 132
(k 5 11 0x6b93e5884bb5c9f2c4d39a94a72c3c1f31343dae7388d8fa1618532659cabf)
(br 133
(k 6 14 0x2e4cb24f1f26c869f31b264e32747c9ce67a7c25cd767c4ca3256126d747c9d659c70f09728ce365a942351f27cf995a1a51a26bf)
(k 7 19 0xb13e49926c9d12b49ce5234a3a4f251465c91a67a3c9346d1f1f299275af130e5234cf0f950525394decb2fd1b47c9b2649d6b9ce4f8919324fcac9d71c3caea4a479ca35ce365a948d93a244e71a6cf25c9f3e499274bf8782fd16699ca4b99e4c93ad7898e727546246659f24f9cebf275c70d)))))))))
(br 120
(br 127
(k 5 10 0x2364ad4143d16cb39c2fe2e88a8c9c9328b93a5ca3eaf2949493ed3)
(br 88
(k 6 15 0x45df6719bc9327e4a85afc83b2c5f93af91072cccb5fa731317e73c3c4ba9428b2f5f9961853e4c9662fcf98b93a8983a922d324ccb2cc9b85a1f0d)
(br 124
(k 6 16 0x43cbcfe155294591e549664892ee328c51a7d0b43c2be464989387a365f93e5553343e1659b2ca5)
(br 89
(k 6 12 0xe3444859ce7184b4c93e519523eca935ce738d131ce6b93e6f0fb5c68a89c44739ae71a36a3d691437a22ca93a43952cb)
(k 7 16 0x9f44ca30fb4962e4eb4c498930dafb8b92e4f91787a2227cd35c911738932a546bf21e8fa368893a24e26cb07db5d1a38c42a7c4993e751267193e992e4e75f88393a9f15f23445132fd9634ce324ca912ecb2e546246cb2fce787c342644b24c99c6c972e57e4ad9617e739c649cac5fc5d1b2649b4f894afe2232c43a5d1b2649b39d1127d5e46c9b444e744cadc5d4632ce78794b0b)))))
(br 124
(br 89
(k 7 17 0x1af3512691c1c1964e58c349725e49a3f1b44c939ee8f92e8d9631727c719ee5893f0b28c58a52e5093719233dc9147c9f8388f9eee38d9368ba1a0ea652c6168990b5192572b04299627b8859962e4c93e729cecf296cb)
(br 101
(k 7 13 0x23f1b2bc9727ce342c4a4e54ba2657846ccd1b44cb171c8c6793e85c3c28c719cd0b5fa1eff0ff3992e719628584b95f0744cff28e462fd552fe8b936ff44e1f0d2465048b45d0b87aa45793689a3e529824ba12d7)
(k 7 15 0x35e4ee31c72343c87c2c87c3486a4a3dd1e1cd2749646488734992b8f92e23d0d48c918d93e0a97192267a2e7fc6c6b9fe3fd1a67a464892e33e2f1311a6bbdd4649c9727c4964e9313e869ee8ba8ccf43e16234af72afc21a7bc252523d0b244e727c9971a1e7299eb1)))
(br 123
(br 89
(k 5 9 0x424934440a5f689cd4e529488b9c84b5c839ae699263ecd72bce741d9e60887265ca65)
(br 88
(k 3 3 0x2fd092568d)
(br 105
(k 5 12 0x3fc4f9464e92249933172566bc4c499324e93e51a12959ff0b09f5f98289c3ce710b43d2707)
(br 131
(k 5 12 0x2364ea1e5cbed13049bec9147e5672a1e4fafccf424e3)
(k 7 19 0x1ec8899e935fa3e20d3e2fc8b8d93233cb947c994d93afb0bf395f64da2e33d3b130831529347c46a7d1b2649b275f67fabca29ca0e67b2bd1aa302351133d26bf11a9f2649b275f63949b89892becff57c3c499467fa6a7290f6ba944588d22ccf2bd268f8c122d2e15e938d9324d88d5193a54b9c879fe2372b27ce74457e60b8c4ad17578fb4951348c9147d1711a8b9fe9f28d7f09)))))
(br 127
(br 87
(k 7 16 0x4251b1968893a4f9a6e317e469261ae3e4b9322649d444e74d94634d3f0d0bf26c9d27e570b1372649d39e5669897264e786c3c65a364c9364eaa4e522e5c85ca3672a349928ca527646739522351b34c9939ce55fc1c59da687a2272a16cf)
(br 101
(k 6 17 0x13e91cac8f9268dc5c9d44cd71c648c446ba270f42c939c6919228f90e4d8d345d3e13e48d2dae4e87334cd727e1e8992788a170d21e71a4e85a3e6b926a911b46962cf)
(br 132
(k 6 13 0x2468f9461292648a2e4fa1e85b4ce708b35d1f9593e16386a2da68d9321239593ee346e1e889ca2ab0f24e16bf)
(k 7 17 0x45c8bc1c94a570b11726da71344483a165ca8c699136bc3c25e6246e2e4f93245d1319f232451125cb939d4685afc4692272893358bf45846a2e2e076729bc9d24c8b4d93e7389b1366f13673a2c992744ca7e1613672a343128d69d262617e67c2e2222e4f9ce45d1160a35461168b93ed339e1f0d043d82919228f93ebf95894a222fc9b45b049f8689327d465260ee319e519ca22e8d38d7ea9))))
(br 89
(br 113
(k 6 14 0x1264bbec83c8c2c57d83c349b47d1146cd70914ba36d328c47c9734d35919ae23e6ba1cb124cd325e1a34c8748e3649c92a1b1b34c97426164f854a649325c9f3ee222248f25d46bf)
(br 131
(br 115
(k 5 11 0x2448727c9333cbf13e4ba127d9aea3394a52bc5794628d9ea9)
(br 84
(k 5 13 0x33d1bca8cfbd8cf2565947e4649bec9712f132528fa26d726ca3132e5)
(k 7 16 0x32c9d24cd734c69a6c9933c6793232a922c5231719e4ca1225ccf5f9369f19e4e91e33d36489266ba364cc4ca324a9db947da82a506565467dec9124df62464893acb4b83d519324d9ae6989293229589cb0d196608cf7d92e1826f8d9324d9915051319e4b983498b94b644992744dda62c59649933558693e33d41519ae35c8b34ccf24517264af10e971232bc5ea0c6ca327d7f0b)))
(br 125
(k 7 20 0x6597e34cfe49d053d1455f99709091a12658a4fe549268fc6c8d93e69a649b22e6593654a744fd7e8d93a65a2e4dc44bd9cea3236519a713394a503dad2658d93a4d89bc6e2673b3c5f4caca8cfbd9224992e5be36264cf89936699825553e33d62519cb0d0cf9892734e5624e579bc918b94a728cf65a264fe22444a5518cb394a3548cf32d510cf34e8b553061b0b)
(k 7 17 0x11728c9925ce534c9d1a66789b47cb135c67afe1a52b9c122849949727d7e4d99612747afc972649b89a22518d37294a25cd327ca57389726c752751132ce534c0adf47386b99e699957e65d561b0b0329221d61b0b1274ad1f42dae47c4c9728ce55f996a9))))
(br 88
(br 132
(k 6 18 0x9a8f438a3448c9332d7f2b09723d7e95a1a9f26421b2f5f99691941235268f9364352e4c9cf0f21a4cc5c9d0e31319692a94aac2ce5)
(br 133
(k 7 17 0x2346991f2b19e9495586a5c95a4d1f08a34c52a0a7d1b19e72a6472a6c12e49c351b172829d2aa4e8bf95936e308b699314352e498d38f93a4c93671c4c8b9ca4b99e4d9c70f1c698a82a50bf958bf2e62e528d389a1ecb)
(br 134
(k 7 21 0xcb38c99274698f4e5123a187dcd47a72d4433c87395234ace722df69391e246bf658e74ed268f8e771843afc8f34c9347e364c8fb24775304e704a72a3e609cf298787333ce725643beccb43c998b867b96260c5728d)
(k 7 21 0x17226e572317e35c5d1f1268fc6c990932657e6787293e60a4e0a64a48a468fafccf8d869a7c5fa4d1f172972662e5053afb22e4e8919228f93e67c5df6cb13a4992e8d932274b93949b7dc4c49df6959ca46982478cb919221729f23d261f683d563e4b8a0cd494a4627c53258d93232c698a53a27e2e1a72b8990719725529cf0f073c3d1395a0ee3))))
(br 113
(br 131
(k 5 12 0x10b28d0f37a8642cd7439264ea3625c9f659cf0d)
(br 84
(k 6 11 0x9f9370b1264d99685c6c9912346ca3244cb5fc349d0a4a648d32d1128d1b2457f131268f93a234938693f42d1135d3225c8d2451f35ccb24c9b899cf0f)
(br 134
(k 7 18 0x11b44e46bf030a4f2f5f91e23e268d24cd312791a5c35d1146c915f9968fc2c4595e990d324dae4ca269b1f649a749f0939f82b92e88a35824e996a310e6598293a3e4895e4b93e4c9a63046f6bc3c85a528495e9393e48a3e22caf49c9147e46e7)
(k 6 15 0x12e4ccfccb2e449dce499324e846a1269c6c912b69191e48c44939326bc7c91c3d7e4f92334c918987391a91a3e84abc9944d4a44ce71324fd9e16216af2749f44d972b))))
(br 131
(br 132
(k 7 15 0x7b69a349319648a6ce726425293609968dcac2348525caf5f9222fcd724d97172364dc4c3a9269d17e8d93245cd765a7c12e4f95ebf4684ba34af8ba8c22e969393e8da1e4992e8ba26e514144d96a5)
(br 95
(br 133
(k 6 13 0x11a48a36d3256a3a4caf25c8b91657a64a92a695a2e5787b5492267a36cb27c92c4c86a4a919224ba267d90d244af25d1b47972a3)
(k 7 21 0xcb4ae468d0e5a3a4c979228d9ce6bc7c972569933cbe947244a33968294c5c92a7c92c4c25e699ae8b49e6633e2e9291e0f68b23d9b34e36489174988b99ed32451b35e3e1966ba1d2e738934c87399e94916939966ba349325cb95188d4bc994fc3449a3e4b9326b93f0f0d321d0f919ae49a2e18d2e2826f47e364c9172e4d3519ceaf))
(br 87
(k 7 22 0xde8d041a1cd734c9ca4e8d37bec69a7293a4b23244931597d9399191e6b9231f0c648cb943a5c9ea4f1b26432ce64b92b8d9329b2747d9965ca8c4992e4e9968d93251a7c959ca4ca947d9966092e8d93248ce55293f0f39c85891a3596a9)
(br 134
(k 7 16 0x19e930d73791e5c9ca3ed963ed0e9746c990de658b932ccf3ee464892648d258f869b5c9147e364ca6c149825c9ca9d11e4b8659828d9226f24c37c7c9d4d9330f04bb2ccf23d1746c9d265f69f0d34689f26ccf659724ea8c45c9b46a1ee7)
(k 7 17 0x1ca4db2c2929898273a35ca971971b264739a6cf19e3b91e4f4a4a1673ca4874ba364cc5c32d26679ca9d03491a8bb2ccf265f69f26e67a364c9174c4cf91c4c1af258b8732751733d965ca8c65897b5d364c93e2359e73c3c33ce71dd2632c65a3448d1f6591e48837b4c8f949cf174ba364c9392e4e725273cac994d8cb234b9518cb20c972353e4dd1b265238992547d1b264e717267b961ea5)))))
(br 132
(k 7 20 0x65a1cc124e24d7e8d12e8f2449b17e65c3ce7246991ae48d1f5f92248c9347e1f2b1a673c5c24a8da7673b0465a5c5fc7df64c8e787a7c246cb47df68b9ce9d05fa3e4ecadf7111236992222d3295a2e35d3a4dc4c939264e93e4ca26888d339d1b275498bc2c8681a66bafd1b0d7da2685a8c7da3688a26e50fb659cea5)
(br 84
(br 135
(k 7 16 0x46b2c65a22a591e9347c9b0cb3948d2451f26df685c6c99141929ca468fb2363647a46489324ba231712e32d27394aaa348f11647a5c912649b7dc341f6cf26d969d0972fc8b49c8d2448f47ce52649b7dc4ce7)
(k 7 20 0x19e46946728b939d2e48a3e17e4199647a34cf28c93888a324d1f8d9324d8cb4ebec33ca31969319e9d1971f27e8fc6ce52649b7dc4c22ce517e45a341a48d2fd5e45a531123c67a46972449d1559a91a9291e729231317292a46579224ec6c9926df62fdce1ec9132c9b2e5470d17e35c9b65865a5d3f33c998b8cb4e8bf33ce52649b898bf2e5470b))
(br 133
(br 95
(k 7 23 0x8735c8d4ac5191243a56739ae45a4e48c34679467d9228f0d32461b230ea1851a28e4e0bd1e9347c5191e8fabc51d232451f86a5c2361b1b1264595e9912747ccf7d9a649a36cb2368f9ae5c90d4b99e4ca7c22c9169a4e659462142f47a462630d4b8fb49892c5e3e34c8b4cc4c24c659ec912e51f27e8a32e571124a48c9145cc19599f0f)
(k 7 17 0x72a626992efb097abc9b11acf7dae433e2eb3b2c959ca9d2ce658d3729258b8cf4c53a9f19f130cb95c44495132e4cf8ba8c3ecd392a2259e561a65048dacabccf46c972662e3953a2b2cb4f9cf0f095a46fb22c9b23c69c5d1147d1a0932bdf65ca228d60893172af46c9b659554e86b95e7299eaab4d3e33d461ae4523e4da35cf0d))
(br 134
(br 135
(k 7 15 0x24648afc1e8abca51a33d3b8d91e9347c91a5c24c912fdf6698bf48e36af2641966f245ae24df64ca6c9a9ca49d5e47a4648869d4d26122654b933170cb329ca9d2a2989514be4a479364e932196729dcaf69a7ce7)
(br 81
(k 6 19 0x9125c9b27445d272bd7e69a6a498939291e91922244b9395964b85f91e659ae8d8d9364ebec33d17244b9275ae4dc4c2467b2449b7d9ce4e97311)
(k 7 18 0x23525274e508d458bf33caf4992e2fcc1494e511a57a2e3633d320612e51ac12653627caf2e4934a4e522c949ca45a342e48522e2e971ae4b91657a3c9115e5c98272a4a48c6c9b6993afb045a4e91922971169327460a469b265f7130579ca459ae873048ba4e458f68d4949134c67a4c92a229f0751b4ca609ca46a4a6992227d2749c6c244c134cca72a7449d2e919221fd3a69c4df6cb)))
(br 82
(k 7 20 0x5c8af0676b93e73d064a4691e2bd2932d222be46679252e48d22c9128da68f8b94b932fb1252bd468f9324d89f4f4b9117a09732515e9148ce71825c9ca45a4e5791e9347c9926c2349134d965ca8df71b08b99efb6b9324dc4c1968d23d232449747c9b2bc997d8fb89c445791e9192289a3e3ed2e2be364c867cc52b265364c62226a659a6479ca8f95efb4f9cf0f)
(br 135
(k 7 18 0x11109748ccf98a224ca34919264ccac46a3619f353957e47a46488891825ca2ce533c8d060c95f71b1728f4992e4ca231725672a229d12b21d1149ce5234bf10a4ea3c729a6af2ab1f1173950697087989179293a8f95f1b2649b7da7c4dd1a95c4ce7)
(br 81
(k 6 15 0x182489ca92972fb33c4f5252bd231235f9ae7323cd32449d26cb97dc6c2e62e4dc4c6651748c917d91b899365555e4e97311)
(br 136
(k 6 15 0x11765916113174691e33e464888ba3446a3c45abd2645d2e4d92b4e93289bec4591e9195e4b9224ca3e4e936e7)
(k 7 22 0x9f93f27d0e4685cb4ccb35d9e479252fe4632c654892522444916633948d33c8f11aaf4989ca34e78f8bf3052723ce7394b94b9324d51f394b93053afb0af0c13948f2253e57922d32ee9e972989ce439ca4491a45a4e45d5e47a4d1f13e9912f60a46489329b1538b9ca459a64691721ce52248d22d26919228fb2c3049b39e8272a75f71b1a64ec8d2645c933177d93713)))))))))))))))))))
(br 123
(br 89
(br 85
(k 7 23 0xd713a5489d8f936499ca13aa126c4caa4e56b9f31b0874ac8917e8b24d1f3e5ae7d92e729371322646e62a513e61ae44f5054593a52973112369897233e26b11366b8c38994a889730b2368fa2244d0b445ae67b1c4e9628894b0921249a168899e619cae724684a2252b8c4f8cf339f2d3)
(br 105
(k 6 12 0x21c40a7d1305d41ce360a26fb2468ba2627e62b12468b94298a12a50f64fa265188752c2c274bf2c62e4d8a583a2663b3c89a566b91e609c651ae4e7)
(br 92
(k 6 13 0x23cc1444a325e8595e60b5ccf3ec889269199e519365094a54b9c739824994a5193e889f6e32368399e4f8c747ac46ba0a63a2e739c6c3)
(br 88
(k 6 15 0x1cac892b48e0a30d4230e264d93f072368ba268590520ca130586fb29461b9c73b8c829cf0920ecf18649849a56bf7d8e58993e7c94a679cf31)
(br 113
(k 6 15 0x4acd7073c7d8613e73b0e7a63a7409f7db0cc78da1221c9f24c9d35c9739c49a12579324f92ebf9ea851113ea320a8da948f94648c9d24cf926ca38da2252aa484a7e9192e4d98e609af07)
(br 115
(k 5 13 0x122813953e175266192ec113e9ea74cf19e88aa427ce56094254a8ca5)
(br 125
(k 7 18 0x97c5c72c6c9327c409269fc1c39a525cc9fa5c2c4ba0a4ea6c2e8fe4592e72a46579328589f25d82bf13e44a0e4591e49b3c0bae533c9a9ca9124d86578cf4c88f42c9d24ca18baa49cc4c549268d95e27c892bd232a4996797e8983d4e663110932fc9161a270928c9a926479365793289a0ea5)
(k 7 21 0xc3284c131c8d989499cb2b017e7b9a916c328cc1274e533ca531e3689867a36bf295524162227ccf5784993ebf24e4e9225492e72a845f9cb132951185b5c48d7e4b90b414976093a2fc8f92ec1275362fc97508c12049d33d3e12549afd2333e2652923294a1518c7274a327ca533d5e1ae5498f0b1ae63c6c9b33c91a749f44d870717e83849cae2651a0a8894b09))))))))
(br 85
(br 99
(k 6 19 0x47ca13948942c09b3948d28eba6710b47cce8d947255293a4f97e1ed8614a9928251c94b5c7c9d284c35490b4de2257a12d739ccf)
(br 105
(k 4 13 0x4cd0b4953f6b9ce91a3e58936b93fccf)
(br 97
(br 115
(k 3 4 0xf926d111ca8499efb)
(k 7 22 0x2465cb8c4a57e8293f1b28239646469228f93a1aebf6792e8d9365cc4c72a3e6b8a1244a9396363951b8993a71bec6455235e625cc443e57e6792e1f2bf33e368293a4f8d588972a307da5271a468f9424f5f8e34d92e6a8e32e48b25cd59f8bf48dca3553e8285454989afdf21ae4fcc6230f09b28df688a1f0b1f2859ca5199eaf12e1aebf354af43df309113284f95f9052864a5ca12b1))
(br 88
(k 6 17 0x12222c91959528f9364f95e395ce8289f10591c94f6bf20a5cb3c5f93a5799e4accf396270b0728f68f93667cc57e71bfd0917ef9)
(br 92
(k 6 17 0x12313e579af1b1f691c4ce71af111caa312b7195e918892bd268f8e54b92b8d9364f8bf4ee2673a230f11a27c88afcaf99bfc27caf224a34157e739ff0b12387a2282936859cecf)
(k 7 21 0x1238f92651b8c50a0b1b11b33c98cacf99a899234a1918572a52249a3e26a67aa5fe4dc4c3d969899128d844b5c8f4591a48a468fa0a7c8928ae54c4ce324d426a93f0f1ab112564f9227f9aa88c241326bc150f24ca371a2272abc4cd1b54a226796923491284d533ca326d1189c2c88b9c35c715091b2364554a2606542942a9354934248dc4d1f26c19ec64d9ca50a132987a225790f4ae16fb))))))
(br 105
(br 115
(k 4 9 0x47a3e4d93ac727cff3e4a3)
(br 92
(k 7 15 0x61b1c4e91b171366193a6bc4c4998ebf09d2fe2e2fc8f25c9d35e26a122ea324a5f8a135d0a47a3e24d1f354bf95a2e4ea2660c3c26e4a24ac73ed1725cc335471a8e7260c148ba464ba2635d2b45c9744d425189724b0528d4b0b11345a2e859c6ff0fb38d1f95a2e4e925899137f9863ec2c9ab613fe0ab1)
(k 7 16 0x1272525c9b27c9147c89bfc85bed0f07d2451f4264a7f9f6e312e859f6a30fb38c71a5d8228f3f48cf92464b9f663c25170f67d98f13117425f689c2c6392251a3e4bc1d42bf11f4251341cd750982c301be267da3f2b27cff3e4c35f94a0bf9fa4648a12e326d1730c3a8e64f90541dc7411f6a13e4305c6a592ac449562cf)))
(br 92
(br 97
(k 7 19 0x17cd7a797e4f982216e54d8c14e83951bec5493a51c4c27c8528e2ea138cc70719cb6d35efa3c98238d1f48d0b6a93e4962622ed550a230f12987a268592327ca342d8f071c63950a518c745cd53961e60c1460882b95f6e720ab1)
(br 88
(k 5 16 0x8542d1722c9b47df6899ce4fafccf31c73a568794ae322e639ca67bfc24ae333ec305)
(br 87
(k 6 16 0x60a364d93a5095295b8d0b44485c3c92b9ce533c8f9365f892a0ac19591f8b93a879c68895267becff)
(k 7 17 0x24ad7216730518e89a6c899136ba8c85c3c24b0b4457b20ca34fa268791323d234450b4144993f1741d9efb272859368ba0ed5051b94d745c8d27df67f8fb4962682a224ac9746c49a84a327d054461667952bf085a4c9b48d1f33d05444a95fb9c5188b28c92c6d1f26d132749f4458e27c85304a344d115f9aae3))))
(br 99
(br 103
(k 0 0 0x0)
(br 115
(k 4 9 0x1092c491912a527d1f46ca326c6093a4f94349)
(k 7 17 0x2fd0538ca29c76f1cc9d0bea107343d82509868290543ca1929feaf15e8fa2e3060a50a62a51468fa126093a87986718e34e4bf578af4c54b0717e2be461c70f49891b8cbf8f8bf26e362853a7fa2e42cbf30c71c8d1f3fc5fc6c9d45e2652861a4a5fb8d17294ff82a2238c932950542d1145cc351aa42949341ca946c0a93e8294a83d05c6989cab10a0cc5174450943e26d5)))
(br 97
(br 88
(k 5 11 0x13f1c673be4a0a371744d093050b394cf11b20e7342d7f31)
(br 115
(k 4 5 0x4a4a1424c128e54a22e3)
(br 87
(k 4 10 0x8f93e4992e60be44b982fb1c707394cf)
(br 96
(k 0 0 0x0)
(br 84
(k 7 22 0x113394b789944dca7c92683c6cd50878da2649a842fdf71708335ce341ccf7da742fc839f2679ce366aa8c5f9c648d1728ccf9c9cb0522e4ea631114735e5221e364e92920d164685f9c74189a4638cd7195224989b235138f92e214931ae4b97f3f50925828bf8b8bf28513839f26a8d748c97274d588c3c3e4e58d93a89a2245dab0b)
(k 6 14 0x1d4d789a2e45c934fa3e4b9178289f46d1335c93414e3878a29324fa1ef945e1245e1627c9747d1343cd74249983a84e5))))))
(br 88
(k 6 13 0x10b46ca8a3667a2c85a3e679529b7d8e58989b33d0b739fe7cafc1ec9f39d1725271a2654a2e150f94249371953052844149147d092a49943df6af1f70b5f99f25)
(br 95
(br 87
(k 6 14 0x1332b2450f47c974442c9528492287a2251becd71f692c2c4993288a1ed511b3565687c1c45bfce5)
(br 96
(k 6 14 0x89be49a9f67ca7d0b141245232645944df67fc5c9ea17111f70924a4ba126b9ca4cc1c4f92372a12e712ee3)
(br 131
(k 6 14 0x13267c2c98a0a4c99f232451f25d0f24692c4c24ca385a468992284a3e4b9528793ea11268f92e4fa26d5)
(k 7 17 0x20ce727c9b2468f93e3e5c66b9fe3ecd73fc9727e0a48d1f25c9f8b9273ece347c9789a844c9f29199e33ce335c8f2451f3e4ff8d8ff11aa39ca67c8c9147cfb89848a3e899cafb8b846b5c7d9cf31888d747d1350aa47189b7da228b9f238cf950c3c226653ed36519228ba36829aa24c51be51725d1b2a49f5089127ccf73a230b1f29192285a3e4b9468b9172451f25cfb899ab09))))
(k 6 20 0x1633ec1f6949029320d2f244d526523235ce849ff2b275134444bc3c25d3648a22678cf85a267f9c633d35275093fcf938d46071a4e568899efb43d5ed7)))))))))
(br 85
(br 132
(br 99
(k 5 10 0x49c9f93e51a1e57a842851346e1e6b966d313f50a225194aff354e7)
(br 127
(k 5 14 0x71ac4579a60e8f6a092b1ac935093a8293e51a22529aecb)
(br 89
(k 4 7 0x23e72b9cd5116bf32cd3)
(br 88
(k 6 16 0xa123491494934152b12f1f1238792f1326c9f1ca1ed7e6593e4d93a89bec4d52e7ca367289f3e57ee7196d30f9929ce72c2cd5)
(k 7 17 0x11138c4bd243ec7322c9b32c9f28dae4accb27c48936e328cfb39692c328e498f6918e32449346df22fdca4e871be4bf32d3e1267d9cabf898f951a844eb54a512e09150cf99a99586122499f2bf27ca30f6fb5084f946e36ac34a2865b5c3e51f27d7e89cace5509aa52c2c499aa0e56b87b26d0e5794688a758652a16e7186d3)))))
(br 99
(br 103
(k 3 6 0xb130e16e53c4a9)
(br 115
(k 3 4 0x444a92cd03)
(br 127
(k 6 19 0x47c89a524692e51a368fcc4a111b4caa49b142459369d4549f4450d1465ae1a788b12a51f2d71b4149b3962657a22bf40ca5a0a508a128cbf8995ecb)
(br 95
(k 5 14 0x89cac4590b2546d2920b1549ce52bca347cf127c21e167891f4550d42cf18994288946a9)
(k 7 20 0x47caf454a52cc1dd3f5092b27f25548c332e3e4ba36196a125e2a15e44a2a469ca93c2d4b0f25692a4e4ecc387a3e294a94b887aa4a14ac8b32ca54ed058d8a098731494978a90585c4c508a14ee264fbc49b93e65c44224f12fa22a321678966429965193b0d21e4f9ca51942379e22568dc3cb344d1f25c9b2265794a45996a12749f3c4a36b89d8683b28ca161b4c4c9870308fa1e78c9596b1)))))
(br 95
(br 125
(br 89
(k 4 8 0x8b24ea926d11354cf38d0b)
(br 114
(k 5 13 0x939cd0d48c2ba1a9191e911169330c9b0dea344caf32ca99866595f0f)
(br 87
(k 5 14 0x5066b27256919131f24ce726d1128cc332cb110e44c3cf1)
(br 130
(k 5 14 0xe71b48cd724c8fb0ce326c92c2c225524c94271a8d1344488a165cb54cb)
(k 7 19 0x15293972959cd23048cd4e71f24c399e29b35c2a5238d8a924493285170d11691c4c2a4a6398a926517110912349f48d112c636c338c1c65491f35284c393a46789260d730ce79aa7c8f48c9124e3688a26a311648a3654dae54d42117254ad1b35d2723ce3285524d92b1cd7f23d2723493a4495c7c9346cd726e52266228992b27c912a5870f0675489128e1acb0671bd1651996589870b)))))
(br 127
(k 7 18 0x6b9228f99e899424d9e2a91ae719372b16248ce733d528f9424d93f0d21a47a2a78936679724fc44999426ba5678c2c449624ac9189a46499e24ae361c70d414f18a93609395a1a78a2d424fa22614f185c3c284b1719e2af1312268d9264fa868258be4506361629392249a0b334459e739f257b94cb)
(br 89
(k 3 4 0x39d0b354e3)
(br 114
(k 4 11 0x223132bc429365c93e50a1a589f26ab9ccb)
(br 124
(k 5 9 0x1168691f50c4c35d0524b153563ee323e549964f9ae35d9e78c2c8d9c6e7)
(br 130
(k 6 19 0xee224af30cb13c41f91e834566a51d2328e61a46499de564f9cee32924fb5c29a7b27f413c51595952a108b27d73111c64f95ea321e89946cb11527d1330e570b0e7215c6d5)
(br 115
(k 5 11 0x9f91e8f95e22a579ce564f93623f25444d586c6ce321a6b9364f9425c95f0b)
(k 7 17 0x1c49926c88a529391a9295245cac54c8f2866aad96b95a1a4d95f1b10f4952b224a0a1b1b49d524fd422828b43ccf28c938aa3e88c4c44a2a5c9aa2253f0a91ee7f2921a92c8c588959977749e46911129314294a7e919231f142459324691e8f9ae49c549f8790f48e264544f996456530f44de243d1327e2244546e30889866bc3e5633e1a435464ad0d47d112e4a321e4d9124cb5d5e355e30b))))))))
(br 114
(br 127
(k 4 9 0x39ca14349f42dae81ccccf)
(k 7 18 0x739f28528c9b25d1320a879ce86a164fa74879468da0a7c887a4648a1713354a34eb2c40dce1531dce794b5c9730ca6a6c9f2961e25c9b27ca544d0328e1644cd582ae4172a09749f3e64a529460a1295ae699bc699264b93eb930e1e73a0aaf226b126e6990b6b8679a7033e5ce19f132c60ab31124d93e26c9fb3a2651a0a13e4db5d0f42cd5618cb2649d30ca326d5e2e56230d66fb))
(br 125
(br 89
(k 4 8 0x9742e4e33ce381861cfe2252b9cf1)
(br 88
(k 5 9 0xb9264a909f5c94265c3c33d965c93671abc67b9c679970b19e8997305)
(br 115
(k 6 13 0x8dc7c8291e8525c9f2bc4f95e9b38c8193e8f9c643c44429c6a312e50946a52565495f0b12e28d3a7193657a06c3)
(br 97
(k 6 13 0x25c40e36a926443c9744dae9d284879365ca7c40ca96793250c146b92b87c450b0a923c9f32e6a88a0a5ca8ce320a859638fa1e48e3647e2267946af)
(k 7 17 0xa335e7a87a1a25c8f43ccf445525094b3511b47d124d93e7892b20c554cb44c3c67c7c9b2849fb3865a6a91a366a94a8926ca189825daa4d8d52349326e530f718cb38c9191a65a3e52d9c81c4c9f3c62238ca12954619686d9ca326c37b8d5e4fc6791a92a468fd9d132849f3c4af28ccb8582be56d71125094acb44cd540e0ab9)))))
(br 127
(k 4 10 0x869c6578216564fa1686b5cd399ae4cb)
(br 89
(k 6 13 0x12734c27e1a8994a789a70b116244d34b869cfe364c8c34e8c38691f8899e0d340a7cae9870d44616d719e8590b34c95a74d527ca12166a93f11256f986b9c4592761a06e3)
(br 88
(k 6 12 0x15ecb28499274c305ca5c9f44e1ee31964b98621a899867767c0c32d5e2066ab2e1e1230d2851334d870b24e494d387a06206cb67c14819a6266549864cc7cd371be46a85a61e5cb0dc6e7)
(br 115
(k 6 15 0x4a52740cd525d0b23e51b8ccf1a6719425294635d2b27ca530c947c99e718479c72b33e1e1524cb5cf98d8e38292b2a4994d92b434912a487942e34e8a98a8829c64baa49d8895e51a06c3)
(br 97
(k 7 18 0xd31053d9469d32d2b13f32ce39aaa50d44626d7023ccba1a1b2b25671a6dae0aa93b358fb8d3e132d75492b5b5312762235d9f0f13e4090646a5694a4e88a4a47a1a4c8a920e4632c9d2648f285151159aa7d11879a6af10295a1a8895248cd36789946ca138ccf34e1e21e4560ae328cd357c2c4f9a62a4f927d2b444cf34e1f03)
(k 7 16 0x23ee326ca127ca333c67946789c63c499b5c679ab0b878f938c9728da66f27e0c37746e564dd3f13f4cc932248d45a3688cae2635d0532c9b1ae4dcfc2a70f2351f6bcac184d78fa5692a7d1128dc612733494a147c92abda61969733c8b81895936566370f1254d5ae699ab1327ca32846993eaf4461a35cd32bca340d0f4146b8af44c71a278395c9616b9)))))))))))
(br 132
(br 99
(br 127
(k 5 9 0x11f0a3355966bc34a51aa4e93e52c1c142cb86a1682ac4e7)
(br 88
(k 7 15 0x38c9f2bce50aec15c7250fa4b95e655351e9ca1c51a166e334d1b50824e4ee34e93f3053e1a692a3e8db8cb3396270d21a5093e52925284b32bca546d174151369b2c94a4a1c56f49c9747d1b50a2e554974e93e898a145d137292752c1c59a2657982d5)
(br 97
(k 5 13 0x1070e347dae8da4673acd1134ca343c35c7959b94d5)
(br 115
(k 5 14 0x10520e6eaf2fc93a8c9746c9f26c9d444b31268b97e4fa3625d3a6aa1f0d)
(k 7 23 0x97a1d1b2fcaf27c9d1494153249a3638d5f250a99caa0a5245b5cd32746d17e9746d17858d746c8d8b334e5672afe264fa851110b38e4a4e94238d6688a8c659268da2e729a632c7357a230f11b23e60abcb371851a0a89b8e4aa51c68793e4e8972cd430d21ad51824e9c649d5e38cd734c9d508e327cd35186babe1e50434d4251c954b07)))))
(br 97
(br 89
(k 7 20 0x1273e48321d253049145d0b2649b46d112fd0d116489264b9aa4e93688982e30c124a5c4e548c7cbf2855efb2465fa266bc1c9590524499285077d996b12f6129265f9424d8bf26c9747cfb41d1791959504f958cbf415c6889aee7)
(br 88
(k 7 20 0x49ce791d547dcacb4be483a4c7d91b1f0bf2361a9746c959f260a6c9aa829d45c2451741d7f13106d3286498f95552e69a268b87d99689d0d173a97ea11f648a3e7c9a614a0e46a4a11e499328d9ecaf24f2b3e41db4d17508972649b73c3c2452b43dc67d9a7051274ad0f92c2c4949b24df6235ce829f2e5)
(br 115
(k 4 11 0x12245d1d0571abc28f0d45d22bf444d343ce5)
(br 87
(k 7 16 0x2571f0db1b42c87b0493a644ba16499226aa7487a7d1134c95a5249982508cb24d1b87a3e3053225d7e88a1643dca519a6fb17e7d9c6878fb34e468d8cb608d51d5328b91b4acf924d173553a4f89f34d4707)
(k 7 18 0x46d2524d0527cfb444991f63793688b2c9d42cd52fc4d64e3ee4a4992b9192b35c8f24e0e49cd38f91a4c92e4acf948c43a447c9af1f1f67ca5e1e2353e35e2e3e4d713e4d24ca345c978286d25ca33ee1648c9342c9745ca365a84e5)))))
(br 127
(k 7 17 0x1ab2b2ba83a7c86c3cf94450b19641dae2aa91a8c9d86a0ac118288a0a3e4a339c9147c48926d325d1b27ccb508264a3459a6e345ccb4455e524e7858d332c9727c57b04d539e0ebf0852be1a8292325c4bc9c4592e93a347ca3ce74149327dc62bc8f45c9f24c83852a0a6d1b2469d0712861b0f415965148d27582528659224d8f4e76aa16b111746c8f43da64892e8f93e8295e2350535562e5)
(br 89
(br 88
(k 6 16 0x494a125c99399c64f99707196499326997efb44c92a2e49c9b45ca141d7ee7294aa94a65c2c919f282b94d5)
(br 125
(k 6 18 0x24a8589f9f9c6e744d0d34c0969195e49a1b2725cd326d8250a26889cabf2942930b48cc14351b93a22cb12e27c9326d822fd32204bf274e75087f519c66994b07)
(k 7 20 0xbf32d1f4444152547d823051f395332f22606546c9992b049d45ce5445af0b23e2861a52b9c1f25792947cea6aa1c9332c3550e8b97e971ce47a4686a646ba6d827293a39d3e3562635c4993e4e9d4bf39d4232d4652c1c6b907245ce4ba1a889464e9aa12585a464b9466aa1ac1414a14457ee3)))
(br 88
(br 106
(k 4 9 0x457e8f936578f507394e7)
(br 114
(k 5 15 0x44caf11b214af4ad0f24d253e491839cc9f414919264fa0afb11a50a0ae7)
(br 133
(k 4 6 0x3e449cf91f23e5967795c94e7)
(br 87
(k 6 14 0x19693c1c93c7c971971b45c9597e4b9cea1126959a665a2e73c3c9d1969f1f24b8f9659328b983051c67397e4e94232ce387beca3a4aa5)
(k 7 19 0x86a3e8d925719f665926bf25c2feaa929cf0f21a38a6443499122fb21acb5f9ce9b21a73c5c9d23e49d2e8b932a2a4a10f658a61a4ea7c4952f24d7e2fd2e4c8bf4d8bf235f68b93b130918030d3e51f8793e4ba2e7389f2fd1744c9d65a8446c9b5157e65a2e1968fd54c6e064a2aa7d996bf45c9d50c1465a4aa5)))))
(br 87
(k 7 22 0x2369292247d0f2324cd739ccb608cb5093a4fa22e30a14450532dc6a30879466ab2dc6a53948f9ae8794673b4c698cb6094a8787349e568b93a5651b26cc14f8f951a22739ca6ac2c48cd5435c627c9b354d328cd7658cb39d7e2464f9c66a946cb52c1c24c9146d0d32ce76093a23650b2ce738d3e304a1518e7888bf1279599673b049d38e0e12ec127511878e5444c139d4a295a6fb)
(br 95
(k 7 16 0x8342c4349125d1b38e264f93665a1632d23244a0b9c9726e0e889f6c1394246fb959221ec932461e34e3e4b92b25e0a4fa2e23ed743caaa466b9f248cad1739ca38588f9472324d1725c92c2cfb8988724c91bece728c911ae69c5d1f25c9ba371327e0e28d9650439c6d2b23d2724c73be50535d1f45c9f44dcaa1)
(k 6 12 0x32d0d27c2360f1727505125829224e99671c4d0b11afb444d513685a5648d1744d1f46ca3415113ed96a5))))))))
(br 97
(br 113
(br 125
(k 7 22 0x244d5071162129668f24c8d2fc995792f0d073578b491a839cd6215e469cd429192b41d266a9331b257052369b2a22cd078d8854ad0591a3e4b936609aa9d0bf8d92e4da7c2852b35439acc939392e4f9362bc9b3553b0b11b57c4457a564f89d27d2e4bc9346c9f83a164d9aa88c3cd70c19596683ae441cd72c66b9fe364e91b42c9d87a2243d11579aaa9)
(br 89
(k 7 18 0x3549735c47c9373a366ab042fcd53aa649b0a931dce8da742d73d2449348e3613a9186a849f035caf27ca99ea849b274d53e63673c14958c158d1b26c9d27cc73561b1118246dae4f9aab91528a8d74c9364153a4fa225c9830b1399193f1f49d2a49325cf946c9b8293e5c9ab0716b8fa467ca36499824b9524c936244933e49b46cc185972b1)
(br 88
(br 92
(k 4 5 0x4951320c4592682a3f2b)
(br 133
(k 6 16 0x2530d17e94a1b2523d1b1f286a4493125244f92fe4682a371f1234a61a54a5c91a0a41a6486a749b24a54a1a4d997133050f)
(k 7 20 0x4ac9125c919cf1f1160f945d6ccb91c1c92a1a4ca3e499f31b0758d91b9195539d0746e3e4ba84739969b21a4b9365490d46caf32e469d1272352547cc132e464dc4c31e464891e4985f90e4991a54a2ccb899ce31d1339e3e4b92b8d92b4f53a4dc14a8a0e46883b1ca9214bf11f7d4a4cb49c65c7c2fc971b44c65a4c08a6495b050d26e4a4ac47caf94c35430f)))
(br 115
(k 7 16 0x8724c8b11e468997c92eaf2564d61a429326387cc6d261f31b8f92e1953d09618c7c974d95ea91224792e47c95cfd2324cf9214af54a744a5154149124d164b88f264a957c1c274af54a1f1121e91932839228892ec111f4ba4692a3643d26555366b86d284bf23693c8c974286560a0eb9)
(br 124
(k 6 13 0x127435231170b24c9932c47e0a42d0522d1591905436364e8a124d3247c9325d3eaf11f2651582893c7d7e27f1f44d2e436362fc97456164d87b4353a6baa4c1)
(br 130
(k 7 14 0x9ea7ea0cacac8fa49a3626cf6284116d750a4a8fd24cb9593e6aae420e9724c99458bf26e3625c9331d420ea974e9aaa924a31e464892642ccb1ce3e4b89592249aa636272a18a8d54fabc959ae31cbf27cd535d7311)
(br 131
(k 5 10 0x434a132d670a92bcd52749fb5cbc57a3e23685996c14949d26487a3694aa61b23)
(br 84
(k 7 18 0x27f231966ba465cc6c95996939064694221d2731e46489266a92e2bccb35e370f1aa9b1aa3a93647eb28da5e21f0d46e466ba746588ab2d5e4990d4b9ae6388fafcc724cd74c8974d93b0b097244d761e1e4993631e7e8da1620cc724d1b35d3a6ac4c46c9b44c9d9192b3561f11)
(k 7 19 0x48c49a362524cc352591b0491823d273d9972b07b22c8d4ad7f0d08d86c8c9924e1e1ee36a112522d2f24e1e9b12b5c8af979aa50c87ae4d591a7487a362730f49cc725d0d509371522a5f8bf97a7c24a49982c7879966a9514ac9335d152e57f1317e5c86d25c6ba64d55093e89c2c8797e2566ac3cbf35d7311)))))))))
(br 115
(br 99
(k 5 12 0xcf48d1724d1b40c9b444a31ca8b9628a95e50929495272e48f4449326caf95a06b3)
(br 89
(k 7 16 0x2bc95c5d1126ce533c678b128525246468f92e4accf8b9361172b19e7d8f72324c45aa49b4e97225cfb2bc9d2e6230d1525f92b9f9730735c274b1244b925e1a3ee2e265524ac9133ca948cf926c9925d178a8479ae679166f25c9b2c5ca152d73ec91264974551788a0b03)
(br 87
(k 5 14 0x12b28ca920e7d9ca3893222a2f10f0d3ed052654254a22bf43cc133cd3)
(br 125
(k 7 19 0x1232448d43491a0a679228fa1a469fc9920b2720a67ae443a0a4b99e24c976b9621ca6b9cd7ea90973d99e6b9622e57e9b3044d50d2c5055ca7448ce64ba3e24d052c57e4ca849593a46c9d54c443b952829425c9364e8a146d054457ea321a91a3e24448952919ce064b8d74c936608d711b3992e48c344bc149b4e8912a57e2e5052a54707)
(br 131
(k 6 12 0x972649d17d508f24e92e8292b214b14d98251ae44883dccc85458732e4cf519361410c90e8fa862abf1724b93622d0a4c88b26cd747c978a815d7e5cd8d4622d038b93a236732e50f82962a9)
(br 134
(k 7 16 0x9734d1ab135c22e3694a468a9365c955194f9428d724d3258aa42e4a920922728ca9d11a919264b9724ea8c48ce64b9461464c9622f21d7ea10b91cca322d2726c932451f25d524ec448890a4c9264e83d2348f34ccf2c49d2857303)
(k 6 12 0x9733c60a569399f1f2fc8d9366789926e62a323e5c92ea123e4c5824dc5451c448f91a9299e2351b4151f25d1750a230f0e52e5178d93149d1743ce54c9467c93aa9)))))))
(br 124
(br 87
(k 5 15 0x8bc149cc8c91a0b1f3043aa5d1b28c9f33c4e4a948cde4f92e60c3d970710e58a0a4cb4ce5)
(k 7 18 0x5bc972660e5bd1542e1e4f9354152721c9327d171275328c9aa2a42c933a947296b92b48d1f25c9f44d0b65a84e51ca09147d13414cf8dc1d03659ae20e85a2ce540d17275154161e1ca51a16976aaa48993e8293a72923659aac110f455131c49926d0b699ca33cbf050a2d232451f26d1340cc183a2e8aa1682c3d96b10d7858974351b8385263e89b5cb148e06b3))
(br 89
(br 129
(k 6 14 0x13ecf31d0d20b0b18e8aa171119ea91625c92e6789721cd5264a926d0d2c65e8b89746c99355172e647073943c91f4b93e8d9324da2e1f51724c9f264c750a22d7)
(br 125
(k 7 16 0x49c531273f92e4d92686897509524ca1688afc8f93ecf30410e8f32d238ba1a4984fa5694a4a49a47278d97e5482ec7d3227d9e04a5f95291a2e49a1a4c93f27858c12fca94350b88abc4f97e549964ad1743523264b12849193e86afc95aa4cb8d97b434a92f61830ba4a1a589525fc9d2e4e5054952324a50a2f0b24ccf2fca926467c355f07)
(k 7 18 0x31ce54f52b32c9ea5d152449398e9322a939831b4449933cbf0e58289747d1b1069927c9b454bf6bc2c4ac93244cf6b9968d9324d8933562e4f62a10b50ed6499228db5d172c54225d3e548cf9184c952d75fc1c8b92742e462a515444e56797eaf)))
(br 88
(br 99
(k 4 8 0xf6d30a18799f0321e85c6d1739441a0f05)
(br 96
(k 5 12 0xfb4152511a82a4b1f42c9124d1719e8592682c3c9b27513)
(br 129
(k 5 15 0x21e48a3e4eb3c9730b132649b45c87c1420a5cb3d971542c879f682aa4e5)
(br 87
(k 6 14 0x3891e4b8918d92654becd31a69909124df669933051a7150869c4a932df66993212efb32e2e8ac3ce50ea48a1ecf)
(br 130
(k 4 9 0xfb2a5515148f274d3394959cab9)
(br 135
(k 7 18 0x129838a9395f6bf1968f12b83c8ca0a4421a92ca57e54a4c6991b1f1f69720e20e14a26bf92a1a8fc6c43a0e69a6420e67becae5c9969b21b171a6a0a74265a7150bf25c9b394997dc2c21b4742c9347c997d90b2151f265a6a1)
(k 7 16 0x12b27491b2ccf2645f91e4c92286a3e4b93b170ea4187f4792720e46234a94351f8b883499414e89d2a52e0d348972bf899324d8a3ca5174351f2352523e899722e52f2324c9b72bec5c99e479224d92634ca98f92e8d8d34c895ae4cb898b932ca98b93a72c2c3a84352e4c926fb32e0ea1)))))))
(br 129
(br 105
(k 6 16 0x47c8b91f2692645cc14ac9325d1f4353ad7394d511f4e9369192672a2e6ac3c4b917235431524623ed7609366ac1421d0d50a2e6ac2ccf)
(br 131
(k 6 16 0x163274a14bc59ba9ab0f1f6d733d1713a8ba7c9798e6bc551310f6583aa2d9e6393a4c9ae8b88b8aa26a9172548cf91a26a3)
(br 84
(k 6 13 0x43ce51ca4a5169191a48a168aa2e8888fc8cb92270f67b2c45a2a89a223690a4c99e8b98ed719e6b9328b8d78899651a0afb)
(k 7 20 0x97454cf27d05274c720a4da164eb2cd526a4692635c3ca4e8f9cb2b26b3f3053a42cc2b2ce54da2e4f9aa67a2233c65a36889aa67c364645c6942c794449b3548fa2272a7c6aa92a18292351825e8d9969e95967939821e52691a224fa1a4da7443e9e8d98286936889ab1328d05097415ae4fa85f6b9))))
(br 87
(br 99
(k 0 0 0x0)
(br 96
(k 5 9 0x93bec49e4682c1c8291e86c7c42e4f1b455110fb86a3688a0b0f)
(k 7 18 0x15548d0549c82c94aaa0a2d30d45d0522e6591aa410e469d2824ea0b1b2aa8fa0b1513aa327c454a383932d3444e512e41e3e85946102519225f8df0724a46c8c91a6483a471f2725fa5c8f9471b2564fa3651c154220f2746c9954a22fb13346c9f959a68588fa1aa12a49aa650b7da230f2164d515434ea41e1e72a2242d0f394a928d3acf)))
(br 125
(br 84
(k 7 17 0x12e519364a5aee533c399464da46659268fc6c72a644b996189326b99e48ccf8dc5c8da846ba7467c2c17e364ec44d50d74bd0b728d747c7b32cd58d93219f1b3962e24c974350b355420cb4b9366ba567f24cd52844ba4e959cb1f1af1b1ab1742d3a12f3188c3c47cd726e3625d3a6a99f07)
(br 103
(k 5 8 0x10f4445f9369f0f2608ca4da7469a2f0b22f050d32fe2f07)
(br 131
(k 6 11 0x22e919267325c9908525d4246d050f2974f8cb27d2f3050526d1b4eae45f9729193e499968d9322e4bf25ccb2162ea312b5ca5f0f)
(br 135
(k 6 15 0xe73547cd342c9345c9712b2997e25c935084b93d2b27d1b4d9a66b90d47c9f4aca7a572746d1724cd33049b4e8a7a84d74be2645d0b35e22b9)
(k 7 15 0x14cbf20a9793e9b10d6b9369d13b130776ba466a91b45c8f48c8ba374f5c8c14c8d74d83b972d78993a2649b2760aa314665a1a8b8d38987b44e3e15cd74ba0a35c9f5ca844f9ae8d8b92650527547111174349f26c4fa8d725152548cd744d051ae4f946b950a2212e8ba4e469264ca85112e5056a917394d7355970b)))))
(br 131
(br 84
(k 6 12 0xf73320b1b25c5fa1a5cb3cc7252aaa3e4b93689972d70a690e49b3c994586ba2cc78d8c7354cf898cf2fd3633d1b4e8cb31d430f)
(br 101
(k 6 12 0x1174150b2349f24c9590d4ae46b917e5c882cce2ea312b82c551322ed70938692346cd71364e9832b5c93f0f)
(k 7 15 0x49c93177c0a268a90e85a2d1f45c972566ba364691e4ca2a4552689b4c34d0646d3d234971273911bafa46d35097525d5f47c9cc150d33caf8c782a466093686a0d3a16482a862a304972fccf26d3e4ac43a36a120a678c724d069d89ae434ccf6093a34c97435724f84bb5c5cc5e26a32468f9aa4561a4b93e31c86b3c9710547e564b88f24da689a8495a46baa0a9d256d527d730f)))
(br 84
(k 7 16 0x11f4551117f1331d0d2620da8a9438f9fa4e9590d2e4e597a2e67a228f92e10a4ba228b8589724d1322d1b10e4da2a8590663a14859066391a939ca49a643692ea11266393265c5c859ca949168fa368b8cf42a7431c6d33c9798c461ed7)
(br 130
(k 5 11 0x4544b9465ca8432d2e60a2e679469d4444ac9c93a67b5cd55c93e889cb0f1ae69946509ab0b)
(k 7 18 0x117284cf1739fa3e304c72844353328ce546d1f5ca765e8b932d332c1159aa5e899228ba4f2b47dae4b9961952b30517434cf46c4c5254a52f49d1332d1b47e568b92ea105fa1d1f8991f10a91c4d0d3053a4ac8d22d2349493508c18b9aad3445730f21a8d93e49897265ae65860a2e89a1ad326c9f35422a8f91a4592e8f3551b6993e65a85722fc5c9326793a4f982d35183044ba851133dae6aae61f0b))))))))))))
(br 95
(br 124
(br 115
(k 6 14 0x8da2cc124c9f12b459224fa84829cab341c38d0d3c48d266365988b122e3609aea320e5191b4c9362ce2e82aa4284a98d84ca8493869ae8391b589caaf2366bbfccf)
(br 113
(k 7 17 0x46e4a8699646e464892e554d723e8da64d524d66c12928f87334e36246699274f86a84265429f24e4bc4c4b9aa2450d8d947899965993e6ba8c21c9f35e9ef11163c48b244933064a46d0b434b324d3225d3e46c69c8d0b32ca147c9325e26b10fa4ca4e8f86ad055e5193e58bfc57966659258f8589e265c963647d3246ccb8987b519fea9)
(br 87
(k 5 8 0x9928c91b2cd719678c3c699ae34d4251a1f0b1aea9236519aaa090d699caff)
(br 127
(k 7 15 0x4c9af0747c974550d13e69c5c659268f92e34e0e8bc4ce51ca6ba4648a2a4b8469330d39582265aa0a5a84913049741e8f4145ce58994185a8c459ca4c86992e8d3c4e58b91342cf18793e60ac48da1643ccf658d741d3658a7a2861aa9)
(br 88
(k 6 13 0x1617889382933250d39592220d268f92f171a713256a127c264cf27ca13061a32d1f0b07326ccf44e1a83a1682c3c45c9f43e0ee5)
(br 84
(k 5 12 0x911951335d9e35e8233d234c8d744d1f25c998bc1c6b9970b0cf2660e8ac1448d370f)
(k 7 16 0xae8b9a64792f0d24469a46869ae489364b93232d3f0735423d468f8459471725c329ab2326445ce68f92e78b2cd72828d9ca92c4c9f838a093e72ade434d745e2ad3878d73560aa125e8f92e7299e1fc949a6609cad733e0eb304fa0e4ca4682b4c9b46cd56092b2cc9125d1b24e8f92ed732c3550d244b369a3e4b99678c5c6b9329f5091719e4c9a66aa2682966c1122a151847a2e9347e1f0b)))))))
(br 113
(br 127
(k 7 18 0x60a4e4c91e499ce6ba2a65c3451a7ca4a571325669ae49593e89a2a65c44286564f92227d264b982889ae4ae270f182659ae27d13959730b10b39d294ad0591982b110d2c50f28516579324ad0d8888b2c62685946a9)
(br 89
(k 7 20 0x115123489328724ca325c86a2a1ce91439265192ec13544ba7c454d3959228da3e4b89b9167395f25244974550d12648a3f2b609aa5193f0b13d3ed8311132f121a3c4e76b8f139c47a228dcad32a9093355ce489464f89348d8e27c9724ca36ba2269c144be36494f13561628497264c1868869835534c9346d8eb1)
(br 125
(k 7 14 0xda4ba844fc919e28f9ed432b12b24ce79a9729f4448f92287a1a4bb04304a125c9f3c61aa312e698a0a1657a849995c1487922499e243c3bc2d2328287a44b947cd30f6f19593f25c932e4e74f92b2e60ab108f414af35d1a7883da2d052bd628f92e48d1f8d9325188d26622a9)
(br 88
(k 7 18 0x39c1ccb91ec9347d0534ccb9593e1ede31b142418f1354d395c4c4b972a098223cc149cf147d1b4ac9f92c3c509e25ca26414f1354c195c2c21caf508c7304af39d1a9291e49596489264948f32cc18592e214af544c14c8a14f9598992f42ce72bde30d07b4a61a9291e4fd1b1b63e8288b7892e25e65a2cc746e26a9)
(br 84
(k 7 18 0x8d9ec6ba528a98e5791e7892e50cd4919ce4595e4bc3421e8b3d91e6392e57a34052959ce7b9790d47e46579ae9928c49d2b2451f28cf66388731e471310e494f135d324ad4d4552548ca124497868c789c2c8695e23c97a1a91a172b2bd1a4ca1e63c4445a165195ecb)
(br 133
(k 6 9 0x45549146c113e82a92899ceb94448a905a49726aa22455234449132d1f60cac28d821228b2654225d1b7893e659af0d)
(k 7 19 0x23ea119612646a4e5792265c6d1f354d350cac454e7355724553531ccb2e6369f123244d395c4c1f573111ae1ab1b47c9132e564bb042851163a26a325611e49cad422853e60a2225cf1899af0f09343c99455824b9a643d1332c9326a6d21e49c5445a5d425193e888af43dae39cd34bde30d)))))))
(br 125
(br 89
(k 7 22 0x47d0e4ae464f9e2679cf070699fe564f9ce679268f92e4cc5c49c8b919362b9ce4993e4b9e2284c13c49f25e2e4c9a667c3458923729328b9e31320e78b063fa8c25c9b44d831124e49d233f9261ce2e4b8e74d9328999e889470513e4d92e739464ae2e67a2289a0a6ac2c4ba3609cf63c433a0a7391f5523ee526d0e4ca2246d9e50946a91ce435ca4993224f2b85a2269946af)
(br 87
(k 7 17 0x34c939a649c758da4d1f25c49a8c991ae9b14621ce74992e4d9330d22ecb1728f93265c446ba4e4b9328899651c2c4993685a3e50a364c9a665c3c4d9326ba1e85aa49392e8d8d7395235bdce4c95235c9742ca92662e5092742cd351a1e45d0b65c1c25e2e859524d94688996f1)
(br 130
(k 7 18 0x27cd745d2542c990d732d1339e9245c4f99647a168fa2749929ca6aae41fd1665a464f92745c83c949927cd749a3e4ba1625e265ca845cc444db3c8b9ca89a1622c929329325ccb2369b44d0ba0972b1039c6cb94ac8925d0b23c72c8d132851651932264a34d8a32e4cb88962a9)
(br 88
(br 84
(k 5 14 0x33e1e9591a48996478739188f3c6164ba2c9b45c43ccb4593713)
(br 133
(k 6 14 0x12687caccf286739264b99e8f99687c5c5c9e273a7c699231312b49ccb45daa9291e91a3e4f92e899e2a1)
(br 115
(k 6 15 0x6accccf2448f0e21164790e50d050743517235ca9307f244cf436369b47c60a64a09368f9425c99e9f)
(br 80
(k 6 12 0x3949f48c9747ccb1266991e4f92e78c3449a4e4691e6593e8fa1e4b9331712624d1723e7e91a3e7892f13)
(k 7 16 0x13d07a78a14972e49391a8792f4fcc149e4a48a468fcac27d2f7891a3c5224788b496464a4d34992e6ac3445926991239593e13e67c1d22499074d63e4b89387a6c1e247a367f459965c8d34f9268f8b94b8a09732525cd5878934cc5c8788722e5e434b98ba4611692d052222d2e8f89327d36e51e24988b48dca28267a44b93962e2e4d53953713)))))
(br 84
(k 7 18 0x892168e6b9964788786846a1c7f879234ba2ca307f87a566b91e51a3e990d78d972879ca51a6c16d965189ab3ca34cc5c2648f3951b4cd166599e244a3395371311e8b99e39e664b93651972879ae65c2c3d97210af14391a4788d899962e5365185191a8fcc5324c61e21ccf2651f25d0f8bc445c8fe4d90b0f651a2d1f4692546c8dc8d2747c8f4c8e56599e24497394a332e2e4be1f07)
(br 103
(k 1 1 0x9f)
(br 131
(k 7 15 0x12660a16698ce729e24fa6c8587f45885cac95974e549a3e4b88b24d1f25e2e4fa8424dca93a2e6991e859224b89924c9b42c9125d825c9270e49325c93a364bae53ea31ca8b9728f92e3950d34d0b24497519174f9e2cb25f0f)
(br 133
(k 6 11 0x27d1f35d1334c34d2691a3e8b88b27cd345c97122f1868d789a84305224f9e25c9966989f244cb34ca18ba8c4fa1e6ba26738d539cf15199711)
(br 135
(k 5 15 0x4b9ca9b35c3f9164991a9392e6589389a368f9ae7288d244b925e2e1a71747d32a1)
(br 136
(k 5 11 0x1164691e49a2665d2c9b86b0428d3e919368fa2e65a26b9)
(k 7 16 0x27c9308ba597d5147912648ca62e4a46bc9c37a452548c8f8690d48d2e4db044d93e27c874ace59391a4792e919a64bca335c519369f47e3627e2eb9099a7ce5355a63949f34d26919468f872a5c9f24d1f1a68d972939ca48b5e2e45d23494f127c8ba4c9911647a5e1aa1133459268f92e22e6aa4c9710d8ba65464dc4c8f8434d322cb948d8248a8ca110d4fa5e2ecb)))))))))))
(br 115
(br 99
(k 5 10 0x1272b08bc7e4685acc85a8c51a3e2cd1f46d631527c599525c9464fa84a393eb5a2254972ff)
(br 127
(k 5 10 0xa982c1c9b445352bcd50a7a4c9b47c9f2e50735e1b0b)
(k 7 20 0x4c90ad74a49b78b3c45a348f21a45a4e8ac8c9141488a0a12291c1d118bb04b920e4793245d11494e55ca7c35cf6a1126d510621b1b2e4d74d89145c479265cc1d4609b58c34d78a90d19d3e2364594635cb1356969327d421aa5c9e24799e6ba368f93f0d88925304cf454d73560b0b11610648a2ea341e4628cd785acc48ca3598c12a49b152b9285113c616728831aa9b28562af)))
(br 89
(br 130
(k 6 14 0x4ace64ba2a8d95e519cb0727c4993224e4e489ca7893e4b95e519370839390e499464fc9582d7226cf1caa9)
(k 7 18 0xae4898232a1a8892e8724e489a68f9471733c959224ba3610d1f25d0d729e267849a3f176b88b9331b35d524bd3e23725454f18988f9332325d153c4c725e4f92e69b5d4233c9f51c1c869224b98e3c51523e564f89127d9e1366f24b5922a41a5e94a1a83a3e48a1c4952922c9b4558e9327c4593e976b88aa5e8da4e8f9a64b9224fb5ca335542888679274cb5d530b1ae24cd328e16af))
(br 114
(br 87
(k 3 3 0x8743c41cded3)
(br 88
(k 5 12 0x46d0f4cd25989512e60a8f92e2848d4949b244932531f46e1a4bc92c8c9147c9745d058993ed3)
(k 7 16 0x8b4951f6998e693049f35c4ba266390d8b90d10d1fd172324c9747c4291647a3e4bc4c46a3e8d98ecb2fa43cb986c5da6a121a8389389936284b92349f8b88b93f0d6aa2265a8c6999612725d966bc1cc1a0a2305048a4a499aa738d9968293ecf0a0a4a8bc1c4dd1125d1767c4d461ec82a2e4ba268d65972a9)))
(br 87
(k 7 17 0x9b8ab4c434de4c9428784d9228f92e8db04a9285af0b21a92a3e918358288bcad724b9326b94225c99a4682a3e95c5cf16586f304b951a1e172d725c55596479222e26f4d92e82933151aaf1284a38586a51a789bcd743d530708bb2ca33560e32e1a8784365687a3552126a397269b1ccb43e16ff)
(br 130
(k 7 16 0x2e4cf35445511304cf89bfc499964fa3e4ba2a8b91f48cc146c8fb2e4a2c49f5c892a465052717a3e8aa1f2b11692a2691a3e4bc5d421a717518519974727d1f3551367c1c92a2a1515893f25455a66793344c9748d1f28cf1509ab0b11b47c9743cb13c4cf8386798e4b93256e1f497f8875088b88aa47f883a2669a8d728791b23c9125d422849b34e16d7)
(br 131
(br 84
(k 6 13 0x35c872e4f133c9125cb109b49e467f88b4699e4ba2ecb22e45c916798e22ecf6b972a312b659ae8b99f1314643a8433cf1659af0f)
(br 127
(k 6 10 0xcb4ac95a831744cf127c9589f8bae48b93e4ae26a112e4f9232e4a125c9933e2e89a8c45e56789464acd35088a936789ab4145d3e89972c7)
(br 133
(k 7 16 0x8d3048f354355a68fcac6ac5cc727c2668af11e289849cad1b355a6679aeb92824ac43c34b99291e4b9226aa3e788d347d0d4c8a5a4ccb47c973c62e12669cad173562624c994fa84679a6284d333e4a28e4fd8d138b98ea3)
(br 135
(k 5 8 0x10e49ac4b9a5663a84499e2cb27cd71624c93e789aecf)
(k 7 18 0x6392baba372333c3c48521d2345a3663c5c8ba4c7899e990834ad368d98f1f25c4368e48a3e638aaccc31e832549ccf91834d0f4733e2e78b2c8b99667a371327c32d138b9693c48ba468f9aad324a78a6e564f9aeb925621c438da58a2d1f25e2e45e263432b638930ea48a271747c9722e33ae491b1c9f3c596a1196869226392e45d232449b25d825c92f4f92544cd31a66bc359ea3)))))
(br 84
(k 6 14 0x35cc70a345cb96ba1aff117434b94adfe6a52516c8b3c49123c972e5af1310ea111325cc72650d7f8d745617111fe44d370f)
(br 133
(k 7 19 0x2e49325d1b18e929aa0c797cac91496266586f8b92b35525498978f9328dac41ee26658938ba3e4ca365ca842c651b1c892464a24a60ac4a125e1a4ca7c518b14449b4fa2ecf10d63a3634c41a4c8f3549125d1b3c5624d886b1e2a1970d4f8cb46cf14562232c98a4649c4d1f25d1b2e49f50911454cb67bfc58ccf92a22789ff0f12b45c8a9fe5c889c54ff95a2e935099ed7)
(br 127
(k 7 16 0x41a37130c78d84d9ab3348c8f32c9933e1a19e48c34c708f33dae9346c9b89b04499964d8a7a36cb25c9b4f99eb91ae2348f2e4cb2661a34d1f2e4cb4ac699265c9970d45e26a104fcc4354f2b92649b454f151c4444ccb4593e6b91332d4288c3c8b99e45c99aaa50b4e1a4d50d15f95a1a8fb2c9b33d173c626b1)
(k 6 17 0x67a4a449062b92e4691e5c92269a2e5098ea3091a1c9333d1f11326cc14391326c7b979268f99e8b932b135c49a3e32c99244d58ba8423e53509329f69a230f)))))))))))))
(br 124
(br 89
(br 113
(k 5 14 0x41cb1115435074396248b4c9726d1b25685a3e83a3658c0c9d28cd5)
(br 115
(k 5 8 0x93455253951f25c2b95e49a3e4fa070720e41e06cf)
(br 88
(k 5 14 0x236cf25c9f2649b24e48a364d9526598223c9920e0b0b12983a63030cb839e313284a519ee5)
(k 7 19 0x42d1526f2521695946829324d93a23ca326d232449d46e0e4fb4c0d321ce660abc9312343a5ca346c52c9728ce5829ae9f44e0e14260b4d1b4544e5ae9f28d13858c1183258690722d2528de2cb04a50d46e16899ab174e996cf0a528e0e3c59ea920ea48699aa8ba759e5259648d173c51b44d42304a13550b5191748d0547d1528d1352882b3d5303))))
(br 88
(k 7 18 0x46c92a1b231294ba36d327445d1b23dfe1e31b3fd17294c14fa265490b3fd9e27d4f44ca53fcd342e1e2464f9a64895285c1c435a6919224f9531733c67c54c143c8da1e46d1a54bfd5e125294ceaf0b650c6cd313d5791f174551324a8aaa50f8288f26d0734ce31231320e9999f3181b2ce5)
(br 96
(br 106
(k 3 4 0x4f51b1468db4c9d)
(br 87
(k 5 12 0x7312591b8d1b1c69911a82a6c65a7ce50cb26ca392c2d0d24e86a0a73c3c879ce7299eff)
(k 7 16 0x4591a8f25c9b47ce52651722692c148289344d9635d3672a068d9330739c4bc8f3966e494d365a7c69a2e85a0e26d03949caff2ea8d9324fa2e899ce27e6b0f0cb718b1a4d2726ccf395ae8b93a3960640d3e09325ce52651582b5ce340e2646c9d27ccf39dfe1c71532c6bc5d2523c9144d1b48c9d33e1a414e340e16a3)))
(k 7 20 0x8da1b3322c86a0a788874ac8b244d792a4613d37cccf135d2e8d947072ce459af0f1c6d311a4392e949ca9191e879228fa1a699e26ac2c51449502752252922c8d0e382a7c408e6a346cd73560e24a6a9466f85a2a47e1ea5053cd743ca546cdf073951a71aa48391687887e0d1b8bbfc6a91acf))))
(br 113
(br 89
(br 88
(k 5 12 0x10717260a370b26c9d27c839e2fb0e75cc0c6ac344950323e81a372b63c14a9)
(br 125
(k 4 6 0x41cd315e8da1a69922c1)
(br 129
(k 6 16 0x5cc2d1f25c8aa831b182739359e9e2991729b274264e725c9daa972a127c608d79ea8c4598263c444fb5478a5e519ce4e93e6ac1c6093e6ac3422d72a9)
(br 130
(k 6 13 0x78c9450c8c85a4ca325d1b0f28da92d339c9d28251952739e31544463a4a1af258f9aa515ce518a3356168886aa2c28dae4f9ce54c960eb9)
(k 7 22 0x172609224bc7c959e26ac6c5c8e74e4a592897cacc147a464892625f252be3e4ba3618273c94f13553235d364ec2c9f116ae869a46939cf2f2758ea103c4fb4f5cc44929726090b35636a31aa16c9746ca12751163aa4958d328d826ac3439cf16b9225790e42ce7498878f92e8d8292952724cf14e532304b939d364e849d5433ae5424f89927d4634cf1284e7868c7549ab07)))))
(br 88
(br 127
(k 4 6 0xaf2950740c57a1e2be0a83ae4c1)
(br 96
(k 5 16 0x10344c0735652694a464595e4ca368985420e4f2ba0c94aac34959a6fb)
(br 125
(k 1 1 0xaf)
(br 129
(k 4 6 0x19663a1eb90fa65a26859cf0d)
(br 92
(k 6 13 0x7b4a4e787a372547c970678d894a4e8dc961f2b09710725878c78d9369f0b09b49747d8f1329f0b16d9ca4b07)
(k 7 17 0x4fc3ea6a83a525495e4cc8c9fa0f1b10e859ce69c7c49a844591e49a3650a0e135a8d548d46ca124e1e4bc344ba1a54a745090715ef12848f869ce4ba364ea7c85a0e21725234a191925285a68f8a14b93f8dc4c3786f3da94939232858e4d92b5dd232861e78a26495132960e15f2324c9b20e9f2750b44e1acb))))))
(br 125
(k 6 13 0xa541c579169391a88c6c9d26aa143d0b25651b4cd52224e8929725947d2343e5624c8f46d2525c9143c4892ea32761a25daac1)
(br 96
(k 7 19 0x4951b25c8308392f0b47d4a51a36d72742bd5932cb7d24b941c83a4c22e929752a3622a4ba46a52bd1b41d364ec3c34c49a6d4a51c4d1110f949154c92549892b9d2f42d0f4554a4e87d1cf3d27622899276acac8f98e25d2724cd547e6a25ce79e89731d7231d0b3554665c0c8789342cd551a070d09794673cd4d5a4a562461a25f2b28d5e2be0eff)
(br 127
(k 5 9 0xa093651a2d0b41c22d966b905274cb2bd4622e1669a0eb9)
(br 92
(br 129
(k 5 11 0x789339ba0e4ea26a343c4db4ccb27245c2c47ca32a49d43d0732e72c7)
(br 131
(k 5 9 0x35cd35b4f1a991643c42caf34dae9321e4da369f44e4ac7)
(k 7 16 0x9b27457c5495c6c4bd1b2349347c9d2958f1315e469334962a31cd78da7c8fb5426cd52a67e2bd1f4a49b48d338db9c3ec444fa26a324635d5e49a3e4b8cb48cd547e360a52bccb92b1d364e92f8a88ac94d532d3e1267d47c9735cd589849cad1f25d1b2751512b1f6669f1a6a49ab135087d88c3c27c8b9589f44cbb9ce51d24a915e4fcae4b0b)))
(br 87
(k 7 17 0x48ca12a51f3c45491f50c542964b1b2368fa2b0526c9d25620b2ba48a934e4a918a523ca96b882c95268fa364d93b0f22a529364ea7c4948f35c934c9424e9a70d44491925275262753e54c1c838c7b79aa4b92b999e2459a61ab1f43c8f41c9125d4a4d93a22c9d86946256a1434f13561688952cb)
(k 6 16 0x24a4992e51cfd1b2730735c9d09796d0719cd79fa364b9258aa064ec3c25e7e8d92343e0e5193b13285111ce52a3e4b9e2659464fd1b42e4a5093a8aa2305))))))))
(br 125
(br 89
(br 88
(k 7 15 0x41c95a0e7899e305331712b8392e8b9429d17d929425cc15130f135478a0a3a9059e89c0c67aa4aa94260a270d067c951f245053c5a66595586a265092b52c2ce512585a3e82a0648926679722e4e54ea1a50952e7)
(br 103
(k 7 19 0x4dc4e4919f9970b13e355a68d9cf07044a44ce6589f8d8e7478e791a164989f5c89f4cc5c7391b22c8f24ce742e0e6986f1953d2e49339e2e9d1064f9ce6a9368d91f13e73a3ccb42c9b528e713d2e4cb39c5c9326d0b4ec149c93a8dc4c2e55e4c93685a271115e48aa44f9530d1224399683a3e499a68d878997398b9392e60a4bd23354e71229cc5c8ba4d1b34d3a86a261ec752450d2e55303)
(k 7 18 0xd525c4ed3eaf127246731720e5095e9d116839722a68dabd172e4d58f92639483e0d46a544c51aa45ca2e54c4441e2f0314b83a2e5ca2289a070d15e6a95944d058fa1b0b05281889659e24bd1b274c12aa609ca978389ca949d2e55ed3083a5247a4e91c7d2e51895c9c8f26d0724e168ba0a45c379250a53e6a851c9caf47927919230b08fbda4d1f13e971270327415d0ba5a3e8bc4582e7)))
(br 88
(br 96
(k 4 7 0x67a0f0310f92a1b171229d34d13)
(br 114
(k 1 1 0xaf)
(br 84
(k 4 6 0x49c579270d21b1744d03)
(k 7 19 0x26cd548e1a27d1b356068bb3c4ed3e49a3e48d1f43d0d8b9a6cb08f65a8426d1b32c9967c4c679173c59650a270b19e1fc97494f18793627c9347c9743e2e27c65c952b85a26a510748d0b34ca544d965cc14e708b93b076591e272cb9191723d224986991a489e3178f92e4ac9124d1f8d9324d88f244932571f25d1b2649b8788b9e2cb2649b196a18589c93ecb5284fb2cb92649b829ceaf))))
(br 87
(br 84
(k 5 11 0x33c8f08d39a4648a22859724ea0a3948b9ccf1434b9284decb)
(br 115
(k 6 15 0x24d1125d0b19e246524fa364b9bc519264697585a1a47a4628d338392e8d9364d4e58293542c9b88942b9)
(br 130
(k 6 16 0x11723c9f19635d2b92b048b91f49cd7234ce479179192e7293660ae44f48f48e6a859495ca7445d1b6593248c912666a4d93aa311746d2523d23274a365932a119635d7311)
(br 82
(k 5 11 0x45d2928c97444cf10b27272b4e2e67917394a134d3e8d89f59d2541e1e88b2cf1)
(br 135
(k 6 13 0x930e6395064991e6090d3952e2578123cc18d9364fae48b9e29aa3e6998219e3334ececb196a12ab11)
(br 81
(k 4 8 0x1bc4fae49926c9d28413f07165970b21711)
(k 7 21 0x11724d3313c2769337c9d1b25c8f2448d8b28fb2c5b4c134ccb49c8b3c62e1cc4f9828322cd39291e0cacb91935498e532c658c149d594191f078f89391647a471741d2e27c6091e91a3e4fcbe364dae44348d91f3d246789179ec7d969d24a45c9348cf13051f26d721364eae65f0b29e45cd383a464e93547ce52767a8588b93acb34d2f5ca8432e7a4d51f24d1b26d7226acb24d0b26d3b11)))))))
(br 96
(br 106
(k 4 7 0x9f26d0542c89a0ad328ce5)
(br 134
(k 5 13 0xcf24c27d4348c9346d0b679ca9b274cb10232d1a45c8b40d1b4952688a164c9368993aa3)
(br 133
(k 5 16 0x8f083c962e32d1e9f1075ed3e34d7b47a4d1f25c9926c32cd32654b0f274e744d111aecf)
(k 7 15 0x4d99669b5c4b9264cb3c4992e7293235d471719e9d105265ae678cf8f8a506ba8d96679a68f933258b8b94ea7c294b226d9f1327a5c91b39d4dbba964d89b2e65635e2e4ec445189b25ce54157212e67a3ea5658b94e91b2649126c971228bb2ccf40d3f0719e8d9ae8b89f24e8199e41e969347c9390794a5d1326467a6c97a568bc454b0f))))
(br 130
(k 6 13 0x9b41b3c65ada9292ed728c152872294650e729d112224fe4e87f8f8894b9369f14654a84d5256919268f92e4d8cb536db110cf27d2347d2b2a469a16cb2864a6ac1ce5)
(br 115
(k 5 11 0x832a42952928546435074992e8d84fc5d1b2a4974e8932a61627d2b25c8f2351b42e22d7)
(br 131
(k 7 16 0x9746c8f48d2b39451d2548cf146d0b67a5672a6c658cb26d0f4ba369d25e8b9e252a8e8593335d2e262794ea7c13a6bb4d0f4b93ea103cb5d274fa464989f4b9238d93650a8c679365091743d0d35d9624c9b32d3e24ca132c9b51c0c25d964da2e26d3a508a526d46a9)
(br 133
(k 6 14 0x6b9ca874b9269d26c49a3ed319686a8467a2e4da7c8b889285ae78c4c65a467899e25cd724cf18b9364fa26a519e65c44a3)
(br 84
(k 6 17 0x4ba464a5234ea3ecf26c4b84547c9d435971724a13545d9e974948f48d1b3c50d659366ac4c2952e4d517435964da2711284a3)
(k 7 14 0xf641a46cf1aea10cf8783eb3e3e8da2e33d369d04db3cd7a3865a1a8935d2e0f61ca0c95a4d174ea7c5089788943a5c9319f1f45d1b26d3a6ac4c27c939e2971a71f8789f8d93627ca7a5ce58b8a7a5c9314f4bc7cd53c49b89a943f8d712e47a47315293622d1b24d1f26d2326a29e78a0e9686b2d3a35e27110c5a25aea3))))))))))
(br 115
(br 99
(k 7 19 0x25d2326ccf42caf28c85936509629f22e5895f0f444ff40c5097295845ac5292bc57a84b90d54c972a3918b14a4a12e48f8f92e2e53622c9b2bd3a8b9525562a4ac9981895a649740cb9888452c52b2a5e2b3)
(br 89
(br 88
(k 6 17 0x14f4a48f45c9f4941ea4c4bc7c911ca48a2e4fb3cb927440d9e4dc544999e5c9ca4fc14a12a4274a9aa9730d)
(br 129
(k 6 12 0x264a327ccf2e4f113a939225c93678cac5cc345049b2e6468b8cf5293d45c9133c9b4362a4f943071073550d2e46ba0e4ca2e6f67aa505)
(br 84
(k 4 8 0x6bc5c1e9e2435073c4ca829724355d24646cf)
(k 7 19 0x11f4bda7374a48b49c9d24c4b93ee54443d95e6992e52ae4cf28c8b93d20c9f6a89d27a8335ca31469f5cc344a4d547c8f4392648857c9572246d30532524ccf3c5324d92948c95a46b93551f25e2e354f125d0d4e92b35d1f25c8f2462a2bd2b4f89d27caf508cf2e4a1518d539428da6679aab952c1c959ca4ad1f34e4a4b8d3294e525d7267a225192b28d2533c92ae4a13960f05))))
(br 92
(k 7 15 0x40d1b42d112a50f33c519361a5173953a25ccf26ce53553e26e1e28d424ac772a6070d12e3953650929436061264b942d751872b4ccf27ca3858d754c1c5194285a228799e8186ab4ccf19e95c94a983c1422285a1ed799bfc3799e28d114961a23c7325c9d33c37a0a78c2c4f942a343e0e549feaf1264d93e4e9fe78a0a1364fc2d033fe1ab1)
(k 6 16 0x12734c932172543c973fd1f207171a71b19e8ba644b9fe8da1f152751108b49c8d396628b922829a611e949ff0722e7299f2513e67a45058d8174ca224ea8c6789f2248d24d2743ce52662e85a22af))))
(br 89
(br 88
(br 130
(k 6 13 0x33c993c4cb27c6593672a949f9829593e45ca548c932a49f265072506391e4f92e4d9cb392c9aab913ea10599c867c1c9926c839294260c2c9593d899cb03)
(k 7 16 0xcb22e8593e9187b089a2a44c2b4137c94b92847294f45a2e9769c1c639966a9364f8998f8d3899ca85c0c25c9f8390385a260f64b95965c1eab0d10d0991e93b07aab3ca90675559e499364b89cb3c932849723e2e4c8cb4e93e4ac7b32d1b266266a88bae4a9859354f60645ca125c9926d0b40caa952c744e1af1))
(br 129
(br 130
(k 6 17 0x45d1b4552b47c972649b2745fcb9a4b1c19685c7dae9f22a489328d9e24550b8f8c789a8489c44e528c6b88ba74a534cc78fa16cf226a9)
(k 7 21 0xa7c8c9346d8e4b9ab0735c6a8d58fc5c49a744392f5092e35d364cc546b9969f22e6b8d55c98235597131ae6ab9491c4431ccb789426a982a305ccbd1b3560e4f87b27c931aaa31aa9931cd378a22cf09d454d727c6ba2da622c997888b35cf189841b1ce527d42284c1519970d098b04b94a48b244e545c9d69a22678c72861a22e72c7ca3435970b09722e88a16f163996678cf42d4aa9))
(br 130
(br 103
(k 6 12 0xd79c936043174e93935d4a4f879274a5456266ac1ca488347cd32e446c9b5cd264a8a89d2e58e6ac2ca7b941cb0b9c9e2a9)
(br 84
(k 3 4 0x354972bca3)
(br 133
(k 7 25 0x23c23d2b49c832264a919ec31e4a870af9291e93244f147c9724a78c6c4e4d763a929926c0c15ca4f254394f2bccb4991e4884395f258d8878f92e78c5c9d20f15087938af4991e489e272a3e4ba364c9364ea2a9f087638b9304cb47a46489268f92e729368a93b1318e9194a57a3e4e9e225ec72bc9127d1f25c1969dc1c9192a2b1b23e99275aea113e2949f305a650a8cd5)
(br 131
(k 7 14 0x91c951f10e9746c48c9311325609e299091979ae9b12f4f4e64b9724e9ab17173150879787b9192232d2631d364c8878ba941be361724eced1545c97295969f1962284324cd531d724c9364951b18f2f48c9145c9b528d54ec4c9193e8a92e1cc978ba2645c8a95e8f92272cac8b9cb1325c37a2663c6c99275aea107f529324d89923d232449731e2e4e8b98a8cb89942a3)
(k 5 12 0xd331e5e870f69346c973949392663a64a32749e9cb11)))))
(br 131
(br 84
(k 4 5 0x972bccf126a0946d719e859aaa5)
(br 87
(k 7 16 0xb927467a566b9266a8933553a4cc5ca6c542e50e639326b93aa104e93245355e29f09935d424b93e6793ae50c732e2e5c942a30cf3391e25e43a16674f6464f6364990b48e3e33d3228285bc5464f9ca6aa94c1)
(br 134
(k 5 12 0x23ed54798e6793a2049720d29224b96bb4c95a164e9364cbc4bea7ca111734d3a5c942a3)
(br 82
(br 81
(k 5 10 0x9132d0b18f411a6639514a49949c8f9c8d301d224fa16f1)
(k 7 16 0x5ccbccf3951b244cb12b46d8f231a66ba846bab231d272e45cd64ba35cf633d1e489aaf111b3c4d547ce5285a667a64409aa44a528d972679ae78a6c8f8cf3390b59c8f788d7508f149833d4963975326ac5c1a67b63996678c733c5d19ecb8b92b33d1e489263c63e33d3219ed34dc5435de29f1a6938cb6391e32e46489ca8d8e54c936679ab13))
(k 7 20 0x859aa91a1c931ca6a91b45879246f192ae4918d74ae4a4adaa990b930491699ae9b0cb20c791f52b47cc76b9124ad324b8f125d726ac5c7892e5c98225c9b30516a0893304d58ba7433d7278c545c9364ca7c35cc769878b4c9723c9b46c935c93a679ab131ae21d2e21c918aa364c878b5c973562e4dc994f893264e51ca4ca4669b1c9746c9d35626a10d33053a5c942a3)))))
(k 7 19 0x25d1b28cd33944598f2f12f698f145a4e4c92251c5c3c62e9d126519330d25e8ba5641a3e639125199647d324eb048bc44cf11b494de4ca3e4b95e4e93e1ed1b2849ca1cc12649d25e3e86d3784bd17314949145492c5d0e47ca125645a4ac14c8c1244cb8693ad7092a2acb8ba7cd51aa4c9468693a4389d4f942af698b9678cb294c70c732e1a899aa52b4de30b)))))
(br 88
(br 92
(br 129
(k 6 14 0x26cd319e659368d93e24c9f26ccb789ab0709b46c9d355a67899f1318e67c3c679968d9364f9aa63c343561a5298f0b127456729ea3e87a170512ee5)
(br 130
(k 6 18 0x3dcaccf10ed326c9d3fd0b20e8794b69059ec2c72bc8f2b657c8c9f25c9b2750f838d323c9325c9b456265849f2bd1343d423c487b4c9b2564b93653ec3077f88395ed3729ab39)
(br 114
(k 4 6 0x8b46d4221f558689726d1b35626d3)
(k 7 16 0x1268f99ec7354af24a4e99f17126a795e67a362953e18957a464fa862e6a92b878af24cd50c795c8ca6c7c9746c9d24a9b1ab0d15e4ec3da632ccf26cd589c1c51d2b0d5578d36792f1709369a464d9e315418f145c9d29452b3d3e20e2687c2c93a36679366a917878869368319e6ac3c789369d6984ba366ab4c9b196479268fa1e4dbc507116869e3158989f4ad0f31e163c443e2ed342d5eff))))
(br 129
(k 5 14 0x44c1f47f2451b294c134e3e33e273d26663c344d98e86aa486c2ca8a2705)
(br 130
(k 7 15 0x11646a3660abc938bc1c8ba3e8d93326c8734ccf49c934190723ccf48c9b85c94a8aaa5549d3545564a93a2a7fa468fcac5c48727e7b1783a84699361d53a67c4c7f90792c3c5793622dfe43d1f2bc9b11f44caf63a1ea192a9467883ce5fe5064aa9)
(br 133
(k 6 12 0xba9aa24ac74f8ff5793a2bd0d47c9d3562e89b4cf111e4993a8da2e3c4c73fd5ea123e7f9e30f18e6786395ed31268da84a933e4aa5)
(k 7 17 0x12b45d1f3548b16747ca98b98e489aa4e93660abc24d1b355e24e9829f44ccf26246e562bc914549f2a4d58b99e1575791e4895267c5e3e4c51b47d1734c9b33e2627ccf60bfc2bca127d8e8fa2627cc14ee0e679ff0f1a619e69afa9dbc64a8b9557f9553c478c9457926d3256ff45e1e2670745cff4fa26267516a8578af929298bc1d133fd430d)))))
(br 96
(br 106
(k 4 7 0x3fc82c0d0b2467fa264ad3651b4ce5)
(br 87
(k 6 11 0x2567293e5058149e4a5cb2c1bd965191528d7272c2d11085a4ecb83c8c12b92c5511435970f1468288b42ca339572ff)
(br 130
(k 7 14 0x32c9128c9d47c9733ce545447c9913ecb2e4a39ec0c45c9f4457272c3c95a2693a364899e33d2326d96518c745572819cb0b09f24d136594624d1f26c9f2450f33c9591667a4689a1ecb0d34bca58b9324d99685a8e4a35ca5a2a4ba3e9f2749ba2ac73950f5cc1cff)
(br 131
(k 7 15 0x1171ae8ba4c97216cb47c990cb8ba1648a364ca8c9b1ae659464d98f13274cf1a667863a4b1f33d1352842c8d44ca3659a69733c9d5cc8c33c9369a064b9967293e6b93a2529323d232451f19e9b25c97a7c9910e4bedae552c3c988499224b9324db5c9d51851d2d7267a46ff)
(br 133
(k 7 15 0x12b24d1f25d1b6393e47c92a3f6765a945ca8c9d22e489468693b1333c31d4633d732324a7f9ae13181a56729164ad1547ce51499e9b46cd309b25ccf395ae8f9226993e4962e7f90345d1146ce5acb2d4b0f)
(br 135
(k 7 16 0x1a695a0665ccd2526692c8c9346ce50ca9d0cf45e068da7d110cad70cb4799e08b6b9a6cb33d268f92e52e3633d322570347ccf0d747d8e4b99ecb24a728cf65c4c819068f9ca67a65362628b99ed788865a4e89cc52547d232449333c35d2b98a4a4991a88a468f99e9b265178a8ff3953ea5)
(k 6 15 0x31c8f25c9d11a48a5e479366593b0d0d798a948fae48b9163fc65a3663c552b2451f27d176b88b45d73031034ad1f2452524b1b28d4a4d9320c6a347e2e22ed74ec4c7f93aa3b3c4da1a2e5ff23)))))))
(br 87
(br 127
(k 7 18 0x454f112b4e567a4c5c69a0a55cd3a4c7caec342849d46e2e78a7c8fa1a509364eaa5111a70f42c9c8d34461a7888db2c8f24ca327cc725c9d434d54ce0e45dca24e8d98f173c55227cc7354d34bce587a16b9)
(br 131
(br 84
(k 5 16 0xd70a547e0a789228da1a4b9ae3c53633e1e4e89991293a3685c8d053c5720da6f35cf15098ecb)
(br 92
(k 7 20 0x25644a1645e0a9398e4eb2c9309ea46869e2cb274df1f25c3c5a695c6c4999e9b394789a643a843c48765926117339be3e196874b90b21cd3509371508b90e67a3693a164dc14f131c9d65a7c95a668d92725d1b6599e4fb5449942a31aa6b8cf35d0d25ce53549d34d970f)
(k 7 18 0x4ea2a50c149b3c50d43c91a66b79aa7891627e4a31e366b84549f3566e43c152335e2e09f86ccd273c4d74b9a60c7175184ba2a639ca6bc5cf13561625c9f2451b31c5099e534e88b8eb3949c8d33c9ea4f2313d8bc5442e468dc7c9731c9f3554a27c9199e6aa949b274d734e1ecb)))
(k 7 18 0x19e9186f699264b9e2226364dae46998e5c9e237a748ba0a47c54659333c5729f1ae86a844cc4486a8c4164a8f9424f8284a3929bd96889e2a51726baa492a3e8d93a50a221148f5c9e26789d23e8d0a11a691a2b4147e4aa524a78a7d113559608f8a9424eb4e1a0a14462e85b5d530f)))
(br 92
(br 114
(br 130
(k 6 14 0x1ae35cde4dc1c4ce0e2664593a49a06d37f93e54d2445cbea930b48d4a2853a4d89351a064f89198e6bc4d1727dfe549ab39)
(k 7 17 0x1ecc74951b28c9d24c9b12ecb19697a3e4bb5c9f0cb5088ba1d2e295464d9aa4fc2c5093a2e9264cc50a0f3942d4a6ac4c91aa445da65489726e0e4f92351c0c5091345d03499aa32d3e1aa478974a6468fa364f9373152852b2d530f09314745a5da651a364d886d4e2e266d331e164f849b4c9b45d0b27e1e48c9310f1746d0f6a952ff))
(br 130
(br 133
(k 6 15 0x41c9599e4da0e32d1f33daf2516126e0e54c546387f499334da1e41d3a9f1a641897454cf6b8d72a53b132064e4f123d2347ca940c976590307b3fa1e934f93a32e26a128cd5)
(br 106
(k 4 7 0x11341c47d0754936cf34ca3)
(br 131
(k 6 15 0x24c8725c63a2ed7274cf12647a468f92e31d364e53ad315250d366b84d99f3d43d3b132364da4a8794a4b99e9f06a3d93e938c792a1e54a468f92e1ec9f52a264ea841ed264f8d734cc74e942a3)
(k 7 17 0x1f5171fe4da7d251031e59692a3e4b8c725d3e47d3ad70cb1ed254983da2d1e918d3235e28f90331c8f35d2e4acc73c62a165334951f24d1b33d361968fa1c9346c9b35d3a2366393749196639e28dc0d531307b7f88b81a8426c6791a4d9e263a370389a1e32ccf6b91f4fc441eccb24e26a3))))
(br 131
(br 106
(k 4 7 0xa13fca94ac99c3c67a7d13)
(br 127
(k 6 11 0x272c74ccc2c5c99a6c63a2e4daea9d43499a3647a16869e225d0d50c549ba7c998d38b93b1321635d0b4993ea3)
(br 135
(k 6 13 0x4ed334951f23c4ba4e8dc8cf113347e06a91e24698e818cb4ba6c9d29e929a6479e25488a952594da364ec4c81a6697a7c4ba368993ea1)
(br 81
(k 5 11 0xc749d1b23d0b26c7932c1e5ae859529323665a169f216a1)
(br 80
(k 6 11 0x1a69193a8fb1c35d0e54a5c35d8f1b08b4b98f0318e8f8d340d1b9b9e315137639968d93b13216819e231d269f)
(k 7 15 0x11733d8e24d968fb4d230f123e7263a4e970cf42d2365aa44592e67a369b08331cd74b91e49923548c74dc0c1168fa0da6194a94ba364da7495a16928f665a3e8d91e4d8cb0cf46da6a526de3150fe21b334ba364e9038ba7c31da66599e49a3642d2333d5233ca90d51b4d84da36d38a93b13))))))
(br 133
(k 6 13 0x4944193f0d0d32a4f141c4c27d8e45ca965883899aaa11171113ea324a7fc3c8fa5622a8da851f2a58e4951f275038b88bb4d1f3fc9789a1a32d3e67a22d7)
(br 106
(k 5 12 0x44ca927c9b28c47926549425192e8d89746e2e4fa22ff0a186a268d93e8ba230f)
(br 135
(k 7 17 0x7fb4d1f46c9291e47d1acb21a3fd23bba3e4b89333e06a924a32d0305946a2d2546ca986a6c4ba0678c5c6b87d45e0665a744699e63846a3e4ba2e67b2d4a49445a3e929530d4d9e3151fe9f2064aca940cf132c439528b10f2511a92c8c9347c9295278c6d361ae97ccd3a32cd323c4bc8d1f3c445a4a7899e9b1a71b52c4c47a3e5488d6592e8d9033c62e24cf14e8cb1969746d158993ea10cf2a5af11)
(k 7 19 0x11b22ed333c4b92334d9e6393623cd78b825d0e7d45c9b4e8c733e2632ca14fc0c9981a6a145b1ccf48d1f1a697899338d821c9753cb28d9529999f134d9354ad1f25d1b8b88b1a73345d3a34d3319667a471347c295a69746c4cccf89a6d178a899a2ef14f84564669a0cd727e1aff19e998cb25c9d33d168b93e8aa471126686a2244523818ff40ccb1ae9389942a3)))))))
(k 6 15 0x10747c9b355752571b27482a4b171ff0f434ba93a86c4c6aaeaf1444859febaa7e8d90b4c93a24e2e21693898f15193f46cf128d0b8693188b5ccf)))))))))))))))))))
(br 120
(br 94
(br 90
(k 7 16 0x2bd671b1ee4d95ea3236bf39ceb1f67b9ceff23687bbc77a1e7f9564fcf740cc99e9e7112c48d96279992878851c4b325e38cf5193ccc6a7ae30f3465168d9c71343cc98388dafc77a0d0f3ccc97f828dd6799930788873afd0f8bc54f9)
(br 124
(br 82
(k 0 0 0x0)
(br 134
(k 7 17 0x77a3e38d1f3bd1eaf27c69a2698c6c8ba464b92645cef978d34c6364d93a22ebf8988527dcea317f0f10aeb1ce69aac4f52227a859c55e5593377ab447eea175064acfb38d3e62835246363ed1727d133bd5ab323715)
(k 7 19 0x28d3d20e38d1b8a9aa4e9d64f5f641ceb3ee2645616b32ac4581748ba0b8e2a6a9d67dabcad0fb579a6ff1aaf72c415c877da424851338e7a8a91546c9b4f859bec9b4561627a89bece77f9072bce738d297b91b38d567595a58afc989139ea2a4f48dc549eb8ceb5f8fb5788dbece738d567b95a58bbd0f)))
(br 134
(br 136
(k 7 15 0x75992fb0efd0d1475a8c9b3147d9de8da2e1cd369f38c7188ba349b2fd0b7591742ce34fabc459f677aad031a1a29463da163ec24e4bda54656c5cab4fa2645d0b75a0648cc525d193254f45d0322e4ea7cd09c664a8e0e5cacc8b8f69192689a16819725f9dec7)
(br 86
(br 129
(k 3 5 0xb33bd0f42ce7)
(br 119
(k 4 10 0x2ccc94cd1728d132325cc2d0f2ace7)
(br 89
(k 5 13 0x5948bd0ca183da4f3b48c973ad1934d1b7d931233458bc1cc9)
(k 7 20 0xcfc9df72f48c9da664588b21d1e910bf97a4658c84a1a4d1f2460bb2f48df65cc64bac6c9b39c25e0e4f9f628dd62a2d346c8f162eb1236997e75a449347c97a3e9fbac5c939ceab0e73ad7f130e7699563ece2c90c97d9ce8b92f39e270f05fa5f3326cc9458bf1a7458b82e93e64a4249afc9b2adf64bce78989347c9b46ceb57c2c5f9464f9268f8af4d9ce8b8bf26caf859233ae262472187956e3))))
(br 89
(k 6 14 0x38a7d0b44d0309f0e2a324e2e3be16559a6898fb34d5e81a3cb91c69092e4f9621c4b14d89145871a3c9193a8c98a779c6a32767186a5fa7cb18b87195f753ac324a3ba9c5f61754f48e065f57307)
(br 88
(k 6 17 0x7d90a479269098e73afce326c48bbc9d1f6759cf0f1c64ea7d0322a639deaf07b454932e48f41cef26d175f89b34d5634e06526167395f1b)
(br 129
(k 3 5 0x41c99946c72aceb)
(br 117
(k 6 13 0x4cd1715e77a745f9729f39d0f0a35797e34d2120e7dafd1f26c34e2f152e53e898af858d3559cf1b)
(k 7 18 0x9b5548d97e2e516999151ce49afc972e62e41c9b6293aa31ce20ee39991b39c5fc1c9347c974662e4e9729f43c38d47131468da2eaf012e47a7cb9429c6bf5187157851afce31c5361c70746d0f8b87192ed34e92f89bec8d8e32e52f1a71b26cc50bf83936fb2754646d1926ca399315274b94fa262324ba3f0746d1526c9f2e4c757c2c739a621aac5c47b39e368391b44e1628d8e579f664956ef)))))))
(br 86
(k 7 18 0x589194cc9b3dd112addf0b23e908598c8af25c309de43962b38ba227b93f07119839ee88c0c8c9de88a067bbfc4b91f88a628c91926e168b9fe7bbec90bccb0a4273bac226699264f946bf7d8e71cf2346c934851944cef27ceb4460e22ceb5792128c7d94673afcaf40dfe485133acfb7992127ca32ac5595ebf3fce77bcf50f)
(br 82
(k 6 13 0x73d751f3ec4784fddc47abe22559667999273b8c6395e5585cc44c97d9fe73bbc444c9519e673bac69af2c4922759923fd0f41cc96b45598a63ae62315)
(br 117
(br 121
(k 4 12 0x28b314453344d35314ff42cb1354d3)
(br 89
(k 6 17 0x594a5212451f18aa338c9d355134448b8a30d62289bec5851b3562f0b2ac77992718fb38d1326cc92ae423bc8b88a1703242b11158ba26859ceb9)
(k 7 20 0x1073ece738cd518a699c6ab3bc41d1f26cd525d8a719568788da464b9c655a1ec59095d8a91785a22698fb42d7273abc9a9de71ac4739627f9df030888f671bed4611146df7214f962699ce05ca7cc9839c7338a89abed8a18a64cce161273bdf685c6d5641d5ebf)))
(br 119
(k 7 18 0x26a71a2a89a22a3324ab01ac56c628ea3899c644e1e25e8d972a31ce71a7d0f444d58599255afc8dabc7186ac2ce35f95e55ac494a265c94f3ea2e4e851c5c9d2fe2264941819357b898a32589727d40cf732616558f747cb94649d39d5eb31114f5353de328d9628b888a37193161e5c8c9898a345e165791b09fced2e919364997e8dc449ac5caf11b7ba8cc944cb942d66fb)
(br 125
(k 7 20 0x262839c6bf13141d1f25cf727a69c8441d468f9368dc4458d2e83c5ce35fa7cf30f67f9c679aac559c70f0ab47d075fc2c5f9239aa16af2ba354af9aa1679ac44845dba9aa356325ac8dcd62e22f357b9568993d464932ad1f13e9746d132bc51a0e26e4997e57bdd1b45e6ae3888bf2333558a162acb1325e6b31ee648ab14747dee4d956589a69fa1f3571c0c42a3238e2243d8a21562b9)
(br 127
(k 6 15 0x226c722657a2e136a344caf699ce7bafc8da224fa167bae48ac3c6aac49c9ee739a6ab1155c94f4f9920b9639cf1551a2246d5f0720e89a1e5597269992f30ab444f33258b03)
(br 89
(k 7 19 0x9ba32899a6559192c48ba2dab0b22e4d92b4f49d6a9152c448a2c9ea2a9097e57a174111e589aa8ca271712e9f2748ca8cb973a2250457a565890648c551947cc944ca327cb979919444f30fa649a6176828bc54b171c1c9589da833d8387d4853e41cb94d89f39cd55187d45ca3485e638d560d541b9e268899285c0c445162864992e88993032c4889631734e6af7)
(br 88
(k 5 9 0x41d0f27d192ac854d47b93e7386ac2cf78c8d53de2687afce3)
(br 129
(k 5 11 0x18e889728f9c73541c4b93526d1363b5471c3d0b1c6c9)
(br 121
(k 6 16 0x41c9fa7cc913f28cc971cd45862a45493038c558e5f25d1b39d164d62e4e483c5d3e22e22af1334661e7b94664a262267ba2c9f7398eab1466485c9c68b5595f0b18e4fb54d3)
(k 7 15 0x354e3444aac545f95e899562acaf325a6738a345cd347dab0b2467189192eab898ab879a65ca16f703d9a64651742dc662972a327e5c99273a7d118a9aa11571a2c8a98b172748b9aa9f4455e2325c992e38786acf50f34def07))))))))))))))
(br 90
(br 86
(br 124
(k 4 6 0xca5791327c52994a4a3)
(k 7 19 0x3247da42bf25697a7c839c67b937131852e4a95fc4415689952d72fe42a317e4ad564f92388c3c41d0f32656e711b43ce35fabc20e7da36b32ad0f64bcc506268d8b373952879c641d92ef12f3ee0e42a1e95a4e8f95e71a36899ce519722227994671acd92eb13f839de8fa3673946888b3649722bde623dd67b8e359c6494627bec64bcd0f10fa0aa4ef2ce7795257bdcebbec5d19))
(br 130
(br 133
(k 4 11 0x11b0e76294255accaeafc6282aaf3dcb133ca9)
(br 137
(k 6 13 0xe724e568b9ae519f2bf1ce6b952ab045aba99275ae2649d284ab2fdd65749d314ae93a62cad172a622819467cacc819ceff12e4da1e7c9feb1)
(br 100
(k 6 17 0x27c8f274a3456368f9564bb5ca9091c6c97445ae67bdceb06bcf5175993d24c9f5192e2cd524c8b693a9593ed7264a94d9238888f264a345dd68ac1c6b9328b99e54a2b0f18a87a2254c0c4f5aeff)
(br 127
(k 5 12 0x46d0345ca108ac6d5650c7ca32bd072c4a92fceb)
(br 117
(k 5 12 0x4d9c659c1d030b149caf39c972e4a33167a27caf2ccc571afccf)
(br 129
(k 4 8 0x33c852ac9927a9093287c449e956a32c4a9)
(br 89
(k 7 21 0x7d8d92e57afcb927b152ac4f532579422649b2ae36f708f2e4a37194257b9c73c4473a2e4e95657972cf2a44fa467193d38c8f4992e4f57e2829f94749e564598a71a42919267d8d8714c8c52e49d4d9412762e0f65f9724b9c73d45d42049dac99b0a7e5ccf62a27ce75182755e5fcae2233c591f48354c1c67a2a508cf4e956f9)
(k 7 16 0xa09428a8e790c1d112a49192e45e0e2373d2bd324d8af1c4934e8a32bd07275420b94f97e9195f1b41c9926e2a2fcaf39d2325c9b2e49d45462c1e1e1ecaf25d6254b8c38ca33dc9b43d8a18d2328caf6796254aac28d1f26ca13ddc655a1e5f99ef9))))))))
(br 133
(k 6 16 0x12f2da832769f32497a7f1328511142a943c8dbe4ab11143cf962bccaeaaab117e55a0e54b8c46ae4af)
(br 129
(k 6 12 0x6b966a31af071af133bca11ce419ae4da2651c44eb0d7464ab88942f31ae75bfc35e722ace74f636889e6879d635ceb7f9f335)
(br 124
(k 5 10 0xb08fb1511a4e9f71328497bfc8ac3c719f673c1c166509528a9625d92b3c1764abf)
(br 121
(k 7 21 0xc54d9724f9424ec1cf744c25ca93dd365c93e89c44494c52762224cc909b6b9ce5192e4ca333d2760e35d3e2e515274a30d747c9b92a2a4e952e7899427dacd0f18a6489298a4f92e8993251b5e227d8c587aac509f635d113dc24dce275c67bc1d0f62abc9a8c547d132ae2aff14654a2a45c9e93a8c946b343cab62bacb1)
(br 113
(k 7 17 0xd746c2ba7d9294227cc58cbec4287d2bd7e649730f17e5ca2aa9064cf64aab1926b8c91927b9733d928c92e49946d193be2a02d3ec9425e7e4d9de57a364ca33154fa26455424961e1f5173dcd754c1c46a26508995f89ea2a54c1c996490f55bacb1)
(br 117
(k 7 17 0x11146c9913e4c952bf44cc517e20cc5324e78abfc1335d454c55f9ce8999277c3c9ec1c649425c98a454594a992a2a11f2525d192a4a394a233d2749e93a5fc4cb92860eb327a929de91a2a8f92e11f2b8da1e4d90f559427397e67abc2650f2bd7eb1)
(br 127
(k 6 10 0x4851151c6c4793651c4ca12bc889425fbec4a636889425f89d7395f35064c6d4619246c6d5646d5f15)
(br 88
(k 4 10 0x83bec41d1f45caf2a4bf43df6cf15715)
(br 87
(k 5 11 0x12349462bece7026c967a46e2a18a5c9ee4e8cf7dcf62277c1c46c3c6b97221c9abf)
(br 131
(br 84
(k 5 13 0x1742e5ee93a3e8da424994235df6519df3d27a6b9464d94288a1f15)
(k 7 20 0x33d1926d1524c9739cf7314cacacc90d74fc67cad2348493a42c94649f314e79293b8acf49d0e22045d32495a4252cbf499924c9373d92bec39d671307dc5c33e464d9f64f97290cf64a1f62a11b152849d48dce242628fb2545519274b989a8c8a9192743dcc992a2ab30e759a331328e7b110479113dcbf39e4a8a9724fcf49d5989f26ce72754650bbc7d9cf0f))
(k 7 15 0x6b9de8ca22a32848ca2f35236aea22214c544523486324d87d5c847a2d1b264b98989f4f547251ae5f94223250bece79a885264d71664dc4c1e87b2e421ae9cf110ba33d119e9cea392bdc02d4f8ba7d315f673c3c5f9ae44532519420f7131af11285ee3ee1e8aaa49a9ae2226798a51cf64a2cd3519c889724d9ce6282533cb928e7b257b84693ad739c92c4e1eab)))))))))))))
(br 130
(br 100
(br 82
(k 3 4 0xc5292629f4a3)
(br 138
(k 4 11 0x27c972adc667a0e519ae7fcf4c7)
(br 127
(k 4 9 0x12b9ea0662aac4ea8ceb34cc7)
(br 123
(k 5 10 0x34d0740c4fa648d9a6ab13a55a06a343c4449d33e7aa942cc7)
(br 99
(k 6 13 0x978b31f25f032db1327d0b024c974450b3db8c90a464da228f92eb327e1b071564f97e81a8c55a2285c3c40e1acf)
(br 129
(k 4 5 0xcf34c679d6b310d67aa422d1744e92d7)
(br 84
(k 6 15 0xfa8992e59afcab0eb22f1b10e8bc4c9732cab5fb8cd30ea87897bad1323d11929324ba2e0aa75926889c72545c9726c995993b0721aa310722e3f93a4144c83a661b0b)
(k 7 16 0x10d02aa232583869c963e22d2e1fcd338d3d083a42889f61b4f8d88b4c886c1c973ad3623c994849347c9720f1b8b88d8cb34e0f0d518369d73d434a326e262db1723c9b48493444a367acc4949d28e261471326ceb32d7e6789d24c9744492a3ea9a464893249936e33ac86c4e1eab04861a7d839964c936898cf3ace3558cb2650744c9d51a1f0b))))))))
(br 127
(br 117
(k 4 11 0x4ad172649b132a92751127cd528ccb)
(br 95
(k 6 14 0x575852573d10a4fa7ab92851139c4de0e509aa9ea8c4ad3d83a2650aa46bc3c4ae7a5198eab3dc8db1426656af)
(k 7 25 0xcf18e83a469090749a066789f4553631d1f26d03898cf2861ecb39c46c8f83a3e919ce4b94a20e9347c9739d3a4da2e88a2a0fa4da06cb45d3e25d1b18e8f9ce52a6d174562632d4244e1e45c9b284c744d46b91961748d5c98e1aeb932d421b54a51aac898639625593250cad0f65aa4678b983a1e52abc34d2331d1b24d62579039e9424fa2251a1ed523e51bdc32e067b94689a1e1bce755917579aac5)))
(br 82
(k 7 18 0xcf3148f22a89a168791e494f250a22679f433e4a455132e4a11c68d94267c2cf70cf92a225c94285d74fab311a2451f42c9726cb341c8aa23136399ea90cf9288b46aac83942879152ada667bac47abc8891b559115f5525187d43cd36b8629a6b69f5667599f032da1675d234eb47ac41f6daf9)
(br 123
(br 89
(k 6 15 0x2acaf47d1ec534cb9132a342c739a65caa4cf07b508d342e9e27c972bca934d0b5f98a889c65c8c5444e32e5470715d3eb1c8387d3e64a5c9ceb1)
(k 7 18 0x8f13b49a8d0f2468d92f0b13f31d8a699726792685aac858a49ce5c94650a06c771aa4f908d2458e24c9769a064c936264b98b846b1e1e38d56739f285952b10932c4e73e5c667a165595233cd763abc57a0ed518a5099e8da226a93d83a1e859254450742d524f50b354c75593d5c95ebf))
(br 99
(br 103
(k 4 7 0xb32bd0f42c699428895e59a1f07)
(br 129
(k 5 8 0x123196889c651acc919666a946a909726d1127d9662946ab)
(br 89
(k 6 19 0x21ce71cc8b49d23284a926c47dc68f09986a2b1128caeb54cb1aa32c65d74b92a4fa86c2c5ae266590b86aacd2a2a5195224695a2271b5c9b2452147cbf25cd3284a342cc586c1c65a16af)
(br 88
(k 7 16 0x236db0747c972648392646abb17454e727248d07929728f92e4c9ce8ac4c4ba2a6aa0ea10e332d15356bb0f17d83a465ca424992e73848c93b0a430747ce74c89197e7392e4fa3ee32e4d38b8e339d1f25cb9509252e4e78989f2854f44ce724c9147c9723445b2ca987c3432e0e127074551a739aaaf0d72bd15659aaab)
(k 7 18 0x38ccb454c513e42a2e4598a8f92f07354869ce6aa8cd3088a7d15838509f4e77191541ce7899a61e50d22a93518e334d0f39e16b921669a467388adb50d1330b39d1aaf10e08d8395e6f4997e4b8af243255e5322450f2bcb925d3634c978ba2a41d15899ce12e5f9ce8ab8d138894738cbf26ce7454b9519aaa92268a93e5788d434bf44c9f6b9a639d52ab)))))
(br 98
(br 129
(k 5 9 0x22c9f2e4f938ca30d542cf973acccb1268f9ce86a1ed7)
(br 89
(k 6 14 0x559d673b8ccb1963c86d4ba365f93d7586d2762e8ac1c2449b25d1575997131c665c446aa8c27d1e27e0e65a2651c34719d639e2e5c91b2ad3e57a1a519970b)
(br 95
(k 6 14 0x2aa4992e57956e326ceb0559b6365191b3ae2a10d1f25d1789a3c5190d27d564dc4492a227cc3c4993f071d65794255a1f0b1428395ed5)
(br 133
(k 5 8 0xaf2aca0c5457a2e9f20f131966aa2aa11566aa8c65a430d)
(k 7 20 0x3e4d513f0727421b076591e4884fc963e919078a891b2e424992e4d9424eb8c6590d92a2e32c559085523cd54992e4d9178a93aeb10738d1a38cd7499078a936509aaa30419564a8b9aa4ec448f9d67382bd233ad972b83883b2ca339d3628e2e41d2587a2a0e7a4a0f25868959c6cb454e78989592e90a3ecb45ca326d0d39d1388ae44cd2e4e92546d1527d1e6a90d38dd644d0f274d588889b5d46ab)))))
(br 89
(br 113
(k 4 9 0xe74450b28ca93ac479468aa4a889d655a16bf)
(br 129
(k 5 14 0x27c8fa1acf10b679368b9f31b13a8bc45132264da8ca92ace73acd5)
(br 117
(k 5 16 0x16b25c9d44ca92c4d383b2cf913e73afc5c93a89a2e73c444ca8c5cc2c739a6ab20ed5)
(br 92
(k 6 21 0x10d46cab454e72a467a1a4395233cf6479ce5781ec94e72bd260f5412747d8f92e1e47b23ce725d3e4da2e4951739d428a94123c972749b45d1539e27071ae73a268ac44a305d4ea1a559530b)
(br 88
(k 7 20 0x48cf673cf4479ce5592a42498bf49e3e4b8a3b3d2324e365853233d3e8b93f8ac1c6b92e4d9ce35d971324a33d164e92e8b9ce89a2aa10914849326c9727ca145c9d83a270d0a0b2cbf20ea13e6922661b0b)
(k 7 22 0xcf32d232bcf9354979e83e59e4b95f3d4e9324ac48afd364f8e789a2b0714122d13659a6d713b47c4f85d264db1b24f2345492a2a9325ca93543da767a13b07738cb89a8427f3d839af1103d996cf2769f39e0e89a226aa8c899a632cbf244a78af244bf25c99509369f838cb34daf0d0cb2a692434a9454d55089d1970d44cd551c2c355ce354cb85a22ab))))))
(br 95
(br 87
(k 6 11 0x3ad1717283a2e6b8d326a3c4c9c6a332c5c9a6519d665c2c38d1f26cd72c64a3ae2285996ab0ab34e3e6a8e74360e575d73d)
(br 106
(k 3 6 0x27a50c1d0f42d11)
(br 85
(k 6 14 0x589530f27c8799e8f1225493e7599e35ce747c931d66b99ea7a3c9926c4f9ce5ca861b1b116225524fa1f110eb38cd786a8ccb0e738e1b0b)
(br 117
(k 7 18 0x21a44a1c4350ab11629f1355893f212ba973e4738e758a4a990b1264f98da6d1538c5ca665765f132564892e7c9324f4f98a89125cb94fa84265531119e7195d245425ca8c196cf41c9f2464a5889f4c9362e6228a92b899f30f04d9233328c999a71b38e1a89a2a679727ca1f0b)
(br 133
(k 6 17 0x24c8f2449f26ce733d1f25c9591247936739226792ea90b14c9a72144c5a5627cd241749f86ae439ca933c9fa2a2aa1152678cf27e1aa30db0f)
(br 131
(k 6 17 0x4ac90ccca3a566bcbc9345c9727a991064be56909f2698b14984ad2747e4a4c9f30d8792e8ab2c32e7b1327c65c44429168f9524b93e9ea84e723635d264da2654942a3)
(k 7 17 0x8f1164fa431747e7e4b89fa6443a3d1525d525cb8c26f3f2e5c64b82e92e5cb8d524dc4c99886a3e4f9233f454a92e636a112e4d94254a8c4fa1a4d9531113324ca35096254b2ccf02c62e285264893e8fcfc97455111426b962b97199f0f)))))))
(br 106
(k 5 12 0x27b0743c9d2ad0b12334c9343e0e7595685a4281a26b1)
(br 87
(k 7 14 0xd326d23454a123ccf1329193a8689d19e0e2e50d2761e435f2cb046a1e86be49d4559667ac45c93a8b9ce8a8cf4553e32d4232ccf51a1f0b1071c6ab42d116599ea902c53e7cc3d9609a7c92327d1186c949d454b1678cb518cf558b9859ceeb)
(br 88
(br 129
(k 4 5 0x1aecb1ae8d9a6cf19ea9)
(k 7 20 0x35ce74d8cb39d27071256991f1f25c67854972cb38ce74dc6c9909092e0d8390a9d19f171964d9a632ccf8d9074ca2e9f27a73c5422ca924c9f659ce7193b0d1971301fd3f0738d96a1091a3e8db5c19e0e9f454a96593927d1567c3c27d962159eeb17265a2a33d3e32e2632d4233e1f0b236719968589d42ca9898d72649f38d422a49d3e4e746c9926d0b455131ae859c64fa2aa1879d6ab))
(br 133
(k 6 19 0x11649a4e8f91e919c64bc1d1b3ad1713365a8483afb1519e8ba1a759ce9f44c67c3c4fa06a311aab)
(br 85
(k 5 10 0xe7454e328c4aca139ce36b9531319eeb0d7454e345c445248f32e4a4f91b0f)
(k 7 16 0x11a9338c971c6758973ae0e9d24254a069b11f1708526e0e71c5483a2e8db5c24f0740ceb1ecfe41c574fa7b4b83c8ff118a9368ba7c4b9966bc4c3ad967193e4ad1783a2a89a8433d264b93a39d5540d366b867c953e899430d0d332e0e88a268a9528190d2248f40d1508bc552723d0d3c93a4ba06d74fa8c4b92523c9b4353e8a827e4a81b2d1541d17678cb38dae12e71b2c9f44d1540d430f))))))))))))))
(br 86
(br 127
(k 6 14 0x41d11464a344d033acfb2627d9d6f92324f9f65191349c9f28d19699ee889cebf24e4fa467594681a3288a167d8af244b125cd345c9927ce728d7e7bd14a5)
(br 134
(br 124
(k 7 19 0x8995e7dc943acaf4c9628f10e9124c4c9631f25c4c90e719f65993b54d271b08b2a4872ce4a75bbc8f95e46e627794944d1f23e899aeb33ee4b1727caaa364b93e4949727df70728d0f42c519d64fa1eab0bf4ed264b9463ed235793346ceb2bca34d8eb47c972fca34f84893258b5c9b3ae26595492bcef87a1625ca3264e3558a32ad1b42d66cb)
(br 89
(br 129
(k 3 6 0x181484a344cab216cb)
(br 101
(k 6 18 0x9f49c912ac973251f46c992a51934caf157131f689c8c779ae579928d8c94fa3289c44a3192889330b)
(br 100
(k 6 13 0x49cd324c9f25c919264449f47ddf1b24669bec9b08d9527f3192e495a7170fb25ce2a30d74b86f5193248d112ad371323e7d936899a65592f0b0d327d1b7d9ce48c9f494ef8b93234d3651a2307)
(k 7 17 0x11b35c73c1d1f25d13464d327ca92568d97d4792289a3e4ba326993f1711647a42559226ba0e8f92e8d8e78ba324fc44a311b458ef8b94b46ceb8c9a64f8e7444d3899470b1272be0e4b8ef888b18b95224e5492f072ace3859a64f91b264d32c4eb89946fb))))
(br 88
(br 129
(k 3 6 0x216559a66bb2ce7)
(br 107
(k 5 12 0x32c9312707123559264bc3ce72644ea6d1712e4ca2e73bbc5f996779328bc4c4b932559cee3)
(k 7 21 0x919d671c1cef1562fd252acb32117e47956719a636a4d1f39c698bf499cf1b06d3ad2341d169912f5f972499453be3e73c6465a6c1f6d347ce70da4792e73a3f3f3bd7f1709b2ad969d107929f697a2e4c9367793a34d569f12f5f99675a2f131de498ef27c4ec65132ad9673c3c739560f697c1c873bce73ad271d68f3ec1b4c3210da9347c991d63f9a71b1d6ab5f8ef274e348d962fccb4fa270b)))
(br 129
(k 6 13 0x48cef47c91b2cab126559ce9f1af1329255996e3196559cea31564f9c70f1cf0b0d745a1655b4ceb)
(br 87
(k 6 17 0x6597238d27251d68f99699246a7c649b45c9d12b5bd5d65a7c32c892e50e3ad264b9178d8774fa324d93a71bec6597ea30eb5f9366593e73c3c4c94665c2c8593645d1a6597ed3)
(br 105
(k 7 19 0x3ec932e49132d1f1164ccfb46a5c3ed92659268fc6d191073ec936499675a329b2665c9228c8c94bc5c45c9d8388b2a4fb4d92e659d6e307a3ee621ed1b4bc8d47cfe4ea42479364b9968c9d69f0976b92345ce746c4c4fa2654afc22e47a468f9c6c928ccb4660e3ece320d7e2fce74fa270b1ceab)
(br 85
(k 6 15 0x3bd1f25c7dc6c994648d9729b274e704bbbce7458e738d468f99624c51c451f32e364c9364ec4c5f91128dcf0b1ae7da4673c3c8d9f6718ba4f8e747e764ce164ca1eeb)
(br 113
(k 7 15 0x8b24d1f25e73cec973ac2fd268da26cb08b48c936ba269b27f171ae37a2e9d2668b9ce35cbf39d118d9324da7c9f9964ec2c1164892e4fcfceb5fbec938cb24e364d8bf8b93a3accb89a1626d0b7da8c6589b91a2e4f9cf0f)
(br 133
(k 5 9 0x9307b4ca3e5cbac4897249c64a32569f13a28c422a28c9de4ea2307aaa26cb)
(br 135
(k 6 15 0x4bceb077d95268f9ae4b8499d6919228b46d1f898973ae32cb0933ad1f44d969b45c65a2e9d0eb2fc9b2e55746d2f65a7ce7)
(k 7 16 0x579da4ceb127978eb1d73b498469928b4ba362fc9111a978cb2c3bceb65a6d1704b9368b65a2e9d10625d962fc5fcedd635c65c1e36236cb4c8cb8c8eb215368ba7c1212448f4c5164bbeceb5f9368bc4c22c9f1324fa3711464b975b9c1ae7b32d164ed2323c9dae49124d118d8cb25e324d892a231b8b8cb26d3a1124993677c95117391722e4bafc9b32e262fdd6a3)))))))))))
(br 146
(br 100
(br 115
(k 3 6 0x5f93d959de59c1d0f)
(k 7 15 0x2251f0a32656652a7cd70d74a57e4dd6655a3e54937110a346d7e4dc4ccb2428b9524aca946d1f45d7e4451f1fca54fc3c1ee22f324e89a364c9f68b91e1542293688a153e5288ba3c7da2e478e29f3cca551895b2cf3878fb23d1335cb31271b47c9f28d175fc1c75a3e93936919238d91345d1b5f9ae21556214d74f9961d69311142aaca526d1727e1e23647a26879bd171113fa1e9f2960eef))
(br 124
(k 7 15 0x11b1164cc4ca923622e268fc5cd527c7b9ce8d9de23d133bd212a51f8b93e57b8c89a3657952a311b155160668d9668b49a3e45d1b579467193efb1292cb3b37aac43956eb089264ef579261e66babe3e718af4d8af2a4ef5f91b20cbf4f9463acd73ce26cb)
(br 117
(k 7 19 0x27cb9242919525cb2c9326c5fa465ca364dc651717f13126a307b499225797213d47d0e5ccbd7e699368b8bf26d174f8cb898bf24d470713e27d1b2bd1944d970f2942ccb934c9f65a26f31a6ab0a32e4d32960e87b9c2bc459228c93683838912651b879a627df651a26d5)
(br 119
(k 6 13 0x21c932bd1b45c15f3b499133de2eb328c599329f43c88aee1f6f746d0f9f93e51aace738c9d96641d363ed5e46cfb43cd74f9562acd75197ecb)
(br 115
(k 5 11 0x20ed744469c5c22e8ca4e58a228fa3671c4deebf)
(br 89
(k 7 20 0x1bc6caf49d1f3dd211418ba564896293a4246dae7bc1c4ed2647cd741e2f132ac83a2e57854e8e912bd1b7dc643f956d51327bb4c9f1263fa764890e93a4254a3e7b93ee31ee83a3254a2e6a93f1106134cd74fa8c49c4ca32af2769f4448dc4c57b4e0e2bcd3464a924d1b44df651956cb)
(br 88
(k 6 14 0x27cf74bc5f91e9193e4da364ccad17090a3f072657e6592b3dbec909078bc4c9fa4690a2e4f9e70f1aea51723d8f390a46ab)
(br 113
(k 5 9 0x34c4fdf6bf25ecb1ae8b97f110d383a2ea31324da2e4f90779c3c95a1ea517e659a64fe42ab)
(br 85
(k 5 13 0x355eebf49ccb27c9b464f31f61b5ae65c4451a94d3087cfd7e659e64d93e529a72b)
(k 7 20 0x3da4c518578cafb8889f47e2e16e2687b5c24cb983895a43072571928ef7244af3551f46df624d4634d5149c9146d212e442cc51f2a443a568f95e489528928c24c91465a651a37073de2e08951bec994f845cb92149f47ca944bee2244cf705a9387afc51c34e8f2f83897a7cbf35e1e8984f952939364c9aa89c1e224bcfb5189948c912bd1b08346e0e87a7d1934d132fe56cb))))))))))
(br 158
(k 7 20 0x46d2b2a523244a324d2125e58a5249a369394691c644fc0c9934c9b13649cb34b93e5dd1f26e224e9d64c89146c997d923274b33eceb69c1d1310e4fa32889464e9d6af0992451f24c9f2c53b44cfb83bcc5d60e89946f9132699367caac236ef8c9324652147c9f2660e04a4c93f757c95e3bd4532d1b41caf8889973844aac9f25c993e4e72bdeebf)
(k 7 15 0x46459a4275a3297264a320eb1887244a326d16ef0a912e42a49de8cabc465f64651f8395f111229393e4c9e669ac47d9de57a0658c2cab0af4cd1732dde21d2b4a51123d212bc9347ccb8c9212324ba3f334451726258a649f83855947314447791e8b9464ba3f19264cb7d8ef27cfb39deebf)))))
(br 88
(br 113
(br 125
(k 4 11 0x4595e49cfcb325ceb27d1934d0b)
(br 89
(k 3 4 0x9f264d709192942c7)
(br 129
(k 3 4 0x1a6c72ace7)
(br 107
(k 4 8 0x15e4ba2e4f9a73f15e91a3e4f9a65f92ec7)
(br 85
(k 3 4 0x3e49f32ceb)
(br 133
(k 4 8 0x27d0739c8d9cebf274cb44ceb)
(br 135
(k 5 15 0x18e47cfc8715f2324d1f25d1710a578834ca3e4ba851315e9b12e319365660e9f274e7)
(k 7 19 0x8748ce711ecb2fceb12b659cf212569317e7c9d71f25c49a3e69a663ad7f1b2ae23d213ac758a65641a642fc97999cf1926c1cc9334df28f92e8c88f41d1f34d8e75c5c9d0579be0e4988f26499926cb8d92e214978c8938b9de4d93a9f13f5f98e91a42759268f92e8b9364ec4c95a46498af8f92e8d8852bce78ca2e2653e4ea26a1))))))))
(br 123
(k 4 10 0x4d42fc5f8fe639f6ba57c94ff3cce7)
(br 121
(k 6 18 0x2a4ab2bd033fcd31f52507f9d690a073d838af2ce325493a3fe2655a1e7da16cb39c838ba579d673c54f9)
(br 124
(br 134
(br 89
(k 5 12 0x25d1b26ceb11e489af1727420a849f44c48916699966793afb1a68a9967d9de4e9d689c2cab)
(k 7 16 0x9712e54a0eef39cd72741267793f1b25df6759498b9ae69afc4792677a3e23c9334e3622cd335e2a4cceb3bd1b2449347d363bc9347cbf41d3e89b2c2149b27c9dba85092e4ea14a92649b9aa2a739df0f2aa32e8a89a2a4e9d677c2c77a2a2fc9325df6758eb8b93a4f899878cf32e16739a6af12e4f8cf23d2324cd725c9b7d93a739a689a1e859d6ab))
(k 0 0 0x0))
(br 117
(br 95
(k 6 14 0x11b2bae71f65c9ce9f2364fbbd0f2bc7d92710f333bc9b2cc99454b98d95e73cd499a368995f0b10a5c9524d9ce8995eab)
(k 7 19 0x9e91efb296324c942ef43caf2528c93e87a26cb4544d92357a42499f669899b2cb934e3683a2e48d17508aba364da0ecb878994851546cd333c5849965cd5172e53e89c3433d07869ab0b28e549225293e8ba1e8593226d23285072427f93287b551365c0c285de5c9feab39c20e81bbd1334d96b3))
(br 125
(br 106
(k 7 19 0x6592e11e4bb3c9381cf52525659867cf5274951e919262153e4bc64928b32fc9f8ca069b00fd2f2a5a75d92c5c21d66478839192613b3d494ef48e3e4ba2e4c93ea1049cfe4a4ea0f0f16665c4c87a4a0da5999649a7a9d8c93689aacaea0e9aa94509a64f89f44ca19e94a83bfd0b)
(br 89
(k 5 17 0x26a919561aaa29092677c94994649b12e8c9a7172750344d0b)
(br 85
(k 5 15 0x4fc9fced233bd2124c97237032648dc649b08548d969d246779268c93aa144d0b)
(br 133
(k 3 6 0x9933c9b45c4cd54a1)
(k 7 22 0x2b2659a642a2caf19657a3d232929115f2110732cd39da4c972b25792eef052992bac493f48c9742c644c9729b10649a46489de4b9a68cc5c51c9124cef464489de4bc3d17ba90a9d1a69fa0e579267792e4da2e8c9724ea7c8d9324e9971308541d3e5791a4e91e919074992e24caf4f48d23d0713f2be6a9191a47d453277a322fcd34662e34e26a1196264b94f93613e4992f3550a2703)))))
(br 89
(k 7 18 0x27d1b23cd31ab0b13e4c94a34c4193ecf44e7a4ea168a92546ca7c8c48c2d192742e91f172844ca3273a7c92b4e1b070c744cd36a89d2acb924a5f4c72e6470744e1a434d585b2c41d0648a4249a3e4b9561f6324f93685942899ce5c95d4844e67a4b8fa63c649b45ca527d1342dab03)
(br 129
(k 6 13 0xcb46c49a468fa648dc649b18e4dc3c639a65ca7d130cb638c76993e89a84274b96593e899a6ab28ea2c2c9ea0e63a26879214649b43d1365a16d5)
(br 127
(k 5 11 0x274899324f9cf3d43ca542cc727a3ea1e8b94a859ce63c6515)
(br 107
(k 7 22 0x41cd312312e8a9264e9ce858393e579232448d2369f2bca924c9d2464993b0f65a262bc9f2749291a8f93a5c9370f67833c8749cde4691e48a2aac9725f9266392e7393b0f1a665a464ec4c9f558af31cab44ddf0d)
(br 85
(k 5 17 0x3bc898915652121f1f26c9733c9f464e72751377c34869ab0b34c73936779a6b9)
(k 7 19 0x1ec3d95e4f5aabf83b4c53d1b24c1d4ef4ca6c69c5c9d284739de4e95e5ca7d13869ab0b116454a12e58e578d515f158792325ebf123928874c91a5ca6c8da4d1f4645f9deaf27449521464a19e93a63a1ed50c72be5f1515e5f87d6a93a4ccc797a7c4ec4e0e27ad5275a6123485a68d93a67936899de2bd1b44d330d35616cb))))))))))))
(br 87
(br 121
(k 7 24 0x46cf49d7c88748d1f464a335ca13dc8c8b6c5e2a7ba349d8395607b252349d88919285aa2848d274f97588d41e1e4a4d53dd4a4651527616c5222559151ae8b4693a0a2d2e4a4fa329092f3d275aa2361e26616cb09925e7a4f9568ca164e972d32325058a8aa2287946529eeff09b1272527e7a47c9b285078ca2e55a1e32d0f41e227f94a85bec41ca13fcab62952699aac7)
(br 117
(br 95
(k 4 11 0x3bcfb92a0e88a1e5ca16699970d)
(br 115
(k 5 17 0x21e45e0e496329192224b07436424ba164d94a4e972559f27fb14cf)
(br 92
(k 5 11 0x8ba4c86a7c49996549c6ef4443ed8aff09d6595288c3c69aad0b21e54ab24693e7d93acf)
(k 7 17 0x9ea1e6ac94499464650d47c9746c5c9d3ec2762e234d523c9d49a3e4ba3228e2a4d92587c1c4550f3ec9d8bbfc4351546e2e879ff0b0a38a9f6a52f64c95d779fe4e9662853e6a925838d58888d1de69c35f6315113549d3bd078791f3fcb338d52cb12e959324fa328f946494fb3e51147d524e8f943c9d6a89b27ca34962acf))))
(br 123
(k 5 14 0xa1b8cd726b0f2868bc44e7232ab3fca542cbf31c639fe73b54cf)
(br 124
(br 127
(k 3 6 0x8a8d546a1ecb2fca9)
(k 7 22 0x4f9333d28d1b43c484919aa7792e5d9e8e33553a2362e2362a2761ec512626afca51252248b24acb23d2347d1725c9d26c6bafd8a47c38894bf45c9d50824e4a8b9664d97ec5132a151a1f0d09732e1a6aa1e52c2c858fb28e6ba1e995faa4093a4c951b2649b2749f86a16878bf6a94a69aac2654213e7792e91acd0f20e4ea1e8f629a6e71324193a5489d6aa2a8584ae7a8da1e85b5596cf))
(br 106
(k 6 19 0x92a422cd268892e32dde4ca324fcf49d10744519274a165bfc4ec3ca32944eaac8b9fe65c2c659565499e69b1c1760e51956bf)
(br 119
(k 7 20 0x12e598ba46cf5252e4a324ca145c24c972df1f2751739d8a22e4ea2a59b5d723ece332c994649b39cb92ad3e32d4249d1f2851926cb963c344c84cd0d964f88b9730d274fb50c3ca504b966a13161abf09d2e49f196c728e1b0b09932d0b43e1aa911a4b93a42d965f93e4349d132bf5089d2fe1e2fd526394b070cb45d8aff)
(br 127
(k 4 10 0xb08834d5f65098e5fa16529cec5)
(br 95
(k 6 11 0x5994646dc687972659a6132e334ccb8591b32cd31466b9a688c5e0e264cb26c65c2ca3314b32adf70d)
(br 125
(k 7 16 0x6594650cf4cc9c71945c9b2ac0d48d4667a41d3a8b9371126b0f2950b1236593610e8f25ccb464cf26d7218a659c51128c9b22267c5d3a1749b1969d316164ac9125d0b13f4fa64c528d4219e509a6cb2cc9b196679330b548cb5589325ca945c994649b2861e2364d942a343dc70d)
(br 131
(k 7 17 0x11a4ecf492a2e4d8d332d724ec3438c46a3ccb4649b62c54629255ca7c33c8f264cb868cb25d192e48b98ec58a88bc353ea124a2e49d8688d2ce2b110c73491a4c9964d9661328c93b3b45d3e7399e3149d38cb9508cb3149b274e733e22a313a5c90d65c3c47a9465afa679a6264d312eba98a8ac5ccb86c2c16763a644dd2147d1b444b367b2e1aa9)
(k 7 13 0x9aa4a4d99eb927515314ab12e8c966459424e94669b8c4e88f265172761a32cb945d118a84eb2d3e09771a2f0d27471a7d4252c3c8c99e698b933c9d27c8da84d332e1b0b0ab34c8f9964eb8c6593a69c2c479328b93a50c3e1aa9)))))))))))
(br 106
(br 95
(k 7 18 0x13f23eba7d27b1908b314516564f92e62a32a19ec1c839f68c859a84a345e4b13166e727b1131caec3d0b1f6859ce3e4e79eaac574fa4f44f5572b8987d8793173a2244cc583a16f70c54467a4f542ff)
(br 123
(k 4 9 0x8d28d0311a5091342dcec519ea93fcfb3e4d3)
(br 127
(k 3 5 0x1354c48d32d21)
(br 89
(br 121
(k 5 16 0x4f4c747c2751f738f2659326394b073e465a36759324d94a55a7c65a844eaa4a33ed0b)
(br 131
(k 6 15 0x4eb3c67d1c0cf4c87b20cd32ed167a504cb4ecac4851b3bd3a4c89d759369f08f62c4c10e32c7d9593e54b3d139ea8412e75bed3a4da2662c44a542cc7)
(k 7 19 0x832526298e75c7c3e94a63c649b1cf172828b9564c9d64da7c44a324c9365298ea3197132265298ea134c6294a7592b8d9361839e91ecf26ceb34ca53163233c9940c7599e4cd2e2e2328b93e9195652932cf5090346c9e91245a4652a4ac526c9ea469b93652b3c92ace8f92f173ae2289824a8db148f25ca126cfe75bbcd351bed0b18e1f70345ca531d0b3ace795aa47d89d8ba2633d5252a16f9)))
(k 6 11 0xfb3e50b24b0f26d133cc9993e2361e4cd0f8893a4d8ef25e16e70cb2449f33d1192a166991933cef34d1ac70ef2651aa9)))))
(br 121
(br 98
(br 127
(k 5 14 0x42c546598f1126ca541ca32270f3ecf71f68d9367ba3287a26529723ecb95199281aaceb)
(k 7 19 0x119146d713d92c1c63c54e720e4e9f7130cb39dae7b98f1115d4d5153dd2345d074458f0f42c9e8858a9964f49d2962231d112e5467d88d274fb38cb98788d28cb93e6163dd92ab0ab39d1f49e4a8d9364e992226f74547b93ee331e22658cb31ce78384eb8ccb7c89f31d467d87d3e616b31ee6b8d74e90732cd728e7b030479928b274b942dce2749b42cb955996eb))
(k 6 13 0x1745c9a65491a73c1c92c445ca22759927391aa343c2360f0b2265084d1724fcfd8e64b8c63a16469d673aacf9))
(br 117
(br 95
(k 7 20 0x95b3ce7097a392b264ef9da842a4ea494fb25d193be6ab91724da7c92c4c4fc1c25c9b39d3e899073bd2746c4c86a44c7c43a3c3dae49132d1325ca354c444fb8c58c8725ca1a859e4fa0e4da2671c3c7191b47ce320d32679425ca267cc2c49d1e518a39424da463608b2d9ce9127e223e62685a1eab08713245c450741942b3156648e728d0d838ab508ab285fe236ab3e61e574b33e616c5)
(br 127
(k 3 4 0xcf34cef19685992c5)
(br 89
(k 7 18 0x8734c97083499324dbbc86a7c4ea844ca8c4962f13196a90b91328cc1d1386c449e9f64d946c92baa504194652b15def92ba3161b0b0245214664a4d972c52749f2960e889427cb9c699927d932ab1354350b2acf932d8b03)
(k 7 20 0x67a1e19e9aa4c9710a9b39d0745c33e4b1528c839468ba7c49c4c4fa464d9178d9523bd0724d1f28d9689c4469c2e1a28447a4d8ab910f86888c3dc623ccf28ca97388d529a657488c5616ab13e549569391a8fa4650a1e23c9b27ca128d0765a26859ce2ad0b39d8b031de869ce999f6f9))))
(br 123
(k 7 19 0x28d1b39c9b41c9d1ae7da846bc45033fcef1473d42c8d93a509367c8a33bd1926cf9285c663a06529ce859fe214fb444a331d0b33aac5187d8d87d31e224f5f283a16bf1563f97e39d3e2a691a9e9297f3d90a3289a064d94a6389e93a5298f1144cc94789f294c75189294a9f31e0e858872949b2ace742df2b3)
(br 124
(br 89
(k 6 13 0x1279e9ce46c974793d1f54652b14cf09928d4224a83274a935d9e41c8f24ce725c9b20d8b0d17e7198a056368ac2c6989d8daac4ba7a558913144b93255a7d1542cd344cd786b2c24d1383a6b03)
(br 95
(k 7 18 0x6d13e7d04f89f4898a8aa3f252651739c8d922a350846c99439972f33c9739c44d327d99669a8c46d154c9228f92e65a6c6b93192a36509228f92e69c5c67bbc264ef3a9228f92e7384cd8c4ca8ce737c1d5222695a4e8fa2e45a651527c98a2a83aa4c587895b122ee7f27d32a1083454cb4c99ea9858a12a49b4551342cd743d570d)
(k 6 18 0xe319650b5ce746c9f4851f26c972369d125519ce8da3e4b9964dc4c5191e4994292936738e74ae371526b0322a8da06ff21a7d9ff0b13a8699681c3cb692e8d946a5)))
(br 95
(br 134
(br 105
(k 6 12 0x23ccb25d212cca327c51c5c54b8c8bc4c8d9f64fa2659c2c15290d4e668d89133ca39789347c97464a38b98f07)
(br 89
(k 7 14 0x495173149aa2a8b9568cbbc8a91726e0f2b1462a4ef28e2e8dc4c5199ea11a5898ef696368f92e628d2c6d5246d198b93e83c4445873c5d1e49e228d9468c8a33153e50956e318a4ba36838739749931e2e5593e899421931b41d13285470b08dc1c9b2ace30fe4592655a3c9927d9227cab38d8a0f29f42d2125ce326d195189189942fb)
(br 131
(k 7 15 0x35c46e4a9f33c4fa6cef09f35d264db143a9228f93e4b8938b932738c525ce73ec9151a842229f3bc8f92e8a94677a85968b9aec70fb5098a6b8cb2e4c535e5f0f196479f64898a6b92e889ce1ce8bc944ca4d272448f1ce9f484c53ee3663b246792e3bc91486168d98e4bcc7928b5c2d1b23d1f4c9ce8b8c926664c2d17889ae32c8f45c9728d1b262997d8cacbe1ea9)
(br 125
(k 7 21 0x47ad311224cb25cef24516a91de9891123c9145aac18ccb459564fa65191324893e55a6c49c5c0f72f549568bc4cc519633c8b4793e48a2e4b8932ac4b1d49f4c91b45e3262a845098a5593e4bb8c46d2744c8f4851725d1932c9b28662a32624b9368ca2e629564bcc55099f0b)
(br 85
(k 6 12 0x604992329ea2a5cbbc8f9ce509de4da3688c4c8da2a4f972cb11688b8c659c68a98e32e770f0cf8898e658e7519c68994246ce7445530b)
(br 133
(k 6 14 0x28c9f3149f92e245de6793e73a84719ce8898e445168d8974d98ac918e1971525dc6316cf38c8f2449731cb9518a332d1b2e536509ce1c68b48622a9)
(k 7 14 0x53c4f98e739368abbcd71ce89c5c8ba226baa246d19445264db1432dde39cef27e3638d2b27d3247c972e4858c85162a4bb8d198b8e324c71a6626a111522a8b89a3665a2267b2451a428f92e38c9b9291522a47a8c9b0e397c86365c94219317225212859e6591b1926392f131274c596489c650cec67c5cb97791332d1738e22a913f25ca97193622aa125d198b92135c9b4ed1747c8bc95926299f0f)))))))
(k 6 14 0x11b31c5199227ce747c9726ca39e943071de3ea324d9427f90a28c9d94251cf60e1f62efb107464d71f67a63c4488a328f9424bb8caec3c1750f574fb0b))
(br 105
(br 134
(k 7 17 0x324f70724d1f42d1740ce733c41d0b4790349a3e4ba368c9554da2e257074962a2362651ae422c67c949d12525d924e97263c5e0e41d5d32e064f91b32c872762627d1331d4220e91a3e9093e4ba06c9275c633d154649d28c8b1c7172e411e7d28d931b44d0332e16b31ce6399656626678cb22e1681aac6793a4da268b94650847936cf2e4cb44d66fb)
(k 5 10 0x11b07464e73fc9f2acba9329291ac922e63b3c7fa0eb9))
(br 127
(k 6 10 0x2ac6b94685ae463b249e8a58a93e1f4cb31e224561e275f6858fb1237db2c7dc4432e2b0f42d0339d56c5)
(br 89
(br 125
(k 7 20 0x27e51a3e529724b88930a49cf6068bbbc4fa364f46d92c1c49aad1342c23e369298a5c92e4dc8b2ad9e40c9746c45b3e0e4ca324d8c58b841a4c9745cab26d3a48c9926cab2e4499a49d5492525d1b2e62633d13509118588da324cbbca1518444a964c1ca12adc70d)
(br 113
(k 7 20 0x15d24a64845a4c4bc8d1926cb927ca3455119e93a7394a6393d8195d85b1491a229e83788945532c990926484c5257278f92e24649b251f8d88da3e4bb24c54da324861646d118b93a222c9315192760625c993153e508c092e81932c92750b2a4a151c3445a4aab)
(br 129
(k 6 19 0x49a2c8b94a63cd50b1162ca7b39c91d2d212ba9347c83a5c9b6488b4e8994fa260f64fb3d1331d4241cab27a4bd3d5222c99284e726d0731d132e546324c728f1b284cb8598b0d)
(br 131
(br 84
(k 5 12 0x35c9185d4864a4ad2346ce74c8d78a864d3cb9858998b93a508c932c9735ce731ca12e5470d)
(br 82
(k 4 8 0xba4ca328998e88c54c9)
(k 7 18 0x3244b9229194146d25456428c9373d1174f52122e9191785a42ef32c9939d925cc3467a7448c4ec5ce725c9986b5c8a9258693a8c9324d941266161730d314978b9ce9f11524e8da2b3d2e49d32cc726d1739d8b130972444892e4ca7ce786a840ef93c949945e1a8aa26678c5638c945daf11099132d732c9123d218d8c926cc7628cb3153a738455318b9970d85a261230d5091b39d72a3)))
(k 7 21 0x314cb14a7d23613acb9182d31ccb909264ba3e4da2e4ca328a8cb5c91b2ad3e5651f1ae4cc8dce23c45a649b24b1732e2639d4226517175918459aec932c9d8d91b276424d890c963e4b89731c9d89a2a54e2e5cbbc4593ae7285522649f24ae71ae7793a50997132e4c5518aeb249d12f45465132e4c511f26d1544592509564c5df1b32e170d)))))
(br 92
(br 85
(k 6 17 0x4951926d151f64ba328a849c4dae7793f0d2941964bb5c9f2861a52a8c24c4394afb455ae27d9f11206e711a35c933148f32c974647da6d0339c9f8694a88c3c81a2251a2ae309f3bd13869cf0b)
(br 125
(k 6 14 0x6b9369d29432d133ec950b1966251709745d9e854e9364f83d93a91952cf1529193acb13b1926e224644ba467793ecf50a26494932854626d173bccb44e170d)
(br 133
(k 4 6 0x45caa93e73b3c42a22cb11a8694b15)
(k 7 20 0x41ca326ca1444cf25677a5e90a22284a34ba468f93d1af1524ca171a368c9362362e2853a4ad17294ef31e26739112844fa26cb18e65cd6062143e91a49a328db2cd745c9d11a4e9af1140ca587b144d49ab3c8d48c24e0ea12751f25c47c6d1924a77a6d1312f83a7d9610799a14e781849a2c9b314c739c4587d10ea298b2583a3677b2c4ec4e2222e4e98a2db5c92a7d470d))))
(br 85
(br 113
(k 6 15 0x10313a73a230f13a819cf1f294929971914a9b0cb4461f1510a4e9ae86a7cfb2846ba8ca09f70b2067d8d743c879af2124c9926cfb27e1a43e2a2071132e26436165194ac9)
(br 133
(k 5 14 0x46ccb77a3e62b249d26cfb27d131ce67a8477a2663aa46399315)
(br 115
(k 5 9 0x1032368190f295158890f4850d47e324d8a14e98ec5)
(br 82
(k 3 4 0x314cf3248d)
(br 135
(k 6 14 0x11b49412ecb275926392146ccb4c8c58c93f0d077b2d1962c543ed8a67a84495924eaa486a270318b11)
(k 7 16 0x12511e62996c925c9d4649f18e32c9f86c0c6793a4d8cb26c9740d1962bec4f5ae638cb40d2386a2b1324a206c735d1562a844f5ae81a32638cb25d1f46432c97485de628c749b2467a749f86a2a12e919924993a8cb1515518214cb7da064b9368cb149d89c440a7111172523c65c8c9126c9747ca309b6b9968fc6c6bc4d1513f40dde8985590a3e679424ba2a51b1e1aa9))))))
(k 7 19 0x42d252850f38d1744471b9c41e4a509ce88cfccb13f4d820f274ccec9b498559094226ca143e3e4fd2e1c73f89891c1d1f38d1340c4fcea9985a2e1228f9428b992e332cd726e2a155ce41cc945d0325cd742c48ce73bd13b0a66226790b33d470d))))))))))))))))))
(br 121
(br 127
(br 88
(k 7 25 0x2b53d39424d0323d1f2449b659cb152ce9e8fa8a9ca9f0e563c4c8aa850f08f43d1530596eb0cb8aaa432daa72c2472aac7288d0851b3962a4653e31e2634dd63961e34d56b919660bec4e932465152ad962e472a3422a742e50ea127e0e54949609f6af12377945424ef2e5aabd1a6b53dc9e97ae30ba2351b5ea465a94255a268499645d8248952d7)
(br 87
(br 84
(k 3 4 0x394fb3dcd5)
(br 135
(k 5 13 0x2428ba7ca11c6758ca8da94ab444f72f48aa8e88b1cad1d68ab4c71b5a65a7e72982fb)
(br 101
(k 6 12 0x5c93a4f48d62c644691941d8a4dc542e44ece341cd6329f1323a88a9bd23629aaa14446294aab10748ca52749b8c9c6ad304fb)
(br 99
(k 5 11 0x1234649d3951110145e6a7293e88cac24cb92f517073045cbdcd3)
(br 119
(k 5 19 0x46447a2c232bd8a9aa8092e9b22b1f28c992b49d27ca142484b1511294ab)
(k 7 23 0x1192f426b1746e328a9424e9465eb142d57a50c0462aac4649195a42256459367b91f19498b5245158f92e4c88aaf4972655622abd426023148925d3a304bd5286ac64a54f92b50a223149f28511505464851122cc5838d556b8c25c9d28cbd4650126c3aab4a583b4cb397a839272f66a6149346ca32e5172d49791a4b93e8494ae569982fb))))))
(br 84
(k 6 24 0xf75f48ceb2452124d1f25c9ac6c9926c5cc5d134450343ce311aef146136889d75d80a1eb5394fb3dcd5)
(br 101
(k 7 17 0x4f93688a26b92ad09172529824d8c145cb99391525e71a3e1e4f5f6898b9294c14551388915648c96ba0ec50de7d98a71a1e8ba264fb544d93a84a26ad21260820e8b27d1940d7255a1288a962a6ab1c4f95a64982eb)
(br 117
(k 3 5 0x17aad3049ac04c9)
(br 99
(k 7 17 0x8c9224ca2d0935cf73149f43c6b93a4f9ee62a8c5298a7b8f7294d79199287af48c82654a8897aef8a91124521275ca132c5324bd2962613e64c554222e1287aac498e522d463148b3557b0706d2f66284b4c778a32849f40e2a2f4519431331507918266a53dc55a6295236ba227b89d1dd1b3de1eb92264ca225297227d115e851a4e84aac40a5d1b2650745c9f34ca14462a6a99301)
(br 114
(k 5 10 0x26c22e0e972850f12e8ba4f1504fab51784ad4ab40cc9)
(br 106
(k 5 18 0x4248b24c9f23c84c8c91485173dc9946c9d2948b9264851b8cae4a143d03)
(br 105
(k 6 12 0x101424b53050f40c5a9562f50398a128094650a2e4f49b2850947c55a964b94abd4f846a94a345d1b6088d26d350bd83c85172850343d7315)
(br 107
(k 7 18 0x42bd0bd7d9829f0c13dcc962a8c5066a2f4c58a880cd5154f911275018991550877992c551aac13a51a84c1628ab5ec2424660c24b7c451338e6a2ad1f3049b23e60c84426828f9824da7c4f48b26ddf1b3251714680c4c51a85118a84fcf4a5a464e9f68ba128989f9ecd4c15ead409fa233d90a2e8994262ad62b07222ad1464da2e62a464ae122f6226495b03)
(k 5 10 0x77c645e9331517a9f22a809364ec4ca118a8aa271118b091134462a52c3cad)))))))))))
(br 128
(br 86
(br 84
(k 3 6 0x83a2285bbc57b4cf9)
(br 90
(k 3 4 0xab13e7db4cf9)
(br 124
(k 2 3 0x13149503)
(k 7 18 0x8f8d58c93e85af5112267da1684b8c2ad2738c8d94a559c6ef09f93a371724af7193134442ae4b0b5eacc71a3651824ad52e62e8c9467d94ae738d110fb2e64b0b5eabc6a927354f759c1c3250b92bac8ca2275a120c93bd113ae6abd59c0c47a3e8b9724c992324ab25c9928d177393a2ea8bc7c8f28d0946ceb4f89f3ae1624e7ba46b926c99274baa568bc960e4acb393b1f578af2649d325f6d3))))
(br 84
(k 5 10 0x1ae6d3bcc9055a3e4db24eb2be9a7c9033e4ef156698e326ca1445ae77d756b15)
(br 117
(br 105
(k 3 4 0x17a4ecad0b)
(br 87
(k 5 11 0x1b49d2f48fa36236324d93a849462f60e85b145ea16b9)
(br 97
(k 6 13 0x2f49913d5997ab52745c92e4560f0313aa5a7c5a93a7b992a113a5e8bd5cc4483992a342c629425197223ca373a16ab28e5351b25dee4c93e51a16f9)
(k 7 21 0x81a3252a8ec54450b42439e56488a2b9cbd8aa3e4b9258d9323151f8c8b94d93d4e8b946c995293e0bd73a3e8d9f2b5265191169d296265091b2f5132e6222f49125ca52649d40cf920f1527c7394a83c4ca14454622ab53dcc52f48d9328c8bd5293aa327ca184a1651ca14441793e84942f742d56b3))))
(br 105
(br 125
(k 2 3 0x5ac94d5)
(br 92
(k 7 15 0x4ad2524c4d52e49af445d2e49a851b35cb531c25e2e8f93649a745e98f1510745d1b5e9ae5a93aa3099cfd2b285032d63e8da2a51aac6a96b0b1464792647cd79fa36114ab284839ce8f46d2311f1f26e56115bccac97464a38b8a36393a2d4c735e16af)
(k 6 17 0x459ee8fa12479224d9267c93a85a362353e83af44d5034962a919ee26d032363e50932518a38b93a2ad1f2858683a16b507191a3e8ba3646d1747c9b284995a93a83a16af)))
(br 99
(br 92
(k 6 14 0xc518b1735c95c9c46e9a5ec944b8a125d1b91c548a9868d93a6ba7ca5897284b32962b1324a77a2a6bc448ac1c39d1b3bd7a4ea0e6babc454ef9ac0d0b17af7)
(br 129
(k 7 19 0x8ca2a48a127bb9c9746cc935c8a933264be84aac9f13e599926ba845ea2b111093de9a1850945e6a314b38aa224f9926ba8c849668893e6b89f39d355ea94a6c2c2849923daa6b992c31196a9467b98b07)
(br 87
(k 7 16 0x1069791e9d2945e8b34e9268db14e329a5094a4c98639d7b1523641a7c5e986a31ce52c44d727e5292341899444a3295ae61aac929c66bc2c08f354a7254457a4e942266bd5189d84925444d785bbc509af07)
(br 131
(k 4 9 0x8893e61a4a7b9aabd22a7baccc5)
(br 85
(k 7 17 0x9d2f4c32469a4c94b2f64b1b1ae2851928cd762933153dc9f2967ba2aa7c4c62a2a89986e70ef46d153257a4c9ce4e9ee89c443bd1b39c9728cf6898c5464b325cf7354a1a6a942749962966274bd3553e738b346c97274995d5df0929a739de46d1127e4b0b)
(k 7 15 0x13ae728c1f4a315d28e6a9d9394d8db548ca9b15324e335c6492249a227391b275113d98a619194f9aebd01ab9c9746d1127d095ea94535135997a2ccd7324e392c2c4ea2a6299242d092749346d113148c9ae8d92688a1662a957aef))))))
(br 100
(br 129
(k 4 8 0x2ac59956bd23e50a2252a8a55c5507)
(br 131
(k 5 10 0x4bb0c9d12e62acca112ea511544cc55998650a8cef42cf7)
(br 85
(k 6 17 0x12e4ca273f47c9b4248a93a89a3691a3e4993671af4a11164ba3e599c68c942ef08ca3e84af66af718a8993a7197b1128c51a950b)
(k 7 18 0x46cf64c93a859f662ad48aa8cf728a45c8aa5e4e17b2514a8f91f3be4ad78d8d739c97316124d51f294e78c91b25d36314e77d884a3e5298a4ccd5ee22a4d94a849f662af6265088aa3ce344cbd3ee2223c9748c0c5135e9165aa464c9373d4444194aa6b5cf7284c55192785acca69153141aa3e4db9d193dca3274fb42d6ac3))))
(br 97
(br 125
(k 6 14 0x4c497464b335c9f28445e4b1b17a62c25111ae62a3684a22a342c11e84af64a2cd8a51a1688abcd5)
(br 129
(k 7 17 0x314f73e4ab1aee713d3ddcf1915673a325ca6c3dd1b59c5c39cb5156c59aa74d512e4d9f28c9569f2326aa2aa11564e8b94d96635d1926cab4fc4439c99464f98a9aa454d550956a342c4ba364c9364e9aa4f95650a170911945e2a6a91527d428894707)
(br 87
(k 6 14 0x12714147e4a46ce323e8da2ebd8cacc5ab14959428b8479b4e347d33151325abe4454972851e4c9f2514a18b9354eb9c464e7599c611f354ec44a31aa51c2c38cf928516859aa519ef07)
(br 124
(k 4 7 0xf7265072846293a38daa85aac50a8c2e97ab5)
(br 131
(k 4 6 0x9712f271ae73a92a32ccf7)
(br 132
(k 6 14 0x23c47aac2f66a9746c9916b171569b38c9aa74d508ccd5ee103358b93a9f1af0b24a6293a85a84a3)
(br 133
(k 1 1 0xd5)
(br 81
(k 4 6 0x11939cb545439d158bc44a1)
(k 7 16 0x1672b26a9291e48c7ca4c6c8aa3e9912e2adcf1904ccd5ee739729b1ce6ba364c8979724798a8facc7ba5d195ac5c1ae5a91f1f09a47c5c6b936c59aa74d51ee454c5464b935c818b8b3aad192e52b45d3a9f1ee0f75e9c7354b9158d8d74c8f78c9368b8a59c693cd53a6ac4c1f4d74f56a4e9c66a8c5454992ad3ea116622d2e8d93239d1b8c9364e9c68a85a91e48c5c9746cd738cb94553f11)))))))))
(br 90
(br 124
(k 5 9 0x2748d9565787f0e49b51865839ee38cab25d138aa06bd)
(br 125
(k 5 9 0x2664ea4ac526684a2246d1f39d174251192af50b)
(br 129
(k 6 16 0x20e889ec4c9169b13a73a8c35e2a8f92e4f6364ca32274b94d85ecf4994662e454e73162239cd751a1250acc629334450973aad0b)
(br 85
(k 7 17 0x47c9b24e4dbbc629369fb9cb30bd8aa5c2e4c56bc6c994642349b23dce59a364ca329f1114649b9aa7447d1b264c56ba32f70e723c4324c9b22d7a4c92326c812749f8cb8c2f52e8d9328c93b1317289a8c71c250b)
(br 132
(k 4 11 0x3dacc9328c6b95e4ba26e745d192750b314e3)
(br 133
(k 2 2 0x574b9)
(br 81
(k 6 13 0x4648b26d1b48c9d093b8e2a91a3649abcc52e457a3235c933dcc58d932738c538d198b8c54ea7c6b98b1311945dc64b8f72bc939298a5093a5c8d72bd3e89c1c6b9cf11)
(k 7 22 0x27c8f44c46a2671c6d1f0f74f9ce57c94738d726c990e795c5d19286ba39cd747d194ea26c51666b9ce2049327c7315e93891886af4cc83216564591a58c015051e49b8e2a4de3e4dd2e282af47c2beb377a56579168fa467bc963620e7787b47d02b38c87b9167792e8ca3e83accaf14122caf495671b8b88f26e2645d1f1af1325e814eaf435d7a8998b11))))))))
(br 125
(k 7 16 0x8d4faf446a324d9256b9c649e164f53a25cd738d3e8988b35ce35091b888e735d46314d538e12ab085b552e62851af499315de23c9724c9971a265095638cc58d8ef31612b312728d3a8494d1c64a38cc539cd71731711949e6a9d11907cf948cef24c9b2964a62a8d1124b0942d7aaf)
(br 129
(k 7 18 0x27c4f9eeb942c459066289a9f28aaf4992e5ce6b89a9f2bd2449335cef4e862b9d3e39c99529422f49f27622454a53bd111ce4d9ae4e9eeb9315464d4d53161285acc6288d274a526cf91debd2e5ceab)
(br 87
(br 124
(k 6 15 0x48d0739cb342ca53544ac9f234ef26d0723cf77193a20ee720ed72764639c971268d27d1f46c9d3555652a16bd)
(br 85
(k 6 17 0x48c99212e31de4da12e7274464c55e8e7426561c4a531646489368f92e8d93315266409ae4c88ab9dc67b93a9f0d762a844ad8a5ea364c93e7b93b110a53bd1b275093557a6b98aa324b0b)
(br 132
(k 4 7 0x1352950b237253546bb14e3)
(br 133
(k 2 2 0x44519)
(k 7 19 0x9718a4cb9c26693922e73bd7a3dd8a8fa37190d546932629ce314d547d1b8ca6c2e5ce8c9264ba3e314b924dee8d9331711b998c506f73cad1b8ba7416e2e0debd314f78ca7c4688f5ea946b8d762a84629155e93a18b194fc4446891a2e4f94b939ee52af4d773942464e788a8c8a8c55252735e462f5493163238c8c933154d8a2c562e4e89b4f9ee315423149d3de22494d73149d2849f3dd4707)))))
(br 124
(k 6 15 0xda929328aa26739666a94a51aac24a3d41d6624a1eace4622a47a264eb5cef25d1b294a327ce7558ef29616bd)
(br 85
(k 7 17 0x1ce77af4c526417a4c9ef256bc6c1168f3bd1f26dcf191169d17ae324e26a77af4e34b936246d78d933151335c98a4ea7c3dd1b459328c9363148b4ec4c4289d294d762a847ba3e4ba364c8ef46e322e5363153a2e53e89c444cc9f7192e8d91b454d75c98a89942a329a92c2c1bca34589193285b5d13294d5629c709)
(k 7 19 0xe71c69f1de6289728d073dd3e85ae48a88b7389746e3246d3622a45b9d198b85ea5d1b4e9278389741c22e4a4c972c57b824f41315192e66a8a9324da0e6ab9e2625c9d3dd4235cbd27d13889151157389393a6a9bc9f71a26bd315464d447a364dc94d53161253450a2283c9616b3))))))))))))))
(br 117
(br 85
(k 6 14 0x8b2d442df28ca2642d133954230d462ce85be51944ca18788cabca32e54a4f49d2e427626f72f56644cbd84845a3d9281b14d3)
(br 84
(k 6 13 0x73b9425d9711226a322aa50ad3dcc383996b308ab4cc383c2c324ad2e469c560eb522ab121e5985c93acb2ccc3839627babc14b1583c0cd524a8994a58966f9)
(br 101
(br 88
(k 5 8 0x10345d1343c22f19a2a270913e5c9367ca2715304c3)
(k 7 15 0x324b92949093b72a2a4da222e5213962e9f3e41869727c9d445730f20ed312f8ca1e2e49d2ccf94f992ad21e599f2c1314929158f91947c993e447d1a4e9367ca132987869a1e84c5c87a7d4247cc127572465152e622355212ab252451f26c992746a8b28f98a24b1745543191aa4693a629a630c9d909830f1325c987118388c9370743c9127cb92748fc5c4ca94f93055a23f07444c131566af))
(br 105
(k 6 16 0x791179e9aa4996a24d5e395365893b1915e4cc8f28d2e4d987151630f058c5c9b4baf4f730447d0f2bcf78c9195a97a64982ad)
(br 124
(k 5 9 0x1299193aaf1ce579aab314abd42c264a52f5ce6ac4d03)
(br 90
(k 7 19 0x4ace7132879ee73946c53041ca8b93a8f25ca33060e4f94227b1742e2a1159e93a60c1e2212e61a2a8b9424f9830784acc4550f45d0927632519ce314c325c72a6c9d28c9c9298bc5462983094450f83abc324993049d2e49f284464c943e2a60b0e0f030c983ab440a2a60af4b1)
(br 88
(k 4 11 0x72a2a8994a5ca32509ee5798707)
(br 129
(k 5 13 0x62932324998b93a395824f942568c55cc1c455212648cae4bd27c5cc3d11324c183a16c3)
(br 87
(k 7 20 0x8b9ce3de868fa364e91f87a2a4ac8f48c9139d1b275425193d2749b46d1543cc1356131918a4e97a509aa0c226b554d0c58ba3459a16e725c729aa4ba6c395729f18a9d454a3285118c8998789d284f7394c5848879ee6ab15864649b2f4a53055b07)
(k 7 19 0xc918b1927ca12f4479ee4c9158b93a5093e39d7b071825c97b1108fd14a1496325eb5425f2545c9d8c8c52e62a4f8b945c9f528c950a222e4c53557b0b13a455130ca5ea2a4cb24c13dcc52860f09192609caad0e728d093563245cf745425e43a5284a5e3262a2a4c93e7bacd11212bd1730f09e73b248cb060ec3))))))))))
(br 86
(br 129
(k 7 20 0xa188793b174b93e13259d2e2254b2c304c2b90d64663e8b966529220eb197793e549f25584ea2f19879093e4d385845947195cb54499ce6aa1e5c816345459264fa1e77c660e7caf469946549567cad4f7324d7)
(br 105
(k 7 21 0x23e8c93e4e972af11f8ca13172c48ca364c88b9264f93a8dc650926d5e2f4992948d9324dabe1efb324929725292e14a4b926cb84865a16af0a56aa5c32dab1f28e321cc2e5aa51a5d3652c72a7a978b93a14a3ee4eaf878e52f56264c1ca90f624aaf83952b52ac23d7a648bd3263254b9c2f51e8c95264bdc23658a467b41d0b92b5cc1)
(br 101
(br 100
(k 4 11 0xa542d07264e32a49b2acb345c2ae4ed7)
(br 107
(k 2 3 0x6f2acb3)
(br 96
(k 5 11 0x2cc1d9270714a498a5a6c3c8c9f287a0f0b44490a4e48a164b92688a1f171128ba1690a7d13)
(br 124
(k 6 15 0x579264c84694a48966af91c1c988a914a9772c3c7da1292c5c4393652a7d1304c5ab4d87a2e4fa2659c2ce309f47c993be1e71aacb1)
(br 85
(k 5 13 0x2ce38d2f2742cb11091369391a91922e547d2e4f9c62752588a270f)
(br 113
(k 2 2 0x25d25)
(br 133
(k 6 17 0x13b424579724f9628bc9513354425472749f2e48b93a4fc855e89a2258c642122bcb93bb952e465254d9264863e4962e4c9624f83eca64db94af4e9524648c8cb2588c3c4264eb3)
(br 132
(k 6 15 0x24a778ef83a1c578e54ba941aa972cd0e52c8493264b11aa58a7c4b8b277a6c4a52f170a53bd2e4d9265893e12257962fb4e9198bc3cb08196aafb92c4513)
(k 7 20 0x22e9ba3427c9d129268bbec4b8af27e4e173252ce4249a3e49d253ec3ee42938971d51a5cdbc57a67172449d24c3ac7c9f08fdbe66489264e93e9b83c64a926252a323ee4b1144c83a4a5c9414b9369192650c22cfb72a5c9b2451f24e3254899ca441c96224e85cabc972762e4949308fabe3249b5472a74991264cc5c9b4fa270f13e89966b1)))))))))
(br 100
(k 6 19 0x13b4651143ce324e55a3e4cd3651a2e8992345d0b47d135aa1e2ce3227e1e88393a1691a428d94a4ca324da26b3246a6a165993677aad0f84838d0b93acd0f838b343d5325)
(br 94
(k 7 16 0x49c47a3e579664da2ee743c35e6a87c44a4a321d4d78b8b38995687a222147394719929196ac24425ce444a343c6a972af92c2c578839ab8c7187f42d1728c85abca5424d592be4779c63bd5e0df3f22285abcef1666bc264b0722273a324466a2adaa848d583bdc45c9b44ca3779c6c1)
(k 6 16 0x15e58b9c485233dc93559c6579ce2d52b2bc9338d3e48ce78f9278ba2652a16d70ef5c94a7b8ef46d07194a33dd66c1))))))
(br 90
(br 105
(k 7 16 0xa3394a147c28e2a8f39c3960e41e42fb21691821a84b147d864d90b4849b2bcb14f946d70e5839462373d24283a4685a2a4c947256bc249594685a2a4ea06c912b27ce722e12ab0b942daec112142dae549cef715664a4a3ecc14851b39d172bd0341e12bd125a693a87952f9)
(br 124
(br 94
(k 7 18 0x5592691a3648d394dc8b4552f23d2128ec347e2e46ca348ce726cab2c5de18645a5e95a3e4da46909ce8bace0e2ccab89855966e708f46cab73b8cf724e6193e47a2f07578719368fa26b32acaf424f7858838e3859868fa368b9624fabdf725)
(k 7 16 0x1ce8aa9a4ea161f4e7839cac52a445c9942e3e8494d2750b7187d13a4c95284b9df613684b161e5198213e47936599534d83b0c7396672a1e3dc51a7586ab24a84a9647ca34251a4e89d509ca1864c93660c25f62649b11b15558e787836c94e543e1645d0f42dee30d093dc6d3960eaf09bb8c9b2a4aba6a2a609cab120f03))
(br 94
(br 125
(k 6 14 0xf6d730d13088c5d66af41d0f1666b95685a464da368993e58b9c57a2e4f992e31664ea3230cc988a262cc9d73a1e71cd4c1)
(br 129
(k 5 11 0x13f59d151b0d72e93e88c2461ac4ab116c116719324889ee73a3e77a3335)
(br 131
(k 7 16 0x1174e45052771c849f24d1f25c9b42513444c92c442dc67796264c64a2a4220d1744c8fa09924d96235d8612342cf771986af13649a7d1718713326321de4daccd7888af27cc94de1e44cb1505ce07a23cc98aa4e89a46499ee4daccd727d0f2c61325)
(k 7 16 0x11e91a266492e559351864f9de57c95af1104793e64a2e89c65c70f0ef27cbfc65112bcf792c2c14640c9d2f928c18593688a264ea2e55823cf7252c448cb192c544de4a609629f45c9d42c92c44928ab3248d47a4690a1688a2e4ec4dae87c2449d131ec8f71a2e4f9921ecb185a7a11e8596657963252765895692a1eef849eee7))))
(br 125
(br 88
(k 2 2 0x394c1)
(br 87
(k 6 14 0x30cab22e4f92e60946559df1913342d8b1143ce318a4ca16d7123284e526d0b36a1e4acb325d19236e743d1128d8660c24959468b9c638cd730c95d350f929cb07)
(k 7 19 0xc127ca922285c949d31490b9ca1232888e573a1e54992508b332582c324a85b5c87b8c93a16519ce4b9ae25d868c921394ef2cd364e8813bd1939d3e1873d3149d899421874d88a1e60c24485ce4950b6ba1e71923494e52cce78492554aac45ca13053e738d730c59a2e85942a343ca9929cb07)))
(br 113
(br 88
(k 0 0 0x0)
(br 131
(k 7 18 0x8b973250de22e2e2664249a3e4cd2728c8f4b89326492c85368c91728cc55cc5490a2e9f44c35917599eea10c335ca18ac2c9293b0f1924b9724ea2e4f942ef172779cea905c9af21378c3314a127d1f264d7b593d42dce3bc8f27ca34949d284c58c8c32749f84890c961eaf)
(br 85
(k 6 15 0x27a8ca427792e4d93e535664e88b4849b3be2673c2445499275093dcc9909094fc3c8ca1e779466494d2ccc992c2ca9)
(k 7 19 0x3252b44cef30460a2654986b91526092e4fa1647ce757c3c8a9ee12e8dc851727424cc349d2523ca127e2a62a364eabe1f1912e46cc51253f9ee73c9c975992125c3eacd468c92146536858734e88bcf46bb15422747b92e8593ac339d3e11526e7a8593ac38992725ca32749f285de3154d4ac9b48d2124af725c90c6ca118b1928c9d42c9f5783ec961f09))))
(br 88
(k 4 11 0x10e549564ba428fa064d983151caef)
(br 129
(br 131
(k 6 16 0x464d71666093ee718649a3e4d92e23d328c93e51cc32651139d46535422e55264a1f153946299250952ef)
(k 7 16 0x2e5211724d53e46d2d232364da471f45ca33247b9231931147d17274a33ddae4a511275cec5046a8d1f26e2a4e9921f51b3947393d88b14c946464a6c28d72d728566ef43c2cc9977a2e739468791972c2c6b9caa92da4552144516858499324e9466bacdde4f8c539542739ef090ef39ca33dd093258aab))
(br 87
(br 131
(k 6 17 0xc12749e9ca4eb9c94936858a38ba4e8f92e4fb5c62c24a112618a4bcf5ce8f9ae4ca3235c6d4f92b8b8ef4ea1224c9f51c44f743c50a4a4f93a4cd414649f28cf762a1ec3)
(k 7 21 0x116c1739362e48f49c27b1546c8cb36b8b38f92e24d2b47e364ca32264e50c535d6773a353e234c135d1f25ce54662e3bd3a2349d519ef111de8c89d13a7ba4650a22d762c2492c3c256c5778b923d1b2cc976b93a29ac18494650862bbcd74262235dee87c2c4550f27e3e519cec3))
(br 131
(br 119
(k 5 12 0x324e713e88a5c992749b45d15127629928bc4ca32a4a1)
(br 114
(k 2 3 0x1112a4c5)
(k 7 17 0x11939c35c734d932919268ca2f2512e27e8bae5ae25c9939d862e5334da3264c547b92e4c9362e5ae73a2e4ea7c26c97264c145c9d619cf1325630c8329a5cc55199e93a0f739d873d89a844f517929828a9236b84b93b3d2e5ce39cd72753e1cf3d89c4411ec93de4a6292e4c88d4d93a22d2511717618454c348cb924c9f9ec949d7384467b25456261acb350a16a343c6b9922968f93688992d739e2aa9)))
(br 85
(k 7 19 0x464565ae91a4e22d2e4d8731ae8b8d9ca8c9ee3153a0bf354acef0e725395194553e465155192339c9347c9727b1b4649b324629469d8986b9df2528ce7395531122a315870f232455ae35cb989839b151926cc9275137794630cf787c2c2cc739ea3251a163bd198a9ca4549ba326d39436d364a879cf09)
(br 132
(k 7 17 0x35dde7b9368ccf50b0f724ce728c739ee4fe6aa6a1727599324846d30cb34dc944952923d2325dae8c877a2e2f151196288db5e2a4ea2e73a7c3bca347a16094cd69626b4b9fcf50b9283bc93316373d8ac4c1ee949468a92f3d2748aa3285b1586a11664fa167786bcacf744c45c5c9d226265666193a7ba8c6b9ee9f9ec444949942d1132ac526dde50b950f)
(br 84
(k 5 7 0x48c779f4a310e779274d43c505116b99273c54e5)
(br 133
(k 6 13 0x24ac926513274c539ca11eec32364da26d7232619ee2ccef92a2a3bd1b305193dc9d4f92589c4461a8d0f)
(k 7 16 0x11935c1a4e725dde265ae1b4739aeb325cc1618b32527398a4bb5cef12f194d8b38b84649b61b153a46cd747c6b92e5cb0c6b9de4992e5ca6e2a1823fb5c9730cf74644658a9d257171664993225e9661c553e574395664b982c312e329ca9b1671718a9d8992345c994640bc979e93626d668cbbce51af1351c444558b0f))))))))))))))
(br 105
(br 123
(k 4 10 0x10707b558ca58c251f2e53539cd5)
(br 96
(k 6 13 0x216649ce14a648728db1d7a51a7a7cc54fb20e8786392e87a3e4dc1e2ab920e4665e8f91f8b93285a1e4f9f2cb)
(br 125
(k 6 16 0x1024ca1e479224ba52a52a4a115e4b9468f9368d94d2c4aa8cb4eabe4254ae4c31726193a519f284b5457a3e8ba364eaf4c91f24ea0e5c992d7)
(br 94
(k 7 18 0x9b30d0f4944794a8ca062c4a5234af4ba3e10a81b1caf878519349329537152428ba0e4d93d09391eab45e4af92e29295f0b01c9872563c1e2a1f223cc739caf3cc95074845891a9325c9b24a57a7d17116c940e1240c9ca2c58a35214951748d1b47cc32ad72d7)
(br 107
(k 6 24 0x1029890e44a2ec74a4a949c9ca528d18e8f48c24c8b49d8e5c91f0b11763a470347c8faba9746c9b27ca332463a4264a468f9365192e8daacf924ae7)
(br 101
(br 100
(k 0 0 0x0)
(br 85
(k 5 8 0x23eaf27503232548c727cb18a9730f06d92c24f9)
(k 7 15 0x24a4eabc929424d92622d3d72c64a91728f8909ca4cabc9724d1726d4b1511f31d725893f030d58396281be49389d396325491f4650312547a461ca90b1d264ca3e8b936a58a89d1aa4eac49b4f9f30f15e396325491907d47a428b92e4ca962a274b14f8af27d0f7c9193e6070b27a8c8999292747a46466169092e7c86d879368b8495192650348d8e4da2e57b556309)))
(k 6 14 0x972bd1f13925e7a4993a45a6ca524225caf26dcb192a44d96249a3e5488f45d5f4652125c9b52987150739273d8ca2a52a2e63c0c2bdca1e4a952986a308b48d0330d8e739364e95f0f)))))))
(br 101
(br 124
(k 7 16 0x2353d1aec53949f4244692eab1aea912e54956e32cc46915354d71aa8b9ae8acf5099182e91a91a2e61909494c323c912cdcb297d894a350f2ce16495524f509718ef42c294972667a54c8cd51df0f3ed0939556af06bc8cc55988f35d5255c0cb1)
(br 125
(k 7 19 0x1cc4f8dab92cd0b1722cd2324d424ea16d544c45ce52db144657242d6689c842361f1118288a1e61c2459b243f98611a4894590a1285a2ee54452e64c1c6aaa44b9092428cb94c544ca94461eab21e469425295643d23849172ce2260877d36168389eca4b922e4fa1659a525cc850913e9d1225993294a94a12325ca424c9862853aab72952af21289a1683b5c84a2654956b1)
(br 113
(k 7 16 0x5093e8f9824d89f4be1e89986c52168998ad523e5098a13b218788c936c58490941c9b8a8c58884e9870f85841d278aa168d26d82af222849324d909265aa48e2a4653e31e2635483a3e4ba324dc54a191a5c9368ba7d13878b930616a51de8bb248aaa443d136293d44daa14ad515f1521ea144e12ab1428fa2e8593e55a1e2ae1289952b1)
(br 88
(k 6 13 0x509570342d1329b0f10f2cc5998e9d8c957092a44fa424da168fa463bd2127d1f45c9b87883a1654b1e26465232451747c9b2e4a981a126bc54c3)
(br 129
(br 131
(k 6 13 0xc91424cb54c5454d7119444c527e7a8aa1e6bae44b98a6b88b324994450f45e2a4f8972650f3154284a947293a619aaa90a96a9aec7)
(k 7 18 0x26c9f22aa135c31cd762c449ea42265ca2849f265118a98a4d592619aeb313d465212329b23290c7cc5265de4653e648c96b8972ccc531c8f27e2223333265171398a91588a2eb987a94649863bc9f31d115c91527c72c454a6bc2c2962a6aaa40e577a1663c64c335d670922a4cc9950899a431918f1523247932a12749f87854a66225c897618a5bbe12ab))
(br 87
(br 131
(k 7 19 0x9994a63b54c123e5ca428d2aa8fa42972aa9b45c9d3143a8d53148d72a2e8a9de8493aa1444639724d9328493a184912cc90a4e92ae49b274996a98a49cef244b32750950c8c528ba1d4a14693a274994662219d830f18a87982c31866aaa48a93e5998290c2cd7)
(br 132
(k 6 14 0x6094a4d9aa638c14bc646aa663164a7793e4c93660c3c274c345c9926cc187c2c4c94a566164fa844bc44d713a618ef3952392a22355113149b30e1eab)
(k 7 17 0x629ca4c95654a344e9565998a9ec6414b2547c972662a354e529a92bbc9114da1cbc45aab2147e32395368b93a2324651f45e2a4ca358231c9b232609df7d5746a9324cd8e4d9568d2753e11f46b15192a4b9276230f2b24b972549596293a465aa23e7324b211158cab290a3e629324fc3d4a45521133a6c3d824662255d2f599af0b2324a61e4a519266226084e91b196a966c3)))
(br 131
(k 7 18 0x27d1f264899424cb5515324c535c878d5314439364ea7c2754d4b93e77a863243d178aa26316226bae463a3e4b9320979eb04992ce2e25d366b925244b347cc5325178a93e45c97324d589859a3e4bc64c950863d361227d2318e8b47c9b25d1311546b050987a9459897a4ac78c919325426bc2c324c78a9aaa9116848d53164e87982c3)
(br 85
(k 7 18 0x5d63973250c511a9324472c86324c9521192452172952c725cc98a88d314c94d93a61890a324dd35352349d4f89d2a49789877932e527cc5276230f18a223372758e6a9154dd192a49d7788c9924eb94a123288993151de8f9924e9866ab161e4cc264a149e1ec7314b344cd73254b0b18e6184fb1cc350891d2d2124ca526511132d531463c4e1f09)
(br 132
(k 5 13 0x9743cc9052cbe32465de8b98262a2225c992950b3059227511304c535626619aeb3)
(k 7 18 0x35cc726460a346392e6bacc9b11b171669d30c9f1af1311947e664ca2e18a72c6447c551f1ca1168bb1d2347c978aa849b30c8c9121b4f230d82394c34ba3e49cc38b93629b19285aa9f2429d06d236ba4e8e547d2e6ac4c9291e8f9172358b115cc3c4654243d36355865b62e4ea22899ae464c935d66394ef4451322a72a2688a5cd71924649944cc98a9aec12cd4b0b1de43cc944c5998ea58a9aaa9))))))))))
(br 100
(br 125
(k 6 21 0xe51bc8b26cc51164649b065228f94a4c9ce62a2e5ea16ef1cf07284739c71135cc32a4494c52646d42cc31165ea16619c71128dae87952ab1463f986c1)
(br 94
(k 7 16 0x3140fe63a3f3f45dc71518e899664e94625cc744c9d41ca3c491b112226b9119abdc8d91177c3c2cca38888dacc26d1614e2ea51671343e2a7bc2c1fc9b39c974450b44dde7b98e4dc9ba2688c95073dce76b93587c24858d78a91145626215112ccc70f65292691a2285a428a8c7899372528e1211992b1e1eab14a51a0e8795635cc518a52acc9d2aca343c55a2e6b03)
(br 129
(k 5 11 0x2363291f39d8a519aeb30caa51ce72a1e7bc1c2ce2a87aa477aac849328ba1e559cec7)
(br 131
(k 6 18 0xe5155264fa7b9ce4d8f74649b39ce5629aeb313d19d17265133951f314f726e5e73a1639582a50c11948f2949939c92c2cc526d1728566ef1ca7b986a9073936e5314a330cd759982879ef09)
(br 85
(k 6 21 0xc52ca3bc9b28d8a8a8a33ddaf111c6274a12658e89c3c8a9caa513b0b22a314e54964e91a26908c57192e18ad731d218d9328c93631e2218ed751a1618a85bbd4a3161e7b8c735d6709)
(k 7 20 0xe51ce9a91b39cc72648d9363d25d1311630ce53f8f738c934794d9189ccf62e39e3e8a9324d946c5889426bacc6b98a4552147cef394c726c26e2a729ee2243c99394f760a947291930c2ba62bbcc3729ae7d5989d51a1e7bc2c51a4a42dca7baa41428593d92916196428da32529324da22e530c45a268da164cb14f728cd75998309))))))
(br 94
(br 124
(br 125
(k 6 15 0x4bc9d1b26c98a424ba3e83c5d1316671b0c4bb5d0f1555d51335e4aa512725c9b6b9c6519ce87aac24ee327cb3c5cab42cc8c264aaf304b1)
(br 129
(k 4 8 0x23f15304d543cb142cab)
(br 88
(k 3 4 0x609268d0cb25)
(br 87
(k 7 25 0x12f4ae764593d9091a4f9de4db8d1b23c9125c71c1c2b93e6ba4283c5c4acef719224ba36c1274f71272cdc69298a25e0e8b92531507235ae4e897529472343c11b23c91d2a424f94b25274f773a1e6ac250b20e8496612a2e4e9ee87946c32364ba128593a6a90935646879ceab)
(k 7 19 0x3bd1f41cc3479ae4b936b32745992e8d9364e9ee9f13ec11672343c23c9b4851f41cd75992e87a950b046ca513e89a37a53cc94f7739aa87a17090a392a825292738d0b12e519c6ef48e2a1de909aa85a3e4da4725456261165991a4fa1690936d73bc9746ca3274a5356128784bd7c9d43d093bdceab)))))
(br 125
(br 96
(k 5 16 0x23e3d8fa95a464f9464996271a3689acd0b43d09)
(br 88
(k 3 4 0x1666ac946aa1f09)
(br 87
(k 6 17 0xef59c9491ccc9ac84449de9347c971cf1b095c9cab71a3e49a424ba9473c5c2cdce6b92e4e8e735d3f091ae46c44739c6444e74264b0714a93a4b0f14371a3e4b91b43d072ac9788a1251b0d0b)
(k 7 18 0x27ca30e3739deab11b28d25939c6494c57398685acc8595687a946192e22c9724dae2962e1870f4e94677966898d785c444967e919369092627d124b87783649987253156610b354e9253162612ed7888b3528d730e164650b26d2327daa87c24629ce3162230c93444c5294d784a1f07))))
(br 113
(br 88
(k 4 6 0x42d130af41956599ab25)
(br 106
(k 4 8 0x839de4fabcb344ca32165198657966ab)
(br 89
(k 5 15 0x141294c19f9de479228f9ae8b91f3bcf31522b0b3dc7b9deab)
(br 85
(k 6 14 0x3bc8911e44a464893a4993e77c444fc913bc92d652124e1f1528c48e2251a2b130d7244a347c9b3bcf6a51de6b88b26cc327d113be2b0b)
(k 7 19 0x3bc8d23d5e8f8af47c9349cef494f731517276330711946c448a9af130ef4462ac108d39c77c544593e77abe32a324a8a849a4238a6cb69168d9df194449d579351863dc548dc449d45cef4f98289c3c455ce1077393e49a3e77c6511579aea521e8d9de8b93e528c389a22609ae39d0730caf35e4b0b)))))
(br 88
(k 7 18 0xef44c619aa2ccc773c942bdce3bc9f2cd1b15e3998ee78584b91a93a164fa462274761a2eb987c548c82d1964a25dab091de1749327e2a27e1e494d584aac6ba0e6abdc2351e3be3291a4235e3e4998e6089347cb38d8ef87a168b93e84956465ab03)
(br 129
(k 7 17 0x6b9128d922ef18f2318e998fa4d51546c9b47c61a7ca5c5d8b1924711062b1e3225e22a51de61c3c4cdde6bc2c3ea1e5c93d31d1f2e4c343d8ad51358c98a1363abbcc35193e52a22859ab090e73dd865198e848f78f90977aac77a1227cef31daa629ee88a463561e4554a6b93142484c6491295212128a83f4b93e52a6cd730ca31aab943dcf07)
(br 119
(k 7 16 0x9ac64464934462a4e98a4558e26d5e60c1c2cd0744e628c851d1727d13a0a32e74464b0b07b3151308392abc9d63c3c9d88da162bcc7d29e64a25c9346c8394ac72bd170a69d8ca1e2751b23252b1e26167256ba2262c248c9ce27ca528d11308de28649a1688a1e4d93e62c96124950947d112df1942c9b2762659972ab1664958e57946d5)
(br 131
(k 6 14 0x8aa227b98a4e8c563c642bcc54650b1848f8ab9c11e898bb157398e7ba944fe224fe2a4e98b0f18ec1166629ce8998e87b5423c9730c9d4649f2bdce889ee48cb33ddae62a1f09)
(br 96
(k 3 5 0xb3424a52bc8a93b23)
(br 132
(k 5 8 0x4551b28d0f13e5295651b1c494d545c9d4458f13216214739e64a39d2531cb345e26d7)
(k 7 17 0x12524661936c511a8d9464d93546d8e8f8b325c92966489849346ca515659c8dae24649aad1f25d1b2749b29627110c78a861926469227ba6e8f26d1126f17147989ce9d1871f045972c747e2b1362c3c43d1b26d13166396295e35e2211b25dced71ce35d564992e4dc4d1143e2b0b2262628da268ba16c52be1ed5))))))))))
(br 124
(br 97
(k 7 18 0x22a73a36266e746c99459094dce7265eec522644d0b9bb541ef4d3ed8b0f394a30e73ed8a509aa6baccaa89d7d9aea90e5355666bb047d9ee54946879af070c573a1e559cb0321e8b96642c8ab9cc171843d1b9384a8b9cec57d92554851c9d1739d0f3dcd53060eaf1cab1)
(br 96
(k 6 16 0x9f3dd130fb62a8d0b11738c2362a94a0ec59e9ee1173dd8a6acf50991a1e859f6af1f638ce762a2a26e267ba166bacc35ca34258a87a166ac0cb11295994a819eee5)
(br 114
(k 4 8 0x24b132cd0720eaf22a879ef1727503)
(br 129
(k 2 3 0xd541cab)
(br 89
(k 5 13 0x10946d0b10948d0b93a364ca2e6a9364fb8c3e93a8f9327da0ee713aab)
(k 7 21 0x439124d93e24a4d93ee336cf44ae664f91247a364da351f28d233ec9ea4709094929225de7d93ee747e7a84c5c4262e9d1411e4a17d9ce24c872948b2749f24ad723d1748cef39e7b0722ef724b0b3550f04788593d052342c9b46ca38a845a348da7a85a76264950b4552324a91c4c9922a919329b11a48d3a4c90b4d9412652326e2652b8e1244d0b27cfb6aa1eab))))))
(br 107
(br 98
(k 7 21 0x3bc558c15291e4893689b9cc31ce22d1f2e556304c74c9368b81b5828d4cdf6256ab26d8625671a3527899373ee16235ee22cb93ed1f11b1b182919228fa6a519c69b22a8fc5d0b31cf757c447d9252850b48d5e1129598e4c91b3f48c8f42d1538c4693a9f26d562ad0b305ee454a14dd233ece31c6c18993d8888a9f72b61c248497288a267b857c550930cfb8b98f0726a6198e39cc38aa1303)
(k 5 14 0x22e779728d2ac9f44ca12c45598eb327b0342d071c64b9365095255a2659962e7))
(br 125
(br 88
(k 4 5 0x2b2c3424a915687a12d5)
(br 87
(k 7 16 0x5364a8bcac5993650a1e559ce6728c39e568b9365196977967111779294a879df0912b45e7a87c1c8b94d2ce2284936c108cd74db0b18659861b0460ccc9b949721724db064284884936c54e8918ce519dec55594283a1e52952e5)
(k 7 19 0x49d1b24d1744c8f9ca45a364da2651b04e30a34bd136098ae72850b1328dc851106093288a16572958a50c246098a4fdc688c1ca921290a264d9ce305ca888fe41d2138d1b20e7389f90a22975c883a4288ae5461171f4c172a4288a5d07878d554b0c3952e528a325c9d44c9b42d21444a1425ce314a3425de22c8d92e50bbd6635552ab)))
(br 113
(br 88
(k 4 6 0x42d1744c9996689b0457c24a9)
(br 89
(k 5 11 0x12745c9f2950b18652c24a90fa509525cc543ea168893e939aac5116ab1ce51a0ef7)
(br 85
(k 7 16 0x109127849aa48d1195b1484847b9d1995937152228491e5c932959de3149a9cf096a90930e2a9f2328aa231310921f150f713629aaa1109459aa8c9363dc933bc7b9de8a9428b2e656a50ef44d8aa31aa5662a89899355425191335457cad4b0b1aaa9)
(br 132
(k 6 16 0x52a0f1543c2c88c9228d93a88cacef26d8a3bc4f51a4ba949b8a8419eec53bd3e27a91a1e7793e8393ac55086a93e509ef195191926c9d27ca185abc41d0b3de32639cec3)
(k 7 21 0x9b45c9f44c99284a92e50f222838b930491264e74649f45d1387b1c1ce46a3e479227b986af15e9d26d0788811b072455e8fb9d1926e2a4450720e8ac64ef4f93526c88a96262bc8cc554246473c96160a141d8f19518c730c60c4d2541c50d132651945cc3b5937151ef1124ab3c2e1ec513e43d0b24d2346c4ce3e73ae4a12949d3149f28d5ed5)))))
(br 88
(br 129
(k 6 10 0xb9265172a4f730472a2a4f94252952e730c6395672a2a4f8d539542354e58784ba625c982c752952ef)
(k 7 19 0x2331544c90a4e6091e899ca8a845a331524473c84c11169724248c6c990fa9d8594d17260b9445a465c92e48983152328da94909824b9330b87bbc4552e49c90a5ce78c9368b89739c9945c9b89915509190e58aa849f859eeb31aa43d0b2e49b274a12baaa922908d5246328d9726093ac777abc92aa48a897738c726c9f24ae5779ef090e52aa84a4648a1e4bc54a92e5deab1cac3))
(br 129
(br 97
(k 5 10 0x1468ba168a966849566ac642e51a17246a2ec57398e2cd1728d428795307)
(k 7 23 0xfb1908127c4fa0e3284b04c524e1aa93a1d2f2249972a2a48890a233d454a3838459228f628e55c888d2e2e2e54a1ca629724dbbe1618aef41ca526d1724d0b4553e50a1227d0b395eee72a426684a0e6a8a9ce7b94288887a12146c12e5112650f52c542367d42d66d5778c152d093bd0f23260b560e17283c5552c71aa5c8c718f191164c9365cc549f35445c2484a8ca5c3d8aab))
(br 87
(br 131
(k 7 19 0xbe9de5ca358f190934ee325162a4b9324d9432329193685b14b94693ae722a31c9b8ca7c53517274e73bc9f8ca848a972136e762c44314ef2cd8e2e64673a8c2351673c3c1ab4d27517454c127d8e73c246aaa4629665098254bdc628c573a1ec3)
(br 119
(k 7 20 0x12718a92c5c8f2449928c9718b1b045c552726521245ce4ba3655c8d1926cb92744e94a5ca7c50d1a4e88aa4248a2c99355251169295648a3650c649d63c3c3148d2e5ce14d6ad2e324d88d8b93a22c99274b95595d2349d4f919508614954639cd51831945c8ca8c9f0459326ad758eab52c2c4e982629564f8a693ab3b1d4231547091aaa9)
(k 6 13 0x4ac892ccc14451527ca343c87a226aa16e7216449428a93e87946c31667b9aa09d95966559464fa1f5d63c24879ee4fa2e6a9671f)))
(br 131
(k 7 18 0xbe8f249a34629268b846a9511b693a3be46a3087a4685c85ca608e53141caa5a6a424fc3d178aa2688ae48aaa451c24939ce24c8b39c972649b72a2a39d4a1fd3e39d52355155091529499444c18489d295467b98ab306aa5d273dcc78c9ce232d5314f7598c551a1e35552c3)
(br 85
(br 132
(k 5 14 0x13a88b9409d28cde779331313b190daa54449f639861064c94b1346c9f4450b30e1ec5)
(br 84
(k 2 2 0x3bcd5)
(br 133
(k 7 20 0x39cc747c2351b29a46932479cf414451f629aa8c93e4e936ef08d2749947cc326cd5629731316611e8db14b930e2aa11728f8ef4b94d8d9325093611ae726cb98a8c531deea5115464f727cd530d8a5ca8c0d69b69a469aa48a424b93a4cb1c9b2e5df0f)
(k 7 16 0x8b738dec530c72c84929324e8e72cc99494b947c7288547a3e91c649b23e77a758a0f79e8c34e936c58984e9328a98e5cb153e24a7b93e61b1463c5547111de26a72912c518eef47c9746c9b11322d8e739de9d8c8449422352589969235ce61a3e4d972c58a863c64b93bd3e11e495de8f88f47cb93bd3e4c936c588889a4a4c9224ba36ef3dc509324d9726a93346b9d4b0f))))
(br 132
(k 5 9 0xae91b192851143cc318a13a8d92e88b94c131566ef)
(br 84
(k 3 5 0x4547392e50bbcd5)
(br 133
(k 7 20 0x92a2a889ab1904bc653a889824fb1c3e93a6a862a0c1b4d577a5d1b26d1709726d1f46dca9d12e8d9371527d118c91b1731527cf750acc8a828e5f22d1b4693a5c8829793e7b986c10c77793e7b98ab38c9195091988a8c889826a9df0f1de8993e1aa43c91999328b05f58e66a3132729727b9ab1327d820fb154dc92a368fc6473a8c9b22b173dc9f44566a5)
(k 7 14 0x59a3c9b3049298621d6660b1430e7a6ac84265ca4649b30c938c724e3283628599867b91f3be2e4da268ab15720b32e58eef18b1351c44464e54e93e29a6ac651513650a366ac4d870f1211de72c55178791328e223dd3e1152e51b24e9e999328bc44459321268d89a2f0f27d820b928dcf1135566a5))))))))))))))))))))))
(br 94
(br 124
(br 90
(br 146
(br 128
(k 5 12 0x34d070ee42d7e919f64d9ce1cf7d8b9a638d56839eea3)
(br 123
(k 5 8 0x60a4ceb22e69a1275d1ce703d5f9c6899de23c9f579572b)
(br 119
(k 6 16 0x2ac9b15e8d90a55c8c932c4eb44c305232bce759963171c64d9ce8ba26a315658c2c2cd1339cb30922e85926919ce23d1757c1c84a2685962fb07abf)
(k 7 15 0x2364d986e72fca30a323d3e919ce60a3f17047a0dc6738e34fc1c2fd07130af214c1719ceeb0af45ceb2fd1f46c9b242b10eb259362fceb4995e9f71891a3e49936bf89c2c2cc24739d6ab1d623d7e1c70748d1747cc339ceb59a2608f215272b98249a7d4624249acca347c9b42513859073ac9b38cbf57956fb))))
(k 4 10 0x4793655a273971a06a330cbf))
(br 129
(k 6 16 0x55a02759ce85b0ca511e27ad3839ce759073154685956b335c6ab04ad080a0e9f6a8e78a8d560a2639d468595a559d6e321218ae341cad3050b6a9cef718a87a12569ae60bfcb1)
(br 128
(br 97
(k 6 14 0xaf43c9f0ca8f282a3314e735c0f4a36998a599ae4f9c687c1c9e9c647d564ba2e699ae5993e899ce87bdceb)
(br 123
(k 5 11 0x24abf35d0f2949e9c669a1e7f9aeab30262b9c8fa2e6ba0e4f8eb51a1e739feaf24ab3)
(br 89
(k 6 14 0x9d314d72728da2e4e8ef8aa2652956738bf39c9d294739d71542cab7186a93a89a17412ada6494e7839ae3d)
(br 87
(k 7 20 0xa4c349b27e36e31c6ff27517454c53ac51dde4d9fe8b93a629d6a31a675c3c1e91e56a9434c8f2b4eb929fe62b9c999168b93a4f9fe8794b0b35c5d64a629467fa2e4e93e52a1e73c1c9292527ca5629aefb)
(k 7 17 0x11a75a7c4692510d92c5486a4a47a468ac6c9b24a77926496368a92f172aaff24e75c2c869fe73a2b1351afc8f93628dde3edd67f8ef26d13274ff719a6529ceab35c0f55527ca5929aa87c1c86a4a478894990d4964673a3e4f92e7fa2e87a2683886a1647a1e499c68f93ebf39cff29556ad)))))
(br 123
(br 115
(k 4 8 0x2565595a58a2e8495f25)
(br 97
(k 5 11 0x1251a68b93a9f20e4e982a320eaf43ceb38c89a1e43e46599a66baacb1)
(k 7 16 0x12127c4fc942129f44e4a569fed704295b256b8d514693a428f9367595b2571a1e7faac43dde495ae7190f83abc24a93a3e56c5dc66b8ad898d785a1e42cd727d0f3fd561571324c9726ce32164ba131710b1e64a4da7d0f77889a3e56c950934d0f83afc42c9f484af11e4fa4d1f45ce335ceb031cdc8f839c68b9d689b4cab2b64ab321634d565f8852ff22b1)))
(br 119
(br 95
(k 7 17 0x51c5c9f1254362f1b11b24e4a1231b8b9364bc541f52524c9b5192e55a2f1309f46c912bcf24d95aeb147244af939368d92e28cc525c9b89849c9d1325e2e73bec8a9d70f12671a3689a2a75956ff21e8aa26759567f9f70b04992e733fc9b45d0b2cd1351c2492a1eb10af26c9125d173149f39d667fa1651a1f07)
(br 113
(k 5 10 0x14ca52b64aaf44c8d10d42c9b44cad2c4b3929feab)
(k 7 18 0xfb15a4e93e9b0577d9268fa368a82b926fb46e2e46c9b4e9ae456161e51b27447926529af173550b89851a4a62bee122b456b04a528dd6b315a85a4646c6b907253150f7d9fe2126ba46fb55d1b26c599ae9f2747dbfcc543dceaf0d715e6ac949d86a2a8994673847c549b43d4a3ee1625ceb2bca343e12425feab0e742d67071662ce46559f64361e75897838ff1828f41d5eb1)))
(br 127
(k 7 22 0x2668593a42a5245a4e489368398247a2673a8ca518241d3ed70a339dd625675c3473ccdc6af22a869f66baacaa8fa47a0e8b893c1d1744ce771a2a55ac475aaa26d136b9566aab4131425237da8caf6aa3627d36121235635195e8db562e8a8d587a2675962126425d671a1689c355a1274565e89c34c57391f42ce346d566b8af47c39d232449b354d38698b0945cd70a326ce735df69f44d0b2c60ebf)
(br 113
(br 88
(k 5 14 0x2aa75abcbf2b4128ca9b45c9d27d131f66bc2cab2cc214ab2fccb25)
(br 95
(k 7 16 0x9292662bed1f1ce91a3e499a71b0d534cd72b64f1711aaa9af1522e1ab1b4895a62a7d1324a6992534e364842b48f379269088362c9e2e123178a897a4f2534d1789a8c7d986eb061abd17484a3a3ca347e4e8a93e75a266b91f3ad5b0b24e5993735d1f27cb33ae4a569ceab)
(br 86
(k 5 14 0xe7354979ce49cd59192249a3f0d45ceb1ce9f44c7da2675c2ca5146759aaab)
(br 131
(k 6 15 0x4e52746d212748742c42df6931f68d9af1f30ce72729f10d47885c94c527d5ea305548f48cc539d5e4da2e4fd164aa52424da46869aa7d9ceb3)
(br 85
(k 2 3 0x11f39cd7)
(k 7 19 0x354d339c39e468da1a4988b479d71527421e2e4d847c959173d8ab049b275ce75acc4849d51daa6b847a431b2ccaf73a7c4f5d68d9228693a4291a579366090d4849d45dce62a8d1315e479824da2630428e2a91a265793725315cea515e4da26c315e4291e4d93a4998a519d66a92139d1f35cc325ed524a8fa4252bae2efb16748566484c528c9d3ad5e10d51a424e9f6d335caf4fa266a9870b))))))
(br 88
(br 125
(k 5 14 0xc32fceb122739aead04a9b45c9d27caa9368b93a84c4caa9d6af2a293c2c6baacaaacc214cb25)
(k 7 17 0x4cc48d8149d1799a36d327c2fccb252425fa2e86a2a8d9365693ae717eeb12323d825692621ad72fd1b26dce75a2e4ea0f1306191e919224e846b4e0e8bb5c9f2b4eb86c3c468859293a2cd212fd1b2b49b275ce2fd65235d64fa262361f0917e49c2fccb254549d2b5ae75a12304d326c9d3ad0989a1f0b15a24aad6b8d725c9b2756b1af3b43dce69aac4790f27cd3274ab6b9d6af))
(br 115
(br 86
(k 5 9 0x3ad7e6bbed172cd092ac15665429662bcd726cb32aca5c0a1325)
(k 7 15 0x1792f0707323d1769b044a5824dc5484bac479a68d9828a9d69f191504d320f5592a2a4da2ea343c92a2a8d9367594684a1ea511e759f622a4692ec126c9d27d0f34dae6290d23ca343ca53060eaf2420d41e54695c951f8d9258488da128f44ca38b884a2e4593646c3446cf225e61916aaa8e268f9ae8f8a8a33153e1554264a4d91b0d3ec9f75afc5188528d132950f34e36ab))
(br 86
(k 7 21 0x24abf45cc124ad724a49cb3424ab46d2523c5fc8c911ae47956973549b868eb35c9346e2e1d49348457a4a6abac9b5192512ebf26cc189bec1f6bf35cc126c9f86c3ca513e849826a9256b884956bf7da1e52c2c4ba3e8b9272451f2cd0945d0f495af07)
(br 131
(k 7 18 0x919253549d3ee4e90b4cc31a71b0929f66f69a37171ae8d9364bc4cc51ae33a7c69a8d0f0d792a1ea51468d9368498628cb342df6126d745cc328b253151e0f30d4e89d4fa1e51d0d4ac8f49c9b6a94aaf12e618973564e3ecc38d92949cfb26cd7909268f87dd2cc335e2e25d8a43448bed4628c9735c9b4f8d725d1b314a3898619279298a8f2128da424b93630e46d51aa8592f17578d526c9f44e1ebf)
(br 85
(k 5 12 0x21286946af2fca52cc57a2647c49a272523f1b26ceb5f96652becd32164f94ad7)
(br 95
(k 7 17 0x48d1546c3d9471322a89c3c28c8f48e8e909492930b2929348c42d3ec54864e8f827c9193b552e4351f09386c9e363155e48cb33143e95c47a172748442cd351a4d1f1aa978b8d58790d282915550f89bec49c9b86a264b92f25d6669a16eb22ad7)
(k 7 14 0xff1326da60f29321c95922c14849745c9d4fb5d0f2268796662946a5136519a635e1e35c699af231af0f85abc4951b42d3e4ad172824dda725294c56b8b4bacd342d2147ca528cc5598d335c9591e519366bc94c543d5efb))))))))))))))
(br 90
(br 127
(br 138
(k 7 18 0x136d72fc6b95f1b1368d95e9f2ac77c5d1343c8d97f1117ee70c12ad1b2fdae89a1e738bf8cc2c4f5ae779ce35caf4f8d38b8d7898d788c1c5f8a3444b19ec244f855bbd46738519a641a1ebf98a06eb20685a2655a2e9eb244851f27d35579568997e81833a2e90ce51340ce71ce3ada68b9af079eb8c46c8f48d1f45c9739d7e6b9921d7077189746cd7899560ef75a8d074451757a1e4d61301)
(k 6 14 0x2fc26dae4e95657c4469c24eb11b23c889268ba3647a8d7e6b91189962fb0d360b8ce71ae8fa328991e55873bbcd338d4701))
(br 136
(br 129
(k 5 12 0x97d2d2324ceb424ab59bbc2ee4da5eef5991b22d214dcc945d156ba1e75a1335)
(br 123
(k 6 13 0x11926d176847786180a3225e2e57a7c5fc3c3d94bd0c4cc9232c10f3091f657461425013267ad70612ccaf6b93e899d6194a5abd3787945486168488f42c3dc84930d74fc7c59c650944caf28d5725)
(k 7 16 0x7b44c4d95e91a2e4fa26d72cc40c24c911649a028d89722c9f46dae5995e46d4646e2e4ea2664cd495a366493a0bf23cab35e4b1585a267d8ab2bc8f5651b45c8aafc9d8792584bbc4ad7e57916519264fe2e2cd1b9a88dafcb38087984a2622a46cf657afe1e17e89bbc42c54c385992eb095902bf759de4fa263ad013be1e8499248cc3325ae20485a1e6091eef35e2b07)))
(br 119
(br 125
(k 5 15 0x5151b35c1cec146e128c91b7ba2e55a261cf014649b44d46878b3858a35f96325)
(br 95
(k 6 12 0x13e579264b859c6e2e73936a30a33ac9f2c64b071071320f0f21e5888d93658c650145cf74251343e4b0b)
(br 128
(k 7 16 0x25e22a4fb8d1b3dcd792a3c97a464992e4d9ce1c64bacc938b92f4ea8c2cd0f35cab274e740c24215d673a126bc2c45ce2479268495e878a59c48323d2726cf748c9332509464e712639ce247a5693a32879d64d9154f9ee84abe4b07)
(k 7 17 0x40d2509b46d132ac93599c675887b04a327c932629746d17232af2c4eb1af1385c5427d66b38eb2ad1f1829b464b192a2a4961611e75ace2615f255191987c2455a16304a32c4ab49612e709f26e5e8b92684a0673a2645c9726cb14655e8794b26ce3263174bc9349d1346497c24f739c9c9622464dacd1743e3284abe4b07))))
(br 117
(k 7 16 0x27d1f46cc32fd2b15f2bcde8593e3898671c5c98c3d132c492a2a579ce85873a167b97e69c956655c248a956237151ee5fc247bc4c849164f91a4b9ee7db0d0b2ad464ad0f4bcd31c67ba3e8d89ed84ba99298a136597a1669a1e61c960f0111651a16559869ac0c39a6ac1)
(br 128
(br 129
(k 5 12 0xa343cab1a64dd2f4ac8b3251944e3627ce751956e31c69ca125598735)
(br 131
(k 6 16 0x35c185664b9ae8f9868143c22d664f869c5e3689a1e1c4d744cd34d98657b8c5993e85a1e0e722cc93eacc9b48c69a4c69c646ba169f2bd0f718d74acd37b98725)
(k 7 21 0x4548fa1e51c9412f9d916469271551a4623c8b24caf48c2ce2e91c963622abf45d238c8a34d93a5582ae2a8dc961e8991b45586e31c626e55a1e8d98673a3c5f9ce55a8caf92bec57a366b8f70b0b334df6494d30b3929a6fb40c24599866487b1468d9aeb309347cd359a1f170c23da7d0930e4af7)))
(k 7 14 0x26d0f2cc89a1dae8589593e90c1d1b2c49b45ca39e95715091d25192ce3626cc3187072bd132ac3050739d3e2048f5795689b5cbf2c457a2e4f89f26d46649072431b45ca3425135f92746d2145cc942c5fa4cd3599571992bec43dae5f857a26e342442afcab8c89493e57a2655855a3e519cf2759964b107b304c346d074253e2fcaf878b3858b355c664af7))))))
(br 127
(br 88
(br 123
(k 2 2 0x464d5)
(br 125
(k 6 17 0x5fd54ef2866a91e8593e4895673a2e759dead1232fc6417e779ce55a3e6ba1ead4ba17092bc2fc699268597e9b2751738c9f2be1b0709313f2f699d62448b484eb57a2e85a266a9dec1)
(br 129
(k 5 10 0x2670d08f46c549f21a304d78a9ab1318e4e93e87c2c6b9ab0922aab38ceb)
(br 113
(k 4 8 0x2fc9f21e4e97eaf3bd0b2acaea16559df19)
(br 117
(k 6 14 0xd348c42a4483c849347c5fa464d9aa49c2c69a7483a7c7791b1739c2160f151aa46c2448e1a579a6ab)
(k 7 18 0x17e0f4656a8978ca2a2668bc358257b4c1264ecce1a8a93e456268793357c2c2349f6b91935e1709109739ae9ca365798eab048a3e5f9733345ce786a2a8d9824e863a4c9b27c60c54e753e164ccd58981c4ea8b9725f8938593f3327a44d1b156b8bf354c139d175786b9224998e6ac35152be1307))))))
(br 107
(br 123
(k 1 1 0x135)
(br 119
(k 4 6 0x9315a9b2acb39570931c8a93ec1)
(br 129
(k 5 9 0x739a6c138d0d21e89c44459ce71a1b0b21a73ab48693e88a16639cf09)
(k 7 18 0x44c9ac6c53e3686a3ca491b4fb044da1a8097271b9c609ce71921434c98ac2c46d5685c249aa128d99246d1e60bec38d3e1c69f2e5138aa224560227d7e435f684c1c1288b2448f42c24e6647a46489930747d7e42d2f1f6934da2e4cd174fa227392345c9147c9f2429e9cefb8495622671d55172acc1129444abaa9cf0d4266aad))))
(br 123
(k 6 16 0x4d49e95e8d3148d9c7190eb5fc44919d6117193ada657a8c2bc9f44e6b0f13345e6a69972a542c5fa22355a685c2422d099aaaca282acd34495ebf9a972c71ce639a66aa1285c0c8cb04c9)
(br 113
(br 128
(k 6 11 0x1232bc5791289c4493a322f9cea314677bac99a94869de75c2c7594ac890d2e51a64ab48aa1e8997e69a16529ce77aac57a1707)
(br 129
(k 3 5 0x9b1ce39d1669aacef)
(br 95
(k 6 13 0x9f2b4869aa8a93e89c449ba5e899cea308b45cb927d128a9a609f244c933d35f70f156ef1aa22d46569df0b1f645a52939560ad2bdf71143e1a8a9a6649de62a16eb)
(k 7 16 0x11555cd5434b923d173ac43a6c51a7c4dc4c295178cbec45511998c126d0b27cd32e5f6304932949b42d152e49f34e1e77abc2251529513889de73aac4d9554551104893b0d93bed5f071ce43ceb3bc37936949cefb5795621eaf3be22ad))))
(br 125
(br 96
(k 3 6 0x12675a268bb4cd5)
(br 87
(k 7 19 0x1194849347c972744ba02b926c5fc5c8c9468ba7cab1468d8a34057e55c444793b0f11b8ca02d30eb48c934849f26d175691151a1e699570d3144055a51956629cf0b090ab4439ce45d2d272168d23c93c8c9131446912931a64798a9718a69a744997e62a6d1726e3891e8c9364e972629471109775a7e1b07)
(br 131
(k 6 16 0x49d1145c49a2f0d314c908b4652742c8f48c9124c9726d1786a8c22c914652739c8f48cc9869aa8f92e8da230909992685936ad2e5173249d8694ad3)
(br 85
(k 4 6 0x11b4451343d0b266759358da16e7)
(br 105
(k 6 14 0x14d2131f081226663ad212b6132f46c90a36849494f95b191aa87a36435469b237172746ac2c8da1e85a2f13294c9)
(k 7 17 0x12327c2a95b27484e726ceb2364dc648da324da2f012428d98a8bc4c262a32b491314c947e668da3246d314d9de4ac89404ef1455195a8dcd4c975c443ad5a4353664c3c919228f98aa2a260aaad27d1926cef86c2c49a3e1e49724d461d6a33149347d1b4f8931d690a369391e48ab61e4da228599309))))))
(br 128
(k 7 18 0x9d27c4549b25d7e64899a371326c9d639cea322687c4446bbc4ce1b0b2945194a739aaaf26673bac31636869aa69a170914645a12529de73aac4e93e226639a65ca23155194a8586993e529ce75a23152128ba3e4e98ed542d5f0732225d1a29e8db23332351945a2e4fa263be2226697464af3ad4612e4fa36d53aca342e12529194355683992ad)
(br 129
(k 5 15 0xb93148da2699a2e88a1e48ce7859562ad11849354451727d4a64b1c6aa1ad322264b04eb)
(br 115
(k 6 14 0x8b1298dc5445c348597e75c248693e28cef999aa5c98a13f092e4c557c1c99b4c75aac98b044261a779aa213073bd5e55a2652a1e64875c3513295a660972ad)
(br 86
(k 7 22 0x1ab3345c1bcb90eaaf246668bc1c44e6647922bf27ca19aa6089345a2eeb3bc22c9f69c6475c4475936899de8890d34d1345c2c4d9d68ca2260c3c75a94759268c82fc8b49c6f24c8f3049145e1ad3839de4d93e88a1e8594b091de899a652aac23da688a1ec9)
(br 96
(k 2 3 0xa33acc9)
(br 131
(k 7 16 0xcb332745fa9e1c5d66aa7c48cc934c649a68dc566623c913150d25d193be2e4e8699925fc562644e2275a8c34cc53262aa51a6858c549a3e4b93a7793e17e5ca8c9f8aa225291b3bceb2949f4462eaf011688a364bd1d46bf759aa2bda709)
(k 7 18 0x47caf49daa8d848e668bb54b92761a64b4c6aa2e267153bc34d238a9732f46d17266d527547130499dea389c444b88d98a64ccd7e69bac75a324ea268d99288c3c639a66491ea513a223334f849a46ef1266a9168898b1926c9d44cc93ad4627d113ac8b57a1e3acc952c2c888d35191b3aca534d1677aac7591e23cd54f94a4654687a1a3bd19274c726ca527d0f4450d5586aa3687a2f193ada709))))))))))))
(br 128
(br 117
(br 97
(k 5 9 0x12e4eaac5a57e7b8bf46a8c4f93a71a2269a170712e4fa1a85c0cb3)
(br 129
(k 3 4 0xe33bcc526a8587ab3)
(br 87
(k 6 14 0x235264fa0ead12646a8c4692e4ea0e5f93ef7146a51264f9470906592c2c469a64888d51a0e4ea2a4fa165298ae71f67b91a69aac28cfbaa9eeb3)
(br 113
(k 6 16 0xfb08556a4e8d9a6bf0bf7d8871deab88cd455c543791b1fe4a8a91a9f44c77a26a329451972b32a61fcca4692587a2a518b37793e89c3459c1c27c5faaca52e64b0b)
(br 131
(k 5 10 0x4cd0f2364fa225cc94c542cf711b5564a5caccd3)
(br 123
(k 5 10 0xbf173253144be6a6293a88972a324a4d9224ba125cbbca51464f9a662ad2b3)
(k 7 21 0x11b11f23e5ca566999491929550fe45a4e6523497324aaa4622277258d86f25c8d4f91134e2a48c88cd51534e266292722d0d24b1b0a6459f68d92e4dc4497917132e546bf2d251acca5156699664f9922fc972ac9d27cd35198ae708da1e5693ebf434ef21a779a656972b32964b0b1ce2364692e69922ad11a4892e69a8c9a8b246a7d7e11aa36284bab4a37794a23669a8d0d315661961709)))))))
(br 123
(br 115
(k 6 14 0x283354249d93e51a13253243564a84b1c8998a64afc9298a64a9426ca347cc592992fb27eb0a7a35489294c531e4aab1565f9a65755f5064a62acc5065e5f88f31ca32964a629aa55abcc3)
(br 97
(k 7 19 0x11a9f2bc9730317275130fb8c8978b9268d93a4f95ea30bf49cb94951b24caf519364e93f1131c2fd81919c623335889234f6262464b95ed5879726998eab13545daa6298f091f648a36d72cc4e98aa4c1c9a9aa519a66397303)
(br 89
(k 5 13 0xfb38c45b4d13157253145754192a364d89f8ba2669afc5f93a69a270935c92c1c4b94aaf)
(br 129
(k 5 13 0x4d444d0941d354655a6bb4ca331c2224d9de56b8cc79a98aab0d78895a69b24b9)
(br 87
(k 5 10 0x27cc712eab26a4b91e62beca324a63a2ea525e569ab0935c7194a849af07)
(br 86
(k 6 18 0x2262247a3e4892e4fafc46922d308f34d1b92c6471a3677a6c8f91f4649f24da717091225564b93e34d1b8c85f25d1b3bd370f0ca4d9c69ac4c11e32c957f091a677c1c5fa1269b24a5)
(k 7 19 0x9d07b499724e88d71a7c354c946c9aa365cc4c9b38d7ea31aa2e49d38d4625d3d494e34f9ae64b4c47a265c98ea5125314ef4f93a529926bc240ca4691e7b34daa48e368c93e4e87b46e26649232449346c2a68b3dafc9d8888b34c975186b93e85177424c9919ecd36388f26cc75294d4ed2326cd74449f0ef88a248c9365ca94c971aac5f9ae719a65299307)))))))
(br 113
(br 97
(k 6 17 0x1af0f03d599724e9271b10f579731926c22d0d35d671715e6ba7c234d747c548aa324f9724d9f659aac356468ac4c5f936899f649d1e6bc2cc71f66bb9c469ce5796707)
(br 125
(k 7 18 0x44c3c35512869194897273a7c6aa6d171729d0e76a9930b0854593e4d8d585a2e4ec445f90aa6a8c4893e559a622cd52351148d0b2ac9f39d12ad24aa510b449364891e42d46699aeaf13e27cd71ee7e52947030bf294af398d527456c34379a6c99395625ee781a16b3)
(br 89
(k 7 17 0x12ba099291b9c9294b191931b22e77972489364651f1524635491c9636569a610e77c9d15025649226aa3d2324d198bafc3bd1b6493a5cc4492a4f0b116ab19214647a229192677b262f0d1921168c97335455ce325de85a1b0335c8b88b93ad33791540d928893b26cb945d1113e57a2277c95464955b07)
(br 129
(k 5 15 0x29a46a329f1a68ca6d1339d354348c93a83a2e88a8d0b172d519288a1e85a0eef2b4739deab)
(br 131
(k 6 16 0x69cfc6992317444ef12f639a622ed3519df2535411f1573a369198e4993e5c8ef4949b31d464e8e723d4a85a22af24aad)
(br 86
(k 6 15 0x9b28c47936d32ad13227112fc4fcc99292647a36489238b93e4da223262651c348b93e899565194b0b)
(br 85
(k 6 14 0x11526a4ea26919267788d34cef4ac8b2751957936d51353291a8c9924f9367793a89c4477a8c8891187a2673a324da9492a4f0b)
(k 7 17 0x9d10f6aabc43c7b6a93623c938d8d54e9727795e9f15e2bcd74fa2e4ec445fc4c13b92936858d91b26c8323519889de4e9cec913e4da268895e2fd133bc9b2bcbe738b39a6bf17eb927cf6a312726d116a93a454bf3bc8d3553e53492a3715445470d10639d1e22cb93bcc92bd461cec789a944d93e519235794b0b))))))))
(br 125
(br 105
(k 6 18 0x499412348f24e9a92b551b4350b35c4ea16b9122b5a4a8d936ad2371308da13275f9364e992a32370323e8599254d1b4357e5cacc449866ba36af)
(br 87
(k 6 14 0x2cd1f24d192e50f23c59986a30a35f967110892ce4b0b24a8ca1e49a3e479464ea170921255a4a87a9461b14d7)
(br 97
(k 6 12 0x9d26d132e44e92e899568f0d5154d746e1e89c4455a2659c0ce722e88a8c2457e898b344d1e51a066bc2486a266ba230b)
(br 89
(k 7 15 0x10346c81a3719236819165c9354bc5c18916c5046d2724e3262bbdaa9d2071144cc91367794a4d4ad494bf2ba8c88a2e4e903aa88b2acef64c34458d52ad2e8da264e98a869920c2c95137395d470924f0b)
(br 129
(k 4 6 0xc34313e89a1e849ced7)
(br 86
(k 6 18 0x8b25c9b0b9234913be664993e8f8d52352347ce727d124ba3647c9346c4bd274ace748d1b3be4a8f9aa8925e328b88d9aa8f93e8925cc3a8e2246d1122451a5d1945e2614644c950d44e16bf)
(k 7 18 0x8d9cebf1224b972738976ba7c4593e8c91a4793677a3646dae4cc9b3bc8f7393aab1568da2e64c4cb7a3e4988b48c4fa5cc924d0d99a3689a2e23691aac9f25d1345daf1110d4444b93eef2ac86c9d1b0d593c4d1739d7ea317e4953e2fd135588ca22629de559ce4964ebf51c2c23c9f325aea503d9264793689afdaa77a364e91385847afcd746d0d42d3e1164bd2ebf51855a8d0b6494b09)))))))
(br 119
(br 86
(k 6 12 0x236b30a32bc9344636bf1125993345ce791c350f17e5994a889570b256194c985c242ce4a87c1c4250b59a228797303)
(br 95
(k 6 14 0x9da225c88d4649b1ed4657c6ce70af24c9f15ea34450d2acc98dacc2468ba2a4fc6ce759c1d0f24a8b93e889925596673c2c42a5e8ba2a5794663a56859cf09)
(k 7 13 0x9311b929ceab11b4449d63a8c939928d91b1f4c98193a629aeb30ab31d1e18e4b9572346c9f45d46a51725998e31d46529570b07d46cc98193a8591543cd563c1c31cd7819562ad4631c9b27cab324d773a1e28cc585c2483a3646e16878d539d562cca3849aeaf)))
(br 87
(k 6 15 0x25c9d45448cd38ba2ab321ec311949cbf0bcad9193ea304ea1a8a915434d6b330e468798f090ad91a946aaac879364f95652a1286c2cd71759288ca3d0f35e2a4f91530d4652a1707)
(br 86
(k 7 17 0xa326cc90912e63e8bc94434c99192347cbf93accab21245a464691e8f9224d6325c8b323d19698d54dc4c2563248faca328bc95a70f24a4f992a51666a9228ca1e4d95652a1b0b11945c9f92a1707113a18ab60c4dd1d664acab23d2727c8d2e50f44d196994a85a0f03)
(br 131
(k 5 12 0x2949f1154b93e6b9725053a64acc23c9f8a93aa31468793ac3125519724fafd0b)
(k 7 17 0x2cc93a1e86a0627d193144b973354343793547cc54ba1b275998ed51863d93e4349d45c1be464fa071908f45c9797c4d66a30b9b0a2a92a946aa1a8a94a6488791a3e354c94b886a2a52993618b90d354a5898d54e98709127599726a83d972a31fe468f88b1472347e328b98a6393ebf16662936879725289d27cc986a070b23e48a324b9a64d8978794628cbf5ca161223d23cc328d092964aab186d7)))))))))
(br 117
(br 119
(br 88
(k 5 17 0x2fc41d3146d132e6662ce2e5595a4fc344690d2367b092125595b0b16683b550338cf7)
(br 129
(k 5 14 0x51cad24d1f324c1294a3434ab3146498b0941ce3)
(br 125
(k 6 15 0xf79aa1a851724892e9391a9188964ab51b1224ba1a84a1f13314569eea32aa4352e519924358262972b317252a365f89b295092cd4660abc299124d95a5594649a7e8d89786a26d5)
(k 7 16 0xf741d35314838a32b6168d93687883a36794f9921e4a37b9072b4f7314c999afcd50794568e859ee4fcad314d53dd0b7196664aac4451502a91559467b8889228525d1528d3e2365195b25858ab25ebf44c4892e8bcdca359c2427d1744e128d9ee44e6ac112e9197e4ea2a27cbf83917858bf519155285fc95ee14d1b0f2a35586093a62c3cab84966af))))
(br 95
(br 123
(k 5 9 0xf325314ab42cb10ca908a326d092bd2521ee344e6b11)
(br 113
(k 5 9 0x8da5246986879a7272bc518af15e51a365ccbd1f9aa1b11)
(br 125
(br 88
(k 4 10 0x23691922234b987966699364fc34af)
(k 7 15 0x10d12e4da1a4352f2e4aea30ae9993122d21494b99a93546e3e86c448892715cd3519731311346cae629a6b312549ce722e768d9a621a9f2ce121e48b26c2e53e43a3e59986459932588c1c9aa5683a36908ab4892e62a264d4c944e3f0f236909724b9228f956848ab245099293339c9741d1134e1a4bd272349148d2147c9734e2644d2b4848d3251b41d1f87ab45698a51956af))
(br 132
(k 7 18 0x494d352439d230d08d314d3a3c4c649a72125d1130c3252128e3688aac4ee1a92a229f113929114f98ab3156629a648abc1ce95c6cb327cd341d2547c9128e1a88a26ad22644d5a1869dc353e6498a57a230f08d27e1a8995eb122b0b)
(k 7 16 0xb999ac49f324c52364093e69acc61a36409a65c93e2e642a314626e662aa61906a39283c90a93c94b148a3e1729391a8fccd2e42d3e30d8a2163f98a45a427949cd359c3490a5644916939860f70b30c8d5183b4f97289c44204b93150b928e2af2366295e2bcc546cc944e4b0f24aad)))))
(br 123
(k 6 17 0x12541cab1568b8a357a2664b150b0c99a98a6195685acc92966e72c4244f29e93a5ca16608469829f47c9746ca321f17274c342d5e47ca30a3295c657bec9d44d0b55a120f32559856acc9d5859311)
(br 88
(k 6 13 0x26c619ce87936973049f267030b383c5425c434cab34551383a170912e6993e899822ce12fb1ce69abc57a06e3)
(br 129
(k 6 15 0x15d083926fb4fc4425e0f0d10d7393ec32ac13efb619930f166a514662c2486c2c73a1664b0428ce7324a52ad0b59ab48ba2a85956e3)
(br 125
(br 87
(k 6 15 0x9f2cd4b25c9d30cc541c4b9862ba5717296c143ce32968ba1e4d63e4ba3627d3624d2346ce35c93a5bd1730d471124a48ca386a36888a32756662c24ab)
(k 7 17 0x23635a433f27c2767e52cd525e7669c1c28c9330cb939cd34fc5d1304b94648a424994b47c9330cc983936b34fc4433a368992539d4662c244f9a70f2223da945198693a364d99246d072750d484d38b9cec11174fa265c8973248da1b1726ce712e64a3647cc9305ce6993d66ad15a61a1a5298a27e1e64aac5c8244e6b38ba0e18651c5d072ae1ae3))
(br 132
(k 6 16 0x4d52524d1b275ab0f44cc907393e9dd2d139289f45e2a4e9863049b44c5193a89b9cc386a2262acc39d693282ecbd1724d1f21a9726ca344ca53251183ab457c2c28d5e59992ab)
(k 7 20 0xb30a35993a4b9aa4d8b9354974fb9c28d2724d0b27d1b0e74349f2451b22cc551c5cc3598c35cc55111364fc3c3da22a521ac119286a16e31c625690d2c9746c9b738e71cf1730cc51ce718aa2260862a36619825c9ab25879153154aaf22e4d96656485885354ca5cc95ce60a1e88992ad))))))))
(br 119
(br 125
(br 88
(k 6 13 0x11b2b49b244ab45c7bacc2cd2f0d08324d1346dae25d664ec2492a1b0b1aa4da2e60a16e70b93ddae25e5724c84c7cb946ce73dd6635e2687c0c6093a5c97eaf)
(br 87
(k 6 16 0x111223251ae479824dc34939ef1727473c2cab1ee73a8c4ba1a8d93a60c3c7b86b2cd064ed268fa323051f25cf74d93b889564e8b351a1e28e1709093a368b9ceb328d0f56afcc5)
(br 95
(k 7 16 0x24b3310a5691293bdc599364987bc95565cc6c8d8f72151b26c8d2e4e75192f1345c49849a8c9b99a368b9ce64c3448c9745c4968a9f46c9b2e5ef11022a250d399222ad1b3152624d1b4da2f0f24a09387c962228cc53261a73c2c2149746ce7569462b492a14a325d1b88a1709)
(br 92
(k 5 11 0x6ba228ba5c479ae9d15aa30ab2ce6b132950b43cf7)
(br 89
(k 7 18 0x27c91314971ce25e9295a5747c9393a37190c13168e49a371112e4998a8dc5c23cae49956919364ba3e9389f8da2e9d060d8e4a25d3d2c632c94c52ae22f72de25cfa49a3e558c18d93a16e2e6294b1d4ad315ab130e6559252ae3289a9481820a7c977b9cea30834892e739268f956106362449789925888e74e8255298a10662a7ce751c247b956649ce869ab0b)
(k 6 13 0x1cca52b49721a84a74c528d0b0fa4992e89a2e6287b25c3992e9f2ad0f44cc5848932864da1a49aac4948f24cc53992e9f45d138890d8594ad7))))))
(br 95
(br 123
(k 6 13 0x95c248b92525d3e4d95663a13110ad92c3c27e4a87c1ca196662a2e4f94655c2cb906592a2e83956d5)
(br 131
(k 6 15 0x22a4fc6ce716673a366495a8b98a4fc2c0c749c2c7939d1b8ac4c8bc442c64b1ec9b46d025c95a4fa8d0f111454a314e4a8b96263a1eaf24a6298e4992e8c9928b95e5693e86a1f09)
(br 87
(k 5 10 0x4cd174651543cb91aaab10d444ab30c2c2cd0f25d5b0912eb1)
(br 132
(k 5 11 0x24441599ce28cb14651592c6c9dc4cc7236494c74dc4444d4755c3c31ca32ac9f314c943e4b0b)
(k 7 16 0x38c9f4cc649114883d9cce74f9271b071ccce745d464bc649b0b8c6c9b24d464bc54c72e48d992639724da2e46e2b1324e8da2a4fac48d9368a98b0f2368a93e6293664a22599aaab0d558a2a88873c551b518a34551b4461a8b98a46c9745ce72c53e45626649194455a22e58c6d6618b0f26e739ab1b2cd570b)))))
(br 88
(k 7 15 0xfe8d93a4facc25d6655c348c9668aa1e8998e55c2c9589727517436268395e638739666bc9617092161f5294650b26c9d45c9f2b61a59b8c4989187d46cb98cd0566639192b5c64344558f198986bb1c9f8786b9724f9f61646c9345556236a398f192ad0b84c0c8ca4a5c9aaf7)
(br 123
(k 6 10 0x125314a313689b5c848e340e6a4d52eb342c9298e6ba3284a16af063c94af8490b28d352cd26ab2e4558fa8b93a518ab63a06d5)
(br 87
(k 6 14 0x12545c9d2325cc548ca7cd72cf0f11e6a9aeab2668b8314d573a1e55986970b11943cc58598e55892c2d462ce1b091ce8c88f25c6b26d192e62a455194f927889193149746cad27d4a878b38498f07)
(br 86
(k 6 12 0x1671912538d1b599723255681c348896655a070b192b3a329291935cab1271b86a2e57e1e25d032cc9b4651124f17899462cd1328e17091ce6a8c228cd5a0a128ba2652a1707)
(br 131
(k 7 19 0x252c939c912e4934951507d81a366492686c6412e7d8190d4a6365ca6d1727492a2e4ea2b1114181a2e8d9c64e98aa3147739264d9921f52e8d9728b93b13136628fe489268d8c989a2e5ca94479068b9726292e8da226ac2c182e78a92652a36326268b93a23d8a88c244964649972528a5305364e9152750389a224be12649aac7)
(br 85
(k 6 17 0x454c91314a51327c61a192628d8a64936889aa59871c3ca5c6cb385c943991e88a2a21e89c96164450b8198e51c24b9)
(br 132
(k 6 15 0x8ac650d42e068d8972751b8990b8b90b3252546d1744d1eb3182c708ba1b194184d8de49d1d8ea313a81c4446c4147a066bb144d58f0f)
(br 133
(k 6 14 0x126529728dc545cc349d2664ec4cd5444889c689b2418526d722e889727198a504b927d174ba366a91926cd724ca546cc527cb938cc950606b3)
(k 7 15 0x4f51b2368994a6389f2e4d53ec644656671c446a98a0d652c668246ca52e4c538c46ca53e973194458ea3222c912739e4a0d67349ce725d198ba264e8d5818b924ab344c9d45cc56b89b6392346c9f38c73a744da8e8da265cc0cc51338191e8998a49a365c93a88b1d4627e1f0d)))))))))))
(br 123
(br 115
(k 7 15 0x2cc69c0c5c98f131133ecd3718b330cc792a8c60c3c43d459298aa518e69c2c43c8d98e4d9a66792986ab1f69aab4315f685956af1827d9565148711ec746c9b2bc9f30d0f2ae4ab111b48caf23c9b2c52130e4a62890c951b26cc389a165cafc57982648a395e61c95661128b95e49566ad26647a3e4d91a90a168ba7cb1324c35f9a709)
(br 100
(k 7 15 0x9745ca306995a293b1114b0904ba13755f9ae52c4c5f889a1e8fafc9d8d91b25d1734d5a46cad2ac8da2f0f4f8e35298e6094b112851ae5f92e55a2c5fc5c9d09990afb4851b275c6a30fba9c4cc7306224445693ad7232d3294c131e124646b93a60c44378fea331e0735)
(br 89
(br 88
(k 4 10 0x12e4f9a6bf5698660c6424f458cc94b9)
(br 129
(k 4 6 0x1c6465f6898c36294735)
(br 131
(k 5 10 0x30c9f2e4e32946188f425a624cd747d1b44c9f30d7e4655b25)
(br 85
(k 5 14 0xad46d090e3316a64fc44d327422230afc934592e699119293a62c4c8898b0b2e4c3)
(k 7 18 0xe315b2f30c47a463293623d7e6194a48d5a69c944ba2e4e94a57b14b909326c975f98660c4c6994b0b0c49ee4a6293e4d92e25e4ba3f190f25fa3f25315f617e4591e9195efb25e61983353162e25d3a5c831ae24d95ebf518c32749745ca3305253162652a17112866084d5a72f10f234851f24cc39298a88a2e4e89f4649d519253146bc46264849323249a7cc530d118594b09)))))
(br 88
(k 6 11 0x38cab40d1b2bcc10b93e95a30ce346c9b45d7e09b306525c9875d7d95e38cd355c9418319929256aa266194518e6ac960e304d557a0709)
(br 129
(k 6 12 0xd5232639a660a7c9c98263a8c4266a51a950b04494ae344e2269a1263a16ab13e35d8631cd36ac1c848ab38ca39aa16ad)
(br 95
(br 131
(k 6 11 0x35424e7663a169f10909134cb942d1e4aa310f35c8598687c86228da3263946af12684a364fa1e4664aad)
(br 86
(k 6 17 0x3ec2248f7d95e91a131947c9745cd3093926698d344bec8f2bd1b4850f1f7178cc949291e8f92284b544689748d0934c47c963313085444849964b0b1564992257a2e4f946e3)
(br 132
(k 6 13 0x89cd42831f42c937da274904f9e47a44c943ca7a628d72451f42d12518b491a4991e519aefb42cc745d3f11112af)
(k 7 18 0x3ec9135cc54290f3daaca345c5a4f65c92e35c8d8f98e8d9362428fa5cc78ba7c1228f9ecb96bc4c6b956af1213164b0b0a5d366a5792b27c49cf64995ea323d219292e1568d9274788861a7caf31d1f46c3d95f2587911186639ec5591b231472124d1f25caf4d844cd4c74962e4447b28e26225726988f44ca345caf4461719))))
(br 86
(k 5 7 0x11341d172ac4fa6b192c28497d92b5c4694623d232451f55a26e3)
(br 131
(k 6 12 0x274d71864ba364d9826ba7c92a8c4292e4e9474449b3048892ed74f946fb069d164aa513e62a226ac2c928973550f3ec9298b21888d731e1231d4aaf)
(br 85
(k 7 16 0x1af092e44b946316468c93a354af2e4974653e35e27111ae38e320e649972619c6d71c66ba365ca7d192bca388849b5e26fb2322149b1aa7b2bc9746c61a4b192747198e9f88c3c1f67b88a12a51f62228d972d728d13354fb30e4b0b)
(k 7 16 0x971a661b8c57ae447c3c518d343d4b1322661a6ac118a60c2c3a9224e98a4d5ae4d86198e9b2757205c90afb4bb0caf26cc112e5cb5d3e898c138cc7275463ec9a98ad745d1331d4a1f72585c4426d0b4f95e8fa328ba262358e494c512525da68f93a9f44daf09))))))))))
(br 125
(br 89
(br 88
(k 7 14 0xe6ad30d1338c7393a13b072fd132acb990d548f92624b27739218b8c14861a558d3898d347cc130c9f38d1739e0e85c64484ae499a68fa368691f24cc32ba9746e3227ee7558e724d1b2ad3a466264949d30e17090e713e48a425c9a68fa36e38c86ab9e128995703)
(br 129
(k 7 22 0x8392949d2b4e907459178f92e91926d546c2449f294d383a6c51dc6a31a6ad3051332441c912753e60c4438c9797883324972449095a4fa4e479264e9aa8d982e334e0f0d2221aa86a225ca5e0e73a26c32ce699465299273c24ab)
(br 87
(k 7 23 0x12746c9f1ce5191e3a93a4f9224db8c9330c971c64b946c1127172e4d31c6868ad9092f47e364d91b5c93a38d47191464e97252e3711314939265c90d2e4c528e32889cf0723e6292688a9469a4a534e738e4f0b23e47d7e4d9ce4e946529a68598b09)
(br 131
(k 6 14 0x25cc910ed338c9f242859268b99246da671c65112428da2e5c8e38ca22a313ea527e8c94a609c6e70acab4c912e64d1e7e8f8573549347c4f91e91936975f9a688c246a90d39ceac3)
(br 86
(k 6 11 0x49419893af92744dce69c640da3e4ba324995711304e30339790927dce46e2e4d8974451b2ace789917699830d2128c926559ce8b893c94d3899c68894b0b)
(br 132
(k 6 17 0x24e40a5d2922d234949b4ac932ac2b9264ba3c2ba8d0b1ab1324a89a46909468f9571114730e4a485133263e496164e9568694ae7)
(k 7 17 0x7b271aa1a68991661afc932e6368f3048f891b564e9092624b2773815d3e4997273c95218b8970951b274c1868e78989744d1b62c643394b5fa431112148c9f73923315278b92e15e265c9a660871c9c3564e4fb9c928bf6292e59d9b4be431712773a2e60c35138c88b936bf88a8c1472773a22a52364592173aac73a4a5586a93a60d2e4f0b)))))))
(br 88
(br 129
(k 5 9 0x4651338c9f42425ce738d1b7512f3512e89982d50f6ab)
(br 87
(k 5 15 0x8bc1d2527c9d2451b20e919274893ee32fc60a0e8f93e5fc6449583091265764b0b2e4ab24ad3)
(br 131
(k 7 17 0xd32aa4691e60a4648a5c9339d1b09338eaa9d45cb927c8d9aa7393db4a4223d268f9827183d4da2e4e93f191164352e23673afe3248d1b4849347d0f465364e93f0915a459c669926739728b93e486330b)
(br 132
(k 6 16 0x92a46909ec9ea1a46a4a6b88b49a42bf1a6619ce8fa5c305ae5f9aa73a6c48d1f1869726ce75fc64304d724cf63552e86a7c9d15a25d1f3549d3daac45a4660a3e7392e47cc3559364ea1b1324b0b)
(k 7 19 0x69c9d2124cc346c469c648936909868dc3d1727424c9b1e93a9f0d34ba4648a42739868da2e4ec4c1229b25d176b8d74f9aac112739d7e6b98660a2e4e93e35d570b0d54948d4849347cc317d7e25e45afcc34ba363053625c9347d0d8b93a26cb939c8da4a90936569c68f93ad34f85f26ce725cc1276262424da3e61afc86a7ce744e1622ce747cc346c61c2c9d38d5719)))))
(br 129
(k 7 15 0x4348d42491274b925d1b45c4847349b04a526a9f8852b4c141d3e4e94a87a6c6ba0e27cc98c89f466128994ad306b38d1348423d5a6293e9093671c6509275ceab09d5c93534d3e5184bc3c9f45c27e0e8da2e89b163212e8d9369f13ea32ad13889132ace784982c3)
(br 87
(br 131
(k 7 19 0x21c1ae5cafb4b26e169339d1b1c69f44449c5ca59ce24d0b48ce746d172e61a88c9445a4a8da468ba228fb144f9ce8da2e8ca22a31a70f15a8791e6293673a364ba2e12287c9c9746d1f45ce78c8a388afc2fc9346c899392e25d0b39e3288a1e1268fc9d1142ce7609a6c31824993e8d9864e91943c9f28cc39298b09)
(br 98
(k 2 2 0x2fcc3)
(br 132
(k 6 19 0x9297e6bab4871ce5fc8d0f34c5fa4d1f073c352556a3e9f0e749c8d48c973055a8fc65112ac9d28c92a3e88a94c317e559470b)
(br 133
(k 4 13 0x97c9cd727c932751917e9b45cab34ce724725)
(k 7 20 0x41a4ae322c6bb048f2a26091e9127c35d1b60a4cd318261a5c919ce4997e9b18225d2330cbf93c5c9d040b9d822b6462b53e4989f69a3e34d0d3052e305364ae2e4ec64a2a4a8f98206539a1a46a46c19089fc34c18da324d93b112ac43511609865f9a6a31824b972304ad47d1b8c889183258890d6b89327e2e45da64e9570f1c655893b8d459286b9572528e22a5)))))
(br 86
(br 131
(k 6 16 0x4944997e69a364f9930d1a719034a3691afc9b27ce78cae51738c4d92e64c440cd7e92a8c489364ba3e64a36609c64fc3ca509348d1f5f9824d9c64fa2e64946529cf0b)
(br 133
(k 7 15 0x84926bf45ce32334d24644a3e35cbf2e53e4da2e2fe266a9ce518d727d1339c89294a3558bf26c9f294d571c94479262e48d2ac8f48c912246991e4fa5d195fa2e242939229291e69a2ebf26e2649d1945d116a9cf0d)
(br 113
(k 5 13 0x8929444afc9f28cc113e64946499368788d0d345c766be8d2539cc92ac9f449830d)
(br 134
(k 7 19 0xbf35c459726ac948f48c911ae46c849308b424d52352339d7e4fa2469a5e739ae971166991e97a4648972498bf22cd327cd544c6c4bce75fc64649469b45c5552523d1726daf11156518e74252e4d9a68bc4c27c9345d136bb044f845922bf27d1215d2e1c5926084bafcc134e2612ed744cb94da2f0f)
(k 7 15 0x1948d24d2127ca347cc929435c69295932511e8f9368d94a296ce1d4572249747c9334d7e8b85192e69afe271922e8f95646c9724d17495af1108b2351b27c6a91a4fa24975fa1211f494d54492ebf8c94a35c52c94b94da2e1a71989c3c45d1339daec1)))))
(br 131
(k 7 18 0x136889ce9d18633a7c4b972609a6a31aa4f98264c3c69a9461a46889364fa2e649c65189f929aa7394b0b12b42d0a4b926738674f89fa4264a2f2509b22cb927d272366690926739a68da2f0d27e90c4546bf0ce21a9192249cc33d92e8892669afcc15194b09)
(br 85
(br 133
(k 5 9 0x26640b9c73a7ebf38c92a3288a8c2fc9f4664b0f08992c24a5)
(br 82
(k 2 2 0x44509)
(br 132
(k 6 14 0x4d4911ac5fa3e2448d26daa739168925c436429d0895f92f191124bc4ca31ae4f8f6314d54b93a51c4435a464e93e5f946c9)
(k 7 17 0x794cc719ae4cd1661c94399724f99235cc923cf691c6c9b27420d164b937130d523cb927d2138d139388d9169291ad523ce330d2128c972369b44dcf1907b21499a2c9724ce36b93a51c4435c9f429164ba42719924d93a3551b484aea765c98a9f25d1326e3235435cb94491e851ae44a4417cce9b0f72147c2ab0cc51ae9726b1b276230f))))
(br 132
(k 6 22 0x30cae0b53b4bd2b21c9b47c8d495aabf35c6ba1e7b0d35fa5ce71ae9d11b4492e4993b111ae9fb24889cec117e8798b0b05724d1330d11062d465e975fa8ca5)
(br 133
(k 6 19 0x9d2224d9ce2fd112e4c5929c69f01927b93a42479a65c93e3552649dc68bc3499c457e60a8c6ac3ca513a17262c94e34f92730546c3)
(br 134
(k 7 19 0x43c9d069c9c7198a46c3daa1ed1e6547718a8549a427392e34ce746e322249734ce738e2e245925c887a3cc539d3a88a7c28e9099269a273330d1b0932f92e8dc9ce75f897a5d1b8b93a08527e7e49a2269afdc6a309326c3b936734444ea5daec1)
(k 7 23 0xd5275171273149b4948d6a91e49a425c9315352546c8f3248d14d9a986e33149ac7d212e49726e1e1124b93a62972928d323d0f93a3ed58b9ce9f0b9484c312199c9c2ba4661b9d1b262935f86aa5e2e085234d522cb934e7e49afdc6a303d92e5cafd47132946ab047191e4d986488d74b8671ee366093a11649afcc538c9f13e629c69d5c94d4cd1b38cc1518d78989f45d133254b11)))))))))))
(br 97
(k 5 10 0x166c116225d664da2e2ccd360c1c26d670928c51b1cab)
(br 86
(k 5 13 0x28e459ae5cc346ba631308f27cb922e3228a4f9ab092e4c986c1c86c3ca521b0b304e3)
(br 131
(k 7 15 0x8ba7a6292e5882938d1e48936b323687936a51c64ba1e529629f2269792271a42649368b94a9ea8c7192e32a5cd051728cc929567191364b992519314f89192e51acd0f35d170d13e1af1530486b549f5994b09)
(k 7 16 0x31d13266c52e5172951b27a919229092e4fa2ec13250f42c8da1e23d1b27d0f1473d7198b1508544cc76a9921aa4e992b3459af0d10d25ca345a36ab047a3289d1daa4ea2a699136b94a8598f0908b92290972b371a2a868d731e124351b3050f42616b1))))))))))))
(br 124
(br 90
(br 86
(br 146
(br 96
(k 4 6 0x8f39c7b394e31d64d56144d9e39)
(br 103
(k 6 19 0x55c7f3dd2b4de3693a2e8fc1cef39c2fe26eb0f6428d2a30b5d2cef8d9ee909d651a2e4fc2c859ceab08da2f611c8729953208483aa71b0110e80a0e59c9f2fce78b913404ab59a16fb0d2af)
(k 7 15 0xa927c7bbbc34c2434952918e746dd671a4238d1f8b94677c4ce51de38cb34cc0411dde4a4e389a3e80854df62e5193f0b132809592bd018b8a327e164c50b28ceb899defb0ef5990946d1f48d2742d217d8ef8b9460e6694f8ef899cf07)))
(k 6 17 0x24c9728cff3dc43d9ea92649b3ad0b2bd09126fb2acc113747c9f90a1e19e73952879d6695f98255d5501))
(br 119
(br 125
(k 4 9 0x1826294654942858832bc679570ba6a0325)
(br 89
(k 6 16 0x24e9a8488f26cc111e60d364a7d2743e860a9a7d92c2d13284a9039afcfa4e952cf02ca3cc13ec1ce7404ab)
(k 7 20 0x20c9f08d4cbac929326092e7f9ce468eb3fd0650a8c9abdc5191b13106a911b3ad8a1466093658d364b0b22b0f0a3304e72a422c9975a428f95260a174d2c64acf1fe469424e9364f85d2349d27cb17589a942c54954645dee256c5496162861eaf11a4e846b9dfe8792567952ab1825899e7190b424e3a6c1c2fc9b8da1e549ce7193b01)))
(br 113
(br 128
(k 1 1 0x9d)
(br 127
(k 3 6 0x18a51a72609cf15)
(br 129
(k 3 6 0x14913eb32a4ab41ceb)
(br 123
(k 5 14 0xd326d174ac2149782a128393a9f24b130faa109d41d3ea3256a92567393e50abcab13eb3)
(br 89
(k 6 12 0x165390e729a75a8e4a4ea7ca12aa17e7d92c2c3c9ce4c9468a87d2761650c14a924a525254fc1cab)
(br 131
(k 3 5 0xc52a415e9fa69cf25)
(k 7 18 0x1871f2da1263ec9506bf13a8b8b2e70bf8fa2e29b258a9365793a9f1a633986be9cf1308293ac534e36a111b3ad7e6982fd3e7d92a2673a8c1632541506304d32851b25d092c4609424ba364da126d2349d578b6c5c9b2bc9d4fa2617e4bb149b41417e9f3ec951351c2c509cea914d3164a17ec525ceb34e0a8b93a0bf829a71b5084cc9616212bf39d46495521f4e760bec929ceab)))))))
(br 127
(k 6 19 0x11f39602849134550197afc7da268aa028594d4065ec52ac28a90a4662cc4a12a51f25cb145d134057e4c59f070a3628c5808c57b9564060e5899eaf40c94a6a8ba128aa165350957a06c1)
(br 123
(k 7 25 0x8da0e82a12559d6c3304496260c347e9b25395132860e41d1734d132861e0a34a48b3149b30e9b252851343e161cb252843ec4d52bf186759ca276261a6949168f484609ca829251ee9a7d19e9d13a9b47c9728c69a868f94699314c30bf929864e9324da7c72c4ca18387d39e1255acc1753b010b330e0e808eb25e1e4949926ce5859567399eaf20297a0e608e54150b2ad6669c0c82942879ca899a6b1)
(br 128
(k 4 6 0x2fd0f40ce7394838f29d)
(br 89
(k 7 17 0xc146c9b3950913aaf39c30d7e30d024ec4c23c9945ce5828729f6122762650899519253951385952fb2ac699324da2660a1625ed3236699ca30cd3a69f64a12e4db0ce513ad339cc18284952f47d35530706064f2520a12c2a51a3c98c8440a4ca5c7cc30a98d98682925a69f48294b23ca398a744e9871339e0e10744d0530c7b3ec95f655b3c738e733ca32a5f6146cf25c9b314e7424c18395703)
(br 129
(k 4 8 0xe512f73a1e85a1283b14c1)
(br 87
(k 5 10 0x9289d5098a284c327d468789d314c12fd0f85956fb12524aa13149f7d8c530cd373a1e60c1ccf)
(br 125
(k 7 17 0x990f64da8a49ccf959ca2362e89afc4951fa693a4b9ca8ba26a11453957e2fe2e89a8c2fc4f986c12644cd55ca67c3c679a617f4d929ca87c2c589ce46aa439492a8a234a34849726d0572d357e18b1b3061f0924a51a16ab12722cd326c9748d1f41423c9b34c9933d0ba6cac9f5f89491651d268fa0b25394c52754213e50afcc351a1e0bfa6c96122855307)
(k 7 18 0x1053949946c879ca5092e4d93a23556e728cc10a126d0b48c9739dd68b93e43ce530450a2e62a12879a6811cabe9028d898909165493691b4d1347c9727d173046999e585ca484a93942a48b28cc32651ed3a6c9434c9b1f64a60c14535a682c3c61b160ebf)))))))))))
(br 86
(br 128
(br 95
(br 113
(k 6 14 0x10d25c7b91b3dc912a64e4bc5c599d6a30ca86c2c9f2367b9d7131253564e496364f92e73a16fb3fcab)
(k 7 18 0x7dc6c59c7c86a5c8da3e47922d505664aeb2ce1aef12e679671727c3949747df673c4c7591b3ad0d2449739ca97d8599d6fb39e26a308d95e75c34e527df70f11b44c9f7d94673bfc235d6779f659a1f0b14677966f70eb3ee368591e28e46499ee8f9ca4c93e19f2789a1e739feab1ee77a26879cf07))
(k 0 0 0x0))
(br 115
(br 123
(k 3 4 0x4950938d03)
(br 127
(k 3 3 0x49ce517ec1)
(br 129
(k 3 4 0x33d31424ab)
(br 87
(k 5 12 0x11e1ea4f2543c1531b2461a24654becb3245093be2e2a48f3be0e75afc59a1ecf)
(k 7 18 0x9b3ec9f3ac49e5284cf4a508b5f93e4d8a5afdd633c46e828f5194b250912c51747c9f3bcd70a345e1275a464893e8f9ae8393c3fa129299e919328f93e77a2f275fc3422df651a2e48a3e6ba0e555caa913a5192e28d173bcc1294cf93acc4ea4a7296624c9f47cb3264518f4cf19e51c9d7e52aaca0962779666090a13550ea259c9c9f2c61ae3)))))
(br 123
(k 6 14 0x10b41cbf2cc2aefab495f3d3ac42ceb424e30ab33c5e60cf4e52968ba162ccc183df57f250ab38e2651a128f92e7fa2e4f9ca87a0ed5)
(br 113
(br 129
(k 0 0 0x0)
(br 125
(k 6 21 0x26ca346d0b3fd173ac38ca420d268fa2e20d46869d725034962449aa4591e469cca9237230e6579529125ceb8688b24cb38583f92f272a51f8b93e49c9745caf42ca9518d535dfe3ad1f26556bf)
(k 7 21 0x12f0b44d1721230290a268f9ae7793257d064f2509784c348ba3e479966b90b45caf32cef4c94686aa48ba16898af28cef35e1a54bfc49c22ceb44e1a974851b32c995f886a3449c994961a875793a1970d275137f94a5652545c9d295ae8591744cbf2755224e8da16bf59c8c9990d3fceb2c57eab0579964ea16549ff0d35d2f07)))
(br 119
(br 87
(k 7 18 0x21ebf26c9d17e20e132535c6a8cb48cd5439268f8bf4ca364d9ae1f66ba362e4e9554f86324c9f26cb3275462aa4e9af3587c3486a2e4e93e1cd468794a84c2c8d9668592e28cb325d0b8b9522ccbf1468b0e616a649b2a49d91a1f07)
(br 131
(k 6 11 0x4b96287c8c49546859214249944e2e2653e87afc12792c6c9345c9f28d7e52acc265559293d8b93ecf)
(br 85
(k 6 15 0xcb35c65885424b0a3f258d8972fcd54f93232c8d2649f2ccd74d93b0d08b5fc4c4999e6593a7da8c86c3ca524a869627d91b679d65f9ae8794b0b1964d93a89a16ff)
(br 95
(k 6 13 0x45c9f46c93926919827591b305f658851927418bc9430525938b7c96364948d24d328b93e7f9970d0a3da49f3052945e1b0f21e9389328e266593e8da2e75a4b092428d9468b93e7d99687a130b)
(k 7 21 0x45df6859aeb31af251218ba36556164d8d72ab0942e4a1d68d9326ac952928e8b234d7244a325ca945c51c8cb492e849f66ba528bc3d0b3fe1acb12675a364fa164ca2e1d75542cd79284993e676a95249566cf)))))
(br 95
(br 117
(k 7 21 0x1250c120c3ecca8f234a367a4616323488aac963e4b96625c994fc3444c8f11f43c5322c892c48d869ca90c8d0e4f9f64951f2c446dbcb38d8874cc2492a128788b908b1c963e4f932ab2bc5592527cab86a1f0b12323ca3849324263e4b9552653e55a1643d1b2bcc1244a92adcaff)
(br 127
(k 6 15 0x84a46fb33d1f27c9745c9911351b948799e24d17264cf7da270d1966bc2c72aa487a16868e57dabc33dcaab)
(br 85
(k 4 8 0x11327cb30932649f43ce593bec939970b)
(br 132
(k 7 19 0x91a428f9972946c8d92324d966bc1c1fe4f13242918cb35cf6970652c64a93a651727caa93ec116925ccb22c97abc8d23cd708d9d996937d8cb898fb47e368b87d93d274c8b14fc346b9252bc86c8c9125df621b2725e268b9666aa8c52d268f93e5789327d1f2bcb1304d72aa6b88b304d7234af94c35f70f24b0b)
(br 125
(k 7 19 0x24d1f32c9f25c92b3c729966791b4851f304d51ca919226591bbaa428f9834127cb192c5c2c4d746a6a8b9524a44891e4cb56ab0f1ca60a364592722d268f99e6592e484d74c8e587c4c949224b893867258b897899ae54a8c1cc972a5169388b28e67a4e361ccb4a464ca271b25d6646d824f88d46d470d24287c2caa9ca197258b9252cb2725e1a8588ba169332e1eaf)
(k 6 15 0xc128d1f25d0f1ae49d55304cb35c8b9293219635e83258b93e35d5e4944c93e65c6e1a265132bcb187c1c19d9e4999649d1b578af51a1f0b))))))
(br 129
(k 6 12 0x21e759ccab10b47d172cdaec1132cf2364e93e559134253d28d232acff1233aca54b9324fa267fc3c7fc2d96d5)
(br 127
(k 6 15 0x3eccf87b2c609326590b3accb46a6c65c5c6ba7487a7c33c9923d2387a2e4ec4c67996a310f659d6ab087b2d0baaabca907599f216095284b947da1e43cfb33e1a4d887abe2e8990d85946d5)
(br 87
(k 7 17 0x41cb309ebee52cb33c95a52478d7848cba0c9432c8f3049119e29a365991e931226ba5d1728c9b275f62b28b9824db2c9d87c348692e8d94a152529326f46e4659b541b64a9184fd561e30612554b386c2c46c43c8d0f6591759a16eb)
(br 85
(k 5 10 0x9da1a9724d1b264b1084a9ae52661e51b5c4c90d25c8da42cb2cc997d90f1f6658594646dd6cf)
(br 132
(k 6 12 0x44d172cceb494a520e28cc127c992c51b13e4c92658b5df6758972366a94a9f2c51712e8db061e2944bb5d1727cb328e16cb)
(br 117
(k 5 13 0x305252a4d5054a426093e9325d9e9184f90d4b94afb45c9b87962cb2cd0b)
(br 133
(k 6 11 0x10f19f5545c9d28c879465299f2119f251334b9268ba2651b543961e8da2ea91f667acc679324eaa2939666aa470d)
(br 134
(k 7 16 0x24c21e9aa627335df610f60a3ea1ccd2ecb19e918cb44c9147e1e8d86546a6c20c9b659169907da5d9689a4b170c12c525264972749b7da7c245f689b544b99e1561e8daa420e6a9fd9eb4a4e6bacc659369193a6a99ea3)
(k 7 14 0x11341c22e52a365283887a2e51ca52e4fb2c9d09945c9f65b3c4f8aaa7d2632cb18b88d98258a4e52a4e26395134d9472512f47ca5949322948b98a2e899464a5254849f29487a429194a9745c9b44e0ed50cf838d7918e50cf72cc61e8d8932652543e2ea908da7c45cd5245139293ab4b3df6b3)))))))))))))))
(br 119
(br 103
(k 7 18 0x434e708335d1b39c6bc4d172749f86ac446c9f24c9726c25c9b9b9ce50c357ea31166b93a6aaa4868a12a4fb5f90d608bf51c2c5f85fcdce72a61b071ae4e90d2a57eab23628d173fe1a73c04a581c4598d9466ba84ab9b9ce4050d44df6b313745d7ef7)
(br 115
(k 7 19 0x22c9f3fc8d9364fa8d0711a83b14c10a360b5c628839fe4bb14bf264b126c9d27dc63054687907809ae54abc274a52fcaf628c517f0d92aac304996293a4260e49e263054641cb15092f41e02529526b956b3)
(br 95
(br 88
(k 6 14 0x25ceb32d1b12e75c550945ca127c75932a3c4c20cfb46942af246559264b9524da2a8b93f0f1968d9f675c2c87a2e4b89745cca7fa164f95f07)
(br 128
(k 7 17 0x46d6986acc5f64e7ba849b0af3fc9326e368ba2a4fa648692e24b232bcff24e367b9361aa49942998b8eb4f9272cd1b2451725caf26df6a31321bc9f3ed467b9feab04893eab6ac3c11b173fd6f8d9f687c2c6a93687c1c469367f9662648d26d4650a1ea9)
(br 131
(k 6 10 0xa12562853ec52366293e265367fa170d18a46e1a84895b158125c998b848c34973150b3dd42af15f0f21e579fea9)
(br 123
(k 5 8 0x42c9745c9f43c858ea95851c5d0b4fa1e50b14a9)
(br 85
(k 6 11 0x3549926d1327ceb11aa312651bec4592289a1275a2a4d93f0f236879364f8c575a26849667dc2c48a1e7f9f6a9)
(br 84
(k 3 6 0x1069926cfb44d0f)
(br 87
(k 6 10 0x304931324bc5c9b3ac86a2eff09125dfe1968da130d3162ea11164ad3246e2e519fe84c2c758eb425324dc3c62946fb)
(br 133
(k 5 14 0x489364992e8da268ba8c4c9aaa11fe46d8a50a7cfb24b0932d0f)
(k 7 15 0x832461ac13551304893f0d6093249a2717048e8eaac94e38688da464892f417f9361c70d3147193e998b89292e41b16121094593675d1e26a322a4892e5989186a124ac91424972662e4f886c94d53fc9746d1789a844f922909268d88db049924d138b86ac351b45d135082464f0d25d1b1231326c4992f1728546fb123659d68ba2b0f)))))))))
(br 128
(k 3 6 0x146af354b329507)
(br 89
(k 7 19 0x4349b38cd513d2751f6a92746c9124c75a5cb49269d26e1a2249d25d0d46c4c8f64db0626fb0913294657a84509f675c2c46c4e9264b93650c35f671c2450b5c3ec50b2cd786ac44792e6b9465295ea91064c94a7190d65962ab18a354a52a4b148d43071565194af7)
(br 88
(k 6 14 0x27b2344d0f4241fe8d57a2626d1b3eca141d0b1324d93e50aac999d67da3e6ba1257a2e55c3c559fee365c34f7)
(br 131
(k 5 12 0x2950f2464e93e51a1221a469227fd2ca538c4351a4352e859324dc8d0f65abca9)
(br 85
(k 6 14 0x13d434d714b25424fb22a8d9464ea1a565433548d9c6579fe4ecdd3e1c66ac8cff8992532df63ed0d3fdd615ecb3ad0b454a544e1e434fb4951b2649d42d133ad0f296124ac9f43cd7425eec5)
(k 7 17 0x2464c9d6879fe1969743d098aa267b88b93a65c350b102629173dc9d6bc8ce3519aac12124359622b3d0ff65a370d1829b2729721aa1274284c6a3918c52951510d20d3ecb8789f6b84e947230cb8ac3cbea9616424970ff9ec5d0f2750b0a3629824d9fe4ea170d7d847a1623d1651b149f38cd77b87f95d52af)))))))))
(br 113
(br 101
(br 129
(k 4 8 0x18aff41ceb354a92c505)
(br 88
(k 6 13 0x2348b26d213acd32644595e2a5178fa4249942bf23e4c9368da430727d1323e69aac51e3e0ee0e75847927097f93641e2e2bd073fcbf4f8bf8990726cff54923859570d)
(br 85
(k 5 16 0x27a4691f154250d21294c84bf2644ca6d0b2a55f1f09955ca957bfcd3)
(br 127
(k 5 11 0x858a58a93660abcbf44c27d5e89a170d21a5298aa31830717ea9)
(k 7 18 0x11b3546a9232124792b829226aa84992122360a75a7c4fa6cc18fabc4952b4a4c123c82a34993555ea512e8a9d66095ea306d424c12355e2fc9b4fa262fd470b1152e9326a84ad292352591a0a8d9324d93e85c7cd357917315470d11b4850928c82a7c919a685a5c9b2644f9424cc34c1578a10ea9930587071864d8d345d1346c8b9a70d5f826586af44e0e52946a9)))))
(br 97
(br 128
(k 6 15 0x2bc9b3ec7b9267d94d3de36a108f3eceb57a748da1a4d9d69f21b1524ea693a4d9f70b44c42c9b25c9f2ccfb6aaaca935ce70af23c9345cada7c9726d0b39cd744e0b07)
(br 123
(k 6 13 0x48c991aa4c8c54f9ceaf44c46e0a5f9ae46d66899ce84a84829069297e739aea913927c48c25136a9ceab26a849565f9ce1234d2bce792ac4c1)
(br 88
(k 6 18 0x4cc3ed2e6523ea12ccbf1831b2aaa926c7390750a75133ac999d650abc8d9824d9ae89c2cab1ce9aa4639e66909260e6af8f9214b93325e264e52144e164d89344e2e84909598bf7588f559af05)
(k 7 16 0x48c6c479326292b27c4fa3c99256479327da130b5f9ceb310a4364a6aaa454b5c73b0423d2b3063e73875c34c18d9324e8eb25cb3264c18a9054aceb4f89d27ceb24b05315f646c93a3c99304fb27e1614d271ce9954abc23d0b3ac9727c9957a267d8ab91e7d9324fabce735e4aab14260a1a23cd7939ce485091f673b044092723daaa1264c50e24ca7d5e106af0f67da5d1b2729d26d1335d5307))))
(br 95
(br 128
(k 7 18 0x45d4657a1649a27270439d72f2832328c938da164149923c9ea4448a8d0b24c978b92742c973ae2646c9942d3e739aea124a8d942519ce4951546ce7414eb2861aa90fb284af6aa2a75bfc57a3624c9727e0a739aef7146858899ef2727cb3285aa7f9ceab)
(br 123
(k 6 13 0x93264c51270512f1739c8293245d271f63675a126ba841cc97829feaf24aa912535e0ab30a69b64a7faac1b64ab1)
(br 127
(k 6 13 0x9ab5513424e735c86a2e8a89148493122a127e16899cea309934ca139e128a915434fb85abca193289a5eb12a4ab)
(br 88
(k 6 15 0x2a44f9428ba16a29ae8f0e6939d64992e828c13ad23424938d88f264d747e2e5093e25e2646c9f3ae1611b2746ceb699570d)
(br 85
(k 5 12 0x1272cc47cfb22c9f28d052cceb62882c350b549cf25)
(br 115
(k 5 8 0x314a11071524a8d91b8aa3c86a8c9f4248ba26c1)
(br 84
(k 4 5 0x494a128c20cd74c9470d)
(br 125
(k 7 14 0x12b27c91484934149724f1b1226993239a3e4fa0a4bc5c869d610e6292e4791a91a3f276a9326ba8493a524589f4692f236424b9d660884c9d3249c9f414978b89135d093ad424850985a8c439267592e5192725ca3859a6af)
(br 133
(k 6 13 0x12b2450524c9735d1b18b0927c6b90d9392e3062a69abd1310d3164e4ba264f9d6849aea106aa0a7d9290525ceb3061a454974fa26a3)
(k 7 14 0x12b2442c92290c5d1f25ceb27cd712b245218d8878f92e6b9a6af44c958874895e9186a8b32b236918b93b48d178f92e21a8a8f31b2653e22b2725e2675834e8e579d68f849aea103553e75cde3618a9f25c48a862e22e69c6ceb869252849f6b8a3a0a9345c9746c84a2e4ba84eb8995ea3))))))))))
(br 128
(k 0 0 0x0)
(br 96
(k 7 16 0x23d1b424ff2267fa36a31367fc5435d3619921e0e8d3fceb57a132315e27aaf46e4a4e9fe25cff6abec46a364c9ae7d9d612692b5c913ad1b274469264ba366a93afb51c346990d454eb5192357c2c1aea32bc994251f9e9fe2428a91f3d3dd8ae7136519d70313d7392e8593a4da36518af28daa8a9ae34ca33ecc53561a759eeb3246758329cd36095434b9668ba168993ab1)
(br 89
(k 6 13 0x12746c8dc143ec244fa748d93e73c5c8d93652c2c4ba128dc5447d214f9ce8b91b4262a85c0c1e5053ac347dbacab0f24ba365193a4f956f7)
(br 85
(k 6 15 0x12542c6b9364f885a1a9193650b54d78f9f623dd6af2da929425286a99ca5828a323c9b25e2675bdc51c0c9eb9cff)
(k 7 21 0x2950941482b5cd520a484a149ce25291e84a4649c1c95c7c83a74849aa4794d9094a918a18f93b1b26c8dc544691650a4e8da464e9268f93652bec469168da1a978d74260a4da2a6a942a320a7da365190548daa4dbac27e0a41e4648e4220e5291ed54b9466b93673bdc7da46909267592e4d9ce8a9eeff040c8ca16a91e909ae499254252347ca17d93624e8d519d67f8ff35e2a28d3e35d4b0b))))))))
(br 115
(br 127
(k 6 12 0xd729484a4e559d646c4fa8c7db5cf72adca62afc62a12c111e2368094254beca35f915609ee55abcd3)
(br 96
(br 89
(k 7 16 0x4162621e3e4c93e84cf49d24e499328bb0c8ab4c69a0a5f98684c1c4fa8c3150545d0934e7a4e9462753e75c0c41c61a5d179e93a4f92545cc389a1251bec18a4bcf49d28cb189a12619a6f71ca41d152e9eeaf)
(k 7 18 0x1054549d13e48a0e19f3d82bec929d6919224f8236528d93efb5884c99e46a0e58cf60abf43cc5083c5d230b7a2e7383c849f25c5fa650928ccf7d828e5e8d93e8499efb3ad1aaf18a8fbdc11782d0d4941cc56bc0c104991dcfa4e87d2750341d0f58b0c11e4e9628aa0f3d82a1ed3))
(br 95
(br 123
(k 4 9 0x10145c9f30d4284cf4b12271b)
(br 128
(k 5 10 0x22a414eb39472aa67aa31324f828e4e919264fcc5429ec9507)
(br 87
(k 6 11 0x46902509ae751d68d9326b9668f12255a8c92b943ecd72cd1e51a2a559cb051aec510d49854c6d86598e5286122cd4707)
(k 7 15 0x10d284d7142599ae8b22628f1b86a2e30d271871b265178a93e09f8dac5f66ba3c489ca22b3d434918290d8ba8c67a0a434eb4c87da5648c3636a90a3868c52a48d39636ab1ae46c9945cd727d1e4f427ce59ec150d50c24414e527e366b8235caa307b28d172c57d396364f9cd42414a392298c35526296707))))
(br 123
(k 4 9 0x274234e549501559254056657b14b1)
(br 89
(k 6 15 0x2bc45c8b27d1362a3ca3146cf1323ed9f2f0995794a519530720f09122ab13e8b9ca51a121f6cf4265e55c0c83903679d6b125e8393e81956d3)
(k 7 17 0xa129505404e512e45b5cfb3ac9912e4e93f0d43d0321e90a0a45a067291a4e94b1b0918d9ae7285093680c342749940d8b1b55b0c679494260a529ca20afb40c7d99e4353392a06c3295aeb111e5194a549ca6b8d76287288b30d8a86beca528d0f83a1220e559f675b1602af21248a424da264b9328b9528a95672942808a192a06d3))))))
(br 123
(br 89
(k 7 23 0x13e7298247b14d725c30d8a30d213953a41d2f46d3f0545c829ca415ae8bc2ceb0fe504629d73d5fc4c83a2e759caa10d74fa8ca51824b95e5189d42d052958b091868294aa911f41d1744d0b6194b0327aab13a4960a55ac4284ab9ba1681854a427296257947072ad0382b3c5197e578c34e8813949d509ae8999e30c4793a57c1552528c58193d55c042752183a2e8089d54a128194a559d6d3)
(br 95
(br 128
(k 6 13 0x13e4b9264c986829ca75cf475932a68d344ceb46a8c6ba0e89a1e4b9424d91f25cd326e0aa92365363e4999e89a1e6b93e2358a519feab11e18647d358a549428ba0e3ace5519aeaf)
(k 7 17 0x13d3ac46c2d1720f0911a85a264fb4d0f3948da467292e8b93225c9945d42699aa395d6a322e4ba1e4950f3960aa9054a133d899aeab2266b9a66aa2e4253e75b0418269d364a7591330ceb72ac48591351956589d654bfc4788da12c33960e6b98241e16395527f9d6af))
(k 7 17 0x30ca325c9b2bd4140cc119eff1862ae7b2314692a845796267947072630f21681a9492c046998623e4a55a063054630e1e4f54a57a030514626e4da1e80c7d0b35d5e13b01236919d684b54a345d0b3958635c6192e4d89d28daa4c9ca52c0428d8675c4c89c2c6a94a75c2461a166bc3cff559133fce530e06c5)))
(br 96
(br 127
(br 129
(k 3 4 0x3152334cd5)
(br 87
(k 5 14 0x489325198b0d3951721b1527c65a2a84c2c49c974561b0f294d51f6cf)
(k 7 16 0x43cd744c9927ceb35445d0b355f64e93552b146ba664c936898d78b93a6784d983468fa8f9332f45ccf1326b8d389a3e33e2a34e2e4fafc9d58c344554a34d46253153ad1f26d0b5f8a36790f7db2c2aa759aa8d86848afc9b25c9f2756252c242349945cc584a16489174f9364e99e26c9f33c8599e4cafc9d589ca6a89128d9707)))
(br 89
(br 129
(k 4 11 0x35d07082c7d136ba0e6a8e57d9473d314eb)
(br 125
(k 7 17 0x23e75cf49b20a8fa424c962414c54e893264b14857f1704f9264b93258987279e91b4e9a70727a75c4c6593e1ee26a3106759aa17e49963270f2a4a4a4996265c6d3e3ad363ad3a24e8390675a2e6f26c9d519a689c345f93e49a3e4b93213ebf2754662a26909cb0b0559392e859d689a0a21b2724e3ea5ca32c49d34e0f09179828499333d28cba10648b0ceb25c9942c9b2fe1aaf)
(k 7 21 0x5f9961a72b2bd1f8b9864ec35132a645c8730d0524c998693a51b5c6aa0a0d347c9793a0a61b5ceb1173ada64949b35d7e48926619454b96265a2a9f2744c9364ea0a619d665c4ca3a8cd586c2c42c9b5f93ac50d72be7a48cb2a1c9330c918aa69c9c69c6c6ba649b27c8d93684a744e9a6a38690d4258a4f49d4250d26dab0720e44d075fa1635ceb829aae5)))
(br 95
(br 117
(k 6 14 0x75245210a3c9d0932e1a90a7ce544c5acfb49c87c6c8f24467c4cb591e8dc7c9f869cab11caa59f62132343abc21aaf2c4d3a399e4fa1f0b)
(br 125
(k 7 18 0x132459972321265a8e9347c970f657a46909328fc6c49a3e84a0a4ba6c589ae9f12725c9f47ccb9ec5c40a0a8b9970b10558c4cd31630f246698b24892e34e4e8d9326592732d1734c9125cb141d3e12f94a4e479234946d0727caf87891212229a6b1898a32c6170d20acf1ca45c8d48e3649a2685936d5)
(k 7 15 0x8b0f68b9ca67a4b0534d1f24a1973d82a126ac1d0f11720c9149d1b6993e4a48299e32b4e1e34e2643d5e6a90920d2748cd345d0525c910cb4f9224995e6bc1cd551c34264cf49d1b27c26c9147c97415ae8dabe1a6a8a392234d254992f0d3550944caf51a1f0b09345d2325d218993ec5)))
(br 106
(k 3 5 0x11b26d0b21e8dc7ca3)
(br 129
(k 6 14 0x3ed2111582a7d1333c47936cb524a193e898aba2ed710246a369f659d6a504dbedae67a8c48c7d24d21265171f6cb58a92c30cf82a92d3146a49d669c2c3ec5a60ab134daf090d75193a919cb07)
(br 87
(k 7 14 0x11a4f4e6cb02367b174993e27d964f59efb03ed212c49f245973d8bbac8a9623688aa2e712954946c3c24c9f46cb13694675895a0e8fa2ed7524eb46c2c2573326c83659ae2962bbac9935d159192310b4cdae933ac6b92e85c5c279224da16a37d8fb24d053ad074561f0d0932468db2df6315d64162e8a90545e1e28e1652c245be1a7293225c82c34a38ba2a4350985a1ec3)
(br 131
(k 7 15 0xd74f4e513e266972c51b44d96a50de8993e24c9d27c9925c9b6b99ea32930f13333e7ad31339eb0c62849a464b98a67b5e4e8d89733cd73ed3e46d363153a0fa9b216415369311f1d93a82a5c9f45c1270f45d0530dae4fb2d630d1ae9288d274c3034d864dd548d45c8f25c9127dae4eac61b09)
(br 132
(k 5 13 0x8293a4b84145c7727626d742c2351f48c972449d12e8799669c151545c86a2a9f6bac4a5)
(br 133
(k 5 8 0x415492daa518aa329269c3c4f88d2749f4144f9f6cb58c34eb)
(k 7 15 0xcf3146198a51a4249a3e414e5524c54b872c14d34851f4c8c54e93d67b5c2358a69c3c658a32c49ea2629642932269726c9f18a9d242d36b9498793d43dd635d9efb13330cfb0d3ada667d9dc9b6b8d725d1b27e2e3153a30e2a43d253ed152aa8aa7c8789b128fa4148d275268f9330c33293a254b83e927138a90f48d1f275158b89b4fb5d630d))))))))))
(br 127
(br 88
(k 7 14 0x46e430743ceb5f94ae5133839960a9478bf35d264f99e4db2e1e09f33eae8fc5cfb75c3420c9f4792950cfb49a0e8f9365289927ce542d7f091ca6795519e698d346c5cfb26d0742d9652952af1093ed1342d96ab19703)
(br 129
(k 2 3 0x9942513)
(br 87
(br 103
(k 3 4 0x156839ab0d)
(br 131
(k 5 15 0x2fcc524c4f5971f25d1b2649b0d59ec5c9d27ca30d5659a64f93b0d0bf8693a72aa501)
(k 7 21 0xa342446d1765a16c517e919225292e4fa36354fb3962e4e83ad235097ecb46ce58aa1642d571f126459221dd9d3ed2f47c87355090fb3144e48c173ed1a6aa85961aa499d53232d36584d52fda64e8849327db2d3e28e8d3149927cd327546859570d09946cd33550b2ad7f0122e4c9367d88d2acd5868fb5f9caa9)))
(k 7 17 0x8aa1a52946cb11b47daa2651f8690f46e2e3ae2a24d1b838e525cd545d07898eb859ae6287349c9922e91a266ab14d7454cb3ac34ceb33e4e8a9ae89c34759278da0e67a2e8aa266bc0486a268a99e75c2d463ed1728d152451f26cd342c8a9372f41c679f6759ae87b955224497264e53150b11b455176290d32d4285a8e12314cb35d56bf))))
(br 95
(br 128
(br 117
(k 7 19 0x992249132a0a72a2b2508d30d7537a3e599ca28cb3394c382c6d1316672a6c3c9324bc8b395134548f25cb351b144092522cfb8691a699ca5492e1531b47c9724b154788d33d1f34d32598d32653e4be26a125f0f26e1428f314a327e4aab12f828c34788d4bd4669a1eaf1a651886a84a947a46525228f92e49556435665ad362653e8992557a1f0b)
(br 131
(k 5 11 0x2364e116e5699aea11ae4d95e45ce548c9b44cc327acf82aa4414e5a6c3cc5)
(br 85
(k 4 7 0x93a1e5490b5199efb1cad7)
(br 84
(k 5 9 0x478599fd464d9a667bec142a2c961a34d2347c9b14661c16370b1054c9cb0f)
(k 7 19 0x23672849d2330e7a62c5c2362e9347c97126698d322c8d264c524d2330e370d03891a7f34e4e4bc4cd75088694123c993f9264bc9c7298a4cc5c9b25e72a364dc4cd7518a167bec54cd386a2a829af0f166394ae8f92e6b98a3ed1f25ce5314d726d1587abc284c525d13154cf34cd786886a468f817c364ea1316368784cc351b43d5f0b)))))
(br 117
(br 87
(k 6 15 0xa3484972468d9664ca8492a464792e8f9a672936a921b0509734c8dc7e1ab111b26e1a62c3c8d93251a0a72aac23e82c961a87c2c8694662a0afb)
(br 85
(k 5 11 0x13e8293659a1689c34c5394fb11f42d053eeaa4c98a3154725)
(br 89
(k 4 6 0x15289c6c6993e89a64a3099a393f0b)
(br 133
(k 4 8 0x122a12c458a7c47c9b414b1c6ccf86aa50f)
(br 132
(k 5 12 0x46c9727c87987053944392e434e5414fb25cb14793225c65c8e26264b14fa8427e5ea3)
(k 7 18 0xf49119491b2c909cb052424b99713131494d35191e91a3e909314cc6c7d92e9b0ca11e729964a82c54234d327e3623d232452125c48a7d15829cab114658a5648861a3c8d2c63e4c92e7284891e95916469630d48c97264e54560a1a68f264b14f8fb1f658a3c9947c9732d1589a848991e8692e395131332347c9750b1431a39c6c97869ca8a823c9b86a65520cb8dc34e52a54246d8b0f))))))
(br 88
(br 85
(k 4 7 0x19efb43cd72cc33df66bc34e5)
(br 132
(k 6 20 0x1ed173ecd723c49df68ac14235064891e245f689a3e4ba368b93e50a2b0d050a4c8735caf22d272348f48c9147c9b25d1744c9f86c3c7d9870b)
(br 125
(k 7 15 0x125396370509923c9334e370d0e54351f25d1e43533171ca6992e9f1ae3950d47c4c4f9a68389f82a42cb186659164891e8b93e4b9ae54a2672c3c90a1f0b2528692e8d92746c91484a947c978b99625c9b34ce587a16af)
(k 7 18 0x12511e4c869cac9124e361862445592c6d21116931af1f25ca18293d35dca19634ea30d484e535e2e4f88d23672a2e659530589c1c105839a74d8692e72a9e4353213305395368ba2a4f90d89c3c478cb35e1a728d71ae8bc14e587abc928ca4fcd31a71b236479326bc549f2be1b0b))))
(br 87
(k 7 13 0x869d4699ae236cb35c998ba846590d8d936a91aea310d699af0f043b4d0935d421324dc355287c2cc5142ab0d746c9b42cb35187f47c9734c9935c84c2c729af0f1ca3992e629326bc154223c9926cd743d5223672aa49b314a335d56fb)
(br 131
(br 132
(k 6 14 0x72a364ba46fb21a44a528fa424ba4661acc72a9a869221cac5435268f8d7204874ba36314e58b89935d3e89a84d523e8d9862e93e629ca899af0f)
(br 84
(k 6 11 0x4945164e26e6f2371f26d13928cb50c14679ae7d94728c44a46370d0d38d91b484cb25c9b28e0a89c2c2e9330f)
(br 133
(k 4 10 0xc535c8698a4ac9f25cd73151393996a118aa3)
(k 7 17 0x479324f8939ae4da0a737d92746d23297171169330d66c524a4ad2306bcf64ae53149728e4e18a4cd363624e4b9aefb33cd51469982a2e25cc524ccf264d74f8394d75a4c593cf626a10b7a968f9324fd3542cb09f25d1f33dca4c98a6b95594a0b0f091354fe679a66b89191651d264791a8b9321cd1f3ed966793ea124ac534e3634c870e68b0877da3c8d27c9748d1f33d053161f0d))))
(br 85
(k 5 10 0x2050f04fc2d133964e658cb8799efb22685966d7)
(br 132
(k 6 15 0x11707d50a3f2513e8984f49b39a1a919264b92f6aa0aa36288b28ccb48cb32649f25cd31464c9970d35d42fb04fc34e57da0a6bc3c6a8a343d1a618fb3569b0b)
(br 84
(k 6 11 0x265252364b996415ca1a648c6e1afb1226193293a36519367d9252849726d1328d1582c2c699ae46c9b35d1f45d15415330f)
(br 133
(k 5 11 0x3151535c6586aa2a8dc35a66b98a122d325d13314d77da8423665a2a59a454262a8c35e9b0f)
(k 7 18 0x314cf34d464ca428f96682cf462a2f2f099629ca3548f27cc327a9148cb325d1f13d9392f1308d8d92e6a966629ae4cc1439b2ccf508a3c1490a27270ae244cb2cd424cc5cd751bec6b93e629f61cafb35e9b0f0b7d1cd30a1264fe0ab47245464ba266b9a7277d927454cb0cb25cfe498c3628cb22c9f49cc34c99efb4161f0d))))))))))
(br 128
(k 7 18 0x28c9b4551343ca513283892b5c6bc3c8693a8995251a0675c2cd355b0c839ca93a0625c9942df607d8d92735e7b0707a5096126c9f3e9ae284c30fb2735e1b0b216ab22f030a186a0685bed9e629d6b311e264a311b25d42759ca62a1efb34d863ed9e529aa1d6699aac329459b3e162655228d15294b343cd36b8cf35cc52960eaf)
(br 88
(br 129
(k 5 11 0x8fa16cf0ab3ad354f4d3679ca84bec4794a6990a8ab5d07)
(br 89
(k 7 15 0xd312144c90a3e4ddf490d1c9f6784e922d34151f35dcb070d33eb2c9ea94509a6264c325e4e20acf46d1519e4ea7e1689c345499651c87495216793d2762e4d94a8995628469a7c9b2ad1349e1a72bec8594a7da3641d0b61c24eb)
(br 85
(k 6 16 0x23c87a2647d131a650c3e1acb04591b5948d0b24d13509ae4d93a46ca926c9d829cafb23643d1f26d1527a89c150b65c24eb)
(br 132
(k 6 14 0x25e9f23d2324ceb24623d431f143174549b44c5793f05294929ae4ba2e8d93a698eb34e0a35e2a859ca23cd72749115e9345c9726e0ec3)
(br 125
(k 7 19 0x43d96af23c911172315e933ac9708f48c9350c6c5788f24d426ba649b19630d4f879d6256a192c5c49d236195e8b867a4e75b0caf48e366ba744f4cf25d424d93a9f11e759264ba2e4e9371324f0b24a4693e57a2e9192e9091b3ad234849334c9ca428fa171735d9632c4591a8fa164bb3caf45cd7508cb25d0b34cd726e265489f44cd752c14e5)
(br 101
(k 7 16 0x13730d1b34d2126ccf194d7839d64fc143e90554a2e489268f93e48c9124cd38d90547ca92464c93648abc9f34dd635cd389c3426d1f2a59e6ba2a3ad3326d5e24caf69a2e5549b4f8cf48d2134d1f1a66babc47a7c579d69b45d152a60a52c3c46d9e499a68b9ae0e650abca3c6e1a11e4ca36489370d4162a41ccf23ca54fa265361f0b)
(k 6 18 0xaf43c9190647a564e8a987a4e8fa2e90a265093267825e7b274849933d1782886932d3454a192b0ca5)))))))
(br 89
(br 129
(k 7 16 0xd765c144c89746c9909d62932c383bec6bc4c354d783a2e4151561a8427d96a30f641d8682aa4535970b1176ba0a35d3e85b4c729221524598643d1c992268b987297da2a2a48b4849f11322c934e5aa45e36fb82a166b946cf196ab1f6eb)
(br 107
(k 5 10 0x32c9d2ac274cb82c1c83a4f1313b091056793ea30fa55a944ec34195ca51a0e8293e55a1ad3)
(br 131
(br 132
(k 5 10 0x15e9d264a124c9b10d3555e0b27d4ba2e51a26cb34ca5)
(br 97
(k 6 13 0x9955c629266a99f2718a3149942e0b1b236908d524d1b485f662a749b07942ca98dc5c6a99e217058da842631f25caf24c39b3e4e1e4a1314cb8d9324d91b8ba7d13)
(k 7 21 0x2367d27a0fb1b4acaf4a50b54c94fb48446d21829ca931213960b1f1f63e9ca9909d8d93d6ae4249882abe3e9b1a650a8c4ea431709993a8e41c346aa0a1ca85a2e7f245423ed32519369f20a24e7a4ea2f130ca9087d8da2e5293e8993d1f5464dd2b2449f34e1acb246499ca8d93286a26c5)))
(k 7 16 0x1422b9268f92efb42d151424cb0cc521a4362e4e9ca8588d98b0d8281fe1aa13149d26c65a8ce542ca57d8fb435a6af20a4ad1b454a98692513e65c348693e69922579331710da3c4d217db3c34cc54144ea4e519a6fb42ca557c247d9caab))))
(br 87
(br 131
(br 84
(k 6 16 0x25cde679368f9a64894a8b99190a36242729324dcf4a1399ae51d2324491c7c9b34c48c6e1a3ec99294e534e1ecb)
(br 97
(k 6 14 0x40a3e94a472746c82a5290a36cb0cf12891b2d1b8ba846a8ea99091508baa30c533df69d1f7090d5424a4c35967dc3cd3)
(br 101
(br 134
(k 6 19 0x11b424fb0e64ba1694a5648916469f684a3651a84cf1473a9f6b7a646299e9b43cd722e51a167da1ed3)
(k 7 18 0x9189ec952343ccc6b93d52c848593391c7c46c6c9cb3c234a16a94a3a9ae67a64314de67a6c1cc6b2251f3145298a8733e666ba424846d4b9464ad2946d2133c9935ce546c5c998da11a4ba364d98a67a060a6ba7c2849947d1b4399e2851b264cf40bec6a8ba47c9b28cd72067b0912333c993ecd3469af0f))
(k 5 11 0x4fa4a45a129322e7293ea347c9726ca51264d94a8f91f0b))))
(br 125
(k 7 14 0x12548ceb26d0b2464fa3613e678289f6b88fa949ca428727c8d9d6699ae8d8b88335ca34255618a50a36164bca12953587b2c314973964e4949d8b86d27616879a6c311728c9b6288f28cc532d42314cb758c526c9d87c34869324eb3c4f50f3ad0d34d96a9)
(br 132
(k 6 10 0x13a55a471f1ae6293a619d651c2c3563f0f2942849728d9619648c8d1b27e3e4e956534d730d1b34c9b2761f0d)
(k 7 17 0x22a91cac9b25cab27426cab91c7c45936489ca4c9238f92322d0546d211428da570d0872364690c7c86a42971ca92a0acf21a998b8cf26d153953e4349969b2c7594d26e75c7d0d10d6baaca56588934d870f020b1595a859610543c894a49747d23484de8bb2c9d628d7528869124dc7ca5415d70b09193652c7c51e1a8f8918dc5cd3061a3682cac9b86c3c55925869424362e61a1e52c2d96a9))))
(br 97
(k 7 16 0x1aa8dbad0320650b2ca31464e8a332ccf7db5c6a9369aa365093267a2a849d65e51346ceb284d74ec3c878cf28df66bc3447996204fb6788da761e519d6276070b1325193ad3137264fb4549b45d96195292accf275ae4d5558787db2c7d9364eb5c4b92b26cab659af0f868cb21ad71af0f28ce53ae161167d8a13ec9926d9ecb21e939468b9228f92e4eb5e0ea9)
(k 7 18 0x11f2350b48d1311afb24ce546c992847d9428528c4fc350913e5094a84a0a729f68988d4c8e54cd0b415096589f28509518cb4d8fb44d3a32c9f47ca142c9b8a909494938688b21a82a12972949d87b5ceb)))))))))))))))
(br 90
(br 88
(br 129
(k 6 13 0xe543c30c9b42e928793d8a88f275492850f3ddca1ca8acf48aa0ea13de12d710735d9e72bbc9e8e577bfc77956eb09b1ee36e3)
(br 119
(k 6 11 0x1d6509ce6b8c135e171509b6099ee51825564a72c244549f44ce792aac42d1343ca15f99f070c1216128b93e54956e3)
(br 113
(br 146
(k 6 18 0xaf45cbf26c69a7cab0bf7d8bf8993e6993683956f724eaaa0f09132578fa27a499ed2347d192ac9b7d9ce5360e2733d484f78b9072bcc345c7d39e1e8995285a1305)
(k 7 19 0x11b2750717e69c6447a0e4c936eb20eff0f734cbfa4b9c95c4c20dd6738e723692a90bf34d1f9095eae8d335d5d4693a50a2e738a957535275d689c3c73c2c48d1f8d9d68392eae91a13e6191e75c6d079e9078c86b986994d84b93f490b62e41c9f4e8f72fd427fa16fb07d42c24ab))
(br 127
(k 7 13 0x41a6250982d310734dd68ac643dd3713232af22a50a330f42c9e9078cc243050b2a50f44c4ea1285952e522e4fa13056999e1cb3142d567bb5c0e294aca4ecf61285952558bf0e2cf44ce72a4ab02d5fa2655c660afb)
(br 117
(k 5 12 0x3944ad0f26a87a168f829ca4144f60e4c9cf150e732c4cc143cf742e12bf)
(br 123
(k 6 13 0x1070cae52a50534c23e0a54b5c829caa12ba699ca2760b0f20a329056b942899058790554c2c82b9c60a4a69c24129058d952ab0aea84d77d8652749f8592527e1273956af)
(br 125
(k 7 15 0x4a49f0cf4795e83a844ea26ac94b47d134a4c35fb941ca4c95f1b42d1e136679871b23c51e0e3051723c9739caf9ea75136b84793a6bcac8dc5d133954254c149e893195424e8a11cabf12349dcb1b2aa72a3e4bc5a9f4644d4ca9b9284d4e547a3e57936bf34e0a396264949d39ca12fe16094b952147d0b464af3049b92d361f0910f6191e33e3689952ab)
(k 6 15 0x12528e4fc1c619571f25c55986991073692e9b24a60c3c4fa3e57ad71724a87c251522e8ac4c2ada667c2ca11152a4af394e6bf))))))))
(br 119
(br 113
(k 7 18 0x13748ce725d0f2e509284ff1fe9e93d4c9eec10c98491b324c18194227ca139c649cf2585952b3084b24a9929feab24a326325c89f8a9ce5095227d0f424c157c1c2cd0764ab49395285a4675a324f9570122a495152bc973fca139e127b8519fe83899095991b13e7594725286023ac9739d1744c8ba0273c961646515404a144e1e494f7548c143ca95c95abf)
(br 95
(br 125
(k 7 19 0x27a89c5caf2cc46cf748ca145cc139513929ff1914592c44a29253ae365991b3fe324d92588a26494c5509ef090eb8da130f42c72aa446cc5929ca5191b39536738972bce78b9253dcc539e1250a1e54a1659c04609d650952b90ad2863273a2289a16cf)
(br 128
(k 6 17 0x13d12e72972132889ee8d2e5464d91526d1b2653e50bac204919ee579271b4651708acbcf72e95f119e98ab339d0f42c97a468b92e7f93d28e4a729ce50a1e85aa459932519ee73c2439a167b9cead)
(br 115
(k 5 13 0x27c3526ca12bcad2cc519671322a50aa422d46cf31426d17284c527ccf28d1392c2cb9)
(br 127
(k 5 12 0x27caf33c51932419ca628e546c9930612eb13667c4c51a8472942a911b2e5d6ad142419530b)
(br 132
(k 6 16 0x46c9311b92846dd73b839264b9ee9f0fa729264b9467ba6d1708da7e5e57a2f152364da2e629ef1144c394a32be9a7b98aa111b27ca128cc544e4b0b117446370f)
(k 7 17 0x1233aca9c4d0f28ca1226b92328a95e6286048191a2f19455667587592e67ced173dd3e46515314eb8994239427d02eb44cb9888eb87c1c958a14f8798b91b28cb9888b9898c145ca18791b4ac8b305214451926caec5cad2368ca2e4dabd132368ca26a128e4b0b11733c5199f0b8a9caa9))))))
(br 115
(br 127
(k 4 9 0x46c9d17262b5c60942af222ad2a50932507)
(br 87
(k 5 8 0xe518a56c046097251c2c306170f0ad2e5466294287c1d09)
(br 86
(k 4 7 0x4450f35d093ecb9166305468795725)
(br 131
(k 5 11 0x4fa8d0b2a511274c9284b91019e93a6789e93acf26cb951a265089b54a12b3)
(k 7 18 0x47e0267bec46c994049b8a9cb0322b132067d97262a84182b32649b13ae5819f6628fb4fa265cc4423672cf6061aefb275825ca8d0f19e4e98a2750159a263154233d465ca1f0b22250a1e2028b8aaa4082a38a9427284d50b92b04a159c244f4b3484cf3ee2235d1f809364e88d92f0326cd78a91554a262e5465749d11a5193a7db3cb98588d2751387a12ab)))))
(br 125
(br 103
(k 5 14 0x2adee75a464dd268f93f112369187347c647ba366bc5d1316699a030b284c1)
(k 7 17 0x1fec124a23641a7c9b728a326ca12760226d528789b2a4b98589ac450f26c9d2a472c4cff42d562cf3d42c27d1343d8280c94e540e1228d014446094672c255ed713e60ca99368da46c98c94d4f58a728c52e4c1274a389942394a181889a3f253149d2e55632519284ab1328ba2662993258595213e49a37253dcc5274af18392b0492c2c60c4ca11ca62aac92932a384a02b3))
(br 127
(k 7 16 0x9cc6d234849311690a644e5d717285070ab419525cc2d1340cc12424989dab52e89a2e839823ac8124c97265132ad4650a06e513680a2e26d037288d6288aa428fa264d93b1b55a223161245d114255a64b5c3058aaf)
(br 128
(br 87
(k 3 7 0x9294683a2284b14ad)
(br 86
(k 6 16 0x1c446d5659a4649a3e51a2e46e161470b83b3d0f1119ba324697d92a46549268f92e51851cdd191d71f48c972ae1628c4992e0e8bb94b9)
(br 131
(k 4 8 0x23691cf409372c0c91a227ba8cc92e67acf)
(br 132
(k 1 1 0x13d)
(br 84
(k 5 12 0x2ccbea3e4ba2246d5d9292f48c9747c938aa1628c8d24d1f25e2e50972cf0ab5949b9ea1ec9)
(k 7 16 0xcf26c9d324c523611641a4a7292646d933d31532b312e819321928f9729f25d9eeb13aa105d4448f13e6d3164a26f1110b2324d1f25d1926e2a3148f26c9d2e5caab092cf6362e48d2ce2e106324d94227d3a25e4992ecf2e49f464a126e2a0832093250b3dd6234b93149d55a8c4e9430f15d67972878479f64b0b))))))
(br 87
(k 6 14 0x49491b14b91af0f08a9ee9f92852c979ea1e4ebacd72858b0902b51792a2ac131566424c5455d650892a2a62b04b98894635d570b0ad425154389d48d1b4258a50856a1c85a127bb15d707)
(br 86
(k 7 20 0x11308f28c9747e330313255a266b923909114ee330b11e91a064ca2e24d1325c1c67a4288a16c12068fa2eb943cb093687a2e8994683aa50908f75966898876083dce54bc9b22c9348d67192a43dd666bc448c9af170b3324919931935d2147d9eab44c399565993654a8d0f858c1071445822648da2688b066a51acce58488708f39a2284952c910b46cc144c96cf43e0f25)
(br 131
(br 103
(k 7 15 0xbb3d23c931264fc8511275172db0b2a411e90c6d2324d17598a6c2c27c8ca924d4660c9481a625162245e425492b3052117ca99b851c2e331522aa112145517358f785a224e943132168ba264694242982b9)
(k 7 17 0x10b48c8b49cb924c174939e849a3cc192c6492a325c89198b259ec442647d236c924e4a9b2331718a9d11b4f89f60c54315034fa8c8d9ee2427bb24c14567a4e947132849388aa688797a22324f74d9468b8c54e89298a22cf49d454a33de2650c24a9))
(br 85
(k 7 16 0x3acc925ce52743ad1e8dacd0f24a5c862a3d664d93a6b95224acf51a1ef7033cd7478cf369374d3264a4acd7094eb4649325c9b8a8759366d3249d40d3e8988a9cacf26cc954931465462649b274c987c2c0dab0cf58a4e84a2756709)
(br 132
(k 6 16 0x92a6ca345ce52851343c4b89da229f24ceb8d8658586d3949d8c839a22c13953608b3d8b84f85e64b14d7818c58a8995188f1a44d18a7d274a389942b3)
(br 84
(k 4 7 0x3dc758d72649b81c545185d92b950f)
(br 133
(k 7 17 0x3e992b348ccf265172740736792664c9567190b333d82478cf91a4249845ce49f4b8b31b48d4849b4c8aeace2f1511b3dccf48e4a8a98aeb24a5c93a6bc4c75a3262a848c8b335e4a26d2124ceb8aa265cc444c8a1274239ee8192e90a2e4962627d3a45d233dd431967a8d0f)
(k 7 16 0x499324ea4a62a3e4ba2eb32aea326c759364ea7cb91664d8b95193a50c4d0f13e6b847cc46791f1972847acc9312f2dc7c2347d25d829b08b24d06998a8e531472b3dd64bce531626464c550827e22e5046d3e89cf5ae4d52344d112ccb94b9324dc546ba84eb51a1f03))))))))))))))
(br 113
(br 117
(br 127
(k 4 13 0x1528a972d32fc69c3d0b3dd092ad032b4c1)
(br 129
(k 3 7 0x107285012e4ab2b4c1)
(br 128
(k 6 14 0x17f3f2ba4e9732b0a346dee9f24669c4c2a5eeab3245495d274a14f9f6559730f42cae986698bf8597264956b313b0914959c1c43d3e579725f99285a0ead)
(br 130
(k 7 23 0x264c945c3dc852663610264a3c9992a123dc7bc6d264b95e9f26c8bc549d2e44e8932649d8b98aa344c30d178d946a10266a7254f92e30c9f57a264d9424ea2a5cc3c51a125c92f0b146ab21e4da168aa2650aa424c992a4b98b9a657c1c7b87325cf78b93a45c9b8a94212e39454f7274d3838a6c1cbf27515859525c956b3)
(k 7 13 0x60cd50b12b3144dc3d137ba172545427656649254fa2645cb33eca350917859252850b2be1f091092cd0b2a4c992aac859a684909a48c5284b92649d3044548ad7e7a4e942b344cd38b95307182b79354295ead)))))
(br 127
(k 7 19 0x97c14305ae22e2f1522a4d54673a7c909ae3062a7bc4c51a841af154ad17274f739d830f090a8d0f97982fb22673c2c2fd15284b997aa48ac242433d42d138aaac47839cd348d1330727212a50b6bc1cad1069593e2661e84883136c53060e314e78595656abc579ee879561052e49f25c9b44d4650b5cbf424af43cab8a95b0118254992305a65595b03)
(br 95
(br 128
(k 7 17 0x2468c9726bcbc91c9445a4a26469a3e36265264b9722a4b951a33151426197d8d97273a7c7baba5cabc0fe2a46d0523715464a925cd34785d2a5463dc6d4f891a0a69974828af34d1e6daeacc979727393d2e64afb2ba5cc3c48ebb0b1338ba4b0924e51a128da1e8591742d1b54972ad)
(k 7 17 0xfa8f28e7a97c54b32bd0b0c2a944cb912b2164a10a9928caf2e491c6e0a495192e4e7899424ac97414a15984cc15194ad1734c9f2861e46cb925ca339d5249d0f3055af703ecacb306d42a7ca3928c10f722d0b45d1e5c98251c96320ba579669e89930d1f252462eadf1b28e47c644cc5cc50974f95ea314657ae4979cf0b2a60a24c993055afb))
(br 128
(br 129
(k 4 9 0x971ae9b4645c92e8ca7ca128d0f424ab)
(br 86
(k 4 8 0x10f3ecb945d0b41ca91f659956c9)
(br 131
(k 6 12 0x2750b2e4a14f88b25f332e58669a264de13171ee9284b9af178a89fc54f74f9ce848d34eacc69a92af)
(br 89
(k 6 17 0x28c4e5256ba4e4951b26e2a45d1e2933b22c97464a109f23ca169a324dc6d473d274a92ba4b89f30e4af71ee7387b9a651a6a4d95e54cf64afb13b092130b1ee4b9ceb927a5c992ab)
(k 7 22 0x35ce704da6647251464bdcf1501ad464c94261c54978b86b91b7d8da324e9365c9ce9f1ce7bc4c619a6738b91ed2392bec3dce792aac26eba5093a30ca14f9f6559730f12e73a4a6bc2c51835d7446e2a8f2e4f795abc30c9f8b9159293b09)))))
(br 129
(k 6 14 0x699428dc151325e898c927e2ae711b07b8db4c7b9ceb31aea182bec7dc3c95c2c699ce8994287a2aa922a4d93a8599239cb38dc24ab1ae738a128cc98ac1cad)
(br 123
(br 87
(k 5 10 0x5c947051ae4ba0a73c248da8427e43071270f2acad)
(k 7 19 0x4869a5198a73a4f2545c9d284c918b1909939c279ed3e4b972518973163212e5cc85364e94284c144e88c92e4eb0d366989909992b4c9d2e53e4652b899430f0992e4fe4b94269aa4929365084f82897414c9848519fc9726ca12e4c339d52b311e51a1e1282524c8f28da6619525caac287053ec9f4252e60825e9a4ec15ae699254156630ca154c1c4f9823051347d0735e4ead))
(br 125
(br 86
(k 3 4 0x2cd0b16683b4cc1)
(br 89
(k 5 13 0x4ca8c69b2441e731b1a62369f25cd383a2e27d4685943191ce8393a51943092a4ab)
(k 7 15 0x3f9ecb925c4f95227cfe4bb0c3db4c6b8d730e425492e5ca6c8d9072e5a6a311e4d5464da74699ce6297251abc3da0e5195299a84699325193a54c2c34e0e8b841d1797c949d879058594251c6435d055784ee4eaf959a627f1b4fa321828d9a68cc85364e857a3269c8546508a6c949d2861e83c2423c6ba8cb92a64aab)))
(k 6 15 0x41c9708d6ba8c83a6441e429b1464c972b34248392b18657a3ca326d2f41e7b1512e4e9728396684946a144c4ba2a8393a89c3c8392e4d96650a2a4ea12899470b2568594659aa48796684972ab))))))))
(br 117
(br 95
(br 127
(k 7 15 0x4accf39448d1f314b97291b2e4d34553e50c048cc3d0b1232349b809425ca2a85aa44692346d0f72a2a88a167b9830911b2370143cb97298267bec48e1239c8f91f0128e2223ce7446368799e33d1b25dee60972ad1013695224680c665646cb97285d4ace588872c45153046173a1e4ad5e4650f8498b05)
(br 125
(br 87
(k 4 8 0x43c651118a69a370143d05304b9)
(br 130
(k 6 14 0x2368f264e528ea326c729364cb9c729471313d46656c10999595246c9960a27112ccc5036479ee6198b0911e5ca32619ce26cf730ca33098b07)
(br 103
(k 5 9 0x12b48c8b264879728dc041de5691a3719232a144cc1)
(k 7 17 0x875151b48c4ca471f25c4f9ca919ee4ba6c46cc192b4d1318aa111e8fa468492e13ef747d098d8a34d8a32cd4289c641f53e89c4492ad694a364c9368c92b88c1c839424b93651d2984a2289c3ca923621c9f34e32549724451944cc12e4729a6a32a64aad123234a13163e23650c94c58c93673a2646ce72e5464f62246cc58492f3151b26d11424a144e1f01))))
(br 87
(k 6 17 0x9748d1b264a323e8dc048492e8dc649b25651c5472986f711b111864d9427ba570f2b492c2c858f726d1142e02e710b47c14b9)
(br 130
(k 7 20 0x5191b1b48c97264e526ce713e50a464ba2a4dc645183e90e46c6d2547a464ba2a4c93713152939ee4fa4a8c8e74da2a4be270709f26656549ca8aa031111b49d3e4da464acd383a26c108d808cf25cc1898f72a515509cb0f42c3049a89a170908d4c93687a0ec514728f278d9078a8c15193684a26739ee13622206162167ba3d52b3)
(br 86
(k 7 14 0x46e7a48e330123623ce728e0e8cc4422d1f1323621a2613e209cd1b34c248da030f2e48c91f34d1b48cb928c8fa369f4644f9ee9591669a3291a370f80869264a34461285899267274651f46ce744c72ae4f710a93a367ba8d0b34e0f25)
(br 89
(k 6 16 0x2049b28d151253949747946aec0494bdc839327bc4c83b0407b253e9369e9137b92544e031109e4648f47ce64ba36509328a8c1519ce394998989fa273d88a030924b0b)
(k 7 16 0x8daeb94a9051936e58889b3161e69c64c79318a9310fa8c9364ae7a60c9445c56230742c9ea3e576322e5367393d4d62a2ba729472526a8f92f1526ce74fa2622ae74ed7d34e0e46d2510e574992a62a8d888bea361e85c0491a56608a2c953e246e54ba364ad322349f394a325d364ae2a73891cae26534f78894d8793b5acada3ca33dc9b80a1709)))))))
(br 127
(k 6 19 0x33ce722e7298233c4d5f717394a32ad1527ca12a4e743e0ab923e4993a5ca1655a1e52d174f50f2ae1228d2325d1f24d0f67982ad2464c92e5c95669bdcc9106729ce80a2a50a1e8595664b1503)
(br 123
(br 89
(k 7 18 0x1832526cc528c45a530744ca10b9274a128cc372c2c56986859cb111073164a4bc244795aab132629466495656c0484a0283a165c952d32364b982628998b936618c130ce54e94273847a0e4d89e73e0e2251925858b95489728ce78488f559074050926ca92acb939da705)
(k 7 17 0x39450888ab4a128d132a64a728ad558a122c8f26cab445133961e1372b84bec27e4a25c9f72a26518b96192b2a4c369a130125672c1cc909945d0b61a0e60b144449b48d1b47cad609865594610f469568da124ec64fb30ca339d8a264a32b60215a4cd2cc528d2b30e0eaf))
(br 89
(br 129
(k 6 16 0x1cb0739c5190724c9b2e5171512664c4c8bb04a1116729f711186a942c72a26738e727ca142e5e60a23091cf052acad)
(br 130
(k 7 19 0x24d3e4cc5ce723315395132844d9ca61c44729a70942ca92acc90e242d1e13caf4992e4d9254c89f7292b28ce58089595e5cc94a32571726cc5609193953a8a862cf49d42ce57389739e265093d30ce53262206d6198a73942937d8e7454993250126c9d3ecb9698c32855307)
(br 86
(k 5 11 0x11113ed32ac32469cbe0e8b88f8895346e26264d340509859465595325)
(br 125
(k 6 17 0x10746c9b18672ade324e52f6c126d2725314a3284d344c19251d2e7e89c44394c573c0492aa48387395ce68098a314af4063e8d93241e321ccc525c9d404e54d8e751a26509a647c9944d8188c24ab)
(br 85
(k 1 1 0x101)
(br 132
(k 6 16 0xa325e4d8e64b9468d9324951b2649b304c34fa2a8b93a28d42534c1396221f4c13149d2851789c1c1ca22c1e7b01)
(k 7 24 0x25e8730d2920d272e472a4c8b27461abc72a5c9d9a71f27e728da4b93a9f46c9b1929293a4fc5c274c147c4ca128c30cd347932928d31312ecf62f15146618a5a3239d365195f259e93a89c443251e34c7d30e2e858a32e62250aa49e9a646d1f25d1e4c897c1e324d88f575358a8c325cd35c89aa7c7d274a12e4c551a265755223e8f2a49946caeb25138884eb961701)))))))
(br 129
(k 6 14 0x9b828e58088ab3e2650ae461b147d8fb414cf619570f13e7399f0b0a35caa473c2473b244f62a60c1c2ad1949c9727d2342d1f43d9ead)
(br 87
(k 7 18 0x47c6998a314b9274978b93739c9784a2247c9b2749746d09444ab30ca187bec4b9ce49450936e58c87111b17265198a93e4951585a22444d34955a4449734d2b87c1c47919535f69184e5272b28483629863953a4662a848c58588d889563961e3ecab69c145360a4e98650956cf13233d46889112661e2368c93651c949d5691f24ce725c9b28ca12751133d05858ab314a384869cae0f01)
(br 130
(k 7 18 0x33c8b25d138ba3c9928d0939439d2326e5672888a468c9372b395172324da75f625cab89ae495b1433e5689a1272c3c72c2c4b9ca43c899867da16cf5caa495a16274a93162e6090f2a4e7889464f60307126919ca18707519363049b4ea268a9138589b45d0b3961e55b4c4551942d0125e0ec9)
(br 86
(k 7 15 0x27c9b2e4ab43ca92268d9a69192e4fa3e8589347e324461ecf3042e59e15691a365cb3ca3396321f651a465cc451f0e3190b9678e58fb9c958699caab46cb94fc3c679370b808809ce89b4e121270154a0f25)
(k 7 16 0x4948d9ca51a84c5444ae91147d1b2853d5c9134d62a519ca27525444d37392b27ca924b1187873a268895267b96170118b09115424c58b9524ea2251a02608c344cc139da70710b12e739324ea3f17839f680956c9)))))))))
(br 123
(br 105
(k 7 16 0x11942c9d30d0943d031ae4ea1e819875709d9ea324d952679726189b28d0f3fc7d42daf2f1664e936618b926cc35489d3261f0723e879ae61c04e702c9f4c15c8a34ac7da7c51a85070f65993e4da26ad15a5093e83c3e32132899463d92759a0a87a0e50a3cc384842c8f28cb982b5ca9559ce23c4f9cf3d16128d3b47a2e83972ad23e839726bacc598cb091ae84a4649a3e679725195261aae0325)
(br 127
(k 7 19 0x95a3e4ea6d13284c96bc0c899928c913485ca82a8c82aa50f2230b207091214ae26e70e789a1e85a12242339524e93ed739d0b8daac6ba1644642ad072c6d4619e959931b5595a84c042ae36859ceaf)
(br 115
(br 129
(k 5 8 0x19f0111180a263958250a16c50ab4f946619cb05)
(br 87
(k 5 10 0x1054449d2b4a1424c32acc516633df68795662a1301)
(br 130
(k 6 14 0x4c9164d98abf17260b0c6193a67a8c6193ea10f65c99e4f9ca3052147c9d2849b33e56b32228d99e6193a51aac61c3c2575d929cb0b2368893d3952f43e0285aa509)
(k 7 16 0x12f4cc0472c4467a744da7c72a8c8fa26a122280b248987293725274c988ab426d17274a1304cf61c3c72c2c88a1664aa5092228d93a4448528d0b5c92b3949d5695284aac889018b93a444e54f91140626508fb3044ec04c9568b9395464461654894cd61211f9e95a5ca13252a556b3))))
(br 128
(br 87
(k 5 11 0x4148f1667d9caa31465cb3c679365c93e5fc44519364eaacae91f0f4245998687c1c67a12ad)
(br 129
(k 6 12 0xd757425c9935d86678aec8d13598cf4c51926cb94f9318889f3ed5627c6d1fc9745ca35688da268b97552e5)
(br 86
(k 6 12 0xfb43c52d192fd1e23d465593e8ba1ecf2362ce3e8c95246cb93962e878fb48ca346cb945d0f2caa967c94c9)
(br 89
(k 7 20 0x12b44cc92fc81027e4abf1849747a2233d92899373d2749ea84b90cf26e7a4ea265c98aa302e49322e3691b3cc325d11324fb285139eaa4296abcf5024e97264b5c97a4648d7e5c92e46d46514b98c9366498689a224ec1d091ae4449b9e98a4ea265ca12ab)
(k 7 15 0x47d1b12e64c5d1926e42a6c9d26a72a3e8299262b0d1309f09b3da357e6293a5cc442fcfb2e49d44e2e72a8c5198664c1c9291a4e99211a992e58689a0e82c3c46897285076189ec6d1f25df65753625ca38ba2624a8fbed1b26d0744e225761e64aa49ec249599223d5d92a228c9364e8e52e5464ae2630ce515d92b5cc954846d749d27d1387a12ab)))))
(br 129
(k 7 18 0x25c9d12e4cb3c415ae9b18b170c382a324d93a9da7c264d78298a414c54facc33e33131198da84628e535d661953635d723953a4649b45c1eae53b4f8e589c444e9725087293664c4505285ae67a8c4adaf0b20aa91ae23d8b092761f6cf42e22ab1ae464fb2e5cb071ae7d972ad)
(br 87
(br 86
(k 6 12 0x42d174651117e67c3ca31238889328c9f8593622272bee2e126cf35d1b27c9b28e0e1861e8498325)
(k 7 17 0x1ae62accc3072afcb98c9ae4e99f111862fc8f8c89f8b9366293a8888f6b946fb12525ccf2849d35df70f13282a32235362362e4e88d2753e5086bb94bf8894633caec950587c2c26f279298a4ea2225e1e51c2449aac49a3e24d1f25d1b3160a396324d93a4f94248cbf3052188927395465361e485864961307))
(br 130
(br 89
(k 7 18 0x2049735cc311e9d26c619931733c25cfa19f2725d1e5c92f6098a6193618a8b4ec1c4e9325ca844ca468d9864d93a8b99272c447d9724ba8c25ccf2057e4d9860753a264c96b94251c2c67932729118392e5197261aa4409ae61c246b98aab)
(br 85
(k 4 15 0x20d0b48ca3679724ba12649364eb5c9330ca9)
(k 7 19 0xc51f51f3942d99e72a4c972649b1ae9d24a5fc5c8b90a628e54eb0c6b8d77d9864c8d70fb48e9a4b9f4c111a81839367293aa30ae9468f2e5f6618c34ea8424b2145df6619363153a839cb110a330cc147c97445ae72b244ec3c47a8e4b9ca4597e4fc9949936619194e842a2e9f3949b2754635cc35099287c2c42867c1d0f47992a91464d97e35e163058709)))
(br 86
(br 100
(k 0 0 0x0)
(br 146
(k 7 18 0x4851f26ca935d1112645c9927d2159a0e91a3249d2148d1b2371747ca92657e4d9aefb2365c88cc6c8f3dc4c4993e20e91a4288afc9b8c9caa311722d0748d115f9ae899214649b45d1359c2c5f9ae35ccf8584dc66270f06724d231137d93e93a1691c64e528d9eab13e4d485a472b28d2147cc127d195f95709)
(k 6 15 0x48c5cc4d172ac7d93655c644792e8fa424f9324e9564da2f111af0b1ae88abb0f15685966a315d26d1743e62a9)))
(br 131
(k 7 18 0xcf28cc919e64c641f72590c441cb4d9294264a270f06bc9e4ac319e7d98a5f85f9268f92e5c98ae5216b3a7c9b2849ec4cc98c8e53253d1ca9d35d138889f444c5324e5284b951acc1213969b2588aa4509824792144cd76351930c94b04a13164b09)
(br 85
(k 6 14 0x1251ca61c643949b3eca33389a966498f4e5274c96792539586146b2b5ce53255311236549f65c86b946618932a4db4d92c2c8c81cb4d6299e64b5cb9276230f24b09)
(br 132
(k 5 11 0x3053523d0b25649d662fd268f946256654da1e4f9294f5138898b25)
(br 84
(k 5 14 0x89a2e8791349d232e52124c195ae72a6ca345c7dc3d0b9299311)
(br 133
(k 5 11 0x11944488c4ca119ea3067986b32ba678fa9f45c47a84e58c94d28b218889f3954725)
(br 135
(k 5 14 0x4bc242934f92e8ba3e4c9aebf324cf09724cc98893a44519276428b8c1274c94fb0c8cc4ca1)
(k 7 15 0xaaae8da4b131824e894a42c124a4591a8f48c60a469b47c46a5cc35f8c1284c36789726c9d28627191ca49890c8d6611ec54b859b163625d721cab32e6321cb29296652e5362fcc532462b951b2e62e116c54e88f46c90ae48d92e5cc645c9ae9b45c9d4f8aeacc72a5d1b2e4599731926c629731718a9d89c4418abf26c9d285f613b3519e899366198b25888d744d11324b3285caa3)))))))))))))))
(br 125
(br 127
(br 103
(k 4 8 0x25cd344c9caa48da464eaacaf404c9)
(br 87
(k 6 16 0x49c8f45c9b25d1f1272b1724860a84b9c5fb4c62946a118a5fa2f1112f0143d0b01ac1d0125d7e60ab4ab)
(br 86
(k 6 20 0x2e92f3d2750f42c11649a3e4b973075f9ae4fa1e43c8b48c8d4251f8d9322e62f2140441ca5c25013d92e8b93685a8caaa1e80c4ca9304ab)
(br 131
(k 7 17 0xe541642a3123629824f8c5416369b0e54154660c5c4f58b0928414b2e5464ba3f21729218292b4ca32394994149f4653646cb98b94b30622bf10e4693293a3e0d73da373d8499228c9b3251f264c182b4d0b20aa9)
(br 85
(k 4 8 0x10b08db150f2a4c999a16d7)
(br 132
(k 5 12 0x22d0f24d1f2649b4050b39c4d93a80885394992750159ca14fa16d734cc1)
(k 7 20 0x1ca48ce7304eea30e58293e41523276369b0c12e5471713662c04a118313095a4291cccd782a3e4844fa4e4991e91a8d1f8d88b24d1f4c9421469f47e321ca82c6d1927d360572fa8d1f25c992862e25d1926d17286021428f92ee545e26bf22646a4e4d9328f91b80992305170c15fc7d13264519329b3250182b4c4c89934d0145ca1325cb0f202649cf0b1464ca1e82992a9)))))))
(br 105
(br 129
(k 5 10 0x35d0f41cb33244c9ca525ae5c833e32c13253a4da268495305)
(br 87
(k 6 15 0x5989f2ce4b1920e67c148f8b947ccf829212fd1f8cc5c43a569491a8f8b92fe0a24d3b8c89351c2cc328433ca33bc04187194050b26c9f92c3c83c24d7)
(br 128
(k 6 11 0x4150f19e42ce533ebb2512542e62a33244f51342d7e5c89967acc1ed3f33d1b11b39acc4f8e31926ca392ab509)
(br 130
(k 7 18 0x1451ae30c9591a90afd3233d21599271b26a9096672c64b926c33cbf3252124e364f51947d025c9cb171ae599829d09f3957e2e4c3324e58b9324e93685a8c4685fadab326cb98d93b1309330cc9518875993645d2122cbf678b92cc9b4ec1c5f99248566a9236898c144daf09)
(k 7 17 0x44cf6ad28c1767f19424b32328493687c1cc92a48f93664823d3e4da2e619cabf8c85d30c8f26c3ea42a6b0612424c18993f425175091923d464a50b464b945c979ca8ca84a38384f932bf45ca32e5665483dacc87ace9f45ca130d9f25)))))
(br 128
(br 87
(k 5 11 0x9704dc8e7a992b4cf28c92c3d090bf396565197267accc5)
(br 95
(k 6 17 0x27c99c6d1f25cd72371727a62c646ba6c92a3e4b972e50f6a291a5ca8c8b9367294713099cf4b98d9ce4962247d1339497444a38baa4aec2ccf11b0f11b48d1f33d1143d1928e4aad125a298b09)
(k 7 17 0x30c72b5c12e8f465871711e9d13288c2c8da2313186a10e542cf6a312b9eb3c6199f0f0656b86bcf59e4961e64aa446c7393e4da32c32ad0f7299f0327b091320f6cf8da0650946859ca84acc4aca946ce7679caad)))
(br 129
(k 7 16 0x39284c53256d4443958a50b9d07322a1a6a5c83fb0ca326c519364ba2e9d8293d728a350b5c88946ab1cb0f20aa91364f83fb5c829cea1619570920e89952559ca24dceb31aead222899561871b444c96b9665488530d42cf)
(br 87
(br 130
(k 7 17 0x23c24d3e61b9cbf13249b942fcc561c644c9729b18a5f9ca5cc5c6191e9d1724d93a59a8c619725f9caa113e5c8fed717e6b8931b5257393a4cce5508e72fd470b18659a462fe1649a3e4ba324d98a4e94635cc5509cb091464d9caab1ae2968f92e85a351135cc360956cf)
(br 103
(k 5 11 0x2ea4c2b61f1747c4fa165caccc32ac20cc15696691a368b9865095719)
(k 7 22 0x12327c5c95a4cc5c8ba364389e9832531587192569a9722fd171473392c4427e4a72b5c45d2650925284c5305866bc3c4e94656a3239d11284a329ac343e4b0b1166298220f4b49e4a1669591725478c59188388f25315262053e246c38f860b152e24ec58da16216bf316324d93a304bf2471b275ae0d6c3274c55094b3162230c92986c12cd1926c9d2850b4454646c4ba2260b0cd787c244c946ab)))
(br 130
(br 131
(k 7 17 0x26d1124e4c9ce4ba22c333c4467a0e319306424862e9d08b48e728ba32a13940f67322c8724cc347d232859e739ca88acc8d9729192e4c9424da2224e8d93273a23212858659a8c5992e33e3e6b89739d864ca324da2e23e67cf54227c90a4cb32849b264c342cc551a22bf166619465f9ca33d9223ce550a16a9)
(br 85
(k 6 19 0xb98da1439c678da3d2324d1f30c97314a390a619ce994646b92e8c95261a6c9d12e739af1339445c2c51dae5ca3285952a30d64ea26729cf09)
(br 132
(k 6 15 0x5146197ed724e72a8a4ba1673accc51cb1917e739ca9b2745f98262c4ca292e60a2659a8c35d238da2646d864b98a4e94672a8411688cae7a62a4685a26c9)
(br 84
(k 5 16 0x5999e4f48d28d1e5cc6c51c845f9cb1747c972651326c41c44aec2cc9)
(br 133
(k 5 12 0x3153319e20a5c994649b44c9d1ce7299eb31168b9866b93e62afca10b95f992a3)
(br 81
(k 6 16 0x1829192630c8349c854452f210d24f9164691e49932e526c9393662c64c909eb6c5c465869d2cc8c9328ba225999313186a1)
(k 7 16 0x2364b91b314836b9ce9f11e33dceb31ce994645ca329b2564ac8da3d666b98a14b8da3f3d4c8c58cc5c9ea2219e9347cb38d92b48cb3326324d9193248d9928f8ba740cf1b4f92e1669f8c9272053227d1f25c993162e25c9931536bf1ce8bc4c8d93291a3e6192e62a265993aa113e2e5824c8998f92e8b9421665c91e50986bf8c8c12e5364e992e5)))))))
(br 103
(k 6 15 0x4ad298791647a4d1f1170b27f172a513098ab4b924cce45a26ab30cb312b4993e26a91c6d6685a2e55a264cd0f5098719)
(br 131
(br 89
(k 5 13 0x2364da2e1ca3945d0e49a164949761c6439d2e64a3630e324ec248c9caa112f111ce50a8ca9)
(k 7 16 0xe5222c325e4f8e58c8bbc86224c91b8ba16bf2849192e4d92326d7e8599251d1b26d2342c32642c38c892c862250a8c4f8e539d2e8d890c94e5236919326093ebf30d36236bf8c93a246bf46cc91ae8da321cd364ec85461868d93b2b50c24256509cb4d92c3c24d1b45d1f39d7e1b4c143c2644c9b4c14850f27d261ce9351afe4aad1caa9))
(br 85
(k 6 12 0x27b3544d0b26685987252ee85b9492a2672952e71726292e7293a898972751361c3c0ae4f9ec9742d13274ad6b9cf0924eb3)
(br 132
(k 7 19 0x3044b88b3050b49d26bf04fc96364bb0d1927a4bd0b4a5231ce49a1691afcc347e4a7295a8ca6c6ba74485166293b1118a648c590c4c61a46628bf47cc33d92e8993aa127e9193246dae0bb2561a32395194d92389a164bcc54b8b2c958250a8c18b29939278f8c14b94289a228592573acc30c9b25e4858622c853d9cb3f9298a4e88d987251f49d3154230d830f)
(br 84
(k 3 4 0x2cca335ce5)
(br 89
(k 5 10 0x971929295b3f46c23661a23255fc6461a424d94649b9473c4ca11cb0b)
(br 135
(k 6 15 0x133250bf4ba3664932e512e64c6430c909f64a7288725c8b4850b24cc3326329b0e59892e6b93260c5c72a748da2e4b9ae07b3049949afe4aad23264c4c51e36a1)
(k 7 16 0x9a9235f9864ba3f3d1172518693a3e49c6490a4a0e2992e5ca17e97444c98cc5c629ae9d13d1832590a322227298b3d17e9393c8cdb62e314d74ea8c314c924a8d9323297264b951926e421cb214662e35d3b1311b28c9747d7e4ea846b9ce49c5fa8cc92864b0b1af44d1f5f93246c8f47e327393339499a3272a468ba268f9198d93273afe4aad))))))))))))))
(br 127
(br 129
(k 7 15 0x2368bb3ca327a28cd326e2a728d3878a326e2244ccf64b5c90a2e91a0a5c93a50a2648d212652b47c9d46d36c511b3062a5c9ca50a5644515304d728ca132626e71ae72c2c26cd3395aea911f28ce76bc2467972ad)
(br 87
(k 6 11 0x284cf4449f19f0121620a5cc85172850b69afc848d3306168b93e34d172750f8097ead2ac4d95650a0ac5)
(br 130
(br 103
(k 5 10 0xab202a31ae90c1c9d4444b9a65f91751a2b132848898272c3c3952145ca35faa48092e87982c9)
(k 7 22 0x72a0e39626a310111f22daee59e9722e42464190e4597ee56bc049a97280c7d366085fa47218c8c11828fafcb98b8d74e826e72e54651589992d30e5404b969a224ac97456266094262b9c405a70f0235ca90a2e484e545cc2bf6994264aa44ec838c98b09080a3e4eb5ce74563612ba1b5c932751928d0f404e58892b8991b84952ab))
(br 86
(k 7 15 0x95aac9b45cc122e5ca164fc1c559268f9324da1e6088daac9b45e7b1323691afc0d79fc6c97838ab2e51b24d3d899364fd1335e2e85a8c305464da2e4ea1e55c442349342ce769873a465d1c4b9519324da2e4e8d34f89928ccf274e755a1f010bf28d0b27cab43da709)
(br 103
(k 6 12 0x9a906bf464c111b6ba8cab43d111469fc2c4852325d4688a1e85b244c446a2e4592f0144546222809424ba8d0f5f992e5)
(br 85
(k 6 12 0xd703da8b01325ca405358a880b95154f88aa324dcf49d89c6c5f5139e91b42d01454e56bc4427d0b404c98dc3c18a4e94685c6d1539daf09)
(br 132
(k 5 11 0x34d119ec5d0b0e68785193ed325d0f5f93a88992e5216c5)
(br 84
(k 6 14 0x4da46738bf469268f932d311a49a3e509331312e8fb250f4450b139469268f92e8593250a1e88992e5)
(k 7 19 0x52d232862e1b443a4e3053e8f91a91c8483c5c9927a47a46c924291b9da61ae49972a310f1989c5409344ce7514f69b6998a4c982226b9314d72754634d453062e35cd34f992e506098a8c93a5cc4d471108d2749345d1932426513515cb1b6985c90a93a4650b4c97265114d51313969a22e5314c951c043950169c3c4ea0227da6648d327ca34462b0b)))))))))
(br 115
(br 95
(k 7 19 0x12328c91ccc45a3f1526c24649937153967ab325f130b32266bc551133c9f9ec1c5993ead0929cb3d2b46a5cabc5795a99c2c1cb131a95a4fa17091322849926d8624f2b59872b049b315152ce26404b3549133049f2cc80aa4e58882e67a9291e90932a326c4dc549ec449f22a4f952a127ac12ce0e35c8f2e4a9858c34049b2026bc5446c44b942d5e0e644d0b3fb5e1305)
(br 129
(br 130
(k 5 14 0x4849927c9b2cd0b2850f12e62a364c9368b946729568888893650946b9454ab315668495313)
(br 86
(k 4 7 0x2f96655c0433e0285956d32e4c1)
(br 131
(k 7 23 0x6990e62a426088a6bcf56635d134d822cf59e8d93227ab335c9b4f8cf649431509193a6baccb924d1725c9f9eb945c86bc567b1127a50a0259911325caa32a6729730f19269a02404c935d664f511325caa91cb09)
(k 7 19 0x629924f52b44ca348cc98db5ce54049e84cb14e526c9f6b9731122a404d39793d48499394c525c9b28c6bc5c6b9ca9f2e4c988acc72a021735d889430f2567297280c2c28d31325112cdae85911284c934dcaa92225999280c24314b9809468da12ab))))
(br 130
(br 131
(k 7 17 0x1212750f4550126cc108595a428b982b921e8a8b95f4d790a2ec327c8b99f1322a8ba1ea1187110d325d0126515409868889f5ca8c6999e89a2a519430b2424f62a61a2650a2244d1151acc2158651a2e4b9ca4d89359a16a9)
(br 89
(k 6 17 0x4ac699865092e8ab5ccf4048aa424998a4b94267c5ca31824c94262a0251a2b13242ab4444991e5198267abc92c2c49aa469a2a55a2309)
(k 7 21 0x22d250fa4693692a424b98a80c7c6b92e1028fb04b969c5c60a029d20246d2147d016bc5480a8c13aa4b3c9b316562e49b34dca809018ac4c25e2e5193ea11012e55d95a2e609464e8a34f9cb110cf31b258dabc4b99e6093a8a93e33d5e1732b508a9cad1b88c3c26dae8993a8a8d35794251a030b22685aa44f5828ba26859a68aa225095f09)))
(br 87
(k 5 10 0x24b1706a4e93f072b456c450f2ac92c2c1a98655a1f09)
(br 86
(k 5 12 0x43d0719ed31238f92b4447f28d33859360fe51c9e2e33cc9878b383a1325)
(k 7 20 0xc53953f47c4cd8659c5c9fa7441c9bc8cc3574d7599268f92e4dc548fa0e9f20f1313d59a264e89d6293f11266069b960e4da233d9284fd359eace2a4fa26a30a347986ae9426b92324d1f45cd326ca172aa44e95223d076993e89a230f1a66b98a28d5317d52d0f479b64b0b1ca6293a4fa165197242d3d92aac186e526c9f1a64d93e4eaccab9ea1709))))))
(br 129
(br 98
(k 4 8 0x15d42448e9b1144d1743cb929ac1)
(br 100
(k 0 0 0x0)
(br 131
(k 6 17 0x1ae732e48f9e926b325ca12749b27d0f09ca02898ba91acd9e50c64464c135d9f110b344c599431928a4793291a326bc44c167a8d09)
(k 7 17 0x28cad2ccc130cd316b23d5d22e85a3e9192ead6797244ca123dae2271b28456b3d47010a35690118256a2f2333dae4ec4485889c9d6651aac1864da2f116b94269c3c2868ba464fa3e4dcf433cd35993e91a164d93a8bc6ca343d116bc1423ca309747cd3a5a7aad11e5192eb291ad72850f80a0aa9143445af09))))
(br 98
(k 4 8 0x5749d41ca344ca144509)
(br 85
(k 5 9 0x7b20a54c6d1113a56952519730b097568ad8c93a2e53e899530f15f09)
(k 7 26 0x19e54a8c46c6c992cc195864b9669d17e24648d05939a650b3cd744c6bae49325d19598994da2e1a6992e49b5191a4e89d28d3e88c1c4ea0e4d942275665cc2c275ae5ca0e8995d54c3c23e0e879464e9365c8d348d1127d1316651843a5e95acca323469c7e6e8ca468b92e89c2d0f67ab44693a35d664f88cb4c33c9756d14b926ca12751130e164dcc387abc9e946618b2cf5af09))))))))))))
(br 128
(br 86
(br 113
(br 127
(k 6 14 0xd349ce742d113dc8f44ca32bcef17e699464da1677a2683ae4a51d673a1228d0f42cab3bca6dace74685197eab34d930d)
(br 129
(k 4 9 0x11b28d1342d1141cef16669b24eb)
(br 92
(k 5 9 0x57cad1726a8dafd1329457bbd0711b13e4d94a7395efb41e8325)
(br 95
(br 85
(k 5 10 0x49c9f2cc86c947d9ce599224993289c44889324fa270b21a779324fa270f)
(br 125
(k 6 16 0x9711649e464695e195227592f0d085979ef1b34c34e4e8d92f1727c759ee4f9264ba2e8d95f1124a8d9758b9d61ec9125ceb27e22a312723511979ee235267593e4ba3657a130f14d9292586a230b)
(k 7 18 0x3acd324ca3123929d68691e699ee498eb51c6caf9273dd6624e7bacd1e2ccf7919225192f170c27590a4b9329f0973ae1b1321a6a916579ee4992e356368993e51c44959227b8c992842c5d233ae3651a2625c994fc2446d0e45a4e6991a89922579264b91b7593e25caf3acd327d1f0f0615991e24e77c364648884c95268990d8893e54b9c9288f436368493e8991b44e2275a1f0b)))
(k 5 10 0x424ab34c8d9d69389f699565487591e4fa2273acd0f83c94f7)))))
(br 119
(br 89
(k 7 19 0xe511b48ce792947192822232522c9727ce724ca38ca2ebf07f22c9347d1927cab8da2273b241273d9571b64c3425e324c9465495727cab64bac46cbf64a1a739f70b19275c0c4ba4a7b91b24c9727d1742c9939ca33dd7f0910b3ad09439267b9324f9ce519175a4e740d9e46ceb4651139d93071aa4993275a1a7b946af)
(br 129
(k 3 4 0x19272b3d09)
(br 87
(k 4 7 0x24a3acff3550b86a0ebf)
(br 131
(k 2 2 0x28cbf)
(br 85
(k 6 16 0x8d93e8ca167fae4a33943991618b269cd22494e549c8d46e1e6493e4c9467fa1622ca32450f3fc9f264c942e1abf24e87b9c42c7dc6d7f09)
(k 7 18 0x1268b25cff3dce71fe914451b2651711b3fe6654a8c7fa3692c248d9528b92e4ca130f13345cff6ac2c8da1673b2491a4a8b92e88925758a33ec9345e364c89345d113fdce4f992194c94fce7858eb27ca325cff45e12494b987c341fe52a4e3646d23464bf12e4fc35d651891afcb93ee16739cacf))))))
(br 127
(br 100
(k 3 4 0xab21ecf39cd3)
(br 95
(k 7 21 0x4993289bec7d8423191e919268b9ee898971f65497275994f79e8658899ee51224ca22c88eb27d1b0d07591e8892e7ba35ca22c9323d1744e1a67a8c1f68b97a36699aa8c9ee51abc4bdd651a324f92f3555ee719126667887a2a34b986c2c25cf6499324f9f67395e3ae5e112aba4ee548c992be36235468ca2e7ba17091ca3dd1143d2344ccf8daac11a5195e49a3648b4ce745ca6c451333dcb07)
(k 5 12 0x45d0f6995e5193e52a16d54346a8eb33e9b0721a8c93e8894a7b9ceab)))
(br 89
(br 129
(k 4 5 0x464f739434dce55b24eb)
(br 131
(k 4 9 0x5047b9cf1945c9f44ca32d273b3cc9)
(k 7 22 0x9d4346497e4e946274e58994b270e545e36919354895e7391b27d264651739e3e49d1b34e265493286a2245cd311b34e4b27648c9464af34d9efb21a8d9ca6ac2c459324f87da4688c959e64aac4452542e3239c9b42cab64bac6a8eb9296347926519a63ad3e4b8eb24e364ca168ba268684c93e69b9c7394a55c95930908b9ca91a365195e28c88a4645aac9346c9f2bd7f258c992f7)))
(br 129
(k 5 15 0x3eda62248d23cf71fd9e27e2e898e73961e51b5446c344fa1a88a1f0b3ac27cab34df6c9)
(br 87
(k 7 17 0x759ca4ba364eb4c6aa8c69c3c46c3467a368b9464f93a86a230b3ec3af22a0946978938d88d9523b92236a3e4bbee2e00dbed272546e323ad171f71b889aa494d57b8fb3acd53de1e0759cf4546c34d5858d534cf71d64ca167bc7e0ebf)
(br 131
(k 6 16 0xa344d1b43c9d3dc8bb3c9292e8d9727b9a685a328b8eb4fa2623d468789f43d2534cd547e12bf1cec9)
(br 117
(br 100
(k 4 8 0x21f370f667cfc88a3684cac9aa7ca52ad0b)
(k 7 19 0x5a52523289a165592e739464e9197bb4c919127dafa5c893c34c897254c948f25e221dcab3dc8d8f9a612f7dccd2334e3633cd30948899e91a353211e8f9a6e58c8972353e0e522c9748cb946d1f88c34d389872c65132a4cf51897c94f7131929ef23244469ef1f25d131f66788d86a26ab15d72c649f87892becb1a3d1f12347dcb1911e7da5cd327ca33de121a6bb91f25c9f28d1b44cb946c3616bf))
(br 132
(k 7 17 0x97a4a69becf711a9f47c28e5e479ee9746c28c8b2348f47cd324ccfa5df648def1945c25df6699ef1324651c9322d27234d347d1b7d9ee4b919434974fa2f0f24a8bc2c699ce4e869936fb42e4a7bb24a5)
(br 123
(k 7 17 0x9f4aca319ebec94e51f623d2547ccf4ae36698e58c892a4651bed1b2449947c9724b1919ee78b897264ab2e4e708592c653e1f647a464892b49a3e8db56263ec7da2695932ab126919225492f170699291e8f92e89c649f87afcc9)
(br 85
(k 6 14 0x12ee7097739f68da230f27c6ac4ca31354452333df685a3e8d93224a6ac9ccf1ca73a3d1f8c8cf2662613e859ca89a364cbee1ebf14685a1a4c99e4e94ac9)
(br 134
(k 6 11 0x25e739254451b27d26fb24e72b3c324b9928fb8d93646e264e93ed30fb44ccf4684792e8993ae764972a31264ba361cc8346d9e2fda61ce72b3d362a69325ccf11b5f922d38b93a2353f0f)
(k 7 19 0x26c92a268d9cefb2362a5ce26d0b879464eb4c08b495131744445c8c9104491b178da4d1f1116aa5c9293e991164fd6b4991a88a36919224ba3f1933df626667bee1649c575ca67bed0b899232441aa7f22d27235268f93e4b892a369322c9133c978c89f4ca26fb87afc4499e33cbf48d1f466361ed365194a23dcec9)))))))))))))
(br 113
(br 119
(k 7 17 0x2bc50c348da160b3299468b57b544349125ca321a48ccc509725792648c6c9f42c5093f0f445aabf21e7393a52899444c746d0f2cc9125caf42ca15faa4459ce21e599fe8a9464fa170d5fa12ab1568b9422857ef70874451b42e468793e849fe50bac46e4e426064b88f42d1b12745c8d39d332324c9b25d5250a1e4e93e7f92527ca142d56c9)
(br 117
(k 7 19 0x36a1cb94fc50877469a72b1325ca6a69a7d7e28cfb25cff44d928594b0524a8a9224b946879fe50c3407d9a75354cd60a24e8ac94a18694a84aac21a8d9f64ba2abf24c21841c9e1a995484351f1b508af4f86493e84c955685972c341c24515444d326e69afe0a28e1a55972b317e4e939559422fc9b8895e5287d97e9925c9f61a0e2a4a1294a326c9d34cb9444ab59bdd03)
(br 127
(k 7 14 0x11543d0b3ecf71aa87a1673b4c50946284a33ee0a454919468aa85118688f44cfb4347da5658d1186cbd5228cd785897264b93dd1742da6bf10d324d788aad091124ba2a8ca1669a125195622251a1682b54d35cabc8ba167395f07)
(br 95
(br 89
(k 7 21 0x45c36a22454a934e7b1b132478da8c82ecf63688b5421c8b6488a8c322c933ee364bb251e46c8b6a9a646c992a542324e74f9ae4556b3ed1b2449734c8d9a6a12bcc751891c6c9f3ecd5888a982c3430c9345cd3284973ee1a122499ae6193e888bc54d36370b12327e4a509a606d3c93f0d6ac24ab09928ce71b552509a6f7)
(br 123
(k 6 11 0x50c5d1b2ad0f425112bc31d4650a1e23c97244a12e4a339d52444d52e4a135d564ad19444a335cc739d5f05)
(br 85
(k 6 12 0x1272bc73a2a6bc1448d1193a2a4f94282c34ae9526b857aa47db561a8ca2a4fa2650c3c87c2c4348f2bd0b39dab09)
(br 132
(k 2 2 0xa115ed5)
(br 125
(k 6 13 0x2366ba849f4443fa36c91258692e99a368ca2257972a342c2861b0f13d8da161ecaf35cd303d2350f2325d0b284a339e1aa9)
(br 133
(k 6 12 0x284b90d7a6c6d13324698d3244c345d118d9430d35446517444b98da8c9f91e6a92e508d588a325c946af05ee7)
(br 84
(k 7 15 0x2151731d5546c87a364595e739224b9a68f284649325c9a6a31231ae8b0f68f44e364b95e519ce2d26bb24d31774ca34a32bce7244972c2c38a8459ae47a4f2534c92c6c912bc9724a6ba36c3879430d)
(k 7 14 0x9e89ec5cc748caf2e636a111a7398e5c95ea30772e51731cc38da7cd31338ba36286268895ed51ce524d52bc82c6d424148ac4d1125d1b2bd46264e728d3e6b88b2bda70d11b445196a8869ec9735d19455421868aa853e46cd357497464d78990d46d930f))))))))
(br 89
(br 123
(k 5 15 0xc70fe4593e4bb24a926cd328c64a36889a70713d4c94673a84548a935d8eaf2d69e9cea52acb9)
(br 129
(k 4 8 0x39c6b9a64258f0d11924d1b26e7a85b54ab)
(br 131
(k 6 14 0x172618f45c9ccd549c82c549f11582a16c9444399058aa8c50946284a334cd78aaa4e71aa699af09)
(k 7 18 0x8dc145762a1a7058da3c8db54574a530e4e4dae463b5c46ce7829aa5793a46d3f1122a6a972414d52bd118da8c0a334c9d2858f1b82aa446c8d92f4cc8c8da4c976493a4f9a639d1b274af51848d1b4cdfd4235c49499274a12bcc363aa60a49dab0d2926b93a648612a511869aa4452f354a52e64f0b092b24d3354a593bec48e1a7d90d929aa85c2430dceab))))
(br 129
(k 5 8 0x2ace731c8793a699570d10f26d0b55a22d53dd09)
(br 92
(k 7 15 0x12344e2e69936d529446c54e0b156390a25daa73c1c39d072160a6ac4420d0726cd734ca1829aaa308da7d1334daa5289d2160e4fd1b54873c14d535ca541e230f09346c9f9593650a0e31d4654abc534c38d94d295ab0b236859a64d94a738c334c9b284a3294af42e0afb246899868889f5192b4461e53616ab)
(br 106
(k 4 9 0x10f2652b25cf727c2bc95a761e509eeab44d07)
(br 123
(k 5 14 0x9192e73a2e50a0e23d2545d232449b39ca563aa413a6d39d8eaf18ea311e649ced3192509a6ab)
(k 7 20 0x42d9287a46489264b91b509ce10b979ec4cc8c9128497454e78293a39c9727448c972750e7392705456222751142e2612689c160e1264bc154a31d0d23673831c932352582c3d1346e224560e509ed86a921a8d94669a121bd3a27e8f1330d274a15489d888a94560e2848f528a922a54a4a499cf0523d0761abc2bd0561bec43e2226cc94649d27d0b3ec5793e73c9586ab))))))))))
(br 117
(br 119
(k 7 21 0xf723d113ed0d20e559ee8d92e7d936488a3509724fa2211b429464d8654891b4ca2a4baa44edf6a13fe1a26439a8cab244f713749cff91a0e48c6d8a2364fa65074461e24a48a324ba0e4353e879eea18488d946629724f92e509ff0d85afc7d897a1c9f2acf74457eb30a128cff868a39fea32124e9727bc1cb33ed8aaf10747d0f1f64a819fec9)
(br 127
(k 7 23 0xfb294f746d0b14685a1a7bb4ce70fb468a3509726792743cf733d1b48c7da64972849b27ca3828a32e61a69a16444a148c9b64afc8d9a67388f9367daa50f2664da228799f1b5f992ab19309051a324d9f7054350942cd35f99eaf10972a162157252c1c51a168492b57a1a55992c5)
(br 89
(br 129
(k 3 4 0x324c518a5199307)
(br 123
(k 6 18 0x11147c9746d1927c9b275131caa12e473a8c50a2272a94629465cabc61936579ce9aa22bf42448aacd3)
(br 125
(k 5 8 0x1529928c4c946898e734e1a88afc51922529a65c98aaf146899a65299309)
(k 7 22 0x9726c9f41c12725479324d92e72abac520e72aba9d2361270764c444151ea92bb1313254a8461a2654ae44f9925c98aa313e579059ea941d525938f2415153149f4c9468985fa65430d21a4da364b9724e9462e586146915f94a64c2c5099273972d3192628e74e9465084ecbe2669935868e585c246493e89a12628a52a5097388b34d32ab))))
(br 129
(k 5 10 0x222394c587b0ccf18a72a947399f0b4350918b07)
(br 87
(k 7 16 0x1333eccf15269b0c08d30e36889f673aa61a394e74451e3ecb951afc11e51c357e5299f0b13a3948a98672c364a51b14309424ee364c88dafc615193e69a1652c245f99e146bf33e0a4ad8a52a12f710925d8a699724f9ee8884e9a64c936933dc9f446565494a314a94249d27d8707)
(br 98
(k 7 17 0x1233945f9288523d233de368c92e4949146445a3f1b414978a91b89afc39c931ce8b30e1a4783ed8991a3289a149d2e636ab08d0ab9b9f70d5fa8c518b927587072947388b48c8fc6c97156e7275138694a83c2c46d135750b5f94a83c245757ec9)
(br 131
(k 6 13 0x27d3b3dd1125ca926cd324a729252649746cf75493651845992a1619a70542c4289f92856d1f056194ab9)
(br 85
(br 105
(k 3 5 0xe547d1b28cf7)
(br 132
(k 2 2 0x284c9)
(br 133
(k 5 16 0x10539cc344ca304ca148b234c323ce728c5264e9127f1f27c9b2671386afcc9)
(br 134
(k 7 15 0x1ca449f645a47251326191f1b44d0f23644a1e44483224ca4691e89a471f24a8fa271539c4788f9367dc44e546d133d91b43e2a4fae49399e879268fa264e9522e43d932479ca48a3e7393ebf92a8422b475f91527d9ea3)
(k 6 13 0x2468aa266491146e7ea913d9288b8a9864db944d49b454e527e0ab92362fdca61a845ca4ae70a92449f1525cc157e5090544d9ea324a489424d93e8988f2851526d138290544d727d9cf0f192a5)))))
(br 132
(k 4 7 0x24a5192586a167b992bf)
(br 97
(k 7 16 0x2fc5ca3c8d9321f67bc15731107b9ce3ee4682ae5caa311b479ee6785099f055f9f70f23e499f620c8b4451b4ac8dc7ce73ed324e8995093e698c591a50a0a4b9324fafc88b3d470d08f28c975f93a729930b)
(br 95
(br 100
(k 4 10 0x8f264f748c9e8da4baa49f43d1326d0b)
(br 133
(k 6 18 0xf669a1ca32e48b23451a3ce75492339ca326f1b5093322d2248c918f92e47cb92349728c914d8d34fa270d)
(br 135
(k 5 10 0x27c33e0a23e1a4ba262151f8d899445368aaa492a265c8fb8d93e8c9eea1)
(k 7 15 0x25c36a149f0918aa45c3433e0a459727ba3e4a21c4ee4a8f21a7ba6497c7e367384699e7b9ec21e267ba3c9707b2449786a6c7d9727bc7ca3a668fc6c73a3e8da4e5460a998888f47ce725d132662aa90459a62773147cb992c34f71a68f8d845c34d34c91b8c92534c45a3c998a91b89a8448e1a898b5c34e58d9a647a2a4892e73a227d899465423ed72a3))))
(k 5 14 0x57c8d2851926c9f25d15050c948b235154993e4ba1f0d2949bc4d0b09b8d946729ced3))))))))))))
(br 119
(br 95
(br 123
(k 7 24 0x1f72305c95642a2245c8ccf5193161d364892657c6d190b910ac526c915592e8cc3c51a331718a4b99e8c89124d1926cb98da7c4651aa1236c741c50acc889167d8fb87a2e489724b9365095ea9424c9)
(br 89
(k 6 15 0x11b0dac5284c91326492f444c733e4633c639ec9124caf27e368a9ca49d2346c9f325430d1693ecc9454a186aa45069b0b0913ec938d9ca265528ca2a5093e73a16ab1563151926cc72acfb8da1709)
(br 87
(k 5 12 0x13263a1a48a8cff17251c6ce7132fb41c3fcfb86a2e50a0e73a130b246a9)
(br 131
(k 3 3 0x212c529b0b)
(br 132
(k 3 6 0xa324e4c9467dc6d0b)
(br 84
(k 6 11 0x39cfb244971f70f26ca10a38d9fe7389bc6ce785a2e0df1b1962a24a235089b39c9125cab42ccf445f62661f0d)
(br 133
(k 5 14 0x11b05d9292e8c93f4dd6f8da8d0f07b22d0f4292e8ca85171429f3243d9254de367faac8bb3ce7)
(k 7 14 0xc52e49124c999fe88a4a9f4644358a5c9231733c7f99e92926489728ca8499a364f94209f3d9230d46c9b5185cc6e2e888a18799267bec8d88b26d7264860e1a469fe7dc6d8a11a5c9228cc6e2a46d3e1ec9d9f71b4551933cff27d4210d6288dd6d4233e4a489fe8cc8cfb2e5463ed1b2467da649b27d15879ceab))))))))
(br 100
(k 7 16 0xe74447d13b353fc52c933d84da1299819259192339e3e4f92e7d9838b94b40c973ee1622ce725d8a508994248b25d0b3ec9f274a143cff5582647d9267b8da06b324e928d79da4685a3e4b93a7faaca143d530d)
(br 89
(br 123
(k 4 8 0x294972844e93e50972ab2bcfb123559f6c5)
(br 131
(k 5 10 0xcf5349d27d0b04e72a2a4ea84739ca62a8c8aaa48ba2a509465498eaf18f09)
(k 7 20 0x9714b1926c6ac5c9d46c2e5ce5355d8c8974d93a2e49d51c0c31d1551a841724ea2b23739430d07a4b942a90c733e362a63e4b9ae112c74c8b914a6d8c852972549b5364e90311692c8e1a4f94273aac25cab369128c9424351b67bec6a9728b93a4f942274b945ca127d462849d24acf2e5563954a7dc2c459524349d294d7639f6af21a4e9ae55c244c9aa8893a5293e84946c5)))
(br 103
(k 7 17 0x46c4d9fefb0ab49c8f24d1946d1f6a9232851f4561b03081c8d168b9f70b22f071428ba0ef71521dd42519fe4ad1f28c86cdc9339c1e44b86a849125d19445aa4545d28cff2a4b9529ee1428a9224ba2252c8ce7464ff72a0ec7)
(br 87
(k 7 15 0x284ff35cdac72e46393a4f972314c751c6ce70c56bbec638a1274b98d93e7f9ce7d8fb3fcd5285470d11a4e93e2234d2e4e72758e868ab3ecc5a58893ed4652dfe2354b0b0ab4c9f68a9caa910b3ee37090c72a61707)
(br 131
(k 3 5 0xa92750f424d5)
(br 85
(br 132
(k 3 3 0x10d3ec46d8f25)
(br 123
(k 4 9 0x9728c9d3bb1418a81d3519284da4e952c7)
(br 84
(k 4 8 0xa3284e726e879327f93a529cec7)
(br 133
(k 6 17 0x18e45c6ce740cff28273ae48da06395031ed8a994645ca6c9d27c91a4a31e368fa324e9fe4fa8424a9bc34e74649d63972a33ecb397222d424c9364e9f64fc3ca2a9aa5)
(k 7 20 0x774543ee36b92749b2065cb9c444d7a68ba21ed586a4e8f9224b83cb14913d911818c1c8e3673a324d4e74d91b4eb1c0f2774558a2758e7390d46542a327a3149b6b91926a459ca8aa32629426d63a948698a13b1b4450d639ceff)))))
(k 6 14 0x819fed713a8aa366ba1f0d294f72221270d3951b45c9d454f72854626c509fe73a4ca53dd8eb9424d5))))))))
(br 100
(br 127
(k 6 12 0x284f70fb44e0a1e445a4e7399efb8689b8791b849ee4ce16bf21e529a66b9058a98a8591b3dc999ef1343ca542e22ab)
(br 123
(k 7 21 0xa34449d2fc5084598e7349cd708b4c99f2324d1f25c4592f1927d072baa127aa359845c641b58e46d3e4ec4556222ab8796b4f4c52ad4a0f64451e49a3e4bacca103e942889b67b1b06d88aad0f2743da94a3549a705)
(br 125
(k 7 20 0x10508544d164f9864d493a364592646a2649e164fc349b39d4619e9919e8f22723284e728c6186d3a99e8f9370554afca521a5086d549364e94a10b2747c9ac64c344c9b2a57e0da89c151f464a56791342e1eab1562ae1b03093936899430d5191b5594b0934c45d7e4f94227ce79384c9430d81886c9ce72954613681c6da6858519864fafcc5294ab34e12b3)
(k 7 19 0x99434c32464d9428891523d17286268c93e85a8c5f9863e92e23cc33151325cd7455032849f10325d1345e224fa8e1ab318a4f9426ba950f1ae5988b24e81942a32064ec461aa91aed317e619ae4e93d8aa1669c1c5f9ae46a7a166a327428c8b284c334d1f59c961a87a1709))))
(br 95
(br 123
(br 127
(k 6 12 0x2566393e31d4689c6c44e371114d8da266ac3c1ccc744463a8d1744e36a9236af42487a0a5ca12d3)
(br 89
(k 5 13 0x26436b148fa2e509caa930c48c9fa6c6c9ec4454b5c3698a6babd090da415134467a84c1cd3)
(br 87
(k 6 13 0x4ac369124ba331711a3692ea135c5c98a72c4447aa42e519a6872b0cfb46c3c7d9ce6bc2472c1cc7)
(br 115
(k 5 14 0x1564d98a48a3f133ed0527c618ab26c9f9ec949ec44a9424c7)
(br 131
(k 4 9 0x11343c4f9432b0e51eccf91aa5114244fb1cc3)
(br 99
(k 5 13 0xa92e5091aa1324d91272a3e98a128cc8cd3a69726d)
(br 132
(k 2 3 0x46a9ad5)
(br 84
(k 5 10 0x12508da6c449b3ec7d90a4795f236619b64a3ed5f11e519f65ca362229b1f45c8f28d324d9a705)
(k 7 17 0x11ac50ba89a2e4d93e28c976bae445c8b1259e8b65ca4d1f25cd77d89147c976193e4f4c546d198989347c9769a8462973110c58d9226795d20a8b2465610b1f4f87d88d9b4e5629232547e322324892667aba6ba15362149124ca347cc5264c35096126d1f3151b3ee2688aac29a235168c93e89a2261ae4c55586d508fb30daf0f)))))))))
(br 125
(br 87
(k 6 18 0x296992448f34cc347c9746425ce786c2d0f35c8691e72aa4b911e49a324d972519ae28ce726e1a72aac444e734e1a72bfc4961a85c24c5)
(br 89
(k 7 17 0x1a73d3148f116994644b93e4793269c3447932739a6123818dc5c3f8d349c9123e367293673a32a3141939168f95647932519ce69a2f131563fa3e4b942619cea912b8bc450b23e6189728c994bd1f3949f464ab6294285c244362ecf)
(br 98
(k 7 18 0xc325ce53fc49ce624d1661aac1ca4693e7b25c9330e1a116619ecff8da3230d368ba8c2464bd24ff86a2e73c4c45d46559ce6b94525f2524d1327cd74ace799c2c51a3273a3711236509366b92f0f0559ec5191a618db2325c9f142993fe1b09)
(br 132
(k 4 9 0x6d1a93e8f9ec9730e879cf0d42c86a16d5)
(br 84
(k 7 16 0x12511e2357269c6d1f25cc30ff2352b2ac8f86a3e990ffa39228f92e55a6c28cfe8f92e7fc5c5193110d4ccf6371339c1a91a8f93621e1a436371108786b3c22e9930cff86a230f08b25c55a84d734d0539e668799f0b)
(br 85
(k 6 16 0x41451c9ce730c9f47c939ce49e3ea11428fa644791a619462b9262149f395731926c51c4c92a4f0b12689972ff095c6ce75cc4495986cf0a126527465aa4da2647d2744e767fa22859870f)
(br 133
(k 5 14 0x11f35c264ee8ba8c9f39cff08722c9125c9344d4222692a4649a0ab94d93e6ba573343ccf)
(k 7 18 0x22649a333330d1b39c9f14d39e3e2149f34d1f48d252e52b8d8851b4972662e48d1724d1f25e3227e91a3e4b972e589899a2c9330c973fc9986a848691b0f661a4e73c3542435328c93612e73a84b98b893c8d1b4651726dfe28497264e72449b34cff4f47189a8c28c9748d134651f39c27e1b1b5cc441168550b3c4f9ae394939864890d9291e4ba328fb551b21a61a64a9abb1735d430f))))))))
(br 127
(k 7 18 0xcf27c6388a9224ba2dcaa13145c9aa8b93e22c9f1425cc5e3645e266298ea30c7354cf51c448293667844d433369c34285a662c3c4d98ae729a19ea31af3386c2c67a368b898a34b9519364cccf44d1b28c9b82a1a28e224bd11879ce85aa486a163549f3150b39d470918a6ba2648d1126d0533d2b282848c536a22c742e36ab236355a67390d8584d942d342d1139e0eaf)
(br 115
(k 7 20 0x459230d629428c9158b9866b93eb30895852789aac2358b1113630c5991e4c9748d24649c3446c64ab31d42a30e54ce268fa324da2e4f99e63ae4559466b8a3142b347d1727cc533cd717a670b22659936174b39e98e435324cd2347cb926c59a3e5cc5d1531d0b88aa49293e859ab0924e48a32509866b82f394c3918518bd33424a98597255abc48d1322a549665c9aec31cacf4267b07)
(k 7 18 0xdb0730ca327c4fa1ed72468b9ae41c8f1ab13244c725d0d4588d434c735546a10cf246d344c978388da3e47a264db4c97878a38b826a2687a2ed35c8d3618a343d0788aa48794254986af0da5055289986b311e8396624c9f25caf6bc2423d725092663a128995e59aac23d564bd1145e2628e0e4f95ec5)))))
(br 123
(br 105
(k 6 14 0x21e40cc35594d4da0e45e267f946b908f28cc345d7223c5c91e4b9564ca3ea92749f5988f739fe47cfb45dab05)
(br 89
(k 7 16 0x63abac508f88a744cb3c4baa452a371327aa119e7d93a4fae4509366393a5c93e8298a7da8c638f230cb928ccf294a172c0c9189d2e4509731b82b5d091862758e4159e4f5421b53d528996b97284aac8d93288a0630e7a4e93e899425c94684c1c444e58292546cfb4794646dae6186d274c530d1183a12af)
(br 129
(k 6 13 0x18a23689a2e50a0ea36193d6798eb929aa942473861a36d53949b27ca35c85cb3ce539d4254a124d58eab)
(br 87
(k 6 12 0x4dcc7294ff39c8f18ea318f09156739cab90c52a58667bec61c1c91a6a638a34ea1e28d4254a128399ed7)
(k 7 18 0x43ca53fce733ca32260937298e50a8d0f6b89726c9f35d9e08b27e5689bedaab923646d9e73a328993e7f8e751a22394cf27d1339e1e395132941f7232849972a2652b5d8a48c9b4448ca14a11fe4c9eca3294e727c369424e9464fb5ca933d8e31612ab0d75c99e89c1c7d93650a226299e8b882b951744ca15180aae49d1364ea1f0554850beca913a43d8a6ab94c72e556316122e60ec3)))))
(br 127
(br 87
(k 6 12 0x46c45d1f6993e63a22b91a6fb1f65c9a62e5aa2e61b0b11ea9041b4d72cf18e54a226790b4258b07)
(br 106
(k 5 12 0x48c8d47c9314649a271b42c91a3e499cf0d4651743c95a0e8bb3cc5)
(k 7 17 0x2850f39ccf34d05434a508d26cc74651746da6445f624c9f3153545d152a4a10a18db1c8a9ced35194d23d1139e1e1f64d9426b94b0567893c44d38688f9367d93f4d19e69c3616b91a68290533d0a534996398a2e4c52751513a5ca7e220c7275af1b4443d98a63c4c72952fb33d460b92a4cf829f71b879393eccf858c531e1a314b943ca573a12ab)))
(br 125
(br 87
(k 4 5 0x23c4b88f59b0c52966c5152cf)
(br 89
(k 6 16 0x4bb9c992942653d6798b1b0cf264b926dab0319f1308b973031fd9e6193a4ca84678c52662e4e8cf8989950c34a31056794251aa44ad1f4344f68e8bc6d9ed307d739a70b1aa6295252b9509)
(br 105
(k 4 10 0xa318635d4243d368b93a46e2646e0651ae509)
(br 132
(k 3 5 0x879ce81b0ca5)
(k 7 17 0x13123c6aa5c9b44e1e738e781882b9d4627ca32229721b1b14b1708b49d178d9264ba750b43ca122252a0a73a1ec56bae49390a8fa2652882a2272a5ca5629865192543451d4f91c6c8da749b39d11272a56b8e512ec3878e535cb912b87b0ca385aac6b89588921c97ae91a88a070f46c9b44c4d93e8992e27dce8b9430d2be899570542d72cf21a5093a43d0542d9e52839a64559ce85a8d86a9)))))
(br 115
(br 87
(k 7 18 0xd5264a5454a105a6a91931ce54bd1193a2a4e98a52c8c4d94659891accd792b4c6aaac1aa47c3533928cf2e622518d72849f8794a4fcb931ca555c2c889a6a91428a94b0911e519a6c3085ccd721cd9e8795261a1307)
(br 98
(k 7 13 0x86c44d52d2133254460a4f91521a4593e61a66ba4e90d1732b4649f6a8c3454992e4c745c9f81acca511e6b818c349d35c9f8f91327e1e1ca99c942361a5cc4463a3e4d9325cc3e164649d2e4a121a5cc460652aac35d3b07)
(br 131
(k 6 16 0xd327d111aa8bc0cd7052a0a971a681c64a99e93a4f933898d7888e534d466789d87ae435cb382b0d09)
(br 85
(k 6 14 0x2e49d1a7251728a9af11206a3061c95114649b27d135cc3c46a94528519670d5cc2c519665caa509047d328997e4e8aa0640d1542d528494ac7)
(br 132
(k 4 6 0x4346aa74a145450b0ca5)
(br 84
(k 5 9 0x2cc285052ecf49910535d72414cf598b333d463961652c44d3)
(br 133
(k 5 9 0x136d54444ea8ca5262465424e97227ca128c678cf50d74d79289d8894ab3)
(br 89
(k 7 19 0x47c8f88f3548925c1ad7361244938ba32244b94f93b274540934ea3e50b1daa8ac4cd727a44a4a4f5424b9726b93a728699aecf8a93ea304bae46392e9d28cd793a2a4fc445c8c730d3a25c9931c9d8b84ad239e93a4cb550d30d428a88c92e49b549b275154f89d26cb925c9f2650d699af031ae8292540d0544d9e3950535d16a5)
(k 5 8 0x103142d36a8d58890524c9b936d527c81a95461364fb5430e07111266aa0a4fa8e1ab9)))))))))
(br 87
(k 6 17 0x479466bae4cf0d74f4da889464eacc9f14235d328c9368b93a4f94688c2c2e5a64fa2267c3c282b363a944caa46a9465498e67aac6b94b0930c91946c5)
(br 98
(k 5 10 0x8193a5198e85a264f89727426d15286964ec3d1328d56d7)
(br 85
(k 6 15 0x2e49b31c9d858a091eb931ca12750b878919364fc2e4a2a49f88913678c7274a151b5c33cd52749f284a585927296065cacc275ae52a0709)
(br 132
(k 2 3 0x69b1ca5)
(br 89
(k 7 15 0xa1444b9294a0a0a52882926c74c86999f0525cba34c2864a82b3e7a4e9255193e8992588c1c699526b8b91b69a4e93e8888c93e82b3cd72a5424142742b9c92e4f9525cb4d465054b0b12e6984c93ecf35d1185c346b8d742e82264a56798703)
(k 7 14 0x699324eb0c28d3a8ba2628c859428a8f69731c45d8e4da4e0e4bd1b08b51c1c24cc325e9a52c2c82a7dae30c9720e8d94a4fa16d78188da2e8aa0ec71264b986d740c9f2961e44d252a49721e8593ed71af038690f4350b4150328cc325daab9))))))))))))))))
(br 119
(br 107
(br 123
(k 6 13 0x31c9f3149d33cab28c5cb22ad18a1f667a8d82569525cc4444c8f55a1656c242ac919472172acc51846b149b2b4a92e4b3888a32b4a12ce1258abc3ee22c9)
(br 89
(br 87
(k 4 6 0xe712e50c2c73a1b0931ca5)
(br 86
(k 6 15 0x24627ea927cb18d9824ea2e73a06324973049d45e2651c34458559268f932c92c4e7929ca51c242acb18d8c9274a52c606738e544e130b)
(k 7 15 0x1ce4fa2258a2652c54495961cea94c8b14da2e4ea2a39d3e2662639d4660c3430521445ca25d1331ccb868cb4449f1529b2751333ca139d570b0a13066e73a2309099494919392340e424990339ccf8f92e29e92a3e7d2aca932e36264c14f8244cf4d9f4ab24ce725ca932e162452724d1f39e2e39d7547d0b4951733e264951f31d1324d0339c9727e12c9)))
(br 88
(k 7 20 0x44c267312e54a8991b304e77fc546592e56926729fe1969b919ce8b9728a93e899232468bb2d1339e1f0d24a739728ba26196819ca5ca26a58a92339d172e51527d1386c2c285033fd26c72aa7390f39e1a8a98e8994272c2424684a268792e7fc349d639727399e7daac8a89345c9b394c11268b9830b27ce78688bc34e539e12af)
(br 99
(k 7 16 0x48d1303fd968fa26a18aa22b9196888894452147c8aa2672a94a127616ab2464de06a321ea913f46cb947c975493646d3a48e26609232e54628cc57fc34459324d93a5088b2649b274c186abc8d92e25e5244e164da224351b2649b4455e609fe81c241ed564e982c9)
(br 87
(k 7 16 0x24249b14a92e4294b98bb9439d212e51f26d564992924c998b93a6084b9324d95afb24aab4f8ab24d1f25ce72649b3061e1324e972cb54c340bb2145c9d72855926c58a8792349d4f9421268d93f153954a4455a242cb197111171b2644ca6d17274c122e4ea7e1b0b09d55a1e28c9950925454a1859cf09)
(br 86
(br 132
(k 6 15 0x15924d1744ca339c4bd925591e869ce1b52642e3e156c9436361b5321fd3e89947251124ba3e51a3681a2ee5)
(k 7 16 0x51ae4973049f26c4ce268f99e4c9368bbfc8793e519ce679ca5cc441cdf62452147ccfac8cb26d2632e2e24cc145d3a24288becab4f849aad173062648d1b3fc1fd36fb44d5207ab9305172751339d46172495264caac9b25ce7127133051787c34aaa4a6093e8f95552a364ca268b99e5549739cc146cb9889332ad1b242993051727d13444e786c2c26c9f13e8d93a67a8d131cf0b43c87b061b03))
(br 85
(k 7 18 0x141121518dec532446a464f9965292e5c8ff27cb926dca5499efb1925c95249a3e738738d9324d93a8a93e25ccf898fb23c9d454931f6b933d4632d1544e1f0d0929ce3625d232851f2e49d26cc9878e5325f70b1264551b1464ba3f132750b12e50a230f27eff629cf09)
(k 7 16 0x72c444d9ce4fc55172468b9cf0f12339c9f8a9cb0b44c4f525245171ff238a91b48d1727afb88911494972452140c9d22e92c8e1a4449ec84991f71b43473a2267c5c9d89a8c1cea345dfe8a9354562222293898a35099e24673a744492e7398a658cb49a2aa319f138690346c9d4361e445232848aa370f39e16b932448e2a32ca386839617154361ea921a4e9cf09))))))))
(br 113
(br 99
(br 88
(k 6 15 0xa3c8caf4249347ce746c41a645548d49c9d47e461ed266092e83c3c3692e59a84879225493a50a364992f131230b1cf03)
(br 100
(k 6 17 0x4ca232742d1b48c8da072147c970e78d9238f92ea92844992250a164ba1242c97285530711140d671911e4ba07132750f1114865e4964645a3e4792e83a168ca12c1)
(k 7 20 0x1392cc914449925d1b8a859ababf84b1448a12244a34258a4e86f28d098aa264bd1b42d1544d430d09923ca332d0b24d1325d1b454a12761aa91964c97e39d2942d523151b50a264351b464cb26d830f29a15e519671585952a52e42962a39d138690d294cb549152a50d44e1f030918698a599428995e5c94a87a1307212f7)))
(br 89
(br 88
(k 5 12 0x25ceb21290926559424f863285d673afcb92a4f7)
(br 129
(k 6 17 0x8725caca424c90d4558a6ab9c9d0c1739d63059284c2c2659275a7c4ca848a916b918262a8c50a1264a946a9425caac6aab464aa4f7)
(br 123
(k 4 7 0x1233044ba0eb495e84972c5)
(br 85
(k 5 11 0xeb45519274a127c648f24e942629aa9fc2c5fa168a9328c93e4e9ce50c24b9)
(k 7 18 0x22ca313e7594697284c91aaad1724b942569930b1259d893b249790a3685a3242e2e8a93a4f9462654275c3445c9325e4e8d8a32bcd58ca2a7593e2449727ceb508eb46c9945d1527ca139e16bf091c6d2147ca186848e3673a428a9470d2857e529726aaa42772747d924ec975fa362fd1b4c907306322fcc58893d4362e4ea2a3251b274af39d3e508c5454a185842ceb465155fa7d463254b09)))))
(br 88
(br 92
(k 4 9 0x9ccf50740ca543d132ad0b)
(br 129
(k 3 4 0x10f42e1acb)
(br 123
(k 1 1 0x109)
(br 85
(k 4 14 0x48cca46a170d464a124ce727ceb3fca90f6cb)
(k 7 22 0x27d1317e60a8289bfc8fc2420e3222caf9188c9aa92afd2222d25106af909194988cabe3e244939d6bf4ba3615f234c8af24d1b48d363ad238b822c973da36bf47caf24c60c5e1e13690a0e4995a57b2d3a4653e25d1b45ceb898a3a1e8f24c9946c9f15e3a93e4b9328bafd421072373c345f9ce8ba267f9d611a8d9424fafd17274cb39d1386a130b15e7f91b43d1725d7ea9)))))
(br 95
(br 123
(k 4 8 0xaf3051788942c518a579266094689b54a9)
(br 85
(k 7 18 0x1324fa4a64a3265c35152bc459464fb14324e786a331328486a4a919224f92673a328a95e65c446595e8a98a4fa324448d44c9f464af286130f21e569464894273a228c93ed52e46a95a7f9922b4c539d1527ca132cc986c2c32d13aa9227f99287946509cea9)
(br 132
(k 6 16 0x2b5fe8724c971ce75c6c86982629469946456c5c8689125d468c9d71318a8ca7c39d2745c9f1a49986b2445caf65946a115b1124a8899256c2c609428ca222868e85a270f)
(br 84
(k 6 17 0x2aa2147b3fd1791a167383ec8ce70338f908e745ceb32e365195f39c46e2290c8cff45d32244ff8a88b46cc925cff45e2622caf5087b87c34b9)
(br 133
(k 6 16 0x24a654292f0d2364b93ea32e51745460a2286b14c921a5c9aaa132c6498b0f132ff0328866125d164ca328a94225d1b87972af)
(k 7 19 0x12744488b14ad32499a4e4462622d179296b4892618275a22659aaff24c19a2688c8e424c9ce3acd50e745a2e48d652132e364f89f24d1939d155198a244c92651527d4249cff28ce71d71526692a2b2124c45a5c73ac71b22a51982991ff192855e1598b9228dab491a2649a4e64a2a4c98a57a84316baeb27e1f0d))))))
(br 123
(k 5 8 0x212519d6c5304a921e5c9d650923495aa64952ab)
(br 92
(k 6 11 0x46495c54276329f14260a8c529ab0b1aa4da0e4e9d68190726ceb4fc3c3545328d16af10f459ceab22e7f9cead)
(br 87
(br 84
(k 4 8 0x11512e85a370d3ac9d28507)
(br 131
(k 6 14 0x11b2650948c6aa231926c9d27c85bacaca84509cea3122499d68d93259e325193e85a9491a224e92e4fa12758eb909093ad8265c3c8793a51a1248d2528ca53ad82ad)
(k 7 14 0x8b4849b2acc1274c51824c9373058b0913a22c60a1d1f2649b2768e8c92527cff73c346aa1a4d93a2ad0d6298273a8c12e4d93a4fa368cb2cc186c3c25d0f274a386a1208d91c3582ad18a929aa4951908d459264f9fe75c5509908e7518e72861a32d5b0b)))
(br 85
(k 7 19 0x3fc4b926af8c932e470d097628568f649d561b09464929aa9b15f46592628c5355169d45475a7c86a327f88f40cff25d8b1311565a8425ca16295a6aa9427d8a86a8c24a495928b24490bac978692184a324d93a8a93e4e4c5899430f02c9428b25c9d3fc9f3250d628971aacb5694624a509aac53254b0b02524ca1265164b93a7f93ee71964e9264d942a9)
(k 6 18 0x43d0b42483a3284a37153fca33244ba0e25d0799a4e88932499094ea2e8da16529d6434a53050b92886a1675a5e462162cc944fa1281c361ead21a5192ea9)))))))))
(br 123
(br 99
(k 7 16 0x10b3044697e5893a50b94c522223632234b38993a5094aa313662c3c498b32849d8594658abc88a324d93a18b5d276265088d96689c45192854a2349d28546ab2a444e6a83c246ac0ca2a0e44d0798b249098ab9)
(br 88
(k 5 15 0x428bf7da0e19d3649d2341c9b899268494a19e8f4862e4fa1f192625cb9503282d5)
(br 129
(k 6 18 0x2acfb2b4c1274a342d0723246582509aae5182569f689972559268f88f4b9464d93a4f9428388b2b4992a49b44c9f8887b42d132ad8ab3)
(br 87
(k 7 20 0x1431910e5f92618e3e4ca365c9aa4d8b35193a394c53553e52c442324db049d314a12fdd70f1125089d27cc57594aab09b6098a4e9422649b29462c94a1599195f8a555c2c3549d294fb88aa48c8b345c9d42ca162c2491a321aa934d93a4f9425289f285464961e355523ae1307)
(br 92
(k 5 11 0x235234850f45ca341c3cb3cafa0f3d226839078c96654b941e5cac5)
(br 89
(br 132
(k 4 8 0xbfa3a0f192947d95651a2e4e8c94fa16c5)
(br 131
(k 5 11 0x649464c99e4d93a5295250b9423251afe4a52992ad)
(k 7 20 0x8923c9925e7ac929a75a3648a3e4c92613e4bb04937d92346cc5899462649f6789f4d93a11947932c926d4a50b944c93a5299e1824f92675a0c4457e759826592992ad1458ca42316464887d21cad4b92675a364c9454f9364ea2650875ab49329462becbf2864b0b12522c9727cc95693a12e4eb94c588830a2c972649b274cf898c919e48c961650aac1928d94ae528e22a9)))
(br 95
(br 132
(k 3 4 0x11155a0ec5)
(k 7 19 0x2e24b9257288d629331146488903070cf266228cc5ca11f623467c4475c4e461aa51bed264ba0e4c8733549325c994f88da8e2e64ab424ceb8c9925098b0f15a75a3264c2c5dceb5accf24c9f28d27929363ec9299e93a364cc8c64a4491c84934647da7c9b888c91ca64ab45199e9926e263552528e8b24464c4c45a4c929229f2649b8794226ceb464a132616ab09295a8d9368ba2683b9622a9))
(k 6 12 0x25ceb12285bec85b95071aa990fb27e4aad1d6929326a89191a8c4192e4452351c5c7d9d68895a9d15a20523355467d8ad28d364ec4c8ca22489424fa264ca2e60a0ec9))))))))
(br 100
(br 99
(br 134
(br 96
(k 6 12 0x233032fd1b4948f12e93a07234249190e4ba5248c8749ee28ca1281c8492a4e8192f1f12585c1c84a0713)
(br 131
(k 6 14 0x10b46c8f24a85c8c6545d3da0721464974248da322ce129312f46529424f64999e9092e46d0354a6c9d43cff)
(k 7 22 0x9faac4953247a4d1f25c459114951f2ad33230a5a5e9097e449ec8b4c91e508858e5379168f94299559273952673c6c1ec8342d2123650aac8d2369326b1f4cc0d190ab2a48b23497c8c3e9531b40c46c7d329b2229d12733d1b2168d99eab216aa99e9347c54a6c39e36469428fc0d3313132ff11b44c8b9aa424be3e4793a7fc248191f0f)))
(k 6 11 0xb326513133252845fc249d0306327d599428493b073fc5f9fe8d90b429324da26ab15689982839cf0f))
(br 129
(br 86
(k 6 20 0x2756f24c59c848d48d1f3fcc126667a5cb7a3f1b264e726c659fe4ca3273a7c65652909fe4da3e8daa4609fe4b9528d9324dc4c8493288c1d0f0b3459322acc14d93f0b)
(br 131
(k 5 12 0xb32134d0c1204389828ca3690c249933ca90993aa6d670d)
(k 7 19 0x62a3e4ba3650a324d93a849fe2644849327e228da268cc359eab232c102d89f439229492e8fb04cb8684b95667c36320fa4c9268fc34ab4d88da2c464fb0d314ab4849327c24e1a62a6424e1a55a6c4cbae221164b99f0d31626314a1529191970d315118487298a8b27ca5424992bac1285ce5b46d1828f88b4ba36509970d858107314851f4c99650c3552b3)))
(br 86
(br 146
(br 131
(k 6 11 0x11b45d1123647a424994a4c8b3264a532ce74fc250f2a432d6685a2e4f9ce888bf236a93050f27d17444e70d)
(br 84
(k 5 11 0x16144d4d11b42d173991e4da3e89a1e23690a3e349264dace9b0d)
(br 134
(k 6 17 0x3044cd1660a2267bed2318224ccf7dc850b47c265667da4665a3f1b45c9b07b3997e73a7d0f44cab)
(k 7 21 0x4a4ab23d2324f1b11b45ccb23d0a9f26c8db3c4f99e33e2e659f70b0ab33cbf264cb758459264fd1617110939b92f4590a6093e8c8cb95a4e47a161665f9833b42cfb8da3e2cd4a1968b27d323ac9347c8b5590b2952947c93264ab10b27c8b2c956cb4d8c12ce27091364f9562528b9828da16fb5fc3c252fb5f9664fa1ee7))))
(br 131
(k 5 13 0x4eca946d234849d445173fc4c9ceb31328ba2273c2c46e126793288a2e73a7d0f)
(br 133
(k 4 9 0x4cd1b26499a3655a6c65a751727c90c4ce7)
(br 135
(k 4 9 0xc113e4d9268f95625d1b26d3a54b2ce7)
(k 7 19 0x7f25ccf2ac7dccd11127659664b9572124d1f1fe499564588b304ff23cab7dc244587f22ccf599264783fcde4255a3f1b07345a644992e44a747da428fab24e9562c9269b0b5a5c994451f24cff659f611667acc8d32cbf48e362253b1707f26c9d33df6e712e3991e499564e99e889327f9363fccb2662e73a7c738b333d172fd2f1312e3ee6663e428ba3e7396f484fb47ccb8d91b39d3622e26a9)))))
(br 131
(k 7 18 0x8ccf50f42ce709727cff869d685a2673afc9182427392c3636205414b88db95d6434bf4c93723647a4249cf50d8c88d9f439a324b9270d4d892a631b3ae2e18a91529294f6260fe46e4a8b99e499330d5087523c8691e714449da4c75a365094a9113e9744c9925e5293b4bc649b1293893288c5c8bb061273acc2662aa36879fecb24a3992e8b9ceb32761aa9)
(br 85
(k 7 14 0x22c1973d2749f2949b8cb94a933c929164ba364ca324d8e52748b25d1f26d1b5484b93a8b8983692e8d98acb87c34b297e49e3652996ff08b46d198693a4349d3fcbf4f88b49626659f68794b0b10a4592e7588b4c8978c93625d3a13ac526e224349d8985d5282524d3b2fe1e2761709)
(br 132
(k 7 23 0xcb3149924c9721b1944ce745d0b0759cdf64949da4e92926759f6362231b24c27c836591e4f52327295ca1fc45c6c3f9168f86a4249c918f91f22c8f4b9425f932434a51164ba3cbf8c93611f3d264bf1320d4998dc362e7389e94a8f45c99464a189852b94a13eccb1b616b32369d9164da428ba3e4ba26c1)
(br 84
(k 6 15 0x2fceb42c99a424d9fe194cb445f64cccb39e162649b32e3689a1e508fb4fd212fc5f9cc8b25d1f45c6593b3951e48a16919264da428fc6d13285670d)
(br 133
(k 6 19 0x11b86afc868973ac7b266420f5268f99e8d91b25ce74f941555394849347ccf46ce71b439d170d8c94a4362e27f0d39ccf89942659f6b3)
(k 7 18 0x4f636b31964f9295993a0eb27cbf2ba3e909758d94a49936b31668f94aa127632e533c67a2650bfc09e8b2449f25cff6583e9264fa3e25e73bed2333c9f39c9c9707d3f916585595964a565222648b4787f4f85fcde4249a3f1b1f6919129497e739324999e1fcc533c8b07f21c9922ce68f494bf24e37171164b99649a3e8bc6452c878d9ce4ba6c8ba3646d32a112e67c4d670d)))))))))
(br 99
(br 103
(k 7 16 0x3042628d25d1127582a313a54acc32952a12e45c8a391bfc22e4685a364d86524d1f4662a25c8327582549730d0a14649d2a61a5cac445932909264d92e8ca224e9065491b464a97f8992a4394a3a68d586a272585aac86899599625ca224358255c0c50936089a8dcb1920d825c9522cc832a4b986a2213a85a2652a84a92e56248d112a60707)
(br 129
(k 7 18 0x1ce3ec34536831946c9b233132743eae446cb94561aa9153110918c9ce8aa366288cb54c559952464c58997239ccb88a8c889530f04bb04a92e62a8883392e73c5513354a92861ea522a1e4a343d32ab1395991e93a3e859567f92e11e909fe49a3e5495673d1e1a8a90d8990d5c90d42d15878b34c4a92e54ab10cb46c9944c9b3061a62c24132b32c51b314b986a2a89a2224e1248d463558307)
(br 92
(k 7 16 0x29b152260d4a125ca928d138acccbf1ca4662a4551926ca132d4622ccb5797e54a22ff0c12bc7543cc5999fe53d662cca189a168891b444a9519cf0d075868cb2cd1339e36b12326083eb95113150f2a62a43e1b07)
(br 131
(br 132
(k 5 15 0x9d9222fdca4b93a4d98a57b2ca344cc1444a51970f)
(k 7 16 0xd53944649ba69194eacc5f9373169a45632a11622c51a4ec4c918e55896662a94305671125e8596652923608e511ac17f9364ea22274a530626a31270f0912750b659ca42c9b2649732d19598859fee52447fa169325c999322cf5ac39231b29e9d315424649d888234dec12cc9b2754624e1f0d21a1230d44ca591a1e7f90f3fd7ea90e54650f2a526af))
(br 127
(k 7 14 0x11932ce722a72ac42fd96a10484934593a50b2d630d444246164ba36728a14449789a324d8e72951927262a331b32c9b2748cc4d82a31ca62a1a88c2420d323154a25d3a25d623149d4649b2c6264550d5091b44612ab1aa4e9336284c9b4e550919889195186ac6562264c54cd0986abc8a873d1e1aa9)
(br 132
(k 7 16 0x294295cb192fc59b142fcaf9b9ce536368c93a23e26a12328897e42d8a3149d50a8c4e8b332d1b4654262c341cb0b579430f28287a2a275199097e73a2643ce52fc20d0f2fcae62a654208d509224e92e52936e543d212fd138595d494a151aac4ecaf659ce2aae52fe1623252ace2632d133061e45486a6556b1)
(br 134
(br 84
(k 6 16 0xd523ce7106992463ac8493246859cf1f25d1b216939328dc44b493f46cca9b274479969992e4e8fa579cea10912768f1327e8d91b89936a32468a9ce5f91b9292e4e996195370f)
(br 88
(k 7 17 0x25c7a4cc97328832ad1a1964a454b307a60ca5223949750a3e73c8c495215991e49a3e48c6c2455649a3e4b89732d430b0ab39d23191824ba3e73a7491996498cb4ce3e8d9824eabc1f91e918d5558e549a364b93a42d831311a44c9125ce7a7a324e91946cc147d970f)
(br 135
(k 6 15 0x5dc9b2303fa1a365ad5b17c4c910a645a3657a4d1547c9746455836a3e8da34d55092e62b2c9b274c1)
(br 87
(k 5 11 0x246e50e791a36c52748d932a1304909268fa363051b4da32304cb5193a3062a28c73265430b)
(br 81
(k 7 16 0x32cb310b3db041d61665966990c123c912ccbf32d8172c6c4cc9720d1a88c644ca6c4db9c9d1ca20d1a1068d609cf1504324d8a4892e48d1546c9d13a8925d564d88339d1b26d1159983131262168c8d5419225f2755673966a1)
(k 7 16 0x48490a9e92a3f2323d1b0e548d1b244973cb149d32d1910632c8d24cb339c4953242d264bb958a4eaac32d2f23497a531539e46396161cb0b49a3e4b86591e5f9aa32c8f39c9398b96364e8912ccab47c978ca842cc0323d1b47c975088f24641aac9347d1146d324d88f4ec4c53d2523cd544c9b47d1b3150e4c93ac1))))))
(br 88
(k 5 13 0x2cc236429347c972bc991ca9d12146d270f1ca4eaac5592660a3e4b93b1316660afca9)
(br 87
(k 5 13 0xab354a6c9490c6446a8c9d2cc8ca8462afc2ad1b3969a3166623d164c9824d93a50c3c5f942a9)
(k 7 21 0xe51969723e4cc8ce7115485254e4414463214e464898a659364ea8c1bcfa4e941354814bacc59afc12e25cd5ae9f5115989726c4b9ab5d235464ec4c5fa2aa124a5097ea92228c9524e82358ae524492aa4a326c992fd198a8315ca8d2a49d8986ab944cc54a950aac1524b996a58a9158c9424d93a444d5295192849b275ca23c92a368fa6ce7355830f))))))))))
(br 98
(br 129
(k 7 15 0x13eb91f6ab3542ad1b245f64c93a7fc4427cff88a9425e470b172559326a942869d70f21a4592e8991144ca18793a529727fb9c919463943ccf43ca25f625e263948b3ec9312f131129912e89a524792249a1b15739115289746c9d2e4a528c8985acc28c993043ccf489294eb598498975594ab39bc2443582758304d527c972e69ee759a1307)
(br 115
(k 7 15 0x2bcb915e5cbec2644b9e61a22249a3e4cc86168b8d524caf45d3a21a4cc2e2a4451f2e54a25e2621c932949945cd548d1383acc57a1659a3e4b87dc452147e367f8af4e857c6cb347c978a8af3fc8dc554225e2620cb35288d9ab0b878972bd72ab)
(br 131
(k 7 13 0x9143517444eb13e759cc8784ca1f438693ea13543793a9190d3ae1e6a94a8884e9ff233ad82cb04e94a873fe46434e525d113557e3ae1eaf21a6a8d52649327c4593e579d6859ab1b1ca8dc4d1728d7eb308d8e689a8d115fa1e27d111d6735994b09)
(br 85
(br 132
(k 6 16 0x49475a3c6591b2110b1f3fc9717e65a849927428c4bd0c9965a7c4693b0b44c479325facc9ec4441966a5236579964b8974f93a8892552a270f)
(k 7 17 0xb31965992e49b9492a7c65a849d44cb9146434d55792e5c93a274d55989f2cd1b5f8a389c2c4f9965c9664b93a2fc4fc6e228588389942fb15e4992e599324e8fb2fc9d2cd06eb057d3492c549347d0d659375f8cb4c8cb4e886973432fd3e0651b3ec9f3accb6a8d546e2632d253ee230f1663ac992cd1346e2aa52368983ba1aa32bc9d659d6ff))
(br 132
(k 7 13 0x10b2451b24d171fe75a367344ca1216759fecb24a8894685a36758a35f8453ecbf28d42af07fa8d175f84fafccb50a270d0cb5794b0f236579ca3ace6236cb3049910d4f932759cc8d9d69d112a542df6b3)
(br 95
(k 7 15 0x12f468a34c9270d07b3adfe7d9331b2d21ce36435669f1664548d51c5c1fe4895e8ba8c998692e4fa847596646d47130ff20c91284afa393e8db54929f6908a32cd264b849a8e264c8a38ba2b110ff20c9145c933ee8e25d3e3ee263051b28e2a4fd2146d1388c2c6a9430f)
(k 7 13 0x46d17494e53acff1464e9d672c8c728973fe4650ae41328d9d665b95f6b32365c9ca50923285fe1ca529ff211964e9472328616af0e5264a10e64a51b2749990c2d9689c3c578fb59b543fd174551b274418f64b9427fb2cb391891072abe7a5c9aacb2fa888972bcf2b37d8cb44e1f0d)))))))
(br 95
(br 89
(br 117
(k 6 16 0xfb08b56936ab08da42c1929328a9569f11b4f9564c8e58ca2b0915686c4ca121a56a8caf2d68994654855c952922c9b2449f25d1b45519284a344e1b0b)
(br 132
(k 5 13 0x39c1632586c9c24c9f446768b95e7dc6c49c8b4992e4ca328b9ce51c4c4c946a1116ab2370b)
(br 85
(k 3 3 0x11546c939ce73)
(br 133
(k 5 9 0x574fca5c6d151029f08d9961a51aa48d9aaa10ae8ba7e8d9428aabcfb)
(br 84
(k 5 11 0x652c57541c32a428a9624851583c6c86962fb45c72a428692e8aa2e2b9cf13284a3)
(k 7 17 0x7b49d2125c9b24e57c544bac49dc5c5bd151e64a4ca328bc6c4592e7392725d1b51a2f1323258a7c24e4b95ee56a9324fa84939632bd0d484a324251d049927d1545e36445215049925d1545ce728e262764893e57c6ce744d430707b1b64e909ce4999e4be364c89333d1b8c92746c9739ccf8994628ce746cb14662e146e52449f25ccf4654227ead46e2211b44517929ca4bab4a33055efb))))))
(br 87
(br 125
(k 6 17 0x11b198ff2a5964c9830d1d665982489fe5892f1926c4992e54933172842461b11126509d665a8c56a7e43982759970f0ae54aac4ce1b0b0e6236892c5264d92e75a325195650a2287a1709)
(br 117
(k 6 16 0x24a4c9849722c8d48519454a146ca91294849b25e1a8aa36435328ca225494251bfc4caac46cab28ca12e61b0b)
(br 132
(k 3 6 0x9928cab2c47fc6d0b)
(br 131
(k 6 13 0xcb28e56ca421d96519272545c8d92e7fa2e5cc6413265465625cc5451a848ac44a943c0ad2e4b250c8d0e87952e5)
(k 7 16 0x8b196ad2651511a8d932c10369aa4ba368765c5c919324951722cb93551b2649b65ac4245164ca8451d1924d570f156a902b62f0d21ad56595672bfc50d1b1827395a49c948b24299465178688bb2c9346cb939e2a50893464e71828b264b9456222ac9926ca11cf155190d454a9284ab32dff0b)))))
(br 117
(br 85
(k 7 16 0x22c56a53253fc7d8ff49d5a5cc451b15a990ff569631911b3ec99869fe589729b45419efb2655a4d9729f24a3948b2655a589728d8cf1ed1b28df71324aa10ada391b245f70f09bced2543cafc4c995694243e230908b09f25869730b)
(br 132
(k 6 13 0x12f2323fe1a8d10d46e764664a88a7c990ff86a2a2b52e8c8574f93b22cfb26582b10ff56a2aa344c7f92e58a2628c9946d1386a844ed1b4fc3d0b)
(br 133
(k 6 16 0x106489466084c995624ba362c6266794b30422cc132c952346d192451325ca35689125d192c4cf508b12853e27d730d)
(br 86
(k 7 17 0x19e939227f8fb49d25ac8fb304439528b2e497494919feb190c3445c6c24a679632149c45c6e1a992365c88b46d212461a7f8b925d63190b93d91146ccf3983fd970d46cc24ca7c1ca7b0f72346e1b1313e67a26a32424c90d929224ba364ce325ca2651c1c1ee4641c434fa270f)
(k 7 18 0x1074651543c13d7f9f689cce42b12a5110fb4fa8c8ca8488a7a50b3c3ecb946a2283907929072e63648932122c141cb95187f97232aa4a341d364950726c9146cb98a8fb46d193950719e1963db0666b94f8b9222929224ba2b2389846972e52451946c9910a4b9325c99e9f44d4227e7d916c12467dc6c971ff072645cc643ed1b8ca7c27d727fa84aba37135885c983230869f44e1f0d)))))
(br 131
(br 132
(k 5 11 0x1174849f25cff8689f28d1b72b2d130b165c3c1227f93ecb86a26a1)
(br 84
(k 6 15 0x73264b911546c913fe1a9092e1152125e2e58b2c28c51a64cf86c2d130e52449786a26a122e8a9731110f0f)
(k 7 18 0x354972649eae48da664c4458ab0d8c95526c39a4b0d24719909194a5264b9fe4c91b3962a46cff4f8b127e2e2664c9624f92e7fc3445c648d92e4c93e58c5d4225e22cb067a04b925c9f45c999987fa6692972c12b45cc345661a56933178d88891b44642e5898246364bc3542a309da4c9f444c1455970f2224cd2539c9332d1b28440a8d112e4cf27e1a24ca32e4e727c73a4267a367fc651144d5b0b)))
(br 85
(br 132
(k 5 13 0x4f9ff0d26445a4a49527234ff8c9259089dcfe264cab48dac44fd279dc3c44c450b)
(k 7 17 0xca45932ad1164ca84929cae7117134649b147152e44c99e5c9424d9ce39456a8d1926ccf89bfc49d221271b458935188da2c9b33e2646cff32e22fb22a19ee78dac4399164893e54e364d9728c8932448b7dc3c7d92720c9123693c8cff4552144c9926cb92c472b067dc3e1aa91727d94246d15173113ed1649515879530b))
(br 132
(k 7 17 0x893049727c86a44ff2324fa364fcc127d1b8693f3064a489324bbec22e1a25c9b2649f7dac48da4a4d92e2367356a8c32d2556c444593651a2f130fa469228ba26589fe13e51962cb0a3b1c6c9944e1aa113e8b9477d94732ce54da230f0cb0b)
(br 84
(k 7 18 0x9492f334851a489622c6a37d865ab4912c531486361fca34c8654dc341164ba424d9fe489628db2e1b1509b28cff868909730d8aa2f1304bb2c989231b86a843fccb2451b869f61ff0d4c8cf2662e15d728ac4432d1b28c51a6451917131f717284cf86c2c43a170f)
(br 133
(k 7 16 0x1452fa8b9cf213fd1b3ed13237111824844b9ce9b45c9332d1b5891132ce75c99e304974f8e71468b9cf47898a3244cf27d430d09332e428d9324f9ce2e48b25c9124c4b9ff2146c6ac5c9f44e320cf3567e8d9972188ab44449b92a2b0f)
(br 125
(br 135
(k 6 15 0x24c8b2448d058d1d264f9230d4849715b1146c88a649b13603b0456d264ba364cc5c8b93e4b9228d849b2c9146e32a1)
(br 81
(k 7 22 0x13322d82568e54490a5351a65b5456c94ff35723244970e78ca52458e74692739e421e48b92a46489964bc345ca4a9192293c6c1ab334fa65111329b093af93224d7317102468b94992e4d9328bc4c7292225d178c996a1)
(br 136
(k 4 6 0x30517082b92364d9ce92a2f21)
(k 7 17 0x9312691a2c91234cf11667a36929230d0934a5258699e8dc84c119e3aa3245a5c991164b86a9fe8b8c82fa4ccf2447f8d87530532b123249a367384b9cb3324ce746cc1265629b07f939274b93232c9958c5c499327397258a7c2661a2149726449a4648a1a909324bab516236b9265368bc4c45a2e6793e49ccf27cb16592745ccf8d93224d2544c4992ee51167f9270d45e32a1))))
(br 127
(k 6 13 0x24e2a48b94992b48d92726cb186a2acb1aa25d1b48c93464e75c99e29e73a349333c9746c6aa640dd1667c5d4713086b949124c9739c9951a842b50d4559613533c9990a8e2711)
(br 135
(k 5 11 0x46c8b91624d5a4f92e8d89122c972351948cb146d4225d36cb)
(k 7 16 0x45c8b49ce74952324473c8492a4288a4c99a649993273c549b146889621773293ead2c64a4cd2125e4648d25446361472346c67a7d322469391b9091b499224f92e58ccd118c92746c5ca8c48a7c9726446ac62e2c49b1731b245211629327c972662acb1ca49d2148c916a972265264ba2e354b928c931aae746d3713049c9dca21c6d488918d9325893e24412cb998a32499231b11733f1f1326546a1))))))))))))
(br 89
(br 87
(k 7 14 0x20ceb8bc6445c9f28ca96593aa139c22c978c8565196594654c349d508a12a54a73c1c22c65916838c891b2c9d3ad422b5ce39d4652c2c72932394a14350e51a163949b2658254bec1033b4fa2e2053a85a221324dc358309)
(br 115
(br 132
(k 1 1 0xad)
(br 131
(k 6 14 0x3188aa4a47972e59e93a8bb04a512124c9d4597244532cf0a155d0367a8c0f74f2c4a32e59ea9206ad)
(br 86
(k 4 9 0x1112742449f294ab264a342e06cf)
(br 84
(k 5 14 0x3951129472922909268f8e5859368ba2a8994650972cf)
(k 7 22 0x47d832748511294cf0733ed9f0d27a22244922872c4fb7299e5c9262445c9ad2e394cf4c8e50fb419cb192e50d4e9361cac133c60a7a5ca1a4ba749b899374a4cf244934649b2ad0d8a91126d154f91122487484b124c915284b9324fb55430308b2649f679365c84793e8bb3e1a7da8ca38c14b8e508b2649f88b3cb9818489214946723c9144d157293e8bb3cb9295470b)))))
(br 131
(k 7 17 0x2824f9177592372a2a859030d54393e7d0ba3e9236ad05171cb133ad2f1929a8aa84819ca45d234bc442749927cb9295caa310348d174b8cf106489264ba2c48a47252649d45c98a329f50850936cf27cb951c348694645c9128e464b962a921a6a8eb44d0b1d6a322e65a06978cab40fe1a8d9328b9465289f4bd1728d0322a51b063309)
(br 129
(br 132
(k 4 6 0x8c93a889630b097ced1528e1ac1)
(br 86
(k 6 18 0x25d1f48455c6ca92642a48f2452147d19439564cb3c9b30433cab7d932354cf4e9369f08d956fb67c4c72a3254956eb0f667a8c65a94679530b)
(br 133
(k 6 13 0x2accf1728fa2a65c649b1965ca7465a364c93652ac49f1aa328cb8c9524fa84659366794aa33ac47996909464f9d6394cb21a8c9724ec8ca327d2ec1)
(br 96
(k 6 14 0x919d627c8f72c644bc75a3ca37d92e8fc351b13e72a646aa744b9d69b1f64fa363ad324dc448cc5513)
(br 82
(k 5 11 0x679265cc548d962499231926c65bac9f44c4f91972a2b111f6a3)
(br 81
(k 4 5 0xcb33c25e32a119f13232eb)
(k 7 18 0x589730d1294851f86b54245217dc6c2ad169912e51c932e4971224b9730d58c64459268fa6c33cab2c4b986893b3c4bc8c914849347e324da7465bac172fb264b18693b8c9368aa7c558fb67c4c328919564e93ecf09f6a956589d6cb8c90d2ac998a94f455524349989a845cc9ccbdf60caa91f64b9729d49e4648a4249a367593206749cb96792e9d8c93613afb2649b4fa2a25d1b2645c92e75c662711)))))))
(br 132
(k 6 17 0xcaaf6ad22c911cb1f25cab284991064592e50c648cc5c97a6e4592e25e3255a2e50a3e72a748bc4450a8c275118d9f70b21a1168d9470d45632c1)
(br 86
(k 7 20 0x4e521264ab46c4e9164994a9194692c644995690a4e52a4a48a3e51b94b108d9629f9293ac123289962cf07293a58926fb47e4e3ed826781c4c17d996364c8971aa499568b8c855b3d3633c9935448a2237c6e2e264b14849146cc122e8dc649b2add624e3d99efb2ac9d0a2c9e33174f8fb33cab898cf51c3413ee545d2e8d99e6589095283519d70b)
(br 133
(k 7 15 0x1ca5c91f4fe469712efb45c395f646e328ba744b99f1312e9f2364c93ea12724fb2c6792e5488ba266592f19509f63ed3e5d4a95ca8c1f5468d9324f9368ba2233e2654a94494e527582eb196678e57d9d6ab)
(br 134
(br 81
(k 5 10 0x7da7c991f6eb26c2453e4ca2a54c5c9d33c25cfb3ae32a10b9919cb13)
(k 7 25 0x12f230cb46d1675c645599e9b28f1712e55a7407b32dca3e91e7f939d6558872ac834b922888c1908b922d266783f956499d6e533e364c8c1264cf4d8932accf46c973953a28b4733e2efb0a3922c132c997d851d824bbee32112792c5198b99e32ccf1458b98267a37192ad3a8aa7c1e9168b982678ab33e471312e245612acb1116cf328d58c8998b8972ad3a26626a1097918cb33df68996153d42a9))
(k 6 20 0x3d90e8da5265a7b2713e65c94ab48c9311f3ae4e8d9964da751327293a465cc5ca133ca528c609460e47b26d3e5594a67a37110a39264da7c9727a27d3a919231f2aca513a89a84a38c952e5)))))))))
(br 129
(br 86
(k 7 16 0x22d1b47cb1274ab43c3f8a343d17112228d93222c9b4e93e87972e511a3ad2e1d53e5195627e1f0d1338ca1a4ea22849730b0de7faa44e9268d87da5c9344ca3999fe48cb9888c1265ca264479aa4c9268dbec464c1149268d8de9d1f69f1826aa364cc4ca386865c351f265235485c8df1926616cf0934ccb1304a367a127fb9c0fe979193e4e94652a1239c6f2659f07)
(br 131
(k 5 11 0x9f22a87a1a58ae4354972c6464fa950921a4fa842c646a913e50952a31334999613e89ccd46cf)
(br 88
(k 7 20 0x9d4197275aac9347c9728e65972499427fa7c9b43c6592ea544cc109f1368d285965cc5467b9423d1f2e4aba388b2ace5678cf3fdce2accf39cb98a93e8986593a75d1c729d69f44d422acd539e1f0d19e3ea663049139ccf868e733e2a7287539cab3957239ccf4fa1e4c4b9354e5529d70b12e43596a9142869cf09)
(br 96
(k 7 16 0x48d1b2644649b28e467d932e516722d470d2744c50d4b8fb4fc3c9087527c8f87a46889228d93272a1a4ea130b3fc4ea2673872922909729727cfb44d4a4cc91b94479327f88b23c9952c546a9d72127d1b29e8d9d64c9fe4fc4425e728d93e65a630b2744bc341f6324ea1a75c4d46cf)
(k 6 14 0x1151fe4fc651b26c9d2ac509567f91689a2acf232e709b46d965593e8ac444d952559cea31564e9cf0f0ab47ceb39cff7281edf64d9ff114553e898cf32d4239d1351a1f0d07d659ce559d70b)))))
(br 87
(br 131
(k 7 21 0x3949724658892ced3e8aa164d93a7fc648c93aa11212066622e409324ea1cb991899274a3509ff0d2770f1596588124d112c442d0e49a0c9746c9b28c9d454569625ca2a9f28460a94ff8ca1eeb11b2e582e7196a921e73851c347f9628ac650f4459709)
(br 115
(k 4 7 0x45c568ad2e636395f687b04ab)
(br 117
(br 85
(k 0 0 0x0)
(br 84
(k 2 2 0x234cb)
(br 133
(k 4 12 0x8327c9b46cc24c97221d338b9467fa12c1)
(k 7 20 0x3051b1218687f994b106586b050f231f67f9263fe3e4b8fb8dc64396468890d39511319269b15a3490d099ab61a49c651a21c937d92e8d8fb4c8e53549724c9946d631708ba5d969d4548da2a7f840a0df69f12b46596a11158b932608e5285f6a52327da2a4d93a20cfb26d825c942a308c9368a9429f2e5966093a305f70f0fb3fcb147d1546c9b8c8fb508a151a228783ee328b8fb87c358309))))
(br 132
(k 6 12 0x2329f2ac44a75173fc55a2f1517145e1a4eac486a2e8fa822de92d2cab8ca367d93a51a844cdca569f67f96288c2c45d0b2053e4c9368893a559630f)
(br 133
(k 6 12 0x1ab25265172749f284ff266fb0fb909467f9252662a4fa2e50952a51725dc9b27e2a27e430f1325ca2e5493a7f9f6b1)
(k 7 16 0xa152c648b9328895255c548d9aa5c93e559234c8c17f89747c992e4ff0aa4f4ad93c662e519194e858936519724b9568dc8d198a8ab3fcd54dd1927ca350923548772b53b464d522a50a7cab26ca92761f0d1ca15a8ca5e1a435321ad1f0ae8f9329f8b84b9470d4e8972954257d17878a36095227d212a4ab7f8c12850f2e562fb))))))
(br 86
(br 131
(k 7 12 0x28cc123497444592e44692e8d8974f89f424eb46c9b51a230d23621a93ca52e5189b28cb95290d4e9632321a8d9aa88a4e3ad3b4993e4e89384c3c28eaa889627f91b91c2c8ca2239546549722468d39e1acf)
(br 115
(k 4 9 0x12e19e328b89b2ad7260946cf424ff)
(br 103
(br 133
(k 6 14 0x3ec3952e8d9ff191f6609d69d45c7d93a9f12e419fe91a8c4949d60c4ca92e425d1b8c89fa5df63ee2e12efb45ceb4e8fb4f897899173ad2327d1151c348d9624c9f6ab)
(k 7 17 0x464ab17255a36354ab9289ca6697182559626ac9632fb2660ea9723c93355f6214c18d9321ca978c8eb49460bec72a46589ab1b2643ee4a4cc453648cfb1271b2662e0ea4d99649a36fb12e499f672ad28dc5c65aad3a0f6fb18255c6499a369d2af174f8972ac8f24cd546c9945c4da2f238993348c3049e7f93acb51c3446d17444d532e1a1d4992e646a9))
(br 133
(k 7 17 0x129aaa4a6aa470f46c9906ac861e8dc644ad1f27d1987a364c8c8a3290c3d1b47c9992c248d9331708bc3d1b7293660a7424652a0c99aaa328d973112a499a364ea2e25cd57d93654a22a33fc99a368b93a7d962889ff0d)
(br 84
(k 5 8 0xa32e44992e8dc34e52644b886a5d1a4c93b2309348c912751f46e1b0f)
(br 134
(k 7 17 0x11b2324cab0fb26e5e919228f956971571b13655a644b9368c9264c9d70923e8897249a4eff10e22d27171f6558713052e2ae368b9729d0d57592e8d9322751b2e4d523499a5e3255a7c4692684a361731949523244d546ce58b9364e956a32765592e275094da36276932ad3260899a128f9326aa36559373b4f89346c993062f0f)
(k 7 16 0x28c51c8d2147c9124c49a7290c44888ae27319445265bd2e48e3f1722e88a3f1b2229909f4ba224894649a3612e8da465192319729829d23228e9f9d84fa4e2e8d9114cc3c6a8978791143cb98d932ab2c45583dceca522d1949897d34a54f9362963e88a2e22cab4c9463ec9f26cab156729d6a343e4b091d6106eb47c892452748c992c5f64e8a327632ff)))))))
(br 131
(br 103
(k 6 16 0x11908b39d1b1b08d8cb2c4dc4c24ce565a851123207545d0245d1e4fc6440c851172847a3690a2319868254d88f45d11899fe4ea8c7390d2957288946a9)
(k 7 17 0x2751522d0b2344352e58ae446a4a48a3649a2e5ca164cd0b3fd1b45e62a544410d42dcab94bc8c4653e13e9ba468b9ff0d126859628d94a27e33155ca8425e4658aa47f9023fe464e8a15ca8c2c4793f89d4b9334453b4988893275ced3e8a89f48ca522a75ae5430f024d1750ac61a889cb09))
(br 85
(k 6 13 0x39d164f92e4d89739d524ec3492a367393e7dc2d133fccb10d12f0b2c4ff7d89f3fd9e0cf86a2285a26d53fdceb9)
(br 103
(br 84
(k 4 5 0x39ccb3ec509ce7da1ab9)
(br 133
(k 7 16 0x8da6d2532c914851f3fd2b48cfb39c8d88d72823632e58a899a34eb9087d46cff3accb889324fa1a4d825c8939d8324525485cb198b9194e825ce78ca1a4d9fee527626a312e8d996728e532e1a3ac9945ce78a93e89ac4a68eb8a8fb869ceb9)
(k 7 14 0x25c8aae4c10c18ab2d13232a312f110759271926d114f9ce2668b097274a191a325c93eeb1371339d6227c75a0d1125c9b3fc4b9064ea272351c345c93a2c4c12725c99673a5c4ba7d1744c8d9ce9499647a2e89a744f97289a863228e9f106484e726d3e8bac61afb)))
(br 132
(k 5 11 0x1264da3e8d943192651704f922fb2851722f0f26d630d444e5)
(br 133
(k 7 16 0x304b906d47c992a4ff355431b12e4f9fe4351b2e523274ff60a8c8a9fe46c6d454913fd232658258a9460962fb4448c9ca8d9324cd2347ca923c9b1524da4d1b46572354fb588c146e2e4e85c93288b953e465430f)
(k 7 16 0x5093a4f9631929a519824d93288c5422d628891f28e4ba2e45ceb5188727c6d5cc64d572bec4ba4624c4ba7df604fced067f922eb11e49a2d1b1f68f9729d45d623ed233fc9126c970a63ec9146d154f93317274b9518e527cb1195430d1f6454e51f70d27572a922e8893254919232b9264a9355ca26d1948d2146d1f35460beca10932e4ee22cc1454914851b47e321dc8d4dac43293650aa61b0f)))))))))))))))))
(br 113
(br 99
(br 101
(k 0 0 0x0)
(br 123
(br 98
(k 6 11 0x2bcbf54c5f9730516d9293b092da9ac4c4c94684a844693a89a131111728caf2e4bf82a224eacc829830726a50a0f03)
(br 129
(k 4 8 0x464b91368ba8ca1324a4a2e4ea22a934d09)
(k 7 18 0x284e734c30d353d8999193f49a3e12f3da47256991b5088f2853a849ceb12bcb92364e64a46d192c51e4e925889365794251972b3246889228fa328d9421f4d7444b35ca1e5895e64a949ba3e9188f39e361263d20d1b2fcc3929722854629b1b28d92a92464951934d268f8a35c8c35788d28d252e49d46d525099248c9d24cc32c4af284a32e56623e6496650cfd4b07)))
(k 7 15 0x25c47abc4ba844ca94b90c5579726193b112364da225797e8a942a30f64bc34849722649d8f95e85a1ab328e52a3e0f68ba64a58da225f91759a2a2e4bf8994225ca12cd1551a16a90b38288ccae2a4f8a5274b926d178991b27d09508b92861e64a1a46d1129488a1669ae5524356303)))
(br 97
(br 101
(k 6 13 0x8daa49f2850d45cc523e4fa2f0923e4c9174b93e4bd1746d3a64a1307064a5e0e84c444ba0e84897275194544ea7d5e41d0988c3c41e0a8b972b115ec1)
(br 123
(br 88
(k 6 17 0xb35748d2ba3ec951924d1f25c598e24ca6c5995275a74e711f909ce5fe4b0f45c6ba1e57a84b92ad09)
(br 96
(k 1 1 0x117)
(br 87
(k 5 12 0x9f22248c972fe4250b544152324cb30ea54a5d1b2751990c1c549f635499464b6bacfb90c3ce7)
(br 131
(k 6 14 0x13a8512526c9325d0ea9908872424ea466ba5c7b264a926cb959c1425e0a649ae598d54d93d4e93e89c4509)
(k 7 20 0x4644e9aa445132162eb9097419228993a4e50f2352527f23244e71f6439ce9317f1f1392e4eb43c8b6aa5c8f8c65f9cf1b27a9d21e48a365ca6c6a9cea1829aea92424e8a94c972b313250c24485aa1324d9665fa7c4c9364ec86228994213f48c14d75481ed2e89a324d93a7dc842e6224c93a899aea92861e445ce2fca948592ab)))))
(br 88
(br 130
(k 6 15 0xd749a270725ca92649b2e4bf2cc489264c95273891579071ec932cc972be42fb166499725fa2e142872e49742d1787bac73a261b51926d1392c24ab)
(k 7 22 0x155234c107121d0f39c993997e8f11b39c8c21d2b39ca92feaa91087abcbf46c845366a9315e918d7609525fa5c4bacc579ce90a122be461f5225992e5fc6446a324ba0f1710f4b9524ca6c46caf3992e909264d94749d3525e1e8ba7424cda4b89759a84aa8d72ce424d9430b2ac4392e43d1f234972bca983a2e5997e85956eb))
(br 87
(k 7 19 0xfb39d0b4944898b1111b86c3c73a361f64f9d687a171b869569913a8491e4c88d91a49a47052849d4248f21a997d88f265ce8a921888811d68f265152ae4cc861f0727258547869052ace787aa4b7885a5684a3691c9d0f25d112cc997da2ac112e509528d9325993e4151927c99424c18390742462a1697274a14649f3061e424b327e22d5)
(br 115
(k 6 18 0x284c935c9941cab2ccbf44441e363f92e2cd324e9366ba2255c344650a4d97e22248972852651f3ec9712e87a0f1320e7d92e9b45552494fb55854a3307264bf13254c54fb2ad424861259c14c1)
(br 125
(br 85
(k 4 11 0xbf41450c6d2a50d565096aa166b96697)
(br 132
(k 4 9 0x851279fa4249a3691a221ab272857eb3)
(k 7 16 0x9911e6a92e609324dacc6292e5c92720f1b508919264da37072e4c94e8d52e5831935c2fe3635d731125295a4e469267591b8c9ae35511304d75cc3c3c9aa4b95d25c935f875a5c86a468ba74c924d11839321269d326324d89f2fc9b5c8b920e4c98a5fbad43050b393a326ba2282c2c25ca12e57e85899154265ae8396649c6c9d26c8397e4bc3c83a861a415aaa9)))
(k 7 15 0x64a37194549913eb92a44c9aa5c95246d0d5f8992fcb94fc141b50d22f191078ba74a159c245f85c9529783a131111e4f84291246a2a4baa4c522a8b93aa127e0a84c3c649725484ba3c4ba1a5cafd0f2751517e879729f828b384c2c628d5325118794212f0f82aacc1)))))))
(br 123
(br 95
(br 89
(k 6 14 0x424e74448cc851f25cc12aceb2bc1627325d1e4c87b39cd725d465791728ce725caf549427595669c14a2a12ad)
(br 105
(k 5 10 0x44d251f695a4249a1e0fa5cac4a3464eb92c149093e4b93258ac292ab4a9)
(br 117
(k 5 10 0x3fe332124a8c946264b9446464f9427f96305212ad)
(br 92
(k 5 12 0x43cff13f212ac579124f92e2351788885879525594273c1432a4aad)
(br 86
(k 4 10 0x4849f28d13584fb0cab0c450f494c9)
(k 7 15 0x222234c9828c539e3321233171aa25e0a4849925c90c262245ce78cbed1323684a843560a48a3673a325090518b1944642af1827d9ae50c3c4953b91922579fe4b942a924a46ca1234b795e24675ae8291d493264fb2511e8f95e4ba2f192a4ff39e0ab111a939224996273a3e24513a48854860a20a9ea270939d190d544d1936c8436a7c908ba91c3e4a889920db25284c9549feab))))))
(br 89
(k 7 23 0xc141c4c9ce3e8b64d92e2733d8d95e5ca0e4ec444ba468b9824e9d70924a5caac399526ba464993e4ba2eae88f35c9922c21d33231326ba4ceb47c7da3ed325c9fa23079e91724d2147e32265421cc5d5195647e122651928c5b47c7925d092bceb12f170e68b92e4fb9c9d1d6ab62973052b451a224b94a55a325ca127394739c4ba37114644b9cf172e49d42507304ab6295b03182b1)
(br 88
(k 3 5 0x6a95657c1492a32c1)
(br 129
(k 5 10 0x41485304c92a46093e509926bb4c35447c44ff628d54457239d5269aac6b95264c1cad)
(br 87
(br 131
(k 5 14 0x14d18b2324d1f25cd7265191825c9ae49a6c9d0e24d9328c9d69f182ad1266095aa320aa9)
(k 7 20 0x8d284ab47c9b2e41d51b2749f47e42738eb479367d9ae24c9f2ad2126ce75cc1424ad52649f276431106abacc139e42a318a47a3e4ca3249499133114649d9093e4acd7465427dc3c3a8c19c899959053ad194f8c53053628d3a5092b464a12761e55bfc95936a90ab30523464fb2449d35c496ba8f936609466bc849f2851162c2443daaad))
(k 7 18 0x518a3495a6c12425094a88a1e48ca1146672464ba4a50c2492c649b25713324339aa56caddad1339e431123e4c946eb0ceff2958aab1830724aad097126a322ea543e0a09f51c152b2a5ae48c9328ca524b194444adaa8c93e529ae51bec494fb39e230f558d745d5ab9))))))
(br 95
(br 117
(br 89
(k 5 7 0x62beca130456a3e9f20a86c2c86a2a8293e5098aab)
(br 88
(k 6 19 0x24e95a5245952479f690bfc84a371f25c4392f192363d952658469524bd0dff0f28415a392450e4ba7d1342c4693285aac7fa364850e4b9322bd42868972861e4be268595705)
(br 86
(k 6 16 0x10e5491a4796b4c94d90bfcbe909aac7c659217f9568fc3d1b34c429329f1571324e8da2657a8d0b13e60a3657a16518c0d449dc350910e54c7d2346cd327ca32e4c12bdf725)
(k 7 16 0x15d116c525cd3093a5f217f93e57a26a309784a2682a3626f05196ff44cd395a8464c446091b5090d27d09284af51bec1f70d50a2260c3c51a223fd0f7da2632497ace7b21a8725c4450e4bc84439971b12ea312e7fa851510e8a887446471382aa44649f90a1a435fe84c2c4155243cc9909098fa168ca2a4f882c348f4651528d0b8990d88aac32e667d92e5593e87a2669a16b9))))
(br 101
(k 7 17 0x89284ab3251728c3260b150a369a7c8ac4c8693f0b444509564350524c8f34d328aa2e4fa2289a170f10f47d132acf6b107246a26909320af095794664a2285b04579265193e88a2649c939230f24e69c849344ca342c9f444ab86ab45264247a2a64a225194243d1f2bc912ad1334ca142d1128e1a56962a9)
(br 92
(k 6 17 0x8b93e4ba1660bec7dc44449568996215b2c52344e6650b54a92ace77f8d52ac25cfaa32bdf62bc5b636fb39e223ed1385a1f0524a519fead)
(br 127
(br 86
(k 7 21 0x4ad2124cfb27ca343ce721687c4447a4ec98306672949e9a1bc33918652a52228e449ae971aed349ca9909265ae3e8893224e556425492249d35463ec994453e4852389833579932bc46d35233547d92f2124c918d222ecac9264999326ac4c9f87913444c949e1644523559cf0d)
(br 85
(k 5 8 0x454e747d0b4651311562a3254a27050c9465130d)
(br 88
(k 6 15 0x1c91a35f264cc34959af2318290a5ca112248ca124dab19047a424cb05233eca16a9af1727c3066673c4c1ec9364c95a2e6bc8e1a436320aec99264be470d466265093f0f0d786c2ca9)
(br 84
(k 4 6 0x14939d0d35ca322a3250b86a1f11)
(k 7 19 0x10d324e711a6a98a4c9a649a0a234d325d111a7054f51990d34699ce35d2f485113d917152768aa7c434d54ccd325cc939d8282c4c266c9354d7869ce34c829a66aa6511a6bec4891e2b926629469192334ca34b8d328cd597a12a11160b68691648b05232865630642305261aa41cae3e1d532699f68a846b149941515466223049924ca134d1587abc426421f68f9cf2786a2a4fa2664a22879af0b)))))
(br 125
(br 88
(br 84
(k 5 9 0x2650b484d72ad0f34c9707b39e36909568592f05)
(br 133
(k 5 14 0x2664e3064256a3ed325c92c3c87a4286c646aa0a6ba849f2ace721a4ba1eaf)
(k 7 19 0x48b54a10ca469826b88d2cd2622d1e2348b35e462b51b35c9339e424f94227d2e4cc344f92e8fa4a47a125bc853048da449786c641aa6b92535c93399424b9332786c5c574ea27c8f428e7545194cc8f1a72b2cd229088b498e78f92e12342c6d1f25d198b91b265430512e182b5cbc931828dc649faaa9f4849fa84978689f34e130f2ac48e5630522879565092e69a0aaf)))
(br 85
(k 6 11 0x22c434d55195e35d3f251ae73c441af0d444f64cd16ad0f64892b4346ac6444c4516579430f1234164a50aa4b3)
(br 86
(br 133
(k 5 11 0x19f39c939a64b93e57af72114d39e4b0944493a2e579ce84a22a324b0f)
(br 135
(k 5 16 0x4c9526ac951b10e458c12148734d1e67e4e4891a4c9524ba424fc3486c24af)
(br 81
(k 6 13 0x12525c4fd2f7392651d2f23cc18d922909524ba2e39cb33554725d174fc346a92e4895e435174263711)
(k 7 19 0x9f256909a64fc94938c1949a66a91649d1e224d522ce7468e72a3279295135d3334d524bc854a52b39cd522c35e67259184591e54a1cc134d222cc8b4a497c957b34c939092e5462e2cca8a2cc12bc8d1832523c93484d345e3625e44a572335c939532545d1b2f649c85324fc342cca92bce748cd52649f86a1219325355234252125c92c7c9f2666711))))
(br 84
(k 6 11 0x8d445232bc97ccd2124669a2f1f25d0b08d9fa46859252ccd39092e5789a9d4d728d0b10b21445325087b25e1f0d)
(br 87
(k 5 11 0x182739430d25c4cc1442582509470b1825092251c64859671143cd3)
(br 133
(k 5 19 0x49d0927d0525d1939c84a84324592152123c8d25ce74264e698c94ca324f90950a8d1135d0f)
(br 135
(k 3 5 0x13f25d19424d7)
(br 81
(k 7 19 0x3990a459664993e24d1b9291e49c07cf659cbe42495ce0d739cd5939ed324b9a70d0e746c8b978e73564e39cc1468b3928c14790d49873c36426992f190c12ccd325c99938d525d218cc5c598b38c92e849aea13029988d90a124b9ce508e745c978c9a7052128c9ce42ade4849710a994666711)
(k 7 15 0x1ce4c8d584927271a72147c9f25c24d1f264d393c6c2767324cd39393282a3e4bc5c3064e8da2e909264f8c14b9a7191ab1107b6a9324591a6487b479279191b48cc91b4b34892e214e70e74592f33829270da59c6e326b8d748d1f2468f9b4b334e12a1)))))))))
(k 6 13 0x3da2c892ccaf2ac46e7e59c2c8d9571527c55963130b344cab50a8c354b362c4420e2a4491e4895690a1a5896657a16a9))))))
(br 92
(br 89
(k 6 11 0x27c9d2a5253049aa1639cd36a8e742e22fb0af2a63641ca5759cf0504fa5d8a8a8fb4644bb1515888e78588ba16e782c0c4faac22daab12065095657962d7)
(br 88
(k 6 11 0x1033fd0b45c9f44cab43cfb10a52956214d52ac55ccdfe27d132add639ca535d0744cab8787b354cb85907354ab2bdf63ece743ca535e0705)
(br 125
(k 6 11 0x4d51912e13ea3444314a14fc6dae27d5f0512e87b54829364e48b35d0f3ae225195eab1ae55a3287a2275a0e60c0c39eaa6a9fead)
(br 129
(k 6 14 0x4d93ad332c6b93a9f10e6baa4a119660a8d0b2226091769b9c21f174f982eb11669996ab1ae75c1cad)
(br 86
(k 3 4 0x48cab39cd7)
(br 131
(k 6 12 0x1471968ba7d13243113050f12e6b93e24242b4ccb3562635e2232ca142d4620a45a6688c855e60bfc548275ae699ab212a44e93e899425298b0f82982e7)
(k 7 18 0x4649d284a534c4b8af4fa2669c3c4492e549564d94287a2644d8a528ab2be22e70a335c9d45da63549b65883758d74f93335d158990532d524662211693d0465c151528c9d133274de9f4455e0973ad2748daa4e9a6af32c274af26d9652a7d131aaa135e1e35519445ce484d58585d444c520a8994acb39d56ff)))))))
(br 89
(br 88
(k 4 7 0x127484972750309125e1a6ac1cd7)
(br 107
(k 3 4 0x434a130505)
(br 129
(k 7 17 0x23c9ea4284a2e64848992c58ab9c424c9264b0a2a4c94ae762a7ca1119425ce12ec54fc447d9153ad8264942a3145285cf0b09f324d3305f627d194849724d0934d0b122888c945932c573c34739d66aab412e51c35ce75aa4324994649d629d61f66f23c9b22c974449945dce54c14ab)
(br 130
(k 6 12 0x13f46d090d528c992760eeb20e9fb9c73c548dc448f9ce51a2f0d2ac28c9325dd650897284a94450b2728590d42d1efb83956c9)
(br 117
(k 6 18 0x23cc126ca5264a36293a6ac1c9f2846493b112226aab428cd38393e50c345798234c9f294c92b4a14460f0b2a4ab)
(k 7 20 0x49caf34c9f24c73c7c839829746c62a6457a946295a9d2844f94a8d93649caf46cc962943190c52be37110d5304a134cc98ca22a31ce84a4b0b25e73a366095e22d1b4992e2bd3239d362bce725cd58c91b264d34f89f49e2e3053a20e39c9734c9d37c9e16264d350a222bd3526c9d424d52848ca4284a0ee751c3488aa4ab))))))
(br 88
(br 101
(k 7 18 0x20e54abc40e0e20a8ca0685245212649ac7ca12962e9f44c5789926ca52bd094fa270f12357b04ad0992942a6bb3915e54c860a2be1a0af212a487295363552b23c9326ca545e124348f2bd3a0af275d652937051224d9424ea0f0d4fa2634d5a2126f274939325491a4895e52a3c868ee4e9429f2b5138793d43527234991229f26c9d2a4ad21a5694b778190d44d0f40e166084cabd56ff)
(k 7 14 0x1f64da129724283a1eaf1cf132b42463b92ed74d883a4d0f579326aa2e574d375a270d093beca5579ce819a70b28a35d1f44d0b485034644392948c9143c9740c9942dae9b12e6a90f90a0e4cabe1aff))
(br 125
(br 129
(k 5 10 0x8ca22e7324a34244b94673b04a909f24ca943dae559826aab4eb)
(br 86
(k 7 16 0x11b26c90a368b8ff424fe4793654a8c4f936d32ac55c3d0b1fe4d93e85b9caa8af146973ac8f48c97c6d114699251cc924d113ac75e45368b88d324a8c9e162bc94a368ba34c987b04838d745ca52a62241d6b26ca92261a73a164ad0739cbda568bc4435d930d60c94d5)
(k 7 17 0xa32951135d0b15245c348da467f9d6879268fa124ea2235c9d24d1f0e4ff3ad0f90883c15094949126a86a0a48c6441c451b2430b26ca5285463549fa2c1a5aa85a430f284436424991a4e94282a8ceb2bc87a32ad992ff116a555b14d321275a0e424eb95955424976b93a03ac84d736abe4a7f8d71fe8d2650b1264ca2e8593aa3868a541d0f6a88ba124db5d92c1)))
(br 129
(k 7 18 0x2328bc54d5424eb325fe7390d314cb35546c1232909364ea267591526cff2762251996848426228f9426593252936899118aa1a549a6ff64aac28ceb60c1c6593e6b8d715699889468591342cff34dce758d344ca32adaaad)
(br 130
(br 115
(k 5 11 0x41d151169721a95a328d9ff112424b93f0b26c9d294909268f9364c9fe4e94a8a942ab)
(k 7 21 0x2168da2a88932519a6316425292324d0b2749b2951510934d3ecb87952af10d4958aab14688a1e95a1a8a94a146499964ea268cc44a53ad8a28633bad2114269a56909569f4449b27450c3d071ab0d08ca4652d765625eeb14daecac84a6b1948d1f909265092e4862a48536425564cc974649d35622838519bd0f2ae1ac55787522c51932c9548a3285aeff))
(br 117
(k 7 21 0x34c65a3c2de4b9468aa0eff46d8a4e94a4ac9d4f80c32b4692e4ebfd11918a3c8c9928d2b509093fd1b47c9d26c424a1445fe8393acb3061e27241d8a4fc84a58584c942d54349b275a6af32483aa48ba564491648a36499079289f86a4625c92a128ba7e1e899462bd0f34d0b44d1115f25608aaa7d92ad04cb161e899425194a315feab)
(br 85
(k 6 13 0x10942d0d21b1544d3926a85a1a5550f42cd74d62a89c44a521aa939c28d2e87a4e90a26699ae4ca1665926ad)
(br 86
(k 7 17 0x11aaf32c932430b1929935c6b9226595e49a3e324934ca169b45c4d91749ca9485928599657aaaa30cb64a7c979971344493a2669922649964fa2f0f22657a2285b9c6989f43ca942d1728e1a88a26d5)
(br 84
(k 2 2 0x43511)
(br 87
(k 7 21 0x26b0948ce70c1284cb46cac86855e1319257234a50762c8443420e1294a0ec58ca4c9992748e56426431f0e786c548a8ce991ce50a8c919ce106c5306429b10e49946738a337a7484932a5040c64a16a9462131965a7c1cf2184a2a8694252c2c8cc44354c122d1a4251e436468893259c8b4992e8590d4462a2350d274e74d94229b35528509154693a86b2d3f0f2428693ad3)
(k 5 14 0x25d2b39c8683d9266aa170d264b79af152951369996629cea3))))))))))))))))
(br 117
(br 98
(br 95
(br 127
(k 6 15 0x26c234914661a51e428a87b8d8fb579eea312e8ca362651512f333d946579eea1031d1d46509ee8ac1450a2b0f21a87a127bc2c7295eab)
(br 130
(k 7 15 0xa3204ab08d982b325d1e519368ac64304973ec9928d671311ea1256518819092e4c936899ee2bcfb39d43072270f2ba3056651a424b93623ca32bd232649750a265589b23c973061f0d2421834786a1f0b)
(br 125
(k 6 13 0x424f7264c1182af08d9827ba0ee539966a3103131024b98657a12a12368994659932579830d15e8993660c3c5195e738852651f424e726cb32be36ab)
(br 133
(k 5 14 0x45428e73a461a9090d8f92e4c8af3053689943073dd0f)
(br 132
(k 7 19 0x8b2cd46578a34351e60c1c59c7c91a6c2cc9b83a5cab20e9199257c6c86a642bcc18da4648cc1488b38f9364b957190b38390d2cd4628cb38d956325331526e8f90d4c92e8ca0f1312e64a0ef708ab0ce58395648cab8693241d2e4bd2328d158c8ab899eea114223cf7325560f48d285324d9830f)
(k 6 15 0x1330c357a4f2b2770d1024cd1b3065321115435671f25c9b21a991825195f190c9394aca773d9592e454e74ee1a8ca364ca844665f13186579824da270f10f8ca0ef7))))))
(br 123
(k 7 14 0x1213544e8fe738d541499394a128d0b55b0c2ae4a5198643d193963e7d88730cb983abc2351f419366a90f41e127d82e6326173b042e4c1838e725ca5325073ecc38c9ca518c912e729931944c9d29aa38590b30d4520e4c9828f276122172526556b3)
(br 127
(k 7 22 0x4ea2a51ae4873ec82996738cb7d8fb8f92e8d84de568dc26324e92310584a8ecb24c973ed1b8b84acea9332e0e20e2a2127db2d4224d1b4549b2e49d285463544d61aa69849746c9b07a48a429a9aac14151539e1e06120e4090643c351f7d91e91a2e8d2849d25d1543cb97293343e16af2acc9)
(br 87
(br 85
(k 4 8 0x8791f0d0d54861e8aa0b0928cfb)
(br 125
(k 7 16 0xac9025c927071298c9731f0761cb07235965ca5c9cc6c9d2469b139659825c87149a3e21a82966cb2e52e8d93b1718648a3624cb94662e4d966a30873947f8ba3e8d97273a842ba94659825c9264e92e8d94a4dc3c608c187a3e50a365293651a0b09)
(br 133
(k 6 17 0x25cd511a4db9c8c9cea1274a50b959a4621a5c9cf378b9072e6422733746d2641d232e52e5094619ca34d94a25cb94e9212e62b0543c3963f09)
(br 132
(k 6 14 0x27a869aa8d1ca90a1a9746c9b2ae8d94a28a92c34a58fc8c4391a72a329194652a36a111983a3e8d937152cd051253958691a328b926225192750765a364d846c358252a0b0f)
(br 130
(k 7 24 0x10e618f25cc94598f24cd06979ce9588144972468839233939d1f1748c4acb3244c38ba47190ce8c97265a2e91c84a586f22cc38ba4c23519434e78b91e919869727259c6c4ba749b0932e5212762e4d966a31025c9aa20f3328cc339c978ba4611a61c5ce7356328d93aa10e72cd334649183c5483996519264b902a50fe4993a5092e8d9365ca2b0f)
(k 6 14 0x52cc325d2146e1ae729646966738c31cacb4852e6ac649b2321d972a31866aa7428d1e6597228cc3498a3909668f88f32cb94b9374651f2ce364dc54479466aa944bd870f))))))
(br 130
(k 7 18 0x25c4e946c332449932609aa5194a0b31726c9d2e4c34b92b244c344d0722e81c84972949926d153edceb31864949d12e959230728d6660c34649aa4b936899824e9ce25d172e499434d561a1f0b42443dce7d992ab)
(k 7 17 0x9724d0b28c9d12e90848c94992e5ce35632518c921a90926859ab198b93a22e8d9373d274d5899192751335582b30d5599724e9ca87b2c324a32e4e5355661aab347982186649325ca2e4d872c1c9b3262ab37384eb0e1e2bab31ce5ca1f15528e785c0c598389466aacd2f0921273992ab06f2e56647d56265926094a21e73b0d130e53550d2760e89946b329487aad2efb))))))
(br 95
(br 127
(br 123
(k 0 0 0x0)
(br 87
(k 7 20 0x2c4914448f28ca92e4c1196479728a94d908c14cc534d92e4cd3222e32509467391988a1651e1e55c349991e489364b9ce69838cccb9304cb83a328a94255899c1d198894751a1e84c1487952559a641ca343ca92adca06cab82bec4397239c84a32449824792e73a340c9ce9943d0b152729cf112e4a334e1aad)
(br 86
(k 7 21 0x8d49ca327ca92e4c124254a225ca373306546d0f28cab90952fb33c4b982121aaa473346516465217d88b4c927087459ca9391254c848f2451f266221824b962729a647bec994f8572a48b34ccf5191947d11558d30cf7d93343304ab8788b24e9199e9927d1f2e51928e163ed272e5ce06e8f9a6b12349123c9743ca6c8420e69e0e32469ca47a429f1224591ae7264a3a8c45946879caab84c34c9)
(br 88
(br 85
(k 0 0 0x0)
(br 132
(k 6 15 0x9a73a5247a450511ae525c9e98269c6c9911b2b71925ce58289dc649786a7c2328526e1a829331520a8ca8465a0a72c3d0b)
(k 7 20 0x9ba864346090a949a654a4f2125d1f83ccc22cc139e1a994640f68f9370799ae4485961ca829721ce8d414b945c1e6715060a2a69c34970c126c998392e8a9a705999729f037c1e66a143c4cce78688b15e424ba3e678c18d9328c89199ec139c9947c972a4b94d81373382a32479a68f92e732e53e4cd1f464cf32d424361efb0459725093f338399f0b)))
(br 85
(k 4 7 0xa9454c93950f42472a1e8ca171b)
(br 132
(k 4 9 0x4351110564d1c264cb86a0a8ca1e51a850b)
(br 130
(k 6 17 0x234e527c67a66215328aa8422cbd93650bed1541e8e67a8c4cc878691e9197267a3632d36435324852b25c8f28c914f4b946cc9266228a87550aa50f0a65c9824ccb93045ee7)
(k 7 16 0x4448f46d2125ca32e4c13eccf12b33c4cc8b25c8f3ee0e8d548b95194724e408f69aa648f394d3266b94f89991e4ca2a518ea8cc1d42738fb19e3ed1aa94645ca8c83899bed7272a7e222349130442a5245a46549a6b946445946a133e162a4a123c9f244d33061f0d))))))))
(br 89
(br 130
(k 7 20 0x49ca94849b25c992bc4ca0ec320e4c9627da7caec5451d3e4da330d44c4f9864c952a11862653e8d9ca8ca268ac44868fb6492e8aa8c61a26264af3968ee712546ca13049728e1a20c8f25d191f4a3aa9928a9254f915326262a5212c51561c2c8c8994951b304fb89a2269c2428c9b25d1b30d3e2c4e75089f30c992bce5889a630e1684bdc2c50d4251eab)
(br 123
(k 4 6 0x464a924a64a5257b94c3)
(br 85
(k 4 9 0x9da1688ab4a122c8fa3688a324f93658942fb)
(br 132
(k 6 16 0x11e4d946c944426a9f60c34a6a5e8892e909252650d7da3e8d899899a68c94644d1b64ab461873a6aad30c99284d386a2a89982b12270b)
(k 7 16 0xa985c851f46d132bcc934ca11376494257a268d9524d9a610f0b24e8f9caaa9228d9429f39cd38689927ca3324d356c944892e8ca365093e4551b264e747b0c41c9f60d1f2bca134e32548a3b04a128c9b25d1b2bcd31328c942839a72744ce786897a1c9f304d328ca2a36c956860a366994289c3562fb)))))
(br 123
(br 87
(k 5 11 0x28ca92c50730c4b9524ca22848b14951b444c38ca1e83a17050aead)
(br 130
(k 7 16 0x9933c2e93267b245192e839194f4a325d3eb920e41c8dc665661a844c973110a19cc1550b332652330c9b8d98250ac50f28e879930b116479324d9864b962729a6484b142ce583aa49292e619f687c24445925ca12509ca588c92c49b2850942e32ab)
(k 6 20 0x24688a1683c645191b494c349cc126cb947c971464b97264c4e4628cab27c0ea669dab64205b559823e9924691e4f9224ba3e61a364dc66224460e54962e5)))
(br 87
(br 86
(k 4 9 0xe742c73a2285a0e8309791b2ca32e4d3)
(br 125
(k 5 12 0x8b14ca334c972e50f30ca920e30e1e8894660c345490d2e41b99c1472a0aab)
(k 7 20 0x8f2248d34d1b1433743c9ba1f194849726cab0cb309829928c58b951142c1028f25e164c9098c936518993054b4649b8897223c9747ca9445cb070c110681868c3838a98d946103338c9364662a888c1395725587f3061e46511848c157497107212a49926cab4550943e170524a8c9823054b2a433a6499a4a48947152671926e0e284993050584907424b98895641616e7)))
(br 130
(br 115
(br 133
(k 4 7 0x20c5ca8c519729b3051544d09)
(k 7 19 0x21e3692c1c4ae3692a3c9120f210852e48f49cab244e554c441fe1a92a649a973190738da0e9b2668c9324dc54489365ca7c27a5c9cb1154962839324da2b131338da4a5c95661922244b12e53e4c92b2c4c343632464992a62a22cb92ac912bb1526626a11258da0e33e3241c8d4664288932899368a93e395f6a317251a4a4951e4888d90a264cb0446c99589424da2309))
(br 85
(k 7 17 0x133264fb1f71926d15266679724cc9399e831729f4861a8c8994dc9443467104b99f8b9464c9939368ac448da4a4591a5c867c9542919374d93264a328ac4d0943c8c848a364d99e23ca3265425ca430d4664a8aa1e849930b1278691e4ca1e4da2a89952b1)
(br 132
(k 5 9 0x4dc4ad2389ac428e328791932d3743e56a1236fb4450b)
(br 125
(k 7 18 0x11b41c83a1c8f2344491a8dc4443c8d2130c88a429709797a47132649b1868999e4d93eb921a4351b32cb9928cf23e329194718d194f88f22c5348ccf4892e4bd2325e262153261a8486936c10d34f95249d073fa8c4f89f8d97221d1646d224691e919866792e5493233c978c8b933d36264c1466265451932c9f25c9930d42b1)
(br 133
(k 6 18 0x1932110e458ca5c91a478aaa46832448f5888f30cb95192e67c3441cc148993190cf25e1a8c9929b4542e49730e1a64a7d1301d51b3790e912c49f48d1325ccf86a850f)
(br 88
(k 7 15 0x4848398648c20ee58da169249d4346d079092e117554ac9b1d5330d25643522839364bc6425e324c95315021491454e539972699be669f24e8d9824b93e83a2b0f13d33d232e49125d07a4a328ac4c41e1a8c93e4b98687a2aa1)
(br 135
(k 6 17 0x49d2b234d34dd1b2768f2372326e4fe364493246e4646c8483a6c973951145461a266792e729364fae410e6199e6591e4fc343faa64a8aa84c1)
(br 96
(k 5 12 0x33c39a2292a7c20c910b3114649b8690d326425ca2672a0ea3)
(br 136
(k 6 16 0x8722461a44c946c8d20e8d9932110e46a368f2564ae42489928dc8c970c09ccb2a291e89a0ee526433c9746c9954972a310e4865e83a6cc39cb151924c9368a9ca9f)
(br 80
(k 7 12 0x9fc9449d9e61c3486c8c61a4a72899b0e1a67a4497265152665c88b48e56244972e4e586c642061a7286f33c8611e8cc3487394cf4892e5ca7c3d8da9993322cb923442c6e5e91a2a4b92b325324ce0f13)
(k 7 15 0x47a0f0d26e4acd3a6a4a64c8c9f9164791a116c3839971b0b1b0e0e6790732e3641d1a9192f2108b21e1a47841c364646a64235070e5619cc8f25cc9265525ca8c4de1a8c9197290d464913963683a6c8cc5420f0d9292e649324d9a69f0479125c9372511ba4cbd23548a92e4e55192e11aa94ca2a8ca0f13)))))))))))
(br 103
(k 6 15 0xe74cc9943d192226188d9d6566093e4ba3227d966995632cb12e49734cab46d198789498269c3e2646cab2649f50865a1c8f34cb925d1b464e72ad5b0d)
(br 86
(br 100
(k 5 12 0x12139d2b32ca348cb6c6487a468da3e73c25071f695997132a50b)
(br 85
(k 6 11 0x9291f0d10d23e373b15986a265de1f231231f26a87a3f212651142c9993e4ce4e8f92747e264c8e52451f2661efb)
(br 133
(k 4 9 0x22d1f27c97419a651c3509)
(br 132
(k 7 16 0x46c8d4942c51a65c8c434e546c8b25d0f10f869f7a991a1ca293586a4a6588d8d84ee1b3587a7c83891a1c92a0c8b8693e60b9c22e1a4fa64d4839e1b234691f43d626993e83c6458a5e08322ce5aa91b0d918c7c8e1e90a324b9a683c4c92a1f1111b0831edce4fc351aa3)
(k 7 17 0x39d2521a8d93e9924a184b939d2588c645c9631328cd316b27cb934e32549212329f2664a286e727c93b04e506d4597260c8c9148491916970af190fe23e4e8393e9934e1a1ce60c352125c992431934e2627d2146499445138787b494e7394d314b34e1a65a3546fb)))))
(br 134
(br 132
(k 7 19 0x1ce438cb552349d91672a3c46c8caa91a30d1f0f16f484d38da0f192764591a61c549726c428ca468cb41e1e8aa65130d351d3542a7c479324d93e89aac48a76394cb22e465592e589474ed2332cfb8793225672c8e3212e559f673c8e2634cb14fa8419669a1c9b4ad2922cfb9193e89b044c8fe65982a3)
(br 125
(k 7 17 0x839328723d0f25cd31a665a36919220c5338c92e43d32b104c8e67f245ce9b304a391958a6a73a7c7392e60a1e69c4c8391e48a364c9a64fa1e61a844fa2612261b9d53112aa3d92748d82548e727e424b9361ed328ca26509a6a326673a1eab)
(br 135
(k 4 12 0x32c8d4ad21464b12a49726cc14ece5)
(br 136
(k 5 11 0xc339d0b2e4439728532c8f28c9b24a51996739163a982990c3305724d9ca9f)
(k 7 19 0x32d2734d0b037aa5065551b45a4f331432523c5550e0ca45a2a73d556221d4216385a56929cec347a441ed064cc8594c842166f39c99ac50647899ac4a148a2b1f069aa489284b949c8d47e6697085a4586a324a0de5196283859969912e739a650902246ab1902668e83244a38599669a6c2451985b0405ce6738c14648549c8f2451b39d464b842a0ca330ca125c9b85a7c92952e5)))))
(k 7 15 0xe732c8727c9b304b9232d317260a26173159d88d88ccc508b3a0ec930ca125cd32e54626c46972618fea390952fb20e9189732e269093d8da2213d8da272f48c26c651525c2192e9da7d0f50c249093e34e3e4261e4d90943cfb9d90743c9b8d98254986b12328890f27ca148c87937257d952ab)))))))))
(br 123
(br 127
(k 0 0 0x0)
(br 89
(k 7 19 0xd319446451a43297da1627d132b52524a4c947214449b6098654962e50b968d4b2c4fe304b924c972c51e4c8c14e93609d8ba42c12662254892a3c92a449d4449726e125094a51956121444d349c997d92ec92c4c12744c93658a94a114658aa425ca92c49ec383c1411e73c65214451f28c9913e519870926d82528c32960eaf)
(k 7 18 0x2762ec339d5252a1305394d31f651a0e8598609f90b0c4292b479aa3549d4d92e25d076998613b2b30d3e15d51cfa4eb4d46274c328d42fb8284b982a32a5ca4151143c9f28c34dab1355ae44699e8c9ca1a684bed07194e560992ad15a82883a1e55c14e55c95284872ae58660ac45c91923497274a95685748f4456d45d1a72c14a304da131928e4aad2c58261882c944693d43d2556962c130e0eaf)))
(br 127
(br 88
(br 129
(k 5 14 0x41c66122b50947d325ca2e4e90f2948d2e49f5090d414b945e2a5499ecb394e7)
(br 86
(k 6 17 0x197173942e4cb679ca69a3e1a6cf48c9147d2e4c865a2d3a33ccb8b84c9824d9aacb3953f0d19e6984cc34e54fc3c45c8321d9672c2483a324fa1e84c2ce721aab)
(br 96
(k 5 10 0x27d0734c46a4c9b2650f09387922909328f93a6993f0d)
(br 85
(k 0 0 0x0)
(br 132
(k 5 11 0x12b2568f24d1b265171268b94a4ea7c829264e94a9b2fe9aa0a7dc3c7da1e8294aa122f15)
(br 115
(k 1 1 0xfb)
(br 133
(k 0 0 0x0)
(br 84
(k 4 14 0xa1cacaf33d1e4d92648a428fc351534d07)
(br 134
(k 7 16 0xfb3549d41cd34849589d93a3c9347c4ca6c1749d57926919a672a3e4b8e58b94b25d36b90fb6592e4c9558c89757a84a39228c9731510749d158b9324d9729f1178c936489266989b4f9232449fa19194accf4852324495ae4a1415ab0f)
(k 6 13 0x27a1851a4e9173ed1e23d264d93305233151268d9213548394b172660a8a9369f1ca41d21394729a69d829051059c93b198b89d2953e8aae48b8999f73d22f19828cb4662a4f53ea10a17da0b0f))))))))))
(br 129
(k 5 9 0x4cd0b21a45d7221b192a4869528d3255acb394e7)
(br 101
(br 86
(k 7 16 0xaf3ec4e9729f8bc6427da6889f651c242cb199ac3ca908746890952af244d57d8fb47d3212254982fb4e94649d6b2e4d58b9a613a3051a699266abec46c5c9b4f88722e4193a9f264a38489b1217da2e69a12af2326a93284a2e9f87c34c9)
(br 100
(k 2 2 0x2950f)
(br 84
(k 5 11 0x13a8a9f70d4449b1168f9f68f41c4c942435154849946cfb8b93a18e221f669c361eaf)
(br 131
(k 6 13 0x7d90d414fb5c93220d09889366093aaf090c34af47d723050d455098b8af3053a9f08fc5c95c251b464d52755ea110926c81379723ec8b9228495f0d4553ea3)
(br 135
(k 5 11 0x2949f2749b34c8a8919234b4849b2761a7dabc48d5ec107745ca134d5f05)
(k 7 17 0x6ac84869222451f465f64ca36af21a489329b242a31aa4150d46d5e4654751c5c09b2260a91982cf28d726a8fb57a748b933151199aa1a8f9aa435320d349e1ac12e482c8486a4d1f46c86a645ca762e34c998aa7c27cd38b87d93c8bce5152755ea111945c995790d464498c1b9c5c994f936485271cd3a4649b0e2909268d9324ec5d468ac444549952a1a4aca33ed424da224e836c149d4458309))))))
(br 86
(k 7 20 0x41ce50fb22c8f2755e2352e1848b48c9d24d368f9468b9ca549ce4fc344f890b561a73c3c86aad0b22267883a2269bec69d2c45c8467a751f11a69c2469a7c5ca971711a5c99ea342c235437da2f0f86b04c9)
(br 92
(k 7 19 0x25644a326a9364bc1482a328bb4c485173951f46d8269abc9f15e69a842249b284c169952a320ae712e5787d916cf2bd368ca3e8b8a5a0a90a2e8fabc9d6089b2a4465aa60a3e4eabe228a93e25c9347c9f5084fa424eabd15519cf0d11a51a1a8c9424e9193051e7390d46cc147ca911a47942fb10d60a3e69a3630633170ce50a7c9d4549c9aa4b93a8ac44a357c1c73c2c86a2a579a6ab)
(k 3 5 0x10941ce534ccf))))))
(br 89
(br 129
(br 86
(k 4 9 0x43497a2e86a32cb42ca92acc9)
(br 96
(k 5 10 0x45cc326c83a964da6b110c332e3258b9439df665c144ec9b30ccb23df70d42c86a2264a1709)
(k 7 20 0x659175560e7393672c651513e72a2aa1197132ae839ce4d9ca8ac4427d96a31ce4fa2651b24354c98ca2a50a2632cc951845a4e54a4265b54c939622a509f23c8b2c5192452124c993949b7d93b509461268f264a9146d573c350b0d52950b73c148b8fb1b505454e56199239c9f50a22394c951883b0e1a85c246aa16ab)))
(br 97
(br 115
(k 5 12 0x9927448a324793292c347da130545441c972660a72a2b11132ab324a9)
(br 85
(k 0 0 0x0)
(br 114
(k 0 0 0x0)
(br 88
(k 4 11 0x49a364c97224c972449982a2a8ba128f2a4cb)
(br 100
(k 4 10 0x11e44a227d9826592e4cc1ca9)
(k 7 17 0x4340ea9d24d3e8d9174861a8ac641071946e0e4c9072bc8393e91484a925c839731126449c64a186bec13c911268f2bc41aa49715e990b2fb8389cabc3ca7c914851925ca9264d58b8564d6499724bc1c49c5cfb5084c92f078a84521c9320eb9264499aa8ca369d15ea9456230507522c9346e32888da2bd19182659aafb86a2a82c242728f10648a5ca9265151228a9324e8c18ca7d1183a130b))))))
(br 130
(br 88
(k 6 18 0x2428c92e69933071478399632ce74f84eb05264b837a7e364cc5ca11971529473a2a52997131cf09047b04cb34e0e73a270d119839ce5ca2a52a130b2a4ab)
(br 85
(k 0 0 0x0)
(br 132
(k 3 6 0x27ca544ce742ce5)
(br 84
(k 4 7 0xb91922bd7223d4a25d4685c1ce7)
(br 133
(k 4 10 0xe7494e51374949d4851934e1a89b04c9)
(br 134
(k 6 17 0x97274498978b9a64e93707048b049732d192644acb9609224fd5f25838466564891283a4a4995ec12b28cae4998ba7c838912e62ea344c24e49c5ca36593a89a8445ce53edaae7)
(br 82
(k 5 11 0x11e489728a9271726ca12bc32c8f2bc9b3960e23df689cbce7)
(br 115
(k 4 6 0x275133945791e89932fb24a899f6609a6b9)
(br 136
(k 5 17 0xc141a7cc923c91484609929325d1b2641f4af4fa8c64a6c3ee328d9369d1931544ce5)
(k 7 20 0xcb354af24489a3c953e23c8b2bd264b8712e5366544ac9b252e58225c9b305a7070b94b86ab046d5788132c8f484931f6488399bcdac12e53e1f533172964ba420cb3f9269f355f63ed1b8c9369d27a4ca331507d275158389f264c927b158ba8c4b93672a2b130973544f92f3d2760e27c992be2e2b3174662a51a26a1))))))))))
(br 125
(br 87
(k 5 14 0x1fc8765a36549a7070be91f4b34ccb86c5ca323f0928412e8d94717869531122e50a2254a94e7)
(br 85
(k 0 0 0x0)
(br 132
(k 6 15 0x15b3b1ccc90ca64a3c9746c9925e86c6432cc9a592f1121a909ca49a364da74a1192a334c2649b27ca3295ca264b160a1ae7)
(br 88
(k 5 17 0x14d32cb934c9746ce512745c5c9164893272a3c9746c9b34e0e73c34a544c86a84a9)
(k 7 19 0x3052922c9d2a48395265a4c9b2951b28d1320eb7865a763e4993650a36529a651a27190b93e93a69a26305212e4a52849f28c9b25c9d12250946648c947e5f0734e3254b940d38cc5c994fa265489326c9d34d82127192a4d364ab49592250932519a62449d2a457e96ca8cba397748a429f25d1b122a30c1a7c9360a4256952991271926c51a84147609bc9d4fb94d3839cf0d)))))
(br 132
(k 7 22 0x4ed113048ca2a8998317047a76e5649964b8c14c9360d532caf43cbe322964ba373b4fa2e4e89e94ae545e2a324ad25e9f45c9d518c14a5171cacb8989d508d51ca56b2623070d324e7634c9d284998b89f28e2a4f4a322cd360a2673c3447869c349b609cab142cab)
(k 7 14 0x1ce8dc9421dca8bc648c9cf1509ec5e329f12945e7a4ec4c6590b45e32a127a4e9728aa26529178cc4472a2ea313234cc14662e4e946284a342ccb4fa2213e58b54a373c34528af65962a905095288c95139ea1611f264c14451e8d9526593685c95cac912e8996269839d06869a72560992ad))))))
(br 88
(br 129
(k 7 21 0x4bc829328ac5c22ce732c9f295232e5f68a98232c9f12948d1f6aa85158689789895a2a46a1a8f11e48a424fa1e89b544fa4687b060acf3941232449947d0f44daafb454e567aad0b2a473c24529728aa1a60c1c4e9f6b0922849722e4cb8387db3ce782905424e78a83ee0a48b3d8254a16559cac3)
(br 130
(br 96
(k 6 17 0x1194cc8b51d1b20f2b27c41bec4f8af46c8d86c849328aae9264ea6c9910d3ed1e3ed5e4360e4fa42499331709b67c4cd342490936899a70f)
(br 85
(k 3 7 0x27cd38da1eb92a509)
(br 132
(k 3 6 0x294d344d0f39ce5)
(br 84
(k 4 6 0x26c3ec9d8babc6193687c1d15)
(br 133
(k 3 6 0x1370d44c9f2bd0f)
(br 134
(k 7 16 0x4cd1b3ee6e9391ecf1870724cd311e379a69f13e499871744c499ca30d474b93a41d1b274e7578fb1849d4da2e274e73953e89ae47d9caa492b8c841d24c34662e4fa26a120e4fa36919a68b9266a9428984dd25730f)
(k 7 15 0xc325d1926c9f1aa4b93e7295efb44c20e61abc99909074cc8f454992566f34d3e4d8d34aca3bed0724c4999e9f265158b84db3e26cb0cf3ec9927307958479ce499cafb265078b8cb33d3e19f193962a89a8489c3c23c9334c9f65832cd3a694272bee364d95d8a9398b93989913879cea5)))))))
(br 103
(k 6 15 0x2e4cb39d2b0b939e6b172ad133044b8aa91a6aab55623cab4c8c3304cb8c846cab91ab5368b95e4653e1aaad45ccb8991b2bc9912f1927cab509530d)
(br 97
(k 5 14 0x51d1f658b2ae4cb83832e8a8cc1d0943e2e45ccb424e78a88391e8dabd825495685c34e5)
(k 7 16 0x10d4851544e2e9730487b2c4649f46d1f2324fc5d0f6a886a331727c9b3049d43d96af2a48b93e093a4250c3d3545e1a52a7d9612345d1b27596609370d5795273bec7d84f98d3ed3b1913b4f89f50883a1e8dabc9a9424ca7e2f0d15e4f9224c94b15123879367d9a6c110652ab51365a1672c2426ca18693eab)))))
(br 129
(br 86
(k 6 12 0x7da16b923285b54a33948393e4d84ea5c9b8ca261168799f19728a5a4660c3d078688ba7ccf5189f434c184b2c67aacc9)
(br 131
(k 5 8 0x324869366a942b910f434a14fa5c4461a8a845a5d524554684992c3)
(br 85
(k 5 14 0xd51ce23d2324d1f26c9f295f633c9b8990f8894685ae509)
(k 7 22 0x89932cf26c7291743ce54f9368a90f2749b8f882b3c27ccb48c9722c93679ca9d26c909124bd3b1743df626e2644c43ce527e323962acb508e751ae4829328793e4d90f226879196a9118ab3d72a509982eb04e74eb3cc345414732df661b3d3e4dc4467c4c4296344d0f39daaa128d730d1870b07543d1567946858cb4449727499394a30a3285f6e708724d1f265f6649cf0f42d86a919709))))
(br 87
(br 125
(br 85
(k 1 1 0xc3)
(br 132
(k 5 11 0x39c4fa3e87a3661832a5d1b4eb2c729cea1444aea8d05)
(br 84
(k 6 12 0x23c82841c34914851f37b2c8b99e86a428fb0c82a3e4e9a6479cea11864c937110c325c9d2849b86a230f0caa5)
(br 130
(k 6 18 0x27c83a5c67a2ec1073a4a6f32c8f41a461ce458e733e96c1499a64b93a2730748c9746e224d89f34e2eb918667a367293aa10fe8b97217c7f50a8c1a68d27d96a5)
(br 82
(k 4 8 0x4848f28d11264d327c11e87ad256b2e32e5)
(br 135
(k 5 16 0x9bb2c8f2e5071375ca4d1f1069746c9912172a1a4ba371726c4ba744652186a3683b0c69a8511)
(k 7 18 0x27615a8324c9934ca1cfd9e73a370d1964ccd3839262e63e33d2e8dc64304295c9329b19e2e6329089bae5268f92e8d93220ccb34c994fc5c20f0d2e49b4ba748b88d922c186b0c658b933c9f46c9912983a371986a8422e839964fa591e4c91721c8ba7c8399e4ea4c9b46c60a64e730e1b110fe499a612269a7c93183192662e4d9ce4e9863947f2e542a3)))))))
(br 103
(k 6 15 0x15d1065d27d0b3049d10d99a4a889464dd2f6a9864ace522ca5235428d93d23450c349c913254452130c99a36c128e2e4ea2a22275495155489b3043061a419424d97288c961ecb)
(br 85
(k 0 0 0x0)
(br 97
(k 6 13 0x9aa4690c651128c3591e50a424ba3651a128ac144e9324fa428da2260c7c415824ca2a4151f2655225d1b28d3b0712e8da2e8ca2222b1f424c183a0b0f)
(br 84
(k 5 7 0x1114550f24c3b8de4e94288b2c1cf0d2ba8392e8d6a85293a8789943ca537c5d9705)
(br 133
(k 5 17 0xc31922e698a590647a4d1f25c56a6ca128c869398c9ce9f275154460e87ae509)
(br 130
(k 7 16 0x5aca325c9d445cb2f1068d92146c89465399293a8aa7c11930ccd2546c8f6088f395aa14d3a13f3348c874ac8f28d2546cbda5d4259e2a294c134e131724a839a64e9428aa221789f3fc3c1832583996435212b24791690a349325e2e0c18697792c1c56495d8c9724ce786c5d3e4e841c796a93c97275421a7078a9171069c92f0732c9f46c9d456220c1869849746ca1274d34561eb9)
(br 131
(br 135
(k 3 3 0x4e48aae4cb)
(k 7 20 0x12f47c9b1a67389392ae49932c256929cab986a12242b973811f3d72ae5092b49339e322e52e8d93317182379ce2e5264c936a3117439729d45424c4349728ce75c93a6f8ca7c4b93a465092564f4e437a5c9e91692a451b4562e4f8d527ce725c9d28d72a11724b9324ea2a2e48b93651a0ce725c45d9651a4a4892673a7c9d8cc44084a5694916d5a2a4a8a9824ca37172369f2ab1128d96a5))
(k 6 16 0xa52329d46d112642953b22e3246561919194fa424ca3688c5c378834f9368d93269c3d1513e478a521a8c9cb2b8ba1e8d93aa11428d9364ea22a315ac1)))))))))
(br 130
(br 96
(k 7 16 0x7da3c4690e929f69088d445ca4da463ee26cf265074250f1326199234f528899e45ce50fb4093e0e84a8c3a9164ea228b946729a6928cf32ca5174a3195908cb196898ca749b34ce57d824c894952334cd58bb3ca3396261f69284ec5d1e73b0ccb3960e30c8d4f48f34c3ed3ecf1194f9a71713e9d137138686193b0d26cd5394e744e1e2350d44ce543e16b9)
(br 85
(k 5 11 0x8b8693e8a9523949f7390d22cc38794a30d4639c974651528da6b9)
(br 132
(k 0 0 0x0)
(br 92
(br 133
(k 4 9 0x13e549aac309f2a4e5619a70d44c89a950f)
(br 134
(k 7 15 0x33d2324a91d24679172125ca303aa331b0ef236792e51a6c3960e67a9251c5c1d51b2a59630c9732e0e4da748b98645cfe4b9ce4d93a9f0e7a4c4c73a4e519aa3a955a4a328b93e899caa119e24c7546d3a51845a4a54b3ca34d8cf11f1725ce726d3e89c444b9424e865c95364fa0e34d870f)
(br 135
(k 4 6 0x34c5364b073951311595a2e4e9caa1)
(k 7 14 0x3193b1730c8f2428b8a59289b275f6cf24a6199e08a9ea8c978b825d97078a93646d3a9f11b27523464d325d1567c4c4b91922e9193a4bbed9e4f9174662a12692a464ba2acf899ca51a842959e20c61a36529fc974f93645c8bbed071574fa469726d3a1365492e52a36cf8991762c54996c326e2b1113a54a4252925284976189726cc327e0e2749b25c4db4e2644cc328e22e7))))
(k 5 18 0x25cc924642a3645a2e51a4a4e9f64ca0e64a2a8890728ca145cc94552ecb42cd3)))))
(br 103
(br 100
(k 3 5 0x2ac8b936879cf19)
(br 85
(k 4 13 0x43425c8b2352523d2330d192861a5493eb9)
(br 82
(k 4 6 0x12146ce724456a26d50c121dab11)
(k 7 21 0xcb27448ce750a230d26d1322210a60d1c8d883235ce9322cc34948f1172309b15e6f0f34c972b317464a3a7c2352334c974da2f1329ab3a324ea26a132e1ab9090afa4c9964a4963210660a565c91a9323d2310a9d25c60a6c994644bb9e1a13e47a4a73a4659d3a4b9330d26a60a2291922739268fc662e2464c92e699cf0d4646ac5e26494994648ca770d09325c9d86a324cc5e1ead))))
(br 86
(k 7 16 0x434e53548c88d2951928d134b9364ea1f072120ee9f44e1ac113a44d0e51a1e435212d30947c9946c2290d354c284a364dc6430869a3f191a70d265117d8529cb1984c5c8c92e8d93220e0e4ec9b84893265098b88ca0d1b2349748434e2f0928f072649b86c3d3ecb21e49a3e8d9368894aab20e4259654956c9)
(br 85
(k 3 5 0x22239ca161992fb)
(br 132
(k 2 2 0x13ec1)
(br 125
(k 7 18 0xa146c9909b1370f4b84851f46c9d8bb04972328d9474bd1b8384e8e62ecb26d3e12e8dc1c4fa362ec6542898450c383c349b44e22b90c3868895c89728e3d9a6b92849b13e5489146d824db960ea30914f91123254b95135ca943053e50b248c95223d2528d2325e1a50992e7)
(k 7 16 0x21ac125cd309726ca972a2a4e9823558645cc3275961825193acb39d3e2349d304cb8989f4554239e224ac11a8f95b0ccb30445c8d4851b455964d94273a7d1186873a428d93f0d4652f444c12329d29a86a2654c961eb9)))))))))))))))
(br 98
(br 123
(br 127
(k 6 13 0xd739488a3313274c9285054250b3545f94a739729b0e542d3214a87a1672a65092e622ab11f8da16729aaaf)
(br 89
(br 129
(k 5 12 0x2648ca263262e4e89d55986e726a4eb1ca318f091870b18707)
(br 131
(k 5 13 0x25e8e889ca9f1930b44caf1929fb0cb931ca527a6394b09)
(k 7 17 0x46c494e591c648c9119092e8f992446364662e518972e4a34d93b1313e579ce6398630c64a649d12e579729b39e3f051ce4c9864fd214649727622264c38b9ca12f11396265797251bec11e4c9368b244fb27caf2e5cea517e639f689a2220cc9529870b24647d1e5798e6193a31cfb30e1630cc98994b0911b828bf39ce58893e4e88f2749f30cfb326160db3d25c9d31e2684972ab)))
(br 129
(k 6 13 0x10546513394e761ae4285aa2371944cc373aac6192b6b9ab0b187090b982a46859ca4ea26c123e89a22858829aaa344ce760972c7172a69866399307)
(br 87
(k 6 13 0xab39c5f84fd0d0651bec559468b93a72c447d95650a9455c3c0953647946558e74957f0b0bf4961655a2252c2472a46c311b285565c982d506331e865fa1e849aa354752fd0f46c4fc658707)
(br 115
(k 5 12 0x4448f35461afca524a3edaa1ca63a268d274b9888b9528fb444b98588d274c387aacc1)
(br 131
(k 6 13 0x1725fa6c494e52758e31c4fb04b9276364849d42df689942a317e63c3c9e9ab09324445464ea2648c9b44d0b15d7ec3)
(br 85
(br 132
(k 5 9 0xfb42d1349451cd79098f1122682a4a88c3ca1324a5)
(k 7 17 0x146bf18e23cc34864a4d91b33c14918a323c9748c9b2e633131f651b5425e3e11a8f92e92a47217d9ca29ac73948f3ec978c897395194d88b31d3a2fc33a34c7396265cc449591928d8ea51053969a4e9f6899193964a6a855ccf4d18e9d26c469aa4f9f6bf2e6230f1255f9864b936484c96b9f6899726a925355138895d23c99284c9274b93561e23289946c73254b0b))
(br 132
(k 4 8 0x31d0b46517324899f6c1284a5)
(k 7 16 0x35c9d2e490a2e4cb0c48d1b285460ae4c9371b12ea15f8a32849b6bbec30cc746c9b8cc4c30d2b7d93a63b54898a2c85f63948f3ee324649931e2e1f64f4c7466464f9ed1726c9d6088d45cc744c82b55731106aa15866397f0f08f45c91265468787323cd72452126622c91f68fa1e46d1343e225091363992a520a3ecc313e63a364da8d172851144cd55c8c33ed132857e6491320ad73254b0b)))))))))
(br 125
(br 127
(br 87
(k 6 12 0x49b04a129a8c9af304839088ca7e1a8b9174362287b2c72b9c3893a659368b8bf26ccb888cb5c942244cb28547071ce72a1e52a130b)
(br 85
(k 6 14 0xa3121519ce48d1f2861239c938c8854d88d5ca2652c6c594499933f5193a849971127e52a1b0f42c39e42e5)
(br 100
(k 5 13 0x14d244993944fa326b9372f86803cce428291b8b9174362285a26a3)
(k 7 18 0x22e4ea8d1339c24d176b93b0d3544fd3346ca151a1e2366aa25134650d23651c1d0f21a8390f1165ae404cd3f27a6a470d155978af2129a932969392249a43072431b08d99a365550546d266aa33112848ca2286c5c91c4d46bf107869225550d5c94287a1209f2248d44e4284a46489218b92e4da8d7ee506aa4688a324da26a332ce735e1a7294b0b))))
(br 129
(k 7 18 0x48c911262cb951744c9d26c8b93a89b2c6ba0aa543cd50c5c150d41ce546ca14fa1e20e9f45c9d3951343d96b913f35e1e4da2e7384fc360e27c9d28d0f44e2235c9b39e0ac332407f47659364f94227cb925ca530ce544dce51a12ab1ce39c1969726ce79ea365c993078c8619930745cb920e9d88a2620e9f519ca12e739264ea364c8973251b8c94660c1e1a1868ca7ca584956b3)
(br 89
(br 131
(br 132
(k 6 14 0x10d48d21304436969306f48ce26095e973251b19672a648da1a619ab19444245869d2469092e6595e4ea8ca5)
(k 7 20 0x49d0b25caf24c4899285926c332c9ec5c993046593646c9b9e9729d0bf2bd1b93a1627e428b99319079a697265a464b92627c971e6428d93251c932bd0b8c85f9fd925be2e4ec3464c4486a3248a168b92e8895e2bd0b445964ea8c1929f48c93446424c9aaa509726ca52fd3e64b9c3c89f264c939a365a49f3251b2be1a21a8d9933d8c89f2650b5193ae5))
(br 85
(k 3 5 0x127294bf324cb)
(br 132
(k 6 17 0x1aa90c9d1f24f0548cc344c933249927a93c6caec65110c99fa366187f24cc92664f0d39446c9d47d965194aaf)
(br 133
(k 4 6 0x1274444364ebf30c57a1a64b2cd5)
(br 134
(k 6 13 0x1268d95e9793261afc32c992e49d8dc5ce7075264cb93b546a9ce4e9971308db24cb90c440dd1793a424b9367295e27d96a3)
(k 7 18 0x49c9392ec126493926e72bcc923e61b2c408e75cc5c91922498e790a369d12627464e92974a52324d1b2e5aa23691c7d961392b97e971414fc862e64c644f99664b944b9193949739d7e65c4c64857afc9d2e6371107f93a424b9367295e13a649ca9f65a8c5793289927355cea5))))))
(br 87
(br 132
(k 7 20 0xa0a7e8930432e1b2307986a44559225fc149347c6b8d79797e9724648a5661c6c8fa371909192251b5c9760a6c9d18651a84ad9830f0d747c972767b1113a4a58251a230b126304d727c6ba4d1f25caaa4b1126c61996a3399114e89d50c1ca5)
(br 131
(k 7 18 0x2349f2467390e8b27a728bf8698327c869cb2b38a4c90c7c243412fce69708d2fe0b1b12621691a1a8746c9f65c6446dae409729b04f464714e52665c5c659369d196116e742e562dee725cbf26c9d90c444350535d1765a8449a368c9362fe2e88942a308d32ca139a946b94a88c3c3aa564a49d2fd234851b8692132e3232e2e4acbf8890d25d1b284cb879cec3)
(br 115
(k 5 9 0x41cdcb92fc913944bd1a4ba4648c6490a17112568b9271b)
(br 82
(k 5 6 0xb8c5c8bc7c92c3c87a36ada46ab16d2449342e22d7)
(br 135
(k 4 8 0x4649135ce5435172240f5264fa22c1)
(br 133
(k 5 9 0x1173950d48c912fc86a328bb2c0e62e5f8e550a8d11)
(br 136
(k 5 13 0x27d1f0894bd1b90a46489aecb123245ae4da8d1917ec320a16d519968d8dc5c415198f9369d)
(k 7 16 0xd721c9590f232ad2513e659831b10e3ca449b2369325c48c48a471f65c6490a1a1fdae5f8d749a3e434d72fd2e24e86b2e33050a34f86b6597e11b22d7ec149a3e4b91f25ca5922cb8cc5c97a464990d4bd292444ba464363727105909caada471f45ca3659369d12e4663e8b872a2546c309f30c9135d2e35d46a1))))))))
(br 131
(br 132
(k 6 17 0x619ec892348b21b272651b48d192529313e974448693ac112646c8b43c9f1b497244e611b3893e929228f9ce7aa1294d5)
(k 7 21 0x234a14450b39c4b84352e535089f4ea22cb21a0d7499cd164fafc24627cf70d03b86c14915f9724988d4b9364952326c91c86223952126d23444cb8c93a434b921a9325c9d197194462e858319cc9125d0b2e49d50a8c5fc3c27d0f9091143daea52324fa1625288c3491927212428893691c6442c5d0b51b244b8919432746c9b51a2225e1e4ac9745c939224da364fa2e4ba3282a1688a8d7ec3))
(br 85
(br 115
(k 6 11 0x1cc97275052b656c9726d256ac644bc4c4b93220e3222c9344d1f30d3b1112e5f9ca4dc2ca1256a5)
(k 7 17 0x992e54724c9b24a4692e4d87649c3422ce50db259f86f91925869264b91b4d943090899fc4c3686d9e91a91a1a499364b99689c4492a4e8f91b07b51c9e1a2763da466ac9c8b47cc38292124a909428547e324d886a8ce546c9b356261ed2324c9b47e22bf0cb86865a26978c93644cc93561211672a257e4ac92c84bf889430f037c15ae95a94938a35f925354a1878d74ad4b0b))
(br 132
(k 6 17 0x919aa4f8d7245126090d23642305234863646d2535d2648523395134ba0a09186c9e328888da2688c8d0564a16bf0975190d4ca0a85a84a5)
(br 133
(k 5 15 0x41513044a332145d0d65a2250a26b928cd5136e7324619264c848c9d1715d46bf)
(br 134
(br 100
(k 6 15 0x24e9493e829164da2e48e4a4fd1748ce527e91d66364951b4a48b234e590848cbd178ca2289a8d0f)
(k 7 20 0x276224f9aa72b0ccb1236a9324f92e899cabf1264d97207b979271b0f7270de3dc8c1ec94910d746c447291a88c844cd3e619164991a1fd1191a424dc144f98672a4648a5c245211264ba427393c657e5b49132c972da99465118b93a224cb1279091722e48934ae6a936bf898e524c9950a8c5fd964d97f0f))
(k 7 13 0x27cc127432d3a899cad735432ce74ba3646d3b170bf909aa8c8bf2644e932e517f198b88c9aa4dafe26a30995f851a2e8fafe32a10e74f9361af2120a5cc5c90c4d1926c9d51c441aa88a25964d89f11a89936c34b9ae50c3c4c9ca214a14644893689942619af291ca7351b244458227e1e14691a4a4ba26b9173116b992a5))))))))))
(br 127
(br 87
(k 7 14 0x1471b2428fa1a47d0d378d547d0d3061247d0928f172129b8a856e564fa364dc25564650988909274ab4551987b2ce73945f9ce849aa8f94386c2c1466f85a1212182a3260a1b174251142d9626dce185cb07)
(br 130
(k 7 18 0x45d1140c9922e4ca2287c4d0939c99a2e22ecb26d118ca266a93a84a8c0fe9f659468693646c9b4e84db2d198a9ce305114562645ce75094d4461e1edaab922a35e1287a1a4ea3622a7325c9d43e22276265c88335d0951aac8d91b4362660afc6b8ab2650d5fb240c1445264d9aab96597e25c9b2fca39aec1274a151a1a649cf07)
(br 131
(k 6 15 0x2fce51ae5fa6c5fa228597211b446668b942bf2e62a4e9112e4a56ba8cb59ae73c348c942cb1970912143546c9)
(br 85
(k 6 12 0x14a992e48cc6c4c9731113250a3613e8592652a2a992e622a31118aa1b0f1321469942e3664b946b98e4c842a74a58d91f4ee225d4d787946859ca24e1b09)
(br 100
(k 3 5 0x446264ba12a3)
(k 7 17 0x23435d33444d545d1a4ba364cc0c6ba6b1339c4b889a2e9791a8c3e9ca868cb394d74362e4f54a1cb232862a24dce26ca128c9ea95158989b22e86a36cb35ca51131f50345d0d65c54a187858633178888ba3688c650d26daab91193944d9424ba2e46d154a4e523d1748c9125ca16bc4d46bf113469ce35d134ba224c9aa25d46226889cb1539d0d3557221a8ca36a35fc2c8c94a232a35f99709))))))
(br 130
(br 129
(k 6 13 0x126b9434d522a8d9364e972ab23660a2e87c2c5ca8422c918995d8c92e528c725cab27d365ca2e30517296168aacc59956c3)
(k 7 15 0x49a3e87cfd152e49d11e26c9d5595ec318e4e9aa5cc4c6ba7e5c8992e49d61a8435d135593ea50246367312eaf2e49b21e5792e4da268ba758652c1c4e9aa4b897264a58fa2e4ae428a93e578275152955f2b44e0eb322257a428aa26c112e50839a2cc74993631e2e2ad3a8a8af529334562647d158788d2750f6088ca0e4ca3e4f92e4d982434ab2bd3a8bc8515295670b))
(br 115
(br 85
(k 6 15 0x22c9726d2131c9f27449a662750d4f49f2e4c788a371911130d1b2648d24d1f13285151168a98e2428da2d1527cc78c9730b1430f18e4ba364da2a5c90f4551b2e626a5)
(k 7 18 0x2649f3551135c8b26ca11ae8ca6a7294223d2341c97444d7869826aae4c9041459224998e909724e9111bc9731cc924261992998989722cc331cc98c8c72e4c325ce54d8c98b89d2e53d26c61982499366ad3c86a6461c651783835a429924cc919297445178a8c9395194353e31c912e5173249f52acc529aa63a2e90a1a6b90d43d3e509930b))
(k 5 10 0x599723249b4353f0743ca123288a2a89c2485aac5ca1e50a12d7))))))
(br 115
(br 97
(br 123
(k 6 15 0x60a3eb91f6b32bcab16655a2e494ab2762721444cf2c50f2a4c708d932579825993655b95f663c14d3)
(br 125
(br 87
(k 4 8 0x99274a333c3092e4ca0b07444c11caa9)
(br 131
(k 6 14 0x8525d1b24c99444c910349aa49b45cb789124c9e8892e8d9924da2e9d2fc5c952a3093304b59269d464a38d96705)
(br 85
(k 5 8 0x1cd251524ea322749982c4493afc3961a4e8d654a8c5191292a2309)
(br 132
(k 5 9 0x2cc9726cc912e59a849d24682912a31036bb0511)
(k 7 17 0x12639c3482a4e8f15248d0539a6439c644282ea3c933f8999392e1271b54a331720ac11ae2151e2e5829d21ac920a4ba8424c9d414b98dc442fe2e3051b244978c9520499d4a95f9727b25c4ba849792f1986844d249925ca14649b828c13253a4149d88a8c5a52b479464d992214c10fe9b45d724154221505485172c49b2865e0cf25d524da0ad7276230312e819038899e5097eb3)))))
(br 129
(br 131
(k 5 14 0x34e461d4c923c914652124c9726d6621e499628d9ae855c88b2ccb926c97889470d)
(k 7 18 0x13295a5293a1248a2e90909479362651734d52519431b08528d272449325e1a8798284c448ba2a8492b60c1425647a349733c88a751911ed3868c1444a326ccf22ea931e0a46d424461e3950f5588539562b90e56084391e4e99e63a424b9728cc3517456225086b98e48a424e92e72a328ba2b11828d74461226cc72e51542556b3))
(br 131
(k 6 18 0x10d465154bc975f49333c07139afc979e8b986a849b30446c399832b5ca329d44419e8526516898bf5caa4b31a6af11b44d116ba8c17b42a227325d13305728a95f0f)
(k 7 19 0x47c6c8dc849947c974549b1ca4793284936bf2362243ac6d3a49536b908f2651992aac1ce364c895c6e2a8493aa1099a74c145d728ac4411727573492649b445156b97e50a8c4c8cf55a2a889824449b394c15cc3c4da227294622258b949fcad7e4351f45cb126488a2e87ae626a9092942879632b6792e8c9ca518973051126ca928e26c722aaf22e434b92fe26b3)))))
(br 123
(br 105
(k 0 0 0x0)
(br 100
(k 4 7 0x10a3ed66549fe50afd0f)
(br 89
(k 7 20 0x22644a069192e4393e48a3ec1284a3182b693a55c84a5444cf2c4a913d60a2251892cf4970fab111988a749b2a4609365495658ae4425824e97267abca128ca50fb0b395f7051324d93a52a16549626785899e44d1742d09252af5fc664aad)
(br 87
(k 6 14 0x85c14ab3945f9722e4a12949b8293a0836097e4dc949d568ad84a220bf24e2e4ca12c1274a1518cf558cf54becd5)
(br 95
(k 7 19 0x2154645a4e91936559228f8c18985ca3e4d95658bee42e50a15198e2a68b24d1f13e993043948d6091e4895650972a326df7051aa469213ee8e7298f111824c94258a32ff08d26ca1244cf264ab156499424dc660a7fc2c214992c51142e0aa91f626afb3fcd582c248ba3e8d9325c9f6858a347c9191395867bed0b8b91b42d3f253fe3245cff84952ad)
(k 5 14 0x232cf3fcc742c09d285191264ba0c9b42e0a89ae46a952ad12e54962ab67a12fb))))))
(br 127
(br 100
(k 6 15 0x9091e84a35468f95288888a0e84942a386afd0f21a54942c726252b4c51c0c04a4fb4c9d84a0689a1ead)
(br 87
(k 6 12 0x44afc173057db050f294d517e5ca1e52c2c4c9aaa904ad26fb42cd55f94a2e5830721ad32667d846b94a95fa1e52982ad)
(br 95
(k 7 21 0xc18d93624c9b459425cbec46dca82a2a50a8c4562682c3460860a8cc75cc44246b147ca14349b7da23091465c91a88aac4561a6bc2c4163656d1588a16a914229265e7a22d425cbee360a1204b9214891428b23d238d9224dd212e62684a224db95461624c972179368f9430554a1686c1c46dca4ca168ca1a1468da228f932fb2ad0b84982ad)
(k 7 17 0x2a5232b51f40cb127d0f1627da950b1464fdf687c3424ca12c5f689a0687c145192e22690a8c9b4650f8294285a0656a1a55b4c4d8e54650b8994256a0686a1ed52064549d4250551882a12d743cad69b04304e582a2285a1ac7))))
(br 100
(br 129
(k 7 20 0xa534c9f44d0f42c86869a1248a424992e4fa330d44ca583845a2626d074a50e6b93e9092e8cc351745509888cf25c912128cc1d113ed462424ba330d426165746d60acc67966126b325d162cc8d19e654c96728e16698d741c9925c65276124f8d325d0926c652762641e1ead0154253290a228c9a6c7)
(br 84
(k 5 12 0x4999e26517394a319e83ab6362b4d78590b236734d8a333e264e9430d)
(br 82
(k 3 3 0x49c83b94d7)
(br 89
(k 6 16 0x10d2b4bf2652342c9347c48c5c93a171929645a6c86a3e8c93ea11469193249d237288b569365fa268fcbc86c4442d113053745c9fa5c1ccf)
(k 7 18 0x23d0733d1142446c8b26cf68ba6252c9b83a32478449fd1126e46489094f92785a2624ca34650b27ccf5083da8c9926d0b44413d464c9168b9274a66291a4a47a0e8893e85afccf56c34a2a364f90a49a2e94916898851fd139191e609224364222d1349d094351f27d42e5)))))
(br 95
(br 130
(br 131
(k 7 17 0x23286afa8bac4608d75899e9310a9b27c4990a8a93f0b44c45526a11f7111174467a3ed1321a3d9829f26d721cb3d4349126472abcb9508c126d1385a8c3999eb3099214af2448f26cb3484b97d97d85a2a5084cc6cb342cb9518b3898e545622a9)
(br 87
(k 6 12 0x304a122aab2cce52ee5891e5c92288a1224ca3127174449b2867e59bec7d9ae608495835d8c93655a2a0dab35090d5cc2c7d96685972a9)
(br 132
(k 6 16 0x609366ac84c744c899631722f1527626ea19ab5d859268fa2e6b93655a2ab339428d6646e2a8b92585a849e9ab11)
(br 84
(k 6 15 0x256992e49991e5092242932214992e62e63a2b1b19e449165991a47922434b38f98e8b93272a2b1128f0b)
(br 133
(k 6 13 0x1666b99eb1304304b333d631926c49967174545596667a1a7d9ae9f2e44667e59a2a49e1aa11664da2e4f99e8a982a3)
(k 7 20 0x429228f9364f9ae4859e5c95b4cbec67c4d1731d152fa47a424ca2e234d749972c127a4495d11b44dcb3d609322364ccf49391a898b9366789945e2aa31328997222e8f93f3f7d8979567b45cc751a842e5561331b4f93663a2a72c44589428ba3e8c93eb49ca9394635d532224d9429333c728e54da2e28c6d509af1b9fc348b88b33df64549b22e263ed4630622b3))))))
(br 87
(k 7 18 0x8d849946ad2c67e9192241d6654c344991a458ad86887928b34a51b2345747a4648963191525ca6c9e849c9cb386895a4e322b6364c953171aea14444ad4328d2786c2c112a346d5a58a42253074cca32251b234b1265264351b285212c6324da2260a17091caab)
(br 85
(k 6 16 0x2cce52367311e598ad2c49f428b349d2290a3f1911b459671326c8dae4a90992cd171142c7289a5489f2b4a9264e544a8c4849f47e7e5993227e479625991aad2452127d1f8c93685a2309)
(br 132
(k 6 16 0x932352723c518934691e89c34469261aac51f3048facc2cd5a8f94660a6424c9172a3f191629b18259a3e6ba1a4da7c6ac2c27e1a85a846a93711)
(br 84
(k 5 10 0x27f119088d28e365c8329731b28d3628c5193d91c6e0e509cb0d)
(br 133
(k 4 7 0x90a2c908d54ca2e8393649d42a3)
(br 81
(k 6 22 0x99a5e44cf4e61f50a45b951749c6aa3493a3d23244a5973210ba898915687b2444fcd727ae5130d26486a6690933306324cc446aa6ca121a2e57b4364224c3550921889324dc1cb3)
(k 7 14 0x10d23c9935c46cfead23226283c3521589324fa4c11b0d4649347c9f2e6369b236679192e4cf23290ac49f265271724eb321a8c9321ca3fac533458b94da2e59c4c499664899e4c93e5c8572ba9347cb933e326ba844ca3e60a664f91b5c96711))))))))
(br 125
(br 87
(k 7 22 0x5cc3424245a4c8d23d23245ca2b4b367c645ca6c2373d24497106b92cd824dc1447a0a59a742ccb92b582a3166a1236679052658259c4406f50497444cf9ec147293ead60942a51824d9195693a2b54a50a2251c2c82a36679425cac433ca186a0aa919e52aac5694b09)
(br 89
(br 132
(k 3 6 0x21690a2681c14ad)
(k 7 22 0x25c47e4e39493a2e919231f4bb04cf16241a0a48820d9f0d2b9264b93249ce52c4c125d0d1232e68a90c1e324da2e30497394b943467c1c9b45d054fc0c25d8267a2f130fa89883cac912651727d9ea10229062248182a1a9d2a5232459e6092e4c848cac972653e4da2e4351390c443da2e4ca8c54a0a9097251a949389d13f194458267c2c888672959ead21a5288ca1a588908912e6333588c0d9eab))
(br 85
(k 7 16 0x11e48d0d3335d2147c9b1ae469224d95a90a3f1b264a942d130972b6868da4a2c51b8c89748519679ae4652135d3e434e52c6264951b27c8d828cf25d1b4649f88849a2625daf0d285464451326cd70e6cf85ae509)
(k 7 15 0x56cdd1b2649d20a8309772a128183b94a83cf60a4ea8c7293a509622b511285261253c9529344ca5126ad15a4b9531128546b913e4987f25d3626e321b58225c9f206a79ae609064dc153a26c9745cc18989712f0546445c5c4bc4cc1588b923c4598288b554a4d50d4449b2c55220c9b27486936b13055a25c4bcce16cf))))
(br 129
(br 86
(k 4 6 0xd313255acc42d118bae4556325cb0509)
(br 131
(k 7 16 0x10f729a64eb0460a22729ae33e1ab9045a7f3b2765c9374145e324dca58a89745458a2c9b2661a454991330d26ca54f88694a6a9af3b0f74f45cb95490d27a4e94a4892689d3d1735c9f22eb9508cf19e5c9374f45c5ca2e9d1ca8a94a9f88847a2a6093254936a09ae5cb94a1c3546b322b09)
(k 7 21 0x52a165891e8d93e294b16788da2e88cf62a33d2b82a12c120a4cd172a4a10fb1128c3ea2e88952c7898a331e1a55ae451919a096263a2e264ab14f31d5222d3a1524ed3e4690863c452149a3231ca94bd425892b8a93e4f49792688a4258a6626162aea2da6cf2965898eb9868b96b94145c8aa62899a6d76089793b0d444a542cab39612b3)))
(br 89
(k 7 16 0x5893ac124a9593a6bc3460a1b1713a6b9828b9568ac4c44e1a6ba848ba27110892851931d1589a8c2649b284b16ba946992b4461aaf090a64cf2e51744c264a390c961a6b86d60c2c45d132bc90c2e1aa91a64992e57a2a4d942559cb0908bcad418aa326b93a6787d1aa60c857289942454e544e2244d115193d2c54a28f210d572ae55307)
(br 92
(br 85
(k 4 9 0x23c9327ca3444b11861b25)
(k 7 19 0x41cc714635c8f33d1f25e0e46ca3869aa555412753646ca363b4c6b9ca35d25133ae9f50d25d464d89b4e8e54ce0f13284839aa4dc44639aa4345f2249721acf274c769abc1829d394af3551735da70f10d44c49a15a652ac46b9264d98224c9b4e98e505338994251a1e4350f35ca127cc73055f0b18e4b94a4da225184992ea343c9b729425789733c9b284a331d0f29616a9))
(k 6 11 0xa32ac8395f0b217174251534ca120e579a6a520e579a6e52168999e2760e72a2213a8aa7c8393a5799ea39ea1ec1))))))))))
(br 123
(br 100
(br 130
(br 95
(k 7 21 0x11127b490a7c6d5646cc19191b3051e7f8c16387d908851eca349a3e4bc643ed471722e8c9224b95646cff33d4663a7c93a848c9427fc2445cfb3963249c39d3636c343c60c2c8da16a90d72cc8dd45119e83aa8e322326d5098285a1f07)
(k 7 19 0xcf34d490d3479824fc652111e619829325e61c7c69a9411691922cf9ea0669aa44994a61aac8c9570942ce528c4c94672a8428d661355263e67acc932ac97167112849d2565592e4ec24a39eb5c1a73d4649324f1f25c9f28c619a6cab043e9ca4ca850b598d7464c142d4a878a68d324d1125e7a85acd5307156ff))
(k 6 19 0x23245bed0748ccf22267a4cc72149744c3ecc78ca0e48c998f8c34b93e518fb8190789acc81a2e4ea847da947dc2c50c3c5994d27ca131d115f94aab29a83aa4ff))
(br 127
(k 6 10 0x42ca32b53d1ae5fc4c6bac444d0398c4453e366992f3048d98272a231f6bc1488a168196269b54af)
(br 89
(br 129
(k 5 11 0xc341cad23255c44b10b1678c38888f2662e33d4a23c9934d52509ca5186194b1f33daf05)
(br 87
(k 7 17 0x2b420a72c2d264f94a4e99e5097248d46d730c918c133e0a17e4dc94c12e6326393a4f94248e222fd462b54a1c4c161c1c2751130e0a52c245693a54867c162e4645499e5fc162219f053951185942276125190552972fb)
(br 130
(br 131
(k 7 18 0x31c20cd34851b26d1fa69f443a3645a3e5892eb93044989b34e9e22d8e4b8d347c975c9829d1824c8fb4ea7c2fce24c87b47c974e972a14443053a50972a31265c93e394b16788b264fb51942a5162608ca4e93e8893d5c98ec328e91a424994a6992e20cbf30d8e8593a31ce58894239572292889f4a12e546a9)
(br 85
(k 5 11 0x31cbf2844cb0c23c97264a59e9624e942a92e4d3)
(br 132
(k 5 15 0x51c30cfb92a324f9268f9b43298e3eac49d45c6bc44a128ca5)
(br 84
(k 4 9 0x5f92e72a3c4cc44a52e45fa8ca1)
(br 133
(k 6 14 0x929ca6d1f64ba3672a3c60a427da929927c4951b395824f8fa9b18e3ec993ec5c6ba74cf284a30da4c946729aea5)
(k 7 17 0x41d0cbf24c970e6464fbae8fab109a47ae417e49a3e6d609729b11e69a742fc8f265211869325df7170811b5825c93a125464bf30c9947d825c962fb8ba7c7d93ea108d9cdf6cf061becd747c9715d484932e5f7176088348cc325c61c653a72c447d98e6b972a319e4c94272911284a32e4cf2c5aea5))))))
(k 7 17 0x2acbf217913050908f22cc149ca334c559a72b89a1622d2127cd38b90b88855a4e6993e88a2e49a1689afc95a168b936cf28df633ca327d118390752c6425e0e7d9723ed86508d731cbf264bea324cab456a749f1ae63ae64241c99132ad2762227cad274fb2e4a1519193ecd7528c72fcfb30ca12e556194a5548838da1e93b412e562e5))))
(br 95
(br 87
(k 6 18 0x24e56fb1270718e8f92f1915635c8f2ad264b9258493606f60cacc78cc2c245f68f92e84c5c31956a10fb46c44c320e8b9830f11ea902c4b98ba4cab2a5f661b9449a32549caad18e37986509cad5)
(br 130
(br 131
(k 7 17 0xd785a3e7dc846ba4e4d8753ec9519304494cf4669a8f91a4b9364fae4a117250a3ee5444a08e5175264d93d6093d50a22a308d58c3c5c91b48c9b25d46c327e909364b9ca2e5465f6166397d50a22a9)
(br 106
(k 5 11 0x45d1f265250b1a0ae44c9726196249a84234c323ce58ba8c95aaca8c2ca4c2511)
(br 85
(k 6 13 0x4652b48444a4c95c7c5c93258a7c9b42cc727a5199731c9327c9926d5d58973254441866d92a224dc3c92a22a9)
(k 7 20 0x30446c84990919af1b304d37d8c38ca3e4bac42e4997d8b92c49747e329b0b947cb17da4a30426a3efb23e364c9869f162519224c9a68f92e55c9749633171830924630ca392a8425c8d45d731105c9464dc95ae48e36c71255894288c3c7d8699f65cc949746d624951b33d3e2e5368b986247255084dc961f0b236889caa9))))
(br 86
(k 7 23 0x1233d92e51972b391704f9cec647aac9349ccf24ec122e49a4ea34864b19354d70d78d8398ca8fbee4a6ac446a91a24a72c862217cb9121445f7258c89347c97264d519e48a8e2f13222a912535526534729ab1124b1947c9f265570f2423ec51c5d2124cada7d1b446330b093355f648d1133d255189387c1c399266793e4ac9144d0747b4cb089ba169198d4892683c664b09)
(k 6 13 0x10745d0f2bb130f32521e83a168498e45d73111825c92955a0e4f8fb25cc73547d92e899aa63a0eb990a2248c9327c975049ec658628a8d31cd75894d49552e5))))
(br 88
(k 7 14 0xfb4649f1ca81a0a89b5cd51ae4ac9f8c84da06d7394d38290520a6bbecd355952cf21e52a0e609562ad03069a4d1f2ad1b36c960a54b1c2b5ca6999e6a89325c639f51b18e729f681a2e87a3cd52960a464d33550555ae446883a364da06848c792b5c1f60eb92a4ab82b0c5c85c9368ba4c67becab2a60a6a986af)
(br 87
(k 7 19 0x10b27ca51269191646a224893e4bc64994149d284ab10b31cab28ca5444a97287dcf4b92169382b5c4149da184693ad72b5262528db5c4151146ca16bae5f646cfb519258788f31ca129553070c72acad6bc2467b54c3)
(br 130
(br 131
(k 7 19 0x4f433c8f186c149a3e8792e7292130c97394619a687a15364850f47c97394729253ed2687a3d3e2352547c972150f508c78881f49d464c190a4c27547466829f2849b1f71151ae49e87d88da0869b1e328f92e8f0c78c91245a4e928c749d1e918d34b9824da8d0f285115ca94909cad512149ca143c9cb0c42d1ec747c974449b294a35c9caa9)
(br 107
(k 7 15 0x26c97a19273d236699261bc9323d1b3954a4fae449986ab0ab8da3e4ba064ea8492a36638c74fa0672c4452499294ab449365087d4f49b3064aa30935592e61860a95365093b0f0ab5c8272919f667d752160a37255291b2754281c2c5098309)
(k 7 13 0x1aa122d528e72a9465091368f88d3546aa5c9b6798620c9b25c4e526c34f8d526ca925c54b0e2212e2993a54ce49b13ec34454612e8190a7d2744fb0d42234a3558a348c8949d1727c930531f26cab305cab9)))
(k 7 16 0x1f683a1e859464851740c45df69f43ca361ae47d81e51761a26fb31cd50c13ea262858f195c90713d7da2250b5cd55283049f1e69a899aa57632b9878c704cc6ca36bc85034455630d250cb212859e49552e51562166ac95f683a364f94a4ea06c8a32395036b9a642d1924ca343d03222d7075294a33950613e84a26fb41da6484e544d0b32c9582ad))))))))
(br 100
(br 127
(br 86
(br 132
(k 5 10 0x40cab25c9f0575fa8c6ba4e7d93e8184ad31a7172742fc9193e7325c99a69570f)
(k 7 18 0x2fccb0cf47d23699321164ba3ea990a6c69a671717e658cb4dc2c4d9276985f4ce2e9f17e979828ba22c08971975790c4c22df6242fb32dae47a464d92e4e99e8b88b32c8f25c9b33e1626641d479dbec99c5d3e33d4f60467c8626a307dc9e8669aac32d7e5592e10e46916fb2ac9732d36605218985fbed3e0fb459cc970e64b9569b34c699af1717e55a7c9dbac3c2a5af03))
(br 129
(k 5 8 0x2848a84cc350551a12c113a439526790533c8693684a16a360b2ce5)
(br 85
(k 6 14 0x10b0decb2424588ca2254a7a8ac6d7e28d97051134599669c3482a1a85c3c8db9446e5651a428f9326594a4da2628c4dc461a51dcafb23688a2a72a1e43cfb2fe1b09)
(br 132
(k 5 12 0x4651142ca511620e6080e6bccc9995d1146ccb51a16bf)
(br 84
(k 6 13 0xd328d0d274a108b6598e24e8da3ecb44d15828a325dca26667c352147c67c4c86c4472a3e9b7d865c34e531d11879ae22e16bf)
(br 95
(k 7 17 0x99bed1122e4c9224da0e24235e5245ccc03a8f271369123d23265177dc34434e57d92e6ba364353219f33838869ca7d92e8ccf62e4662b0531c4686bc84fb25e1a33c97464cb414d78ac4c2364e4a49f8a91e41e468c88d4a48b26cc720ecf20f23466424b897899970b11982872c9e1a4162a46ce5879ae4f98e22e16a1)
(k 6 16 0x35c8d4145360a45d0522c9941cd34552111e67c449b86a1689832cc790a2a4b99e8984a8bc35056ba8ce5)))))))
(br 99
(k 0 0 0x0)
(br 125
(br 86
(br 134
(br 129
(k 5 12 0x2a4d31073793290b3ca393684afa9f32cb309326ca932daea344cab19e4fa26659570f)
(br 133
(k 6 13 0x65acc47a4c45c649b99e92a328897e9f26c92c5c458d322e429391e91a228b9969d28c67a2e4d9831319eab)
(br 135
(k 7 18 0x15d093f98245909468cf8da4c45a3d2113b4991e991264798317073499a68b8d321ccb38912939824ca7c4599f1919e1ec7354a124591a4fa3260a6c33d3e47a421ec6922d3660a129d08b5f9366999f131164ca26ab)
(br 85
(k 4 12 0xf647a4649892d75166593ad72649b2cccf)
(br 84
(k 6 13 0xd722d231966ba464ec9c35d1622d32938cf35d3b4464a9193b2145c4997e838bf91a426b93a65c6c5f9aea30d346c3fc8d9e51a6c0d9ae6999e8b93713)
(br 137
(k 2 3 0x69c9ccf)
(br 81
(k 6 16 0xd332d091127512729112949ae6999645c94398d28f4452316b3d9a649c84449966991eb31251ec8f6ba0f1b2669799f34e0f1926c69a3717)
(k 7 18 0x8934c331ae3a89f699fc8b2521a69f2fcfe45c9434a3d1148ccf25e678d31dd3e49897a2e221dc934448b0d2bf92a4721196459a66791e88acc5f5474f89327d7e48cd335d9e83c6c5fa468d8d745a6446c69cece645c6499a428c94b5ee369b18222263a59251b47f93c5c32e3627ccf26d076983bb4d129d))))))))
(k 7 17 0x32cc148dab24e65a424fa36bf2945fa468d99e84937191212cd17295171122e52a5247a4635d23296122fd298c9198d9a64da8c8893646d471324233c8b2fe32889470b24e85996528892657e5999eab1964ad824dc8f42d2147e2246d092369f33e324a48b2650b47d3635d4a222849cc95a2d5633e270f25665a425293245e32888b34dc4fc6d0b26cd35192b87c1c87a62a9))
(br 89
(br 132
(k 6 14 0xc5c9c9911692a8b0523645b94ab24ca124ea31271944d0b444659a6529264c9461967f1968ca8d1b40cd386a2307)
(br 129
(k 5 9 0x43a0e91a428c9570d10233c9926cd3869ca559469f)
(br 131
(k 7 22 0x11b34c8dc64659a61b4a52fc914ad9e1e64249e462fcd34d9268c9324bcd360a17052361ec7f46da665926679330d17e52932659a61967386a43170bf33e1a1c4cb9394a69872a471b34d22a108f2656d828cf24a94a3c9924e1a509962fc93a3c9926d1732e16a94444f9324d89b919225ce428ba16659a688a8c37a0a88996c3)
(br 114
(k 5 13 0x49a3e89c9c13f1b4952b939168995249a3ca128cab)
(br 134
(k 7 19 0xfe4cafccb34c92a62479326583f9168f48c995f86f2fd8148d9f1b19e69c84679169314b8dc44ab127399a71923669a6c34ccb93c2c4c9564d88bdbcd348c9b444ab1a72142d9ea944c33e6e4ca84479328891744c3fc9d2142c2ba171926d7ea3)
(k 7 22 0x2fd8b60996928cb4ac91116bfa6c6d2148cc3264338ca3ea4c93a4667a2f1f03da468fb3c992fca932e371109f32d9e4ca9447d7e4f926889871928a90a6c2a57e4d94a61aac93c2c4797e6098665a4eb6c4c4ca848d8baa3))))))
(br 85
(k 7 22 0x4c92ba693a88c6d2332c8d93f92c849347cc313a9092650952a319f1913a9b44d03294519254cc88a0b21196936b9336782bc9ccf2a5210ae938d86f4e8bf8c936495212a49d32c8b33e2627d4281c34e508b40c9f26c9d86a2252c3c6b97e888619964ec6d113694a81c246594633e1a879cb0b)
(br 132
(k 7 20 0x1052769491689a364c926919368287735c93a532330d1b22c9926d130ee9f24d05394f605d26cc33d922479264ca370d83a22bf08b24c8d464e527e1a82a3613e72c349ec14da1324f8db0d839aea12945f9cb0b)
(br 129
(k 5 10 0x28ca12449b2750f414e534c6b88d43407c9386b5d46c1)
(br 84
(k 7 18 0x8724cd342ca126c9d07d45986518998ff311463fc8c43b3d1b86821d2b92a5261a370d90a3e0ca7533e260c34cc361e4d88f32ca343e161466191f0d1872145d0b33ccb8392512342d2b4949b6794683a428da2f0d43e2228d111164da2267c6d2319f134850b6bafca5)
(br 133
(k 5 19 0xd2619124693e94a4a91a048f26c93a451320e9345e1abf13f86a3e6ba664fa1ea120a88a1ea5)
(br 82
(k 3 4 0x9944cd713ee5)
(br 80
(k 6 15 0x11b48d1f0939f91628ccb41e3672845a768d9ee4a49e466190748d224f99f0d10a8b95d1fc99459264f9228f98630c9323ccb51c1449e1a82a3e67c4cd7)
(br 95
(br 137
(k 4 12 0x8b9354a4814852323d1793c348690b054649b)
(br 136
(k 5 14 0x4d5314944d26c499864693e45c851b23645a448f48ccb20e9945c839366193305)
(br 140
(k 6 18 0x45c45d3e29a9f30d3545e5e65c348b8c332e1a42ca48b22e9312f32c8b86a348f03186c1c2bc8c48c935361b2110793a4a47a4690c6c9b)
(k 7 18 0x46c1c4bcc313d179389994e4a30ce545e524583965e7b8d99624e49ced1730d1b0c32ea367b8391e13d359184953f33395172931b32c8f22c30caf0748d220ee7b32d3b24c60ca48b4951b48e424848b395370d099a7e368b91646e4a4788da4f0d83917918e523d861bcd1cce4213d170c4c135c72996608f52630d3705))))
(k 5 9 0xe4d32a92288a0e9f31644f1a20e9345d1b44e964d9211871b2649b44e0ad7)))))))))))
(k 6 13 0xde226a360b3c434a54650b5598250a230f42452a3e8da328ba1f0722a86a1654a1282a0e4fb4c8994622d0b48c9f47d1944ca3869a633c9f44467acf1926ca33051383986b3))))
(br 125
(br 89
(br 129
(br 114
(k 4 9 0x93a324c946529829f2a4d3)
(br 85
(k 5 14 0x1129193e8895a4599719264548124f91e659228894b052e50d2c4c3)
(br 132
(k 5 11 0x30d1146c992954530414249a367126519354c1619a70d)
(br 86
(k 5 13 0x5548f91724d2b44ccb48d1167c6428a88b3d21304932651b27c9b28e0f0d)
(br 84
(k 5 11 0x21d1713b232452124d1f19648986a11ab11434245212c4d346c9b28e1b07)
(br 134
(k 6 11 0x8f0364fa225ca5c9946c4fb2cd31479a98641d3a2571958932898874652922c95a4d13264c350a0acf)
(k 7 18 0xcb30cd32c48f21ca58ea4f9a7070c32253a60a4e91c5c23c8334cc122cb183a5c25643912cf45a949b0871171741cc36793ea113a61c4ca32e426a1f4cb2248746d4acf4593d20e8ca0d3a918a52e5261fd074b8b926a9d30e266093651c44149128c94a4c8cb8894619623d234849332c678ba74a5122908478bac445d3a45d6249a3e52c4c4f9864ac9f47cc36aa859f05)))))))
(br 87
(br 132
(k 6 16 0x8691b2650791a1c9342c43af647d2248e16cb26c82897465864d97e4cb040ea71619369d34c394d395a85111076597ea324a94a328d92526523285118fa0ea5)
(br 103
(k 5 13 0x13719705123378ad4d91661a324993e829970d21a54ae432e0a4ac9f2861a889731b)
(br 133
(k 6 14 0x10d93b2c9b12524d2393a0e8fb0c30ce524cd38395a4da7495a4e61afc1965c97f0d93a8465c445fa8c4fa22a518649972699324d90d8b9428894aa9)
(br 134
(k 6 16 0x2fc619824f9fc349869325c41cc127cfe49c6c24cc383a37110bf2b5271926ccd95a658cb93c5c1964b9532741d864da743f97ea317ec18bf3f952a12e4d3)
(k 7 16 0x931224b9b49b34c24633c9c9b25e7ac12e413e91c7d96699864dc6408f24e373d8297317045e3ecb829369d0cb3054d8289334e3224d724e87f2b53e274c145c9361c1c0e5659325f8e68bc7e0a69a849ba0a45cbf26e37110d33f97ea309f48c91445172a63ea5)))))
(br 86
(br 85
(k 3 5 0x11f4450b22ccf)
(br 133
(k 5 11 0xbf32c329964fe435524b19196e52331314b869971124b09294cf)
(br 134
(k 7 20 0x4bcfe49c9c5564e4fc9497a443a9164bc8c27ce59392683c6c48c9325ef7210589fc972452948e4f1726483932cb13ed326c302656463649b3c8d8cf3049383869c9e2e72a129d032c6c93679964b936a922e5492e9093267c4c4f9525549f90c44355474f952a3)
(k 7 17 0x11b141aca47072649b29447c6d93a42499274852332cd38399e33cc132c9f4849312260c7e364d85724d218b94a1a667a464ba42bf89c64a924b1108ca23253553e41d4a89952a309f46c99304d36593d495212ab1f24e8fc8d1b23ea2a3719116930fe45a42499a65192f134448da2695a42c12657f09))))
(br 131
(br 132
(k 6 18 0x6093e909264cc3447e4e8d93ee532cc30c358a5c4c9864fa6c499aa6191b30c9332d6272c644b893a5d869d0b19e9264c93a1c4992761aa113ea319651982d329511)
(br 84
(k 6 15 0x7a10e8f264d532c659a7279e8b94e84e9973d2e5275094688c1465b9488c2c23cc32657e11e5f9bda68b93a6592b34d9e889470d)
(br 97
(k 5 9 0x22e8f27c99284bf32c4dd1f356164f97e65c9c8690d3564e97)
(br 134
(k 7 20 0x25249c9c8b485231269f92e48b042fcc185b4ccb33c2c4cf2e6471b264699964999e33cd38dc64499824ca166999e9b1231719e8ba741fc9945d0b6599e9f03f4acd31d49f12269a164f9ed7e13e38997274b8d342e324c8d38b93a67a85110734f9a6a3)
(br 82
(k 5 14 0x33c9f2452349d2124c4fa2e49c649b264a311e4c93658b944fb5511)
(k 7 17 0x9724c9924e2571b678cf175724c9964b8932451f25c9932cd360c14a698242d7e6599e354bf272cb34d1f8dc6425d0b0918db3c93304998286d8c9729b0928de919266aac49932e7a90c5c39497039c6c936792f492e60a33c67c6e3219e90c162e9d12e90926859824c893c6d172c50b265964159e9f24a6a91f4948b24c4bb2e7a4e99e8b93224ccb34d4d274cf45d0b8ca851113ea3))))))
(br 114
(k 6 14 0x25d2344c7b24c8487f93a3e49c97919278da4249ac422cd38689722d2b82926a130c9b0baa928cab)
(br 132
(k 5 11 0x1f4930fb2b2acc30939366d60933051a60f669b04ab48c34a112742d3ea344d11)
(br 85
(k 5 12 0x8f294b932e0a4da1a589869bc6c67a1a6aa16bf)
(br 133
(k 5 14 0x10d24a13e94a4649a26c128cc328499256d586afc5f9365295267a1b21)
(br 134
(k 7 16 0x1212643f92627d2124d824c9a7270fe3a89990b3c5898224ac332c994f9a628e619969f18244916919969124c45a663717236679369d0bf32e9690c446099e33e8e65c4c698d32657e67a843f9426984ea26509734732d9ea917245d1307fa3c9d2113f1926ca934d7ea3)
(br 130
(k 7 20 0x4aca968e3e91861c6e4b274849323e619271925c25648a6a459aa4d9973d5489f58a42cf07a152bf32c9f9e857d7e7f9387d9088f49a3e4b893484cf8c91f4c9731718697a369092e8f88c93e5c9cca934ca4a728ca46d532c9326d2167a74678ca5f9524ea43110912e68e5f98293c4c35499274c38da842c49f24ccb2859e4da943f8509523fd1d7ea3)
(k 5 13 0x9592694a4a899365890e618c124ca348cc35fd1ca38a330cafcf5135f9732727a45d3a5497311)))))))))))
(br 97
(br 87
(br 96
(k 5 13 0xcd2328e1a90c9c82c7ccf46c1accf42e8719233110ae8fa16839631721a88a0f0f)
(k 7 16 0x49ccf23d1b43472c5c58c6440a7c2f92e72952bf20a54813c14a948c9793a8493a1a47d17549624857e25d4267c2c4ec4444a8c479514c9a6152cb72a230f09748d1f2c53a49523508509970d34e1e51a23090995485f33d425f9264ba368c93a8b93e51a221968da2e67a848b97ea92649f11b5093e9d13ea3146d34460b07))
(br 129
(br 85
(k 4 10 0x25c91464b12e4a144c435116a9cb0f28d09)
(k 7 16 0x4144fa0e8d25c9b03386a0acb274d5097869354f9368b89b3562635c49a7c9b137138289735c9f50886b5d462330d26d0543e2209748c9332d1b27d424e93651c360eb9033d824b9728d275198688f26ccb25ca992e4d9a6a49733946c4792ecf82905508cb275192e446cbc275ae5ca4690a326592e8ddd60eb109912e6b936b932ca30d34ba861a35dca32cb182aa42feb7a0a69c6c8cc1d62889ab09))
(br 131
(br 132
(k 5 10 0x15c93264d30574b9a634c9b2fd264ca36b10936093aa327cd5)
(br 84
(k 6 12 0x4850f24ccb46c9916242a75172566597e4b8d34d93220d3a50c1487c4448a8c90a1e8d99e8ba22d7)
(k 7 14 0x2fce64bc9d1b45c9924e8d93248ce64b89125c9b5f99705129484974d92725c9b4f88f89347ccb3992e4dc153ab921a8299649a3e4c9ae6992b93a85110778d93e8ba2217e306e321264a110a50c5d111ae0aa30cf2fccb2e44999e48a8449996d51a665cbe1b0f025c9b82962b99f99628458a745fa7c9928cd524a8f90d25d726a9424849951c164f0b)))
(br 85
(k 6 14 0x1aa6599e91274b921aa91524f9324ea331111f5fc9c939aa9701e9524ec3505285aea319e33e1a7284eb54e526d132c52f0f08799e86b2d1144cb14b9465fc2c162855f9aa4f92e51a2309)
(br 132
(k 6 15 0x12e949969195c9334d0542c6991e20a72c9d264b8d310532e4a7b25d7e13f9593f34d7e4bc361e4da3220a72b5d3a50a16b11424ea1672a8cd5)
(br 84
(k 7 16 0x3992665c6cd325c25e3e67c1425d964cc4c49897659331709765a748da8458e8e4d9a6112489964b9264dc35aea30a3484cb24d058d93b111964e9328bb5432cb11aa499971b17e46a4e909aa72a645ca6c9d86a2250c3c4c9a651a226aa1f0b)
(br 133
(k 6 14 0xe69f2fc6ba46899964da5cd335465932699215fa8c4ba85111a665b3c8b8c1464d3355ca88c3c23e4e4b9366797e5c99650a1eb1)
(br 88
(k 7 16 0x3987f23c8d8d9a646d823052544caacd5264bc346587f8d9a66088997e399a6d74992733cd38f92e23669b5d330521a4ba27191825ca6c468cf237238289990895c6d268f92e8c9824151f465971703051e69c9d1b25e0a4152126dca22e8cc151f1a72167a7482a848b8cb5548d2452134cc126a9325c9b1ca9919e6092e4dc64464cb5f99e4b93b1717e4ba861b0f)
(br 135
(k 6 12 0x4ba56469326587333c972b9270d35c97a2e899a68c8cb4646091f4723620d969d1829b8682249329d1c4bc648f47daa435ae1a6468d52b9264fc34d750a22b9)
(br 81
(k 6 13 0x1272649483b11a9291e7d24c6952346c7a65ae61ad70972361a3063317060d55ae378d726ccb729aa9d0895c8971769227d322fe324d8a492e4cb5e264ec146ba84868d78293a4164311)
(k 7 14 0x35c6b9cc9944d270fe9a8d323536073554e85f4b9961354fafe32234cb12f19484bf47c9d8b83edec86a6c4f8974ad2347e421832146d236b94921b5b47e2e4da760a35c9b8989727435ce64fa271b5090503ca7c9d44d053fc6e22b9)))))))))))
(br 129
(br 88
(k 7 17 0x20d5a91a5d1313e89b2d093044b9aa464d534c8d48cd767996196cf42469ced3e0d34f92ecf50c3410d4f92e91a2667cf5824d46f1ae2decf8b91a8f9328f6584bb3d4227c9334c9726d4a84c1465aa427e1a8da26e511627e69c648d46d234846792669c3cd726e1a72897196d73949b1269f2960a33d1b32c9b83ae4284cb48cb913a6a9476591a4fa470d13e4b92290c151b264a944d9e849caab)
(br 85
(k 5 14 0x1191cb0f2643952e58c27ca522a4247a4654a1e88a5d9eb928d09)
(br 132
(k 4 7 0x27d1b34cd744c32c9f51a0a529aac1)
(br 84
(k 6 15 0x69c351f394a311a32c94a4e908d322d2735e2691a5ca326c9d10f83946a1868d77288d294cb25e0ab9)
(br 86
(k 7 16 0x4ea462753e51a26cb26c22c8d41d2748d3d4b9468989744ca35cc6427d9689b94d712e4d849a6c97395821292359e6a9169392272d0cd335d9611ac132c97354e511a839cb1b26465a36838b9499aa72c649b2329d4f89734ccb2649b899470d)
(br 92
(k 7 16 0x24c7d35482b5c82a328da7c9b08f27d2334c918898cb051b829369d13a90c1c658fe197476089327d3a4dc3446cd72251f434a567c4c196699046593e91a37078684fa1a919192952ecf828d3899aea108d4d486b0465a5d1945d3e4d8cf46c2249748d9f0526d3a26e271121a82a365084ba36529aa9f65a8c4349091acb47d3e4d9ae4e865c64d7508cb25e9735c9b83a230f)
(k 5 12 0x43cd744c6792e46a2649a224c91f65a330521a20e8d44e364e9364146b8df0d44c9d65a8cd5)))))))
(br 87
(br 103
(br 127
(k 5 9 0x16327a58ccd0f45c4693aa9284d311665942559368893d549a705)
(br 130
(k 7 24 0x81296429790ecb0b9a1a2c659ae8d1825293f250de88c8c911829b08b494d7295829347c306429730a35c97244b9a1ac44bd1f65c6429516588e26593632e670b13e459264888d44643170a4a1a8ca172145d1f0a69f65a7413f3365a8490a1a52a32ab2a4d3)
(br 134
(br 84
(k 6 16 0x1bcab46c56a3422521aac9465a5244a4a15a5cc8e668dc1c1966539c3c9315a972751119939c2c2349787a171712e4db4ca1)
(br 136
(k 5 13 0x1969aa0c8b48c9b24cb8a5645a468dc6442e86918cb2249f90a5c4da64ab27517)
(br 80
(k 0 0 0x0)
(k 7 20 0x9193e41b2c9b0e69f92b48e67291ae44a2c6b996252d78393e8d182486ab2534c4f9821cc4193c9f4690e9591221e520cacb26cc1929a6ad2428d93613f3346d82932464a5232c4d390a5c21c9735ccb46d5a608934949f4851b83c3c91926990b92c4cba18874f52126d263325cd0cb134d2f1914383a7e6993613e7334cbe8ed4399c2c35cad398cb3049987a17171268d93e6b88b92f35658cb83a74ab))))
(k 5 10 0xaa693050bbe99421c9192288c2d064d9264f9a719))))
(br 96
(br 132
(k 6 14 0x8d5f9fe4f8d74992e35d2546d232449b518934cc346ba430520a7fc2c829ff110bf46cd786c3ca5)
(br 127
(k 5 18 0x2b92658c851723d23245192669b47c9746c9944449a230f12e4c9370b04fa2e8397f2786a1ecb)
(br 134
(k 7 15 0x4597265afc9f05d9d9369325c4f9271b1269912665c6435d3f1123691946488935f94549d9688c5c6b97e32cde4f88f2b48391e9294682afd264b849a46d727d3241e324da2f0b032d7e4b9be46216bf26d2627c938d89732e3248e2eb11266597f0f)
(k 7 15 0x17e5c9af2311a286d72453e4846f49a3e27d2f0508dc853e20e935fc6424c995fa6c1967a11b49a3e4b9973d2e60a49c4ad264bafe33170a348d9613f21494e5828bf25e3224536264cb8bc2c27e0b11065c5c8bc6c9327e0ab10a65fa3e4d9ae1963394a588649741c92c65cb0f))))
(br 85
(k 7 16 0x4cc9347ce525c4b8cb928cb24e370d0b165a3f1926c869ca589429d21a5493a8f9428c9625f92392c2c5096248c895fc2426c9f6b8b94249d4660b1109d44a8c6593a4d942494a172a230f129879ae919465491f4460aa517e869caff)
(br 132
(k 7 18 0x127439ae4f9258d9418f9a6ad0a52648f28dcaa113e50c144f9ca8d92747d5a50c6443a741a94282ac482942ff243110839da227fc3c8ca0a8fa4a47a46509ae285325192535c9956d232c4a343d19446427fc2c439a66b94149848ccb199230d46dfe4ba3e41c4bc3562434d75084992e7f91e48a3e69ab447ac6324d82ba24cb284d751a2285a0abf)
(br 127
(k 7 20 0xb190b2c698aebf272243075fa4c82c7c9746c569ca99272958ad126588cb2186c644c9729b10d6597e2fd268f92e8d8e54c886b2d3b1710765a7c22ecb828d325e1aa117e394992749f45e1a829422e49d27c4eb2d12a321a8d97f112865f91e918b14893e2fc9f4989f225464c8cb28cb11949f8c936509cb0b17e4fa2265c3c9ea3e4ca94569425f8896594aa9)
(br 88
(k 7 15 0x5c90e4992f0d172439268f92e27f238dc1424c9b86c646593654a744390749a3e4b875395324e92147e33171969f196828bf436326ba842e49f34ccb86c3c49a3e4b9324d94221c47a4c9726c9927ca145e1a72a1f0b23642cde8f93ea5)
(br 130
(k 7 16 0x1ae8d45d2548c6b9131b47cbf23c9b1324b89946d964daa40ee972050b3948f91e8d9a685a1ca9659369d22e47a7e21e4648891b2e3e4b88b8d8cb8682eb2e324ea8424a2fcd383a4d7217d42a321a4f932519525f9af1121642c85a2f1f22f1148c9946d0e234774f952a5)
(br 82
(k 5 11 0x23691c6493a3e5093e8790b45c2ec7d0f48c9f35c9990b94a9)
(br 135
(k 6 15 0x175965f932ad13e65c34858872249723c9146d5a8fc645f93e9b21a172939f92e4fe364f9a7171964da741f90e659a66bc1c20ecb2fca92761a6ba8511)
(br 81
(k 6 12 0x9f48d72659330d13e41d271926c4684fae49132c99868bf34c938cc5ca120e9193248c9127ccb2661a1264fc1e324d9430b09117c9d32e1b11)
(br 136
(k 5 15 0x654842e525569529193648821c932a55abf26cd790a362a5324f91b8c93a24e2f0d)
(br 80
(k 5 8 0x77244b9274438cb4fa364c847b630746e324ec34d7)
(br 133
(k 6 11 0x35ca69a649ae45f8ae2b48917e974392145c47ae52632ca94cc348692f2fc2fe0e95b4d5b1926c49a74659369f)
(k 7 13 0x65ab4d71965cc8c4d97293854c8c89438bf286329749b49845a46874b8cb26ca94cc3449a468f8b5a468734d964d893a0e91a1c83a4c9b47d731921a83841b2d724da7c0bb41235232655a11a9291287172932449f25c99869294348f99690afc6591e5f92683a3eb98cc5c698b98b9360eaa593ecb8c95224683b2e1a9d))))))))))))))
(br 88
(br 130
(br 85
(k 5 16 0x17e5cc6c9142c8b25c9b2651311689a849d2a5093fccb)
(br 132
(k 5 18 0x7fb04e69f17e65a3d232450b17e698cb8da4c95a171f25c9d1829b284d51aae544ca5)
(br 92
(k 7 15 0x27c65853212428d2368fa46699424ba749b2ba4f91a5253b1735432d7e4992e4f8854e9368bc348bc4c23d7e5287b464a123ca549a3e4ba2e4d90d32d174e89726cbf4fa270b0bf25d0b27d218694ae5)
(br 133
(k 6 18 0x3552145996bf24e6b91e8c99654a4d1f25c5fa6449e1b131ae9b21a90c5c9d07f6597e4b92734d324d99e9f24ea1294e5)
(br 114
(k 5 12 0x4f5131498685e5830d90949484d748c9b8d88d1373d8f95189847a268b47c9727d428b952bf)
(br 82
(k 5 10 0x65a7c65a4c50c7c970cb2853e49a3e4bc5c9b44ca9)
(br 80
(k 5 9 0x23691a3e4ecac27ea30d12e83a3f19116479aa4ea466ba4f1722f13)
(br 137
(k 4 9 0xcb25cd51968d8d348c9126c973fea30d1af17)
(br 107
(k 6 11 0x92a0e9192f0d1074ad2f86849c3517938c14b99f2108f48d971b21a4b90d9088f8d886c9d269d1824b883afe369b)
(k 7 13 0xff1fe4aca967a2c27ca999c9c7fa664fc8449d074fa4c6ac7c909529712b2a48f83893a7da64d89f48d199089f498ff26c8f3563f1b13e990853fd511fd2145869a7d268f92722d2e4cc5c4f91e918758d8ff23c832a52627d358f89f48d1f8c8cf23d2346c60c7d3a11751464ff2a48f48daa2fc8327e2ecb))))))))))
(br 92
(br 85
(k 5 11 0x49ab45f9ae8d9267fc344589767c649b27c45c4ccb)
(br 133
(k 6 15 0x15a42c94ff1a64da2ee508b32c8f5f92b35d2523c3db2d262f690ab5192348f48d2e4653e4da2e34c9b7292b394cf4649f508bf26ccf4849332c9d45e270d)
(k 7 19 0xdabf27ccf22e4fa2683b5494a3e34e264d82ecbe0e8d9fe8bb9432c93ae8bdb4c9332c7a25c8f48c9346845afc67a1e20e4e4785b9091a9711723116938c8bf234938d895aaad524d474da2e4f8ad1966993691a3627d268bc653a25c931364b8f48d898972749f0a5ca21e22e5621e4a93afc9748c2fa4c9f20e91c6c5f92e919264fc6423d272357e4f93a4992e83a331712ea7c4d430d)))
(br 85
(k 6 13 0x42ca9236ff00d92333939318788b285264663e2b5fe4d952732364788b25e465553a35e164f942899fe0d54e922972fca13fd1b44e32cf10f19f1b86a12cb)
(br 132
(br 114
(k 6 16 0x1fe769322c8f23483c6c8dbfd2327c7f93e91a4b211169747c22cd32349343c9127e0e9b2468f937132767f91a8fa269192ea1)
(br 82
(k 2 2 0x196d5)
(br 133
(k 2 2 0x48d21)
(br 80
(k 2 2 0x13ebf)
(br 137
(k 3 6 0xd725c9d34eab0d)
(br 79
(k 6 13 0x12b49432cd74ad2124c991ec34398a3c352523d0a488ff46c699968549a0e8f8bf20d2f190d346d0f60a6c9d)
(k 7 18 0x23c51eaa4688d2651e48a460e29348e565552590a3ebf045a1ebf86a5c435268f9971b0d720ebf23d232aa912645fa869386bfc9390e8da4a6a91a1074ce7690a4c8b23c8d3fe1e919228f85f88f46d6b49c351f6585fc352f1904be1e92c34976b894d548d22d2525c959fe45933231831948495a3ed55fa6c23d964b9aa9d)))))))
(br 84
(k 5 18 0x4ad274952148cd75f9361a755899264b88d8da2e4e88b35c9d32cd324c9745e1623daa26dcb0d)
(br 133
(k 7 20 0x6ac94ff093a4267a1c8f48cd75f846ab4d73048f18247a26cb498d71bcb89aeaac84d549c9123d2344d2e32d3250c32e4649dd456997218c856a0f3f22c5f9af214da2e26665923191975545d3a34ccb45ccf1964e9324dd553e0cf45c944e9ff2750c3490a26e5)
(br 134
(br 114
(k 6 12 0x27d1b45d1312e0fe8d4592322d252453622c9b49d13496420fe650f660a34a19af134947fa3d2615a6ac8e368b93e1ec9741d252351b1271748d42bf)
(br 80
(k 6 13 0x21e870ff0a5a683a7c3f8be6791a4ca3d2310e65832e1ebf45a4c4fa5c4f91e49a464b88b48e0f1711e918cb33d234592f192744b8cf25e1f13)
(br 137
(k 6 15 0x1fe306aa8d91a90a466bafc65b3c65916d328622d4360a5c46cff33d7e47a426aa64306864c9266a8993552346d7e9b292a1a7517)
(br 79
(k 6 13 0x256911824ea0e7f92f9092523d0f2427f91ecb3552649d2e4c8a434ccf608cb4e91e34d224d5435ad26838ff20d074b93541e364d935354972452741e2f19)
(br 78
(k 5 9 0x14321c2467daab5c67b2c4648b65a4c1c58234d2723e3223d23a1a5c33e331b24f17)
(br 139
(k 4 7 0x25e8da34b5a866aa4f1926507)
(br 77
(k 6 14 0xc121cae97ed322d2b18245c8d252646b95a92892b3cd73bc84194ad3fcfe458c10ef214ba4a182ff48c3c23582932fa4993256b549192346c6c32294a5d9e499472452324cff4857f19)
(k 7 14 0x8b0699948d4391e20e8d21e4222e466bafc3291a908870f4650c26ba348f65a4c7f91667853608d3489aa20c918786b20e4e2fc9135d2791869b050790a5c48d1b1b11e0f46546d2699051d5d67a2c8f12b45c8c69916915f8874a48d4844ed2b2361e90dad1b07fc3d7e47a36cb4986990e91b3c8d23c7fa4e838ad45afd2f19))))))))
(k 7 16 0x12946d2341d2121e83a422f685b5a4d1326c65a4a2152524ccb99a365293650869d348b47c9b33ca595894a4b0f8b92745d1f26cff60a2683b543fd254da264a51b20e9b49445c8c919371347c83a5d175f93ae5))))))))
(br 130
(br 85
(k 7 18 0x23636a462159e4d24d0911ea9265131167291a92a264999e84c649b09f44e4ea342d1113251a1292a16d70a99392e25e3e7f90d234a523d23484ff47c679fe52a3f338d88d20ce58c9364f90d8986b9427fc354625d1b44c9f28e2235cbf26c9f28e16b9)
(br 132
(k 4 9 0x27c9128d1327e919226d25d0b3546ba56c1)
(br 84
(k 7 16 0x90a4a72a4c9747cd546c3a92e65c3433d478694a9b09348d1f25d9ea128c6591b67c4c6794b0b19f1110a236cf92865c6ce58b88b91833e668da2c8f83a428f92e5192b4c84fe0f1b484e525ca34d872a2ca325d4211b0728c9947c9732e162148f25c9b28c9932e22bf)
(br 133
(k 7 17 0x49cd707d5550649a4a47a3e33e325f9474d87b48c9747ccf5081750645a5c67a3d232849347c65c5c9b4e8cf898cf47da6b911e398912648f5f8bf2042a9ca7d10d2253e4788f8ca4d724e936122bf25c9d509176a94789a8c65927465074b8cf45d238f94d51936899191b48c91a9724e8f48c9144c9347c9b264a341d82a5)
(br 95
(br 81
(k 7 18 0x1271fcd312639922658541dc8b48d1b32c9137a4272ccc24e426a9274bd218d8c19291e91842c9ce58c8a39aa9391f4d48d197f85f4bae41d5aa6ba643047f9965b86c4c99a365c9329b27a908565ca924ca2646cd372c5c999324dc441be1a72a2e4b9324d8869cb3324c9b5cc1c3d92e65893a4c992e49125e0ea1)
(k 6 14 0x25c9328e899262150e4b93e27d1341d1a9b13e8b91b45d2323ccb4592733c8b27d2627d2345e3e22cd74b872a2c93495232449f25e1a1168527d3222c7524ccf25e324fd232451f3fc9726626a1))
(br 92
(br 81
(k 6 13 0x11e65bfcd726c3e94d3950d4f8194dd21465264ed2e60937071ae1e5264da743c91e6a92e6b9371112e6bc4ca1)
(br 136
(k 5 11 0x9719e6b87f35d2ea526d1311695a2e8991e91a0e8f92e23d2324d133fd969d)
(k 7 14 0x1cd9e9303d91a5d90a5d1f1aa4ba3219ec125d2b35d1a9f1164b9a69b11b172329189f4ad8248434a89a6d260e27c8398321498ff33cd348e3e41d273954d5263613ecb48ccf5251b8b8d347d369d0fe1962fa5cc1a38e51cb3324d474d89f034974f64fa4c4fa5d1726d3b0d12667a1a19f5d52936395ab131964f92e7293a4cd1b33e1a35e26a1)))
(k 6 13 0x83a4692c844f9ca8bc7d133fc991174449148d1324c9741e7a7fb5c49a0e7f87f9ca47a7c971ce1a4e86f4ca2627b0d39486c851129452a424ec6c9926cff6ba8cd5)))))))
(br 131
(br 132
(br 82
(k 3 4 0x1fe60ab4a1)
(br 106
(k 5 12 0x4ed2346cd324a4c92291a370d4444591e46a361fd26918938c90d4b93e88afc9b)
(br 136
(k 1 1 0x155)
(k 7 18 0x1fd1647a36919226090d4950f46c8d3052149afc1eda64348d43a5c35c7386a4a4792e4ca369f16f86a4a8da464889723d4546cff2451f5f9a7191232451b1270d65a746b92e8d93a92a6c4869663e4e4ba4a919224d9454ca365044847f34c8f4bd2922d1b5f9ca8d11a8d92572a429321a92a3691996489a71926d5a4ea8c519964f90248a3e6ba4a21c8d27c9125e9a878a32449f24c991b49746e1aa1))))
(br 84
(k 7 21 0x438852b442a25232e48f458ff34d2165922bf08b1fed76591e931aa0be6bb4e4e23642478bf91a1e9746c11e7f9968b5fa6434a8e4892e5ca6c32d1a489ab171727fa748788b32c9125d7ea1085916bf35d5a509264ca364ba2e4da8c32a8a929aa4e99e33c17e7b25d232249b4593a679330d90a1e52c448ba3626d7e24d722fc935093a24c9926d46e5)
(br 95
(br 133
(k 6 16 0x9f45cd308b32d27485269188b88a328f90d4b99e8b93ead08b24ccb234cf27c9909f2786a2e6ba842b493a429f2526589f93a4247a4c9b264a145e1aa3)
(br 135
(k 6 16 0x1ca8da229b35c4591e5c98222cc14692288a424fa3e4ba364ed1134d3251c9346d118cab424cd3196cf46e1aa1)
(br 81
(k 6 17 0x266a3c3405e67212443fa321a66f1fe979ae9491691ab61a8d0e586a429321a6590d32c5946a5c48dca86c6c991ae4c9729b2f665a1a484cb3fe324cc5c235ca4892e6ba8427e9a2f70d45e4311)
(br 136
(k 4 8 0x87869aaad13697039a464f92667ab61b21)
(k 7 19 0x147869ca8d9fe92a463963e4fd2e4fa6c1968d27ef622cb9304459268d23d2533c22d0e609272148c43982910f6439226a9829727c4cd164f99e9946e1a4852746d2334ccf19e913fc65c7c7fb54319a6609224fa5e326bc65c345ee427fc662ead10e9388734d3f49d2622d1a49d1e8ba36919224c93e27d174b89f67893234912e4499a67f91a47a370d33d178c9aea1)))))
(br 92
(br 127
(k 5 9 0x354468794e8cb4f9474da2e728cf508d742c65a8e8ca7d470d)
(br 135
(k 6 12 0xc16791e4bab486a5e8da7c4351f67a6c1e4e546e1a9d09f2148d46c9d34ccf8694a6ba844ae4b11)
(k 7 16 0x39412e47a468d46e1a1a69733e32ad097a474742e1a72a6c33d264b847b94d752c5c4ba9a2864991647a2e85b3c69b2c45a5cc186a7437b2abd91b655478689733e3246d364643c89765c34cf4ea7c13e976599e13a52a5ccf27d1b8c9aea11964d92e11a4dc34a590c442e8f21e61a34e324d9412370d4662e88942a3)))
(br 96
(k 7 15 0x32c9142d1913e6ba168c8cf246488cb1b47c9b34e4a3fccf23c9f2de9745c91c6c35d19444cf4693e8da6e1a4eab425d9650c8da4237a3469a6e90a4a931ae998688f12545ce54fb2e321274fb2e164d835d2390a2f0d8893aa309f23c9126d1f2749746d1156c3cd5)
(k 6 14 0x46c47d1935d2e4fc846b93e91a168ca22679ab1709f465ca9d3fc3fdae8892f4b89325d3e67a3613e934ea2f0d12e8ca4a25d1186a16275fea32424ba3e4fa228d9a70f))))))
(br 85
(br 132
(k 6 16 0x4f9268fa2249511436428994a8d9330f3fc27f0d4946b9fe8dc8493a36659ff23266919ff192b648e7e939971307b5191ed547c92a3650dae4f9970f2655a50a162b622bf)
(br 133
(k 7 19 0xcb26450d2523d724c97f0d0ff47ce556c643c97e9b2745c9324d97e9f24a9f92e6ac4c678e6396326ba8422d1f32d7e0976791e49a151932d1f2fd724c8bf4d93e4e89732cd77fc446592732dfe72a8c26ca132e1a51a1e4acd75faa422ca95c946a5)
(br 82
(k 4 8 0x4849928cff23254a224d9467f942b9)
(br 135
(k 7 18 0x15b3b0655693e4893211eb92651635ccb4b9512e5938dc3489916908976799632d3e0e64593e469aa8dafccf1136591e9747d5b1926c869aa8fa7432c4291689afc9d86aa432e1aff1ca7f8bf398933fccf2ce4fa26b9276326ba845c9366584f953256a9ff11)
(br 81
(k 6 19 0x27a2f9523d91e9192250c9cff5f92e65c3465a4a72c649d1555689091e50afc9125ccb86a324c93b130acd949f2a48d8d790afccb265198693b1121ad5)
(k 7 15 0x489526bafc5ca471b11b234936ba2c6b922972649b2744851b32d723949f23667a3e6aab57f191ae32cd786bfc5552549c995691b3fc973561a33cff8c9363553b131163fccf1164fae49d8c9aea108b5f9364948d48c4bccc45c6d1f32c90a7d724c8cf8c843afcd5548d54e8bf23c91265192749732dff11))))))
(br 132
(br 82
(k 3 6 0x9f46c993fd5acb)
(br 133
(k 3 5 0x3545055b87946e5)
(br 81
(k 7 20 0x4848690b2746c90a36ff4948f48c9128249b2c35499a46419269484fa52bf9d9166a92947a368d86b046ba8a6a9ca9905a53b46cd54fafe1a4351b24486c9c57e9a69a7aff56c6412256b061a72a6c9d1219393224c9d32daf132431112ea1)
(br 86
(br 137
(k 4 10 0x4692386a428c92e8fa22bf34c9b)
(br 136
(k 1 1 0x125)
(br 78
(k 4 9 0x4f9ae8fa46972451b24cc1)
(br 77
(k 3 6 0x35d232449746d25)
(br 140
(k 6 13 0xcb3948d10d3953e49d2646886a4e9322ce547a4648afc659a62164e4692291bfd1f1ca91b540e6658f6d322c8f235232457e3fd8297)
(k 7 16 0x1fc8b13586a562fd3b929aa9f1a61fc8b5fa3d231273945fc94873548d4f91f0f08b43955395254fc8444842c9d2b234a3a7cd75f92750d821126a9175592846afd1e3fe429311e6598291c7c9791691a1e21b2f35d0f22c72c7d236588b43c9160a5c4f4a0cd53e8f85fd1d267fc6c34c8f5f91699))))))
(k 4 10 0x659ec9744c4991a9fa4669a328d84f3692f0d)))))
(br 84
(br 114
(k 5 12 0xbf21c933546ba7e87a5c65c6c9926c65a8c9d1ff0b17ea1)
(br 136
(k 6 16 0x2fc9f85f99e8b86a5c08d48d2e499128b86c8449a46489aa8fc6c116bf86a6425c915fa6c554d592c3c6aa744693a1970d4b84dafc9332d2590a1f0b196929726aa8ca5)
(k 7 18 0x32e86928cb9088b91922bf10e7f9166b91e898ad65a4c67a86878d393869ab626918d3908ad6ba5c10f2f48d25484915f9aa49c6c21e42a56919fe569968b5fa647f8bf25cff5ca6c5f9a649a4e87a4a21e467f9226a8d31170f4b867996bf3553223627171727fa7423ccb5f88b50c91354cb4b92632cd54c9362b53a494d58bc2c65847a1c8d48cff244975fa842428591e45ab4d7264b95f996a3)))
(br 133
(br 95
(k 7 20 0x10a449164ec8722ca64bd27486269291e919223fcd73048f4988b33d324fa2ead19e51d964c834cee4b996919324f93a84879a643c60a4a879972124d1f19f175692b43d4289c643fc8f499964fa3e4b90f6790f07a4b99ead27ccb5cc441dc27d296090a56a2691a4a47c9c4f8ef2118b3fd2923e4e9332c979969383ba7d2390a26971271ed3e9926e1a8b848c3542a3)
(br 82
(k 5 11 0x698ee9f24d132649b45c3953e21ee54b93650a267fc64959ab111fe34cff8ca22a3)
(k 7 21 0xe50934e9360836099667a7c9b869aa33ccb1ca4fc64d7509171aa9b2862623246a464d917333550f88825da64dbfd1151ae44b8d71123bd548d34d3e8f9364c89299e9f26cff8c8a2c84d588925898439fe6786bb3d273fc8b908cf47a4648a5c8890e930d72452e49c4c9926672c646b9264ca6d1719e4d98265a268ba7425ccf659335151123d21264cf468a38ea978c9369f868d323c65936ff44546ad)))
(br 134
(br 86
(br 81
(k 7 19 0x379a66aa7cff1ab294948f17e6bc8c910522fc8b469732103bbfd7e305ae51e4a47a4c32d1a5c85fa352390c445f4b95f8d74849346c6c5ae4e48491445ff1926c91926418973fc917288d5d63688c5c6591e888d3499369d31e919fe6b91e88922909964ba364d93b13)
(br 135
(br 137
(k 6 12 0x1ae67a4c2da3c9148452e6a909831b11618331484e52452723e869711b3fd9e69a7465a4e44a427f8cb459ca9908d1a6c12659e9b)
(br 78
(k 5 11 0xcf23243a4e9f23c9113f212867fc5c27d96459ae47a5c6bc6c50e32115829b)
(k 7 19 0xa38bf21d2b3fcfe32d16608bf35d1a9308d499168f24449527211827295917e67c86aa24c734691e484accd64a6aa7c45a4e22e42478cb48a5c6597223cc12465f1b06aa4c9f658ff45a6432cd321c93429168d91a34c8b2351e488bf6a99e22d2723ce54bc648d91a4f9fe6987b50d2f4952125c8b1168d3949146d824ca6c24a8c9af53498cf304b94b8cb26b19234d54948f25d3e4c9ff17)))
(br 137
(k 6 13 0x1a67f98267a42bf11667a4c9f8cf4383d99ecb4691e6992297093459a648a431b0cb18516990931a6c148cd5679329b069afe4e8899f1709746dae33cd734eaa9d)
(br 127
(k 6 14 0x14735cd348d270cb2671149d27211a66a92247a46e52324597e608574691e91922972644b91e9192272a743fa7645a32489724ca6c9fa22679af1724225c8f32d1a8c932444d78b9369f)
(br 78
(k 4 6 0x5c997210eb1b13e6995549b5c1ea3317)
(k 7 17 0x4b98269c9cd7097ca4d721c89235234bb3c4384190ecf49cbf4448b48d2f2113b4457e67a4293069cbe4e5464a5f99e6a92e9089788a7c459a61a68d4f8d347a4a2fdca91922909271b08d1b4cf65916991a6b596b1d64e1a64be7691a429767c6446e8649a56919ae4889751d724ca6c1268d49449a3c915f85c8e68d1a71932c8f494d54f87f27d2e4c8d788860dbd9f17))))))
(br 81
(br 80
(k 4 9 0x48c7b25c8f729224c996bf)
(br 137
(k 4 8 0x931ae7b25ccb0bfa5b049926c9d)
(br 78
(k 3 4 0xd70dec118288a4c9b)
(br 139
(k 5 11 0x24a9f24c489fe928ff46844a44ff235aa6992632cd34bb0449cff60926992da48a4711)
(k 7 16 0x1e57f2525f2122c8f1aa97191356671148c6bc6ccb1aa2769f1723f92eff9384fafe4a5552524e9491647b552212292996c6afcd791971166220b47717b49d7e8d908a19aa5fc9c5fc9494c4452e2245a7692c852649d2134cd724e36c113e459962fc90a62d720c65b952522d1b1ae9335424e555f9bd82991274851146c8f32ce52668d9ca915f9274449391691a22ff5cc643fc975f88d1ec9134dae9b)))))
(br 92
(br 80
(k 6 14 0x67843b4c8b6aafc6791a45b2c33d971919f172660dc8ca7a7c6993e9388b27cd31a71965a5c27cd348e2e1eccf27d0f1b08f65a742150e9391a8ba464ba9f13)
(k 7 11 0x97b04970fe4bbfc4999624e33af12e1cccf1967fa5e3232e2e32cd78dd1c97a364ccc146c4ba1e8db3e8e9b1264f91213ecf35e3627c4bb052346ccf65a744b8bf32e422fe364d5ae32c8b48cd78bc4488ad23c91a9192634e1e43ce58d84991e91b3cd745ce54e99713))
(k 7 17 0x4ce52959fed322c3f93e8d45c8ba6693b2c499a619e49c3e2e21e8f2165634d3e13e4f2511633e8e8ba4e46c4d2309f4fcf691a44a3a4e51d1744d2646a46658d367c6c939134cd2765a5c22c963a93e91a641dce53d9968d91a48a46678e522d271271db2d2f19))))
(br 82
(k 7 14 0x35c4da3e4b9321ff7baac3caac4c1e67a87c5c6a86ab2c6ab3c729369787834d0f609228fa7c87a46304cf6aa5e2e242cf898c126d137f846a4a47a46899cad550c646b83061ecf4188da327fae48bb2d136ac444f62e89932172cb244ff8c8ff35e22a3)
(br 135
(k 7 21 0x27c9b34d1345c5548d4a4d31a727a6a4a8f91335d2e4d8d335c6b997554e93224c9f34e2ead13e609aa27ccf244276934291648a428d8b946d3ee535460a751f1ca9701b5264592e48afd2146c9d34dcb131ca9b09495d7e6791e488e54b9831756872afd420cb16d56c5e8f3544dff1909fa5c8b23c9147c9d17e4789f4995590a3e4c8d74dc955b11)
(br 81
(k 6 14 0x4695d269188d4a5234bc5d131fe9926c4fa7435596489212451b49c569ca9091e9192215d2f1726d7e1971744dff19266274bac5dab111caa1)
(k 7 20 0x35d1744c0b45d2352327a9747e2e24abf3fcd346e264d93232d3aad09726d3e8989f26dca34c6991e8ba3e9088b48e8645d2748e4a6a922bf1aacf22e32c9092247afdca970e593a423559f1b26c24725354935fc4d5a0cfa6cad2325d1345c9e99692a3691b949aa2e899cab92754251c95c9d137fc644cc9b458932149b224913fd2b09148c9b5693b1b44dab11))))))))))))))))
(br 127
(br 95
(br 87
(br 86
(k 5 9 0x22248a170743c8392e87b4ca312143ca334d0b65c34e5)
(k 7 18 0x489325cb048fa1a4cc14d51124b932d3232a312795a3669c5c8b946909a64b9324660b152466992ea108fa1b17264d565a1311041b2c934463286aac11e6a9173068e69b2cab86c3c22acb4461aa917234c58956549968c9a75d86c2c69b9495923849328b98e48c9b46c97264a12e5a61a64bc351928616888b9518869a650c15521c49328ca931dcb07))
(br 86
(br 85
(k 4 7 0x88a125c9264fb5c659af0d)
(br 132
(k 6 15 0xd541c930913d91a4792e6b9268b46c991224f88b2451f2649f86b2c658d58d92ea34444591f27d2128d96c12570b)
(k 7 17 0x6d20d2f9091e8db4ccf47ce51aa4cd162652165c349982468b266af218692b8c88cc84d78bc4c4cccf45d4711113444d72646586aa445a2e4c93e6091922e4f99e4cc35970f24e0499aa5ca2e1a8dccc991261899667a364cc5cc16990d51c1c8c822d132e4a7a272135c9327e66d320e4999ea332e1b0b)))
(br 131
(br 132
(k 6 11 0x1169091a49a2eb128441942519328b93ecb08d946d33d92e22c9b45d1b5893ee50a4a32d386b5511)
(br 84
(k 6 14 0x415211ca0fb0d31d1f42ccc9945c8b9a68299e8db2c7289931c9146e6632c914849731e2e5ca8d1320a4162a4ba26639aea12266bc4458ca326e670b)
(k 7 17 0x484c1454931371f1271b27b1928267b2c48493729ae8cc4c659831727c72a326586f31d334d93eb909f24d1333e0a465a6a14448991b45642888cb1ae9326c428f665a84c182a8c8b8484d555c9347cde6bac4a32851732da70d2220469ae60b4caa936932e562518cf508a14fcce1b0b)))
(br 85
(k 6 14 0x20d410d790926549962253e2e4cf4da2a4ad1372c6c459964c9724fc4447ce548c9b58a230911b7290986c3c6b97248a3e8c93e659430b)
(br 132
(k 6 13 0xabd548d27d2160c34829aa8d92687c6472c544f936bb91f26e4631cd323c9b265178aa0a6ab2c29a49a2f2721f0565a84469aa489ca5099627ca18ca22a31630b)
(br 84
(k 6 11 0x8b65c3467a4632e1b052371721a82c548691b82a2e505058ac4c3949786882c551f25d17899aea10cf264c7828cb959ca8a9af112921164db2cd3869ca88c3c889970b)
(br 133
(k 5 10 0x444b10aab4c9b35d6234ccf5198b2346392eb92c5194f8d327ccf50891b1d970d)
(br 88
(br 135
(k 6 14 0x1232461ad546c9927d0545423c8b3049134c9327c9b86b2c8299e1eccb33da64ba3633d1b2e5368c9294848f2e4913950525ccf4662a20daf131a6a1)
(k 7 14 0x1050cf918e590a4e4993e4cc49c9799a449f33d830d14baea4e4f6364992f192422da364cc5c4ca3672c5455d2b909058d9314f93133d231a7194851b8b91747d058ab2c69957909058d932484978c85b32e2e196699ca8f97267c35054662a395af1309f82a1a12e9f33ce52651335da6a1))
(br 135
(k 4 6 0x22d1127cd721a4ca2a6b90d44c86b1d96a1)
(br 130
(k 6 10 0x4cd1546c9f35c6099648c9745cc18c8c7435178999ea319e4598e8688a92e8bc4ccb51a848b9ae232c133ce54554711)
(k 7 16 0x44c18272a2e1a25e328fc851546c9f35c35425e669391ec133ccb868b98c91b32cb9265362670d19690c662e09f609970d8a86097248926354cf909970d46435e1a5c9328cc546bc5e26a32364544897267b4e1a35527455ca4551945e266ba844d8908d7484cb89c348d93ee54554711)))))))))))
(br 87
(br 86
(k 6 13 0x8f946294a333e328895287b2c83a2e1328f97283a34d327cc1445970d39486a324d93a4fa2233d4687a130b)
(br 92
(k 6 12 0x10531d1511e2e946c12ac6aa2f1f42c35449daa69c5d9655a225191522d8234e170d20a85a668b93a2350d8a91742d3e34d428894642d4145ca131c9f305cb07)
(br 133
(k 3 4 0x425152a50d)
(br 131
(k 6 15 0x1090993060b2b434cf0a58aa324c9154651a60a1a84c5c465094362e9d2428a9a68d93252b1c45cc14360a8ca124e9069f14a5093a59d0d67a8c86a33112424462e4c88bc6e928693aa9)
(br 84
(k 5 10 0x8b34c8791e8a9226393a889a71722e4ca224e91ba4a1b1f)
(br 135
(k 4 12 0x1151828495d4ae4648a424e93669a2a4f9570d)
(k 7 19 0x1092132b045a36ab2126ccf05331cd54850934e0a48c5c84a746aa2a489174249d34cda5199ea111726cd3829096a93a9f10933d2326c9d8c82e90923e9a4c962a548c3391b212749b304d533e0a2431731d093049913da0a12285098b99f058ac7c8a93269a124acd38b93a243051095094660c549d3553f0d2364c936679aa3061a297178cc4452a12888919a6889364ec163e8699eab)))))))
(br 88
(br 92
(k 7 16 0x1ecf49f11a10c5420f41554c769a2ae51ca8a93e50c3c9199e8f88ca4c9769a064d9ca1aecb46c9b084659550ca153a47ca52728d3962a4f91b2fb0726ce52366384242a75158985bd7da4a2a72c4e1f051a68c88b568d365a2e729428a93e638e535ccb838e526c9f28483a268582c346a846a962a19e8b06a942d34b9367298e8a93f3332e1b0b21a8d996ab)
(br 130
(br 107
(k 6 12 0x14acb33c49c5c40c3ea74a565cf4a1089ce67a87c54295969f0cb4c99eab1364fa0655c349fa3f0911a8b9cac1)
(k 7 17 0x8721a8f087606429347c8f98254c6c41a7411a4ec650d81a4ecf0f660932679529b1078dc4c40c0d4586a6091354a945051a22ca920e7b1511724d1b26e0e5298241e1a6aa7c2964e41c9d48cd58da2644d2747d0723d2345e2a67a849e93a509aa8fc24679233049b454cf89a130f11a4da1e9199eab))
(br 85
(k 5 8 0x4f89348cd384a270d0ad7291527d1342ccf5861ad7)
(br 132
(k 6 17 0x1a69ab2c48c4ed268fa06d365917355034b93232c974e8d7464d540c18291a06d769b2d370d1071d5ae4c94b150973561a25e8d9aa41b2e329f1232646d8694a6ba8432e1b0f1a68aa1e6bc2ce5)
(br 84
(k 3 4 0x9333c34e7a2361acb)
(br 133
(k 5 9 0x11932c72c5472a7c8ac4c3962a6aa84729ab0f1ae6a9cb0319e4c93e13760ccd0348dae659430d)
(br 134
(k 7 19 0x7b21c9147d2735499b1c63b2ccf1966bc8c24cad658fb1919e123336ba06658cb4ca6c65c5c6787d6ba0665a2e9d1a68b98232d214dc9b47c9740d236bc548ca7c454d791c4c4ca06a1182284c14649d24d036393e4d95a67856a644c98e72cbdaf0f)
(k 7 14 0x33c1368d4f62a56b5c93a364199e09f8c92283b1c9da472133c9ea47178ab2c33cd772835d1a67b2c998ac4c9393e05d6399ecb8a9caa1226455970f1364f98e3049b27c9131d1733e2a0e533d1a9ec55af03))))))))
(br 86
(br 85
(k 3 5 0x4f932cb24c6ba1ae5)
(k 7 20 0x21ccf42d971911328ccf6ba22e5035c615c92245a32d34b99635c912a4e522c659ae4cc8d194da2e22d172a53a45d193953e25d1735c9d32d2389a222e48b45d0b0cb24d0b46a0713444a95193345c679ae45a2eb91266ab2c9f87c34195a66093e889112427299e88ae5aa4cc999cac132d172668b9ca5c95265a8c9f4461b071a6919228fa2e2360e4e8aaa7c8365887444a36a9cb09))
(br 131
(br 132
(k 2 2 0x274a5)
(br 84
(k 6 12 0x679964d9430520a7292e6ba27151ae859970d0978293623d0b49a8d110429893224c9932e1a2e515828cb8b93a8999e6aa22c7)
(br 92
(br 134
(k 4 7 0x35c45a668b8a347dae67b4ccb)
(k 7 15 0x22c6798e8ba94988cf8fa6c26d1947e0acb1a695a326599f0b11ac1065b4c93639ca8f87f4b8c147ce58b93d3950b294c14dc548da4e909aa8c936859ca9f0cb282a1a6e7a1963488942983054ea17130cb272c73962a2569ec6d272752322ecf47cd582a8495a26609aa8cc4482a5215d8e478e591a264b9824d852c54c11ae60c15260df1b4f8a6c549b44e1644c9726cc14662245542a3))
(k 5 13 0xa490565a3482a1a4e90d244972649b27486c8c9f445056ba8cd5))))
(br 85
(k 6 15 0x13395a3e4fc6d1108f33e3688a1687c4d0d054a269e9465d82b2c4c54342636889528690521a8a93e35d0389a641426724cd343c9f28e0a8aa1709213116599ec7)
(br 132
(k 4 8 0x8d25d052750b0da8aa92a5444d5)
(br 84
(k 7 11 0x51a9a72c548a9aa4d8679368acf627052270f21f111a68b91740d9651849a1ed5729ae88c3433ccb8691b8a94687a230b26245c4d93b2f8684994650a2a4eb2e0a43e224459e4351728d112949d285aac7)
(br 92
(br 133
(k 5 9 0x11527c1f62acb13b130e58aa848ac4489a06a319e4f8d728d1628c9b274d727d11999970d)
(br 134
(k 6 12 0x35c54e2ecb39411a81b2cc1395169b1824ad969f08d4588b414cb3953b1312e4f996a113e33d368cc441aa65c1526182cb394d54f942a3)
(br 135
(k 5 13 0x52a2d1727441656d709d32d4946ce582a325762a6a99f131ae8993ea123311)
(k 7 16 0x12118e4984733d368b45c9d0c1355194f9364ec7c699ca4ad1f25d4a47ce54fb5c48c97394c1829aa304d58c89e91a60b4c9331c971971b18ecf4d91b304973953a01a60ce45298272a369b8ac4c49c6392f033960a5348f883051ae72a268fa2f1b8a8cb4fa8425c49d2147d9667a94d519e9b0831f5964da7d1582c4460a464d9aa8a8976b8d51aa8a9373d2762635cc732d421ab0545622a3))))
(k 6 14 0x81a2669a2e4fc55494148791e919228d99e8f9ae4f845a34418c85d2352744446a2d1748d1333d1582b2c82a1a4562e4e90d275118584f9968b9224dc34990c745e1a8a93b23415116ba8cd5))))))))))
(br 88
(k 6 13 0xd322e5c99ed72625cc544c8cf4cdae69c3426dae67c3c4e93e46d0f6bc2c67aac6baa46b91a69972ad4248290d265170c6414a934d172cceb1b6b972c3)
(br 86
(k 7 15 0x2acd319e504cf4b936464a98b93a5447f2753e22d465584bc351934d172749f87b2c11f1928cab45ae48b88b65911434b39192323289b2ccf45e1ec10d34bca36590d5c90d464cf28d1760c2c919168993a8c9468d9326b93e8895709)
(br 85
(k 5 10 0x27d13275150c36ab4c8ca2659891a1654932c32864ecb2328897285c3d09)
(br 132
(k 4 7 0x829422649d28d2383a22b3)
(br 89
(br 97
(k 5 6 0x12732cd71822767a888cb679e488882a4e88b2e4697)
(k 7 15 0x971235759f190a914a8b67937051ae918d78292e8c9324dc544c8cb6b93683a7c32d192659e4d9198388f415193549b52c4c33ca0c7d964c89dc1e3232c9933e2a4151589822d13a7932cf2a4b986a84829ae5491965a2b1112f29e8b26507679724f8cf26d15889aaa309923e8c93e65a1ca386a2223e86b2d116bc2c4b848d1324e7a85973056b9aac1))
(br 84
(k 6 17 0x284d345d0f26ca520e6b9aacb0ca50a17151ab051391f48921d2e45946489268aa2e46c9928d1f24517919a625d1734dae12e8bb2cd335e1e25e22c3)
(k 7 18 0x102479228ba266793e8584fa16d72331f10b2452e4d93e91a224cc54a0c6c4dc4c8d933072468f99e8593287c5d9630ccf2649fa0b2311a6ba2688a364c9554451535e0e4d8d74553144c9926e1a85b2d466ab04274d528d0b8ca365084eb2c93304a31268f987151470d17d4e9266094a8bc2c86a7dae23d0d12e4dc549f28e0e30cd545ca1b5c6093a85a7c869aa8ca27072861eb9))))))))))))))))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 :=
  fun r e1 e2 h108 hp hmid h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [74] [83] (by decide) OMA.W315FirstRed.r_bits OMA.W315FirstRed.b_bits
      OMA.W315FirstRed.closed_root r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
