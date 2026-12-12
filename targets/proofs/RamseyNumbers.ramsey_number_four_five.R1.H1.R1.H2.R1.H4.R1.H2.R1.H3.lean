import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1

namespace RamseyCubeCopy

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7],
[0,1,2,3,4,5,7,6],
[0,1,3,2,5,4,6,7],
[0,1,3,2,5,4,7,6],
[1,0,2,3,4,5,6,7],
[1,0,2,3,4,5,7,6],
[1,0,3,2,5,4,6,7],
[1,0,3,2,5,4,7,6],
[6,7,4,5,2,3,0,1],
[6,7,4,5,2,3,1,0],
[6,7,5,4,3,2,0,1],
[6,7,5,4,3,2,1,0],
[7,6,4,5,2,3,0,1],
[7,6,4,5,2,3,1,0],
[7,6,5,4,3,2,0,1],
[7,6,5,4,3,2,1,0]
]
private def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]
private def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6),(2,0,6),
(2,1,6),(2,2,6),(2,3,6),(2,4,6),(2,5,6),(2,6,6),(2,7,6),(3,0,6),(3,1,6),(3,2,6),(3,3,6),(3,4,6),(3,5,6),(3,6,6),(3,7,6),(4,0,6),
(4,1,6),(4,2,6),(4,3,6),(4,4,6),(4,5,6),(4,6,6),(4,7,6),(5,0,6),(5,1,6),(5,2,6),(5,3,6),(5,4,6),(5,5,6),(5,6,6),(5,7,6),(6,0,6),
(6,1,6),(6,2,6),(6,3,6),(6,4,6),(6,5,6),(6,6,6),(6,7,6),(7,0,6),(7,1,6),(7,2,6),(7,3,6),(7,4,6),(7,5,6),(7,6,6),(7,7,6),(8,0,6),
(8,1,6),(8,2,6),(8,3,6),(8,4,6),(8,5,6),(8,6,6),(8,7,6),(9,0,6),(9,1,6),(9,2,6),(9,3,6),(9,4,6),(9,5,6),(9,6,6),(9,7,6),(10,0,6),
(10,1,6),(10,2,6),(10,3,6),(10,4,6),(10,5,6),(10,6,6),(10,7,6),(11,0,6),(11,1,6),(11,2,6),(11,3,6),(11,4,6),(11,5,6),(11,6,6),(11,7,6),(12,0,6),
(12,1,6),(12,2,6),(12,3,6),(12,4,6),(12,5,6),(12,6,6),(12,7,6),(13,0,6),(13,1,6),(13,2,6),(13,3,6),(13,4,6),(13,5,6),(13,6,6),(13,7,6),(14,0,6),
(14,1,6),(14,2,6),(14,3,6),(14,4,6),(14,5,6),(14,6,6),(14,7,6),(15,0,6),(15,1,6),(15,2,6),(15,3,6),(15,4,6),(15,5,6),(15,6,6),(15,7,6)
]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 8 31960512 ++ symClausesAux 8 autsL_g0 autsG_g0 specs_g0 (8 * 16)

private def cube0 : List (Nat × Nat) := []

private def cube3 : List (Nat × Nat) := cube0 ++ [(0, 2 ^ 96), (2 ^ 33, 0)]

def H3 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube3, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

end RamseyCubeCopy



namespace OMA.R45Rup

abbrev Clause := Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

/-- The two masks contain variables assigned true and false, respectively. -/
def Extends (a : Nat → Bool) (assignment : Clause) : Prop :=
  (∀ v, assignment.1.testBit v = true → a v = true) ∧
  (∀ v, assignment.2.testBit v = true → a v = false)

private def residual (assignment clause : Clause) : Clause :=
  (Nat.xor clause.1 (Nat.land clause.1 assignment.2),
   Nat.xor clause.2 (Nat.land clause.2 assignment.1))

private theorem residual_sat {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hs : Sat a clause) : Sat a (residual assignment clause) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, ?_⟩
  rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · have hf : assignment.2.testBit v = false := by
      cases he : assignment.2.testBit v
      · rfl
      · have hv := h.2 v he
        simp [ha] at hv
    exact Or.inl ⟨by simp [residual, hp, hf], ha⟩
  · have ht : assignment.1.testBit v = false := by
      cases he : assignment.1.testBit v
      · rfl
      · have hv := h.1 v he
        simp [ha] at hv
    exact Or.inr ⟨by simp [residual, hn, ht], ha⟩

/-- A single pass over a clause either finds a contradiction, forces its sole
    remaining literal, or leaves the partial assignment as it is. -/
def step (assignment clause : Clause) : Option Clause :=
  let p := (residual assignment clause).1
  let n := (residual assignment clause).2
  match Nat.beq p 0, Nat.beq n 0 with
  | true, true => none
  | false, true =>
    match Nat.beq (Nat.land p (p - 1)) 0 with
    | true => some (Nat.lor assignment.1 p, assignment.2)
    | false => some assignment
  | true, false =>
    match Nat.beq (Nat.land n (n - 1)) 0 with
    | true => some (assignment.1, Nat.lor assignment.2 n)
    | false => some assignment
  | false, false => some assignment

theorem empty_unsat (a : Nat → Bool) : ¬ Sat a (0, 0) := by
  simp [Sat]

private theorem unique_bit {mask : Nat} (h₀ : Nat.beq mask 0 = false)
    (h₁ : Nat.beq (Nat.land mask (mask - 1)) 0 = true) : ∃ v, mask = 2 ^ v :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_beq_eq_false h₀)).mp
    (Nat.eq_of_beq_eq_true h₁)

theorem step_sound {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hc : Sat a clause) :
    match step assignment clause with
    | none => False
    | some next => Extends a next := by
  have hr := residual_sat h hc
  unfold step
  generalize residual assignment clause = rest at hr ⊢
  rcases rest with ⟨p, n⟩
  dsimp only
  cases hp : Nat.beq p 0 <;> cases hn : Nat.beq n 0 <;> dsimp only
  · exact h
  · cases hbit : Nat.beq (Nat.land p (p - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hp hbit
      have ha : a v = true := by
        simpa [Sat, Nat.eq_of_beq_eq_true hn, Nat.testBit_two_pow] using hr
      refine ⟨fun w hw => ?_, h.2⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.1 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · cases hbit : Nat.beq (Nat.land n (n - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hn hbit
      have ha : a v = false := by
        simpa [Sat, Nat.eq_of_beq_eq_true hp, Nat.testBit_two_pow] using hr
      refine ⟨h.1, fun w hw => ?_⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.2 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · exact empty_unsat a (by simpa [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn] using hr)

def scan {ι : Type} (clauseAt : ι → Clause) : List ι → Clause → Option Clause
  | [], assignment => some assignment
  | i :: is, assignment =>
    match step assignment (clauseAt i) with
    | none => none
    | some next => scan clauseAt is next

theorem scan_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (assignment : Clause) (h : Extends a assignment)
    (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) :
    match scan clauseAt pool assignment with
    | none => False
    | some next => Extends a next := by
  induction pool generalizing assignment with
  | nil => exact h
  | cons i is ih =>
    unfold scan
    have hs := step_sound h (hpool i List.mem_cons_self)
    cases he : step assignment (clauseAt i) with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs
      exact ih next hs (fun j hj => hpool j (List.mem_cons_of_mem i hj))

theorem extends_negated {a : Nat → Bool} {c : Clause} (h : ¬ Sat a c) :
    Extends a (c.2, c.1) := by
  constructor
  · intro v hv
    cases ha : a v
    · exact False.elim (h ⟨v, Or.inr ⟨hv, ha⟩⟩)
    · rfl
  · intro v hv
    cases ha : a v
    · rfl
    · exact False.elim (h ⟨v, Or.inl ⟨hv, ha⟩⟩)

def passes {ι : Type} (clauseAt : ι → Clause) : List (List ι) → Clause → Bool
  | [], _ => false
  | pool :: pools, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next => passes clauseAt pools next

private theorem passes_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pools : List (List ι)) (assignment : Clause) (h : Extends a assignment)
    (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : passes clauseAt pools assignment = true) : False := by
  induction pools generalizing assignment with
  | nil => cases hc
  | cons pool pools ih =>
    unfold passes at hc
    have hs := scan_sound pool assignment h (hpools pool List.mem_cons_self)
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      exact ih next hs (fun p hp => hpools p (List.mem_cons_of_mem pool hp)) hc

/-- Reverse unit propagation with one supplied pool per pass. -/
def check {ι : Type} (clauseAt : ι → Clause) (pools : List (List ι)) (c : Clause) : Bool :=
  passes clauseAt pools (c.2, c.1)

theorem check_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pools : List (List ι)} {c : Clause} (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : check clauseAt pools c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact passes_sound pools (c.2, c.1) (extends_negated h) hpools hc

def repeatPass {ι : Type} (clauseAt : ι → Clause) (pool : List ι) : Nat → Clause → Bool
  | 0, _ => false
  | fuel + 1, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next =>
      match Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 with
      | true => false
      | false => repeatPass clauseAt pool fuel next

private theorem repeatPass_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) (fuel : Nat)
    (assignment : Clause) (h : Extends a assignment)
    (hc : repeatPass clauseAt pool fuel assignment = true) : False := by
  induction fuel generalizing assignment with
  | zero => cases hc
  | succ fuel ih =>
    unfold repeatPass at hc
    have hs := scan_sound pool assignment h hpool
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      dsimp only at hc
      cases hh : Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 <;> rw [hh] at hc
      · exact ih next hs hc
      · cases hc

/-- Reverse unit propagation with repeated scans of one pool. -/
def repeatCheck {ι : Type} (clauseAt : ι → Clause) (pool : List ι) (fuel : Nat)
    (c : Clause) : Bool :=
  repeatPass clauseAt pool fuel (c.2, c.1)

theorem repeatCheck_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pool : List ι} {fuel : Nat} {c : Clause} (hpool : ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : repeatCheck clauseAt pool fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact repeatPass_sound pool hpool fuel (c.2, c.1) (extends_negated h) hc

end OMA.R45Rup


namespace OMA.R45
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
end OMA.R45



namespace OMA.R45Rup.Indexed

/-- Each bit position names a clause. The six masks hold its remaining literal count. -/
structure Counts where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

def Counts.dec (c : Counts) (mask : Nat) : Counts :=
  let b0 := Nat.xor c.b0 mask
  let m1 := Nat.land b0 mask
  let b1 := Nat.xor c.b1 m1
  let m2 := Nat.land b1 m1
  let b2 := Nat.xor c.b2 m2
  let m3 := Nat.land b2 m2
  let b3 := Nat.xor c.b3 m3
  let m4 := Nat.land b3 m3
  let b4 := Nat.xor c.b4 m4
  let m5 := Nat.land b4 m4
  ⟨b0, b1, b2, b3, b4, Nat.xor c.b5 m5⟩

def Counts.moreThanOne (c : Counts) : Nat :=
  Nat.lor c.b1 (Nat.lor c.b2 (Nat.lor c.b3 (Nat.lor c.b4 c.b5)))

def without (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- The highest set-bit index, within a mask of at most `2 ^ widthLog` bits. -/
private def loneVariable (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x8687f3884af49989544b60f5089ab78aef55594c00612af60e09c19b35b87d8bcdf05d56be5a754d42007862182ba6f7ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71df800ad2e108351ec0bca3fa9c3d5251f9dfdc7fa37e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91cff2d82ebc9a8d41efcf9e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee8fe81c8d3fbe038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000 (8 * (x % 269))) 255

private def loneSlot (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x80180200c803e7d00d294804819e7e35f00eedd295688805fcb81a655e7faa136047300f4f7ede024296dd8689728806b6cfcc91081b3fc6566e8e80b09aa25c6361e9547489b010d294f87d6edfa280259db297e62dd961868a55d7292ac807557b6dab3fcdc8091107d81c0c83fdd04657df46e913be81831b0aadfaa36455c75e3362a09e96970475f3589ccd1011a57d2a3774f979a7d7422ee011ba295160267719dcc09298f0fe63aefddaef5619a5e68bebf55e31472ab732ad10a808dd3558f30b6e0e8ab46a0fce4d7c811f59120a607ea3b81d4520c95343fe633d0533c658fe3df5da46ea0ed13c233e82f08832b1ab0b1e6ae0961aa45b764666d5c82185e4f8c363e25a0aba8e97b95971d6a476a78f36b2989dab9cd28c30129d5a58d64d2b3b6378be14fa2be79b86b7d818342348bee11b311c841a2a88a517c420271bb7728d59dd6a5c0ae2d29950ff106c3e6445aaf05ffddbcb8ef6f1761a948a5f85268c839ec003c55f3a3315d3172b2eab742da2aefd310be52809ed9dd4e91559df0f3176db6f0a20e9214ab517f6a1944fcf17b4d8055c824101f6740913f530a724207f4dca3c59c81e7934532620ca578535c943ffb84634b4fd0605933dfa7659bd9fe414bdf6c2fda53bc6eb7ae0ee92813dc86234936e83d23f09e1f833bd3b1bf7eb0c32e1e70fcae141496212daa59cd5b871a64728666e7bc5c92fa219d4a5e51faf8d700364ccae266f9a0b269ba99a6e984a9b966ca972744d6b3ca477b21a794bbf37ca5b2a37e89e4b2abadb3cd39178c430301346e9d65dea59337d65c3dd2c73b3b77b7379f57be28f54fbb8d2bfe0479cead86cf5c7d999d184ce44240ab48c159ee2a021b42f311d58c8428b3a2bcc188bff2518246c431c4028f841bcc5f7732c78d6be79ded416a6a81c0b083e2ee4029a5c0510667f11b496c4fece6527d45b7eeaf14e0600fb5ddc5afcb9ec8ef7546f188fa61b12494934ba60a40853a1268dad883a713ec10d103d0675603253a4e6b3165a0d329f372cb122ebd14b7516c2db5002afe16fd4dc410c822e53b5d80ae7aedaa9edd53f9e92a2555ac7ddf1642f3279776eef2b700e50a36300ea1e3215b92ab63b31808876a24579453a0fd0ded17c40d4d9575056c2cc83bd04112831f7266741ca2914334f54eaa0a85892432c4080b464dd543a3d0ce59d16981f3f67941e04545722635860cb56f5793e953657cc95bc340044ab850d86353ecb50e09d0759305aacb33e539fa827065a076bdaf77fe557f14c990df7f4ac30461da6c983bd49c6ec1ed7af9c00efbc69297a113e04cc87786235403937095e84fc6d2482cf0a44de201ae834176bd49c8b1cb88f7f5aab0d0e032f4451e80db0fdeb2ae2764415a4a96363812e0bbaa65509ced1c5b93ef71b4ea648ed02877f466fb537bdc675ca1022fb08d21ae0cd4b8715e62d11fb4c3f8ed0a701250365722ccb22de275966fa153a0c39a26a0b5baa05d9a7434e99eb74aa044b97ace6cbf61973849745d90d6c3413cbbb0478611b22921a7a53c4bc198f38cafca6af7b2bfab37f74e89fae74b39b8abb273db47decd46ba9182048c565d304cf401429046f6e49d70795df41ea5a69c33895dd66bddc3e5fbd2d76973cc903b8f7a7b89a237ac39f588afbe3fe88f60634fca21b8ec282c0582e0598c79d1aaeae4e686d14ff5d1947da41a99e988185993ce51894258620ac19f48ddfa15ac1dee34f1a03fdd1b5f4d2f499711e3ad58d75e843c338b4952a2ca4fcc206e88c464ff3ce95198ba2476afc44da91c59ad029894f85fa01bdc9bc6018d774a6f2c86068d73c0be8d859df968d42ac36a749fa82429c0cb9f08438fe2f6efe4122229b35a5c1cff5111f0668866f1220fb4a0f76c57b2fed7e9e6663d27e3e445c9c37ef0b0af29584e17596010f2fb643adddb025b0b7dcbabc9ec91a3ef8eff547fbbf1992c8fb77b61c133125bbb94a7a434c491a61d9ba41f3f854141a13f6c68e64fad952e83b04f714dfeec262a0d243f03ec8a0683de5610c03265673a5789e6c15e317a325a1b3bd332389f4e9f72d909b1325b2ec406d15c21b764ce16dde22dc93a50187c2b0aabe171d8fd5098dc5ee710df27823c72e54e87b5ea9380b7ffe7b817edbfc9a9f4f5dd6b6a3fab07e93d27a26e6055b555c7e0c6df282f643a07f33a5579811976ff0def3ebdb71dd10e64d50a4450631fe10ebf061e45b5216e23b93a76ab79d33b42bc1811b18881b96a350d458cb69468373a12e8fd1ed7dee0a017d17940ef514da791576b82057bd7c2d7acc84d21bd132c4129cb2842f81f8cc82674a7742b1fca34b091546c335739f55b8beab99b0a9a0058acbf244f822c5d3f0815beb4727b4de5ad544122a3ead60cf32359eb1016ae14820e783f7c7b7950e31e13b1455deb573bce264332587b440cc3f457056d57a4483ea59153707457df48c961ebbc404a401fc444b174b860de0d976263654e3edeceb51100e0a2cfd0872059439805beb5acc84733f60f53acadfa9ae52716b865b28e07769abdb767f78c37fe6a1f5801a814d418991860df84eff4b3abc31a4d4628b8da7892c99a6d3be96649db9d6ed3581ee20d7b063b9c19560f0b00bc7efd92a1317a2d9913f64d04d628c880be787a302369074044cc938aa9096f25e857fdfc7b68d2555382da53f0bdcf44ef04e219d11af50b835ed517778fbd5d1f9c9cc6b1d46ab899fef805bc5abad4b0ee760e1de93303f24460721e9fc20dc54c0fe71eeb360dae328c765a1d4164eda4b890964356639afe12f64b0bc905aa77fb551dcd9cfed3d1d4685bae743f0fc071c28a4eb3546497f9ed1e722887f77f5ff7670ff9b54a8a7be672c686d15cbffb103e4b2fcb5608eced21ba8ce0df1ed4c7c0872bf25e76742d2dbc1fcc6a4c451df8f6d3d0b1cf7025cd251d53366ffd7232a7ccc10522e8bee28e4d5979316fb2fe154e3ba0db5839b16426b0900b624bbabcef05ec189a821d435f67e9aa8eeb82e34abe0f0456b3b98f20acf9006ccd4ef628de9747c284a9eb746874d91c48d6dbf4342b323cc5e9bb18e347967661230eb232d4922dada7bdbe53d7804bd1fe199389f39c6ccb031dca74c6af81c9b2c51ffac3d5380f9174f9798a06d5ae80354b4d0d9b99b1abc1d1274621db57047dfc50cd55cf6bb70b91925320502d8c6d5565e525305368cf57c7015fff2916854707256e58989d82a907a1385e0cce41fc06a5b10769da3833923095ef89d678c0bde488c3fe2a5fc84fd2ee4f76a94173d599c91fa43b9933f7b12a7b96fd9a33c737b300c3a8f2f591568b01c1be4e3dfe9fb28f7a0f0649f04fdb5aa22eefb8f39dc29c9f2c1166583bc0e0626d98d49979e0921ab5a7eaf0b84e7c6486e24d150431f5ebad19574b7dbcf141b5f899f060989191186c1a99494fce69aa18ad8242621f8637e60ad4371a077848ef69dfb3db15be9cc1e879ee4a904f2e5da04ebafdea731b62e5f4e7a92f54ad998d3c11fe113aeb4158e04775f2cc8446b5c3485d8b5b9a953d96a2df22a50508cc3ad106f60a88d902465351ff46ceceabef51ad508bbe38248f646b08dbc458e0daa3861c69769aec4d02a7c4895c03f8684cfa13c41be9edc9c496c6174818ed7f775876a70d392c9d93607bec8d8c4a3c1d7cbe9d6fd86d729e0bf69698ced43344ac4d896a8b344a0a66a833ce42ad75c0d5ebba0c57085bb33909e3e308e56f0f97e4247b223bf929c67835b0205c2614d0096c5123101f1da0669b258678d1f132d621023eb4b9240f8d466c6daf7b3ce0feea7d7ea347e67dc063e88327f53f3e5ac745d7829c4a467f04bf0b1d8caf32009598ab4e219b75a6ab60238b0f3755fb7f3b43bb37ddec6eb031155b1cb2b7e4a3cbb31fbcaf44ecaca91a4a69ef94c8f009fa548afafbca86f1a1cb92dc148fcb2e77c3d161d521134484126faebbc42d94b3d77a585934d382492d78a62f93d9ccdca42751f40c1085597b14297fa148a2f6d5ee68f6d76507d1adaaea52fba383c0370501467154b6dffc5aec3d0f62bea50d39bb44008803f9b3c8b983069abe3dfbb65621d30c12b73272765683933a662378aa18e6ddb715f9e6318706a338ed5a27e1b3ce33d34c522398a69f5cd7ea08e872e5d190a371b146bd25c6f32ed70d407f71d1691bc22f9ab772554cf73316e207de3e452dd02f93b5f25028c887d47e2b1d57aacd5de186601d9226fd6527099693dc6307ee8bfc10e36af285d6824cf7c7329fe557c9e886dbb5f017a9467b80c00080000be7c29381835eedc687fca654aa04724f6023dd7727b6b90f3fb6e7b085c5e9489ad287d5a279dae6161755c2ab556ab2c7f07c0c7d03df313a830ade6445e2a0896ff34cd0a5637679942111a515770c08f0eaeeef4a5debe313b72109dd2f2f0e769f4d61f40a5a3a45153363233bfe2da30ec232f07b191e59605b666c217f8be24ba7b94d69a77b28ab88c29d4d633b5be02bd86a18248a1b2840889c411ba8d46a4e2c50e6c24595fecb7f1694785183803b3a2d302e92d9fd2e51ed8e90def76c0a121317e94317a05440f73ff522414db59b792261577c93b83b4e058fa6bd814ac2e3bb7ad927c85935d22e1ebd2f7d32d0fb41312c9cc7192857bb2f9d491f96ffcc96f82689a54a86c97433c9b204baca437d4b1db291630246d5dd336c3c73a7b6f568f4b8ce03eacf5b99cce30aa158a012f258b8b2cc0ff12451c3f83c5e2c6be6d40a80082e3f5bf666b48feb27c7ed4dffb45aeec75458f912334aa3fa11ad77120d0066324e6a59f9f2b11d1316b4ffe15dc3821b5ce79a9d3f8a24c7c641796ef10e462f1e2b913b288645639fdec40c574c2bbcf282265ca1333ea95882c3b455420cd1683f51df57158556e3e857bbc24490d73ebe08592aca53826f075f7657e98ff49460c9749b1ec9bfbc57a004b785402094fc582b44c1ad1759c7b875a90df4440daeb1763a496370ba54fd1b3ee4e9ecf7f3b52c6610108ce0b8702d04c2d0924f72122c5951523990b405c433eb6043acdf60848d8f340baf61092053b197caeaf6faa74dae69b72727dd6b920365ccf328f6e307841d69b95cbdc5fa768c8ff799a1c388aefe7062a20c2758198b1a94e514e19341998799218886119edf9c1c4f0fdcf4c9963ac75dc32951a4e06d463ce88b96aeda89ac893f9fc9a18ca6e6053bfd84967ac249e428b9e38e6ee221359cfe1ef86520e0f67b17e863c3e39c20af9577580f1439b01b7cbc81a2efefba92b77a132bba7a3490d9af3e140f6b64e52d04edfd62943ec893dd0bf56678815da31b3a237e9e90825a405c204cdde193987baaa1d7097ee6f26c71e86a927fe816fc84f4b69b06d26e5f5540c582ea06a54118f0cebcdd04d444ffe0f055b4e22a759d22bb1b01b850ccb58362e7ed609f178f50790b81bd67abd2032b9ca2f7cc74a6b1e4af46b738b8a99a9ffcbef81d3e5bd27a5ac121ad5322b0fe13e77c7a0e23b0deabcd331b433f356c447590073f471ea049fc31730dd76154decd0ff2ce71f397eb484660ecacae46b728d699766c36a1e1a741785f4ee3aaa4c8b7891a6c965b9c35720c63a955affefc130d9864c6270bda2f9064cbaa8f247fcb67552a52dcef039d050aed478ed1ecc54699fd5bbad3e75de83f1071fc154b71d60c28ba1c4ec88f355afd64a9047fadcced2467e73fbf2893537f8e717f6ff6ff8a896716d0ffae4ab55ceca8bf1d7bfbf1673dbbc6951c6d21ce5ccd52ffc2a61048bde4c9302fde3ab5716308f24aceec1721cf66a8d2e2e0e6b2f1f8ffd4d8dd7c19ea873c47bf3b315e88e267530d2d3dacdbd77f1fd388c6b31c4c51c851e3d4f909786d4034d0c9b01d0620703c4f5ce70a25202cd545243677c6ffe6847248972a8137ccdc05106a3722ff888bf487e2984ee4e940598fa39321296fc3c62ff8f11551c0e3cfb1a0e9efb59eee39cc9e165bbf26c4980915a60b7c6324c430bac74acf05f705f190c1994e9a9d8121e7e5436777f683dae9b878a8fe5ceb9a722e47a84acd3be10b400462cb6b485cb99d95f21507ad06099013506cdbeed4fe37f638da8df385975c4c7c3c0284b3c39ec495747d7e875d38d92bebc49d7bd6ed71bf58cd343d88b33a653cdd745eac56bb29e28e4f9647abf867701f61396b30fd9fb248d02d523d923d45daecdfa7c346dbf88253eac6781a454bed8b1ff8aa19a6aa38a754f3ab36c6d114cb14a231ef43ca8a684c79f9af9a851cac13b2d3d0520483fad42c3d6858381d77f92cdb750c0f97a97e8a15ed6d67d0ae9ba20361454b5c59d0eea49ba0879b2982abdbb51d22b6275392622a17db69e57058ec7e0e32c518a5cd68e75d03706bc6f270cf7091af99254732206e4402e5f18c747dd56d5c65f225526692306bfb3695d5cf629e7c86da01667a00000a29235d68665347102272690e6e65c48997d49d96162aaab107bd02139add5e196eccf375420514c07aeda5c312108f2e69e1f3a3953233ada2231b1895f66bf8aba6d68b278c1d62bdf86948983fc408d3e2b6c15fdf1585003ad2f2d8e50e8f76b21294205373e24059a260c92b4dfa51493ba926934e1df7c0fa12b7187bad486fe6f79a46c83c84b937cdb13015dcc3b7b58f3e02f5ace21572f18b1ff01c2c5dbe5a7fe3e665fea7ecfb3ec68f8349a10711065e699f1d124fedc2b5ba9ca23640ef062eb9088539e40bc2a281ca0ea82c25411671de5843e7bc10d6e07ac926ef7598e45f49a9be79f78409382a1ac9c65a8443eb0a480b9d1a4e87f2c6508b86f4c124e22b1510b3432042f5fd8ebae91f196af574c9b67dc202cf26e241c95b5f9c8e9a08ad061c2698a4e419298618719dc1bfdb99575c95006cce76ad9abf9e18b604d83ac142738d220cfd8640f57e73e20ae757438b7b1a1fb9779bb948ff3df6a52cdfc43d3dc56515cb39e9d259c1fde087a1d6ee5c70a918154f3b05e5e0c4a05117ebb4d3fdf5b3a742ba1b7cb42e609ef4fb807aa32a2f64a54ae737999cbdd3d279120321e12c793afbccb4256b58ff46048172760ecc2cd396845cab6b6698c351a685e3a98b6a6bb9b20b954efbd97626a2e4caf23b66a51f0250978dcc49fcad2de707054a60ba1b88eafc903dcb466fbe352e70ff5a886cfe49cebf1cbf0dba51b1cdd512a58bc92fe39162249c16f652e16b18fe8dc9e9c46b308e130cdab77e38731b1c73d39770339af61fc4e70902b5237c5683896136c04a36f8748684d93ffa21283c58f01bffb09eeeedc9dbbe4975a5c6242f7495f618f94dd807e47763d9877e5ba717a7d3ab3f2ca85bd9450660834fbede368d9384c4bc013c2494d7dd37bead7ad708ccd87a64d73c559e1f95bf701e96ad9e8cf23cd44cde345881ac5a44d8a8a96a9753b351134a1f42a679f8a84c123cf48242b857d76cdac0e97d5ec7cfba1144c58ea3086981bb42b5391a169e48ebe318a48e636f6f1f6ff98731e435f047cd5b224691bfa5d429d6d967900935c65202190d5c37d3615ab0d01adc96d374513aec311f2d1f2531da1b1766aba5b26d6186883e8d26c0f140392d7e8e21105223f25fb4c148925e1c0f9717d476f66c74b8db05db7b4e01ce12f0fefc5ca7e6647ebec5348710e68d11dc1a9b63f62d88440a280ea75401dd3e60d5ac8f7445e9bd7838299c5442a47d197f108a4c022a0b2041d8d91eaf49b52016e195ac8d8acc254e398519cfda75b06b6acf9d603ac038ccfc0f43e1756b7afb8bb8f3c52b43c564b38258ddf1d5c6f814b040c31164d25b22b9cb309db7f3294a4736cbc278320c78bcb56af45171ecb395caa6971a53a8a6a20aefa6254c9b65f0178c9fbde6549a1aafbdcafbde6fa87e48f1bdb91cc2a492e161c152e08fd9e8b2f30b77d31a3d203261e708522682135a3548593e1278effafeecbbd5a442e5f594c7e33d8e5a7a6b3e85a50534ee35383c00493d36d798cba63c54f9401dd9d23bcdd880a438a8752112f419f7c11481856cd997c7ce143ea29802b4a158ea8a336ef6e7305efd5a6905d36d800865190c7d2aafadb373aebf2c530b16ba4d6083d6bf038e8d05125e147e1b7166f54b75dae002efc5b663ec470fd10a9a62c409ea61dc0d4f739bc828441d1808922904091d9b46e0c8cc24984fd906af9cabfcfb3e0b79bb752a5632571d48130c24d12b809c328735277c775691703946963a7209624b6478bde5a19dc9e6ee47db82a31602df9e730a319031707681a3493d8eeeeb5a35f47e2e59b3d504e34bffd358cac5301c23a87f8a71119f6480cd87cdea12b38e936d72fd595d200790baae372f2bb15d5f6bee8c25de1a6f45d92ee66270ea994081dbf72827d1722891c6dfc23fd8f9bcfab785292568124d009b734c7616f695208b63de4dc8e462a22de30903068093ceea5f3e58503bfe8c901b87e11047f7cc2b236cd58006aadf2ad5ee8be195d8661a981da8262276defd7cf952881109ac75694b62dc72a130867fee9e57bfd01a10f7cb36b005f29e8a5d7a978256ddcf8810c74b612a067ee560197ca004e89a966dc80fb6067d018003a9580e67c00280d001000000 (12 * (x % 4099))) 4095

private def lowOne (x : Nat) : Nat := Nat.xor x (Nat.land x (x-1))

def topBit (log x lo : Nat) : Nat :=
  lo + (if log == 8 then loneVariable (lowOne x) else loneSlot (lowOne x))

/-- A literal occurrence maps a variable to the sets of clauses with each sign. -/
structure Index where
  occurrences : Nat → Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

structure Open where
  live : Nat
  widths : Counts

def Open.assign (s : Open) (occ : Clause) (v : Bool) : Open :=
  let live := without s.live (if v then occ.1 else occ.2)
  let mask := Nat.land live (if v then occ.2 else occ.1)
  ⟨live, s.widths.dec mask⟩

def assignMask (ix : Index) (v : Bool) : Nat → Nat → Open → Open
  | 0, _, s => s
  | fuel + 1, m, s =>
    match Nat.beq m 0 with
    | true => s
    | false =>
      let i := topBit ix.variableLog m 0
      let next := Nat.xor m (Nat.shiftLeft 1 i)
      assignMask ix v fuel next (s.assign (ix.occurrences i) v)

def Open.select (s : Open) : Nat :=
  let candidate := without s.live s.widths.moreThanOne
  let conflict := without candidate s.widths.b0
  match Nat.beq conflict 0 with
  | true => candidate
  | false => conflict

def close (ix : Index) (clauseAt : Nat → Option Clause) : Nat → Clause → Open → Bool
  | 0, _, _ => false
  | fuel + 1, known, s =>
    let mask := s.select
    match Nat.beq mask 0 with
    | true => false
    | false =>
      let i := topBit ix.slotLog mask 0
      match clauseAt i with
      | none => false
      | some c =>
        match step known c with
        | none => true
        | some next =>
          match Nat.beq known.1 next.1, Nat.beq known.2 next.2 with
          | true, true => false
          | true, false =>
            let v := topBit ix.variableLog (Nat.xor known.2 next.2) 0
            close ix clauseAt fuel next (s.assign (ix.occurrences v) false)
          | false, _ =>
            let v := topBit ix.variableLog (Nat.xor known.1 next.1) 0
            close ix clauseAt fuel next (s.assign (ix.occurrences v) true)

private theorem close_sound (ix : Index) (clauseAt : Nat → Option Clause)
    (a : Nat → Bool) (hc : ∀ i c, clauseAt i = some c → Sat a c) :
    ∀ fuel known s, Extends a known → close ix clauseAt fuel known s = true → False := by
  intro fuel
  induction fuel with
  | zero => intro known s he h; cases h
  | succ fuel ih =>
    intro known s he h
    unfold close at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c hget
        have hstep := step_sound he (hc _ _ hget)
        split at h
        · rename_i hs
          rw [hs] at hstep
          exact hstep
        · rename_i next hs
          rw [hs] at hstep
          split at h
          · cases h
          · exact ih _ _ hstep h
          · exact ih _ _ hstep h

def check (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause) : Bool :=
  let initial : Open := ⟨ix.live, ix.widths⟩
  let s := assignMask ix true fuel c.2 initial
  let s := assignMask ix false fuel c.1 s
  close ix clauseAt fuel (c.2, c.1) s

theorem check_sound (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause)
    (a : Nat → Bool) (hc : ∀ i d, clauseAt i = some d → Sat a d)
    (h : check ix clauseAt fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro hn
  exact close_sound ix clauseAt a hc fuel _ _ (extends_negated hn) h

inductive Tree (α : Type) where
  | leaf (value : α)
  | node (left right : Tree α)

def Tree.fill {α : Type} (zero : α) : Nat → Tree α
  | 0 => .leaf zero
  | depth + 1 => let sub := Tree.fill zero depth; .node sub sub

def Tree.get {α : Type} : Tree α → Nat → α
  | .leaf value, _ => value
  | .node left right, key =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => left.get (Nat.shiftRight key 1)
    | false => right.get (Nat.shiftRight key 1)

def Tree.modify {α : Type} : Tree α → Nat → (α → α) → Tree α
  | .leaf value, _, f => .leaf (f value)
  | .node left right, key, f =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .node (left.modify (Nat.shiftRight key 1) f) right
    | false => .node left (right.modify (Nat.shiftRight key 1) f)

def Counts.put (c : Counts) (slot width : Nat) : Counts :=
  let set (plane bit : Nat) :=
    match Nat.beq (Nat.land width bit) 0 with
    | true => without plane slot
    | false => Nat.lor plane slot
  ⟨set c.b0 1, set c.b1 2, set c.b2 4, set c.b3 8, set c.b4 16, set c.b5 32⟩

structure Data where
  occurrenceTree : Tree Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

def Data.empty (variableLog slotLog : Nat) : Data :=
  ⟨Tree.fill (0, 0) variableLog, 0, ⟨0, 0, 0, 0, 0, 0⟩, variableLog, slotLog⟩

def Data.view (d : Data) : Index :=
  ⟨d.occurrenceTree.get, d.live, d.widths, d.variableLog, d.slotLog⟩

def toggleOccurrences (variableLog slot : Nat) (sign : Bool) :
    Nat → Nat → Tree Clause → Tree Clause
  | 0, _, tree => tree
  | fuel + 1, m, tree =>
    match Nat.beq m 0 with
    | true => tree
    | false =>
      let v := topBit variableLog m 0
      let remaining := Nat.xor m (Nat.shiftLeft 1 v)
      let next := tree.modify v (fun (p, n) =>
        if sign then (p, Nat.xor n slot) else (Nat.xor p slot, n))
      toggleOccurrences variableLog slot sign fuel remaining next

def popCount : Nat → Nat → Nat → Nat
  | 0, _, count => count
  | fuel + 1, m, count =>
    match Nat.beq m 0 with
    | true => count
    | false => popCount fuel (Nat.land m (m - 1)) (count + 1)

def Data.put (d : Data) (i : Nat) (old new : Clause) : Data :=
  let slot := Nat.shiftLeft 1 i
  let old := match Nat.beq (Nat.land d.live slot) 0 with
    | true => (0, 0)
    | false => old
  let tree := toggleOccurrences d.variableLog slot false 128 (Nat.xor old.1 new.1) d.occurrenceTree
  let tree := toggleOccurrences d.variableLog slot true 128 (Nat.xor old.2 new.2) tree
  let width := popCount 64 (Nat.lor new.1 new.2) 0
  ⟨tree, Nat.lor d.live slot, d.widths.put slot width, d.variableLog, d.slotLog⟩

def test (get : Nat → Clause) (d : Data) (c : Clause) : Bool :=
  check d.view (some ∘ get) (Nat.shiftLeft 1 d.variableLog) c

theorem test_sound (get : Nat → Clause) (d : Data) (c : Clause) (a : Nat → Bool)
    (hall : ∀ i, Sat a (get i)) (h : test get d c = true) : Sat a c := by
  refine check_sound d.view (some ∘ get) _ c a ?_ h
  intro i e he
  cases he
  exact hall i

end OMA.R45Rup.Indexed



namespace OMA.R45Chronology

open R45Rup
open R45 (BTree)

def defaultClause : Clause := (1, 1)

private theorem default_sat (a : Nat → Bool) : Sat a defaultClause := by
  use 0
  cases h : a 0 <;> simp [defaultClause]

def Store := BTree Clause

def Valid (a : Nat → Bool) (t : Store) : Prop := t.All (Sat a)

private theorem all_default (a : Nat → Bool) :
    ∀ depth, Valid a (BTree.mkD defaultClause depth)
  | 0 => default_sat a
  | depth + 1 => ⟨all_default a depth, all_default a depth⟩

private theorem get_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i, Sat a (t.get i)
  | .leaf _, h, _ => h
  | .node l r, ⟨hl,hr⟩, i => by
    unfold BTree.get
    cases Nat.beq (Nat.land i 1) 0
    · exact get_valid r hr _
    · exact get_valid l hl _

private theorem put_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i c, Sat a c → Valid a (t.set i c)
  | .leaf _, _, _, _, h => h
  | .node l r, ⟨hl,hr⟩, i, c, h => by
    unfold BTree.set
    cases Nat.beq (Nat.land i 1) 0
    · exact ⟨hl,put_valid r hr _ c h⟩
    · exact ⟨put_valid l hl _ c h,hr⟩

structure Oracle (σ : Type) where
  empty : σ
  put : σ → Nat → Clause → Clause → σ
  test : (Nat → Clause) → σ → Clause → Bool
  sound : ∀ (get : Nat → Clause) (data : σ) (c : Clause) (a : Nat → Bool),
    (∀ id, Sat a (get id)) → test get data c = true → Sat a c

structure State (σ : Type) where
  store : Store
  index : σ

def add (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) : State σ :=
  ⟨s.store.set i c, o.put s.index i (s.store.get i) c⟩

private theorem add_valid (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) (a : Nat → Bool)
    (hs : Valid a s.store) (hc : Sat a c) : Valid a (add o s i c).store :=
  put_valid _ hs _ _ hc


def loadFiltered (o : Oracle σ) : Nat → List Clause → Nat → State σ → State σ
  | _, [], _, s => s
  | keep, c :: cs, slot, s =>
    if Nat.beq (Nat.land keep 1) 1 then
      loadFiltered o (Nat.shiftRight keep 1) cs (slot + 1) (add o s slot c)
    else
      loadFiltered o (Nat.shiftRight keep 1) cs slot s

theorem loadFiltered_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ (keep : Nat) (cs : List Clause) (slot : Nat) (s : State σ), (∀ c ∈ cs, Sat a c) →
      Valid a s.store → Valid a (loadFiltered o keep cs slot s).store
  | _, [], _, _, _, h => h
  | keep, c :: cs, slot, s, hcs, hs => by
    unfold loadFiltered
    split
    · exact loadFiltered_valid o a (Nat.shiftRight keep 1) cs (slot + 1) (add o s slot c)
        (fun d hd => hcs d (List.mem_cons_of_mem c hd))
        (add_valid o s slot c a hs (hcs c List.mem_cons_self))
    · exact loadFiltered_valid o a (Nat.shiftRight keep 1) cs slot s
        (fun d hd => hcs d (List.mem_cons_of_mem c hd)) hs

def load (o : Oracle σ) : List Clause → Nat → State σ → State σ
  | [], _, s => s
  | c :: cs, i, s => load o cs (i+1) (add o s i c)

private theorem load_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ (cs : List Clause) (i : Nat) (s : State σ), (∀ c ∈ cs, Sat a c) →
      Valid a s.store → Valid a (load o cs i s).store
  | [], _, _, _, h => h
  | c :: cs, i, s, hcs, hs =>
    load_valid o a cs (i+1) (add o s i c) (fun d hd => hcs d (List.mem_cons_of_mem c hd))
      (add_valid o s i c a hs (hcs c List.mem_cons_self))

def replay (o : Oracle σ) : List (Nat × Clause) → State σ → Bool
  | [], _ => false
  | (i,c) :: rest, s =>
    if o.test s.store.get s.index c then
      if c == (0,0) then true else replay o rest (add o s i c)
    else false

private theorem replay_sound (o : Oracle σ) (a : Nat → Bool) :
    ∀ cs (s : State σ), Valid a s.store → replay o cs s = true → False
  | [], _, _, h => by cases h
  | (i,c) :: rest, s, hs, h => by
    simp only [replay] at h
    split at h
    next hk =>
      have hc := o.sound s.store.get s.index c a (get_valid _ hs) hk
      split at h
      next he => exact empty_unsat a ((beq_iff_eq.mp he) ▸ hc)
      next => exact replay_sound o a rest (add o s i c) (add_valid o s i c a hs hc) h
    next => cases h

def run (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause)) : Bool :=
  replay o xs (load o seeds 0 ⟨BTree.mkD defaultClause depth, o.empty⟩)

theorem run_sound (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause))
    (hr : run o depth seeds xs = true) (a : Nat → Bool) (h : ∀ c ∈ seeds, Sat a c) : False :=
  replay_sound o a xs _ (load_valid o a seeds 0 _ h (all_default a depth)) hr

end OMA.R45Chronology



namespace OMA.R45Chronology

private def unary : Nat → Nat → Nat → Nat × Nat
  | 0, _, acc => (acc, 0)
  | fuel + 1, value, acc =>
    if Nat.beq (Nat.land value 1) 0 then unary fuel (Nat.shiftRight value 1) (acc+1)
    else (acc, Nat.shiftRight value 1)

private def decodeLits : Nat → Nat → Nat → R45Rup.Clause → R45Rup.Clause
  | 0, _, _, c => c
  | fuel + 1, w, prev, c =>
    if Nat.beq w 0 then c else
    let (q, rest) := unary 220 (Nat.shiftRight w 3) 0
    let lit := prev + q*8 + Nat.land w 7
    let mask := Nat.shiftLeft 1 (Nat.shiftRight (lit-1) 1)
    let c' := if Nat.beq (Nat.land lit 1) 1 then (Nat.lor c.1 mask, c.2)
              else (c.1, Nat.lor c.2 mask)
    decodeLits fuel rest lit c'

def decode (w : Nat) : Nat × R45Rup.Clause :=
  (Nat.land w 4095, decodeLits 64 (Nat.shiftRight w 12) 0 (0,0))

end OMA.R45Chronology



namespace OMA.R45Chronology

def seedStore : List R45Rup.Clause → Nat → Store → Store
  | [], _, t => t
  | c :: cs, i, t => seedStore cs (i+1) (t.set i c)

theorem seedValid (a : Nat → Bool) :
    ∀ (cs : List R45Rup.Clause) (i : Nat) (t : Store),
    (∀ c ∈ cs, R45Rup.Sat a c) → Valid a t → Valid a (seedStore cs i t)
  | [], _, _, _, h => h
  | c :: cs, i, t, hc, ht => seedValid a cs (i+1) _
      (fun d hd => hc d (List.mem_cons_of_mem c hd)) (put_valid t ht i c (hc c List.mem_cons_self))

def initialStore (depth : Nat) (seeds : List R45Rup.Clause) : Store :=
  seedStore seeds 0 (R45.BTree.mkD defaultClause depth)

theorem initialStoreValid (a : Nat → Bool) (depth : Nat) (cs : List R45Rup.Clause)
    (h : ∀ c ∈ cs, R45Rup.Sat a c) : Valid a (initialStore depth cs) :=
  seedValid a cs 0 _ h (all_default a depth)

def fromIndex (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) : Bool :=
  replay o xs ⟨initialStore depth cs,ix⟩

theorem fromIndex_sound (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) (h : fromIndex o depth ix cs xs = true)
    (a : Nat → Bool) (hs : ∀ c ∈ cs, R45Rup.Sat a c) : False :=
  replay_sound o a xs _ (initialStoreValid a depth cs hs) h

private def bitmap : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if Nat.beq w 0 then acc else
    bitmap fuel (Nat.shiftRight w 12) (Nat.lor acc (Nat.shiftLeft 1 ((Nat.land w 4095)-1)))

def seedBits (w : Nat) : Nat := bitmap 256 w 0

end OMA.R45Chronology


namespace OMA.R45Chronology

def advance (o : Oracle σ) : List Nat → State σ → State σ
  | [], s => s
  | w :: ws, s =>
    let (i,c) := decode w
    advance o ws (add o s i c)

def checkPacket (o : Oracle σ) : List Nat → State σ → Bool
  | [], _ => true
  | w :: ws, s =>
    let (i,c) := decode w
    if o.test s.store.get s.index c then checkPacket o ws (add o s i c) else false

theorem packet_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ ws (s : State σ), Valid a s.store → checkPacket o ws s = true →
      Valid a (advance o ws s).store
  | [], _, hs, _ => hs
  | w :: ws, s, hs, h => by
    simp only [checkPacket] at h
    split at h
    next hc =>
      exact packet_valid o a ws _ (add_valid o _ _ _ a hs
        (o.sound s.store.get s.index (decode w).2 a (get_valid s.store hs) hc)) h
    next => cases h

theorem finalPacket (o : Oracle σ) (a : Nat → Bool) (s : State σ) (ws : List Nat)
    (hs : Valid a s.store) (h : replay o (ws.map decode) s = true) : False :=
  replay_sound o a _ s hs h

end OMA.R45Chronology

namespace RamseyCubeCopy

open OMA.R45Chronology

private def oracle : Oracle OMA.R45Rup.Indexed.Data where
  empty := OMA.R45Rup.Indexed.Data.empty 10 12
  put := OMA.R45Rup.Indexed.Data.put
  test := OMA.R45Rup.Indexed.test
  sound := OMA.R45Rup.Indexed.test_sound


private abbrev Snap := State OMA.R45Rup.Indexed.Data

private def keepMask : Nat := 0x300000000000000000000000000000000b8a20000000000000000000000000000000000000000000000000000000000000000000000000000000a000a00000000000000000000000000000000189200001aa218920000a8a20000000018a2000000000000000000000000000000000000000a000a000a000a00000000a91a00000352005202520040000202a202a200001af21af200721af21bf21af202a2000000000200000002a2000002a202000000bbfb1afb1bfabaf21bea1bfa1ae219530040030003b2000000000000000000001af21bf21af21af21ae20af202000077000000001ba21bb2000000001ae21965bbfbbbfbbbfabbfa1bfa1bfa007a4feffffc0003410020400ff073411012047f4f8cf5400c71fff0017df00886150000ffffe7fffff00dffffff77efbf0000fffffef7fffff00fff79fcffff0000000002057cfdff0010c333919fffa4904908819dffb278e93ffff7cffebfffbf6f9febfffffffffff000ffffffffffffffffffffff000dffffffffff000fffffffffffffffffffffffff000522fffffffffff000ffffffff000000fffffffffff04057dfddebe7bef0017dffff9e79ff80775ffffbfffff9f63e0666d7de798063e0662f69e7f806fe46f6ff9e79b7f87fb2b5a79a000b1bf9031f713e80ffffffffffdff7efffffffef9fe07eefec7efbf9e7980bda8eedaf9e7980ffacfffbf9e79ffffeceefef9679fffdcf05f9f9080000a3ef2e785c007ff7fffff7ffffe5fffbff6efbffffffffffffffff798d7ffbbffe37ffffffffffffffe4ff7bc70e95ff

private def start : Snap := loadFiltered oracle keepMask (baseF ++ cube3) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x80000002733, 0x80000000007734, 0x100000000001734, 0x800000000000007e83ce580a735, 0x115e018082863, 0x2f6a818082864, 0x5e09808082865, 0x27d28580861866,
0x5a2808082867, 0xe83c1a2a868, 0xe83c045ab869, 0x80808000386a, 0x55c32aa8000386b, 0x10000000000000000b51aa0b86c, 0x10000180808000586d, 0x10000000000000000f016ab86e,
0x84600b5d50000513c, 0x22b574afd000686f, 0x107a8d516a08006870, 0x203a8d516a90000871, 0x2a0d0410554e48004872, 0x1043010782873, 0x12432a80005874, 0x4002daa796a8004875,
0x56743b28005876, 0x10403010782877, 0x4a73ec890782878, 0x967ce5038082879, 0x742ece83d000087a, 0x9af6a8000387b, 0xa82d5056a0800687c, 0x4054ab556575556d000087d,
0x20f011e2a800487e, 0x805955032aa0000387f, 0x8e0051555608006880, 0x81aa455486a90000881, 0x200000000078002882, 0x457b405c05ba883, 0x8e5b0c5800ba884, 0x1370c5800ba885,
0xac77b5c5800ba886, 0xb8993aaabda004887, 0x4482b9d4653ebc3a805888, 0x6cd6a08003889, 0xbb5ee7d7800288a, 0x9399, 0x215dc33c8002719, 0x4194ab67dd5541c80581726,
0x1b39fdc33c800278f, 0x139fdc33c80027c4, 0x2019e400e77ce, 0x20219e52006888, 0xb477219e4580588b, 0x6cfb97a9e4580588c, 0x15a557575532f0833b848188d, 0xd9f7219e4580588d,
0x9f7219e4580588b, 0xebd7219e4580588d, 0xaa9a5c32b2537682e78fe188e, 0x9a00fdaba634a9e92ea00588f, 0x6c01da9ad74c695f92f7ddc0b6a188f, 0x101b6a6755d31a567dcc305c0be188f, 0xbd72194e4580588e, 0x1b537fb6a8c0f5bb80288f,
0xbd7219e45805887, 0x113219e45805887, 0xbc9dad376f837023cb88b, 0x16c88d, 0x24c88d, 0x20e88d, 0x22e88d, 0x29088d,
0x2d088d, 0x2a288d, 0x32288d, 0x32488d, 0x2080288d, 0x2680288d, 0x1d00488d, 0x4500488d,
0x4200088d, 0x8200088d, 0x5a00288d, 0x7400088d, 0x5400688d, 0x540006c88d, 0x640004e88d, 0xe80005088e,
0x2080002288e, 0x114001a488f, 0x1240012688f, 0x2680014088f, 0x5400006c88f, 0x6400004e88f, 0xe800005088f, 0x20800002288f,
0x1140001a488f, 0x12400012688f, 0x26800014088f, 0xa800802890, 0x10801004890, 0x14812000890, 0x21434006890, 0x44848000890,
0x1080001004890, 0x1480012000890, 0x168000a002890, 0x2480024000890, 0x2140034006890, 0x4480048000890, 0x10800001004890, 0x14800012000890,
0x21400034006890, 0x44800048000890, 0xc8099080001890, 0x248249080001890, 0xc8099280001890, 0x248249280001890, 0xa80d5480001890, 0x148129480001890,
0x1680ad680001890, 0x2a0354080001890, 0x3a0174080001890, 0x2a0354280001890, 0xc80099080001890, 0x2480249080001890, 0x268014d080001890, 0xc80099280001890,
0xa800d5480001890, 0x1480129480001890, 0x16800ad680001890, 0x2a00354080001890, 0x3a00174080001890, 0xc8990800001890, 0x24a490800001890, 0x2694d0800001890,
0xc8992800001890, 0x410412800001890, 0x24a492800001890, 0xa8d54800001890, 0x149294800001890, 0x168ad6800001890, 0x3a1740800001890, 0x2a3542800001890,
0xc80990800001890, 0x2482490800001890, 0x26814d0800001890, 0xc80992800001890, 0x4100412800001890, 0x2482492800001890, 0xa80d54800001890, 0x1481294800001890,
0x1680ad6800001890, 0x2a03540800001890, 0x3a01740800001890, 0x2a03542800001890, 0xc8990000001890, 0x24a490000001890, 0x2694d0000001890, 0xc8990000003890,
0x410410000003890, 0x24a490000003890, 0xa8d50000005890, 0x149290000005890, 0x168ad0000007890, 0x3a1740000001890, 0x2a3540000003890, 0x101001080001890,
0x101001280001890, 0x101001480001890, 0x101001680001890, 0x404004480001890, 0x101010800001890, 0x101012800001890, 0x101014800001890, 0x101016800001890,
0x404040800001890, 0x404042800001890, 0x404044800001890, 0x404046800001890, 0x8080001890, 0x400000005c890, 0x8000003801890, 0x800000005e890,
0x200000000b0890, 0x400000000b2890, 0x800000000b4890, 0x1000000000b6890, 0x400000000160890, 0x818000003890, 0x10000808000003890, 0x100000000005c890,
0x2000000003801890, 0x26000000002802890, 0x100000000000b2890, 0x200000000000b4890, 0x800000000058001890, 0x80000000000005e890, 0x20000000000000b0890, 0x40000000000000b2890,
0x80000000000000b4890, 0x100000000000000b6890, 0x40000000000000160890, 0x20000000000000000b4890, 0x20000000000000000582890, 0x260000000000000000682890, 0x40000000000000000584890, 0x80000000000000003801890,
0x980000000000000002802890, 0x80000000000000000586890, 0x200000000000000000b00890, 0x400000000000000000b02890, 0x800000000000000000b04890, 0x1000000000000000000b06890, 0x4000000000000000001600890, 0x20000000000000000000586890,
0x100000000000000000000b02890, 0x4000000000000000000000584890, 0x8000000000000000000058001890, 0x8000000000000000000000586890, 0x20000000000000000000000b00890, 0x40000000000000000000000b02890, 0x80000000000000000000000b04890, 0x100000000000000000000000b06890]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x400000000000000000000001600890, 0x1000000000000000000000000584890, 0x2000000000000000000000058001890, 0x2000000000000000000000000586890, 0x8000000000000000000000000b0081e, 0x20000000000000000000000000b0481e, 0x40000000000000000000000000b0681e, 0x10000000000000000000000000160081e,
0x40000000000000000000005800000481e, 0x980000000000000000000000068000281e, 0x40000000000000000000000b000000281e, 0x80000000000000000000000b000000481e, 0x100000000000000000000000b000000681e, 0x4000000000000000000000016000000081e, 0x4000000000000000000000000005800000481e, 0x4000000000000000000000000000b000000281e,
0x10000000000000000000000000000b000000681e, 0x400000000000000000000000000016000000081e, 0x1000000000000000000000000000005800000481e, 0x800000000000000000000000000000058000000681e, 0x20000000000000000000000000000000b0000000081e, 0x4000000000000000000000000000000000000160000000081e, 0xe83c06c81e, 0x457b405c05d890,
0x8e5b0c5800d890, 0xac77b5c5800d890, 0x22a6ee7daaa1d3729c0c96e3cb890, 0x3a0219e458057c4, 0x20219e458057c4, 0x103eca54d737ea07ea858112c, 0x6c033c800212c, 0x40000000000080112f,
0x26000000000000000000381313, 0x203c293316, 0x1000000000145c67b, 0x955f61695, 0x1b080ea53719, 0xe8032e8378f, 0x10c843ec201887, 0x20000000000000001e1c088a,
0x2a07200488f, 0x44a4000890, 0x2612f001891, 0x125417206892, 0x207860893, 0x108e1acf3ab894, 0x41121801895, 0x2e0000000000000000780b896,
0x49061801897, 0x214802c2c898, 0x400000000180001899, 0x87c3a2b89a, 0x546aca474800489b, 0x4a005dd2a80589c, 0x14a803de00189d, 0x25c940b09200089e,
0x1000080000058189f, 0x2aa1800828a0, 0x24a4ea0000028a1, 0x2a002720000048a2, 0x1f25214a800038a3, 0x14aa8400950078a4, 0xa5557640050078a4, 0x10000000000000000f035d8a5,
0x403d6407d50008a6, 0x5a056407d50008a7, 0x204cae932ba000018a8, 0x295000170048a9, 0x4c00000007818aa, 0xbb6401a195938ab, 0x150ed68018ac, 0x16bc908018ad,
0x76c06e9828ae, 0xb76c3405c8af, 0x9564002eb8b0, 0x10000036ed868018b1, 0x2f4aab8b2, 0xa974141a0b8b3, 0x8000280000000000000000867414042aab8b4, 0x400000000000000000001565674140e3b8b4,
0x20000000000000000000275656741406b8b4, 0xeae941a2838b5, 0x1bd529d828018b4, 0x400000f01080818b6, 0x2dd038018b1, 0x13a6401840bcb8b4, 0x3b61a3c7b8b4, 0x326f4aa8009828b7,
0x1529400d2dc8b8, 0x8000000000000001a94a011ef7c8b9, 0x53eeb20a7842cc8ba, 0x150403d9828bb, 0x5767d2f8bc, 0x4000000000000000cabeeb20a3c3bc8bd, 0x5490108018be, 0x495906307dec3bc8bf,
0x54959053dec3bc8bf, 0x46e559053dec3bc8bf, 0x76c347828ba, 0xed868018bd, 0xe83180818bf, 0x23be8280818c0, 0x100000000000001e67d9dd494242eb8c1, 0x2000000000000000d40046ab8c2,
0x2e77bb3ae039c0fb8c3, 0x3ad5d49418d4cea538c4, 0xa7df428406b8c1, 0x80000133a02e40cbb8c3, 0x400001bb3a02e44bb8c3, 0x1d9d01ba42954eb8c4, 0x3bbb32a0c63c7b8c3, 0x14e81c06b8c3,
0x5202e3052ffa538c5, 0x159dd9d0633edc4bb8c4, 0x2a5d93b0633edc4bb8c4, 0x740a6e63d041dd938c6, 0x367a16247bb8c4, 0x32a02758018c7, 0x55541d2e462543a50b8c8, 0x1d182d3d427650b8c9,
0x54a316d43a2b8ca, 0x57f40e24b2a50b8c8, 0x57f40e24b2a2b8cb, 0x555458a3167521958cc, 0x400000000012aaa68319f6edf31b8cc, 0xe8724606de8cd, 0x40000025478d6ec05cea538ce, 0x57f40e247bb8cb,
0x3ba16247bb8c4, 0x200000dd0efb1974b67555578cf, 0x400001aaaa05b1974b6755552d8d0, 0x3a03d18018d1, 0x151d807f08d2, 0x200000d5905c48cba15b3eafbd8cf, 0x3ba16155a14b8c6, 0x3ba16155a4b8c6,
0x5674aee0c6155ca13ab8c8, 0x3a1fd632a6455978cf, 0xaca96752b1aceb657594b8d0, 0x103ebb2bd2a4ddab8d3, 0x10000000000000006acab5dd2b1ad6ae51ddab8d0, 0x4000000000000001ba1fd632836b5978d3, 0x2000000000000000d5905dd2b1ad6ae51ddab8d0, 0xaa818ec60d92d8d4,
0x7742c2a82b8c6, 0xee87d08d2a7008c8, 0x5674aefb6d1a54e1eaecab8d0, 0x800000000025641770633edda11b8cc, 0x8200eecf8d4, 0xace95dc1bea54e1eeaaaab8d5, 0xa4b94f8018d6, 0x66cb592858d7,
0x159d2bb9dabe0ddc1cab8d0, 0xca9a972af9f6a9774ab8d8, 0xca9a95afa546aea9774ab8d8, 0xa94066c60dded218d9, 0x7742c482b8c4, 0x7742c06b8c4, 0x8af0400c7b8cc, 0x400017badd2c61e4ea58d0,
0x42d6eec86ea5038d5, 0xe81c06b8c1, 0xa4b2a0ab146c8cb, 0xef848018cb, 0x2183c4c8d8, 0x4eb20bbb8fd0fc2dc8d9, 0xec8767028da, 0x5253570568e646c8db,
0x292bbcd9ec7baa3b7f49fbc8dc, 0x292bbcd9ec7a1b9b7b549fbc8dc, 0x177d2bb93630e8edc6c8dc, 0x3e153460b45028dd, 0x200000ddd2bb8cf630e8edc6c8de, 0x200000ddd2bb93630e8edc6c8dc, 0x5ff3a0bb923ae4cd3dc8de, 0x200000ddd2bb936368edc6c8d9,
0x1ddf77725ad1d81c8dc, 0x200000000000000077fee760ad07c8de, 0xe81da038dc, 0x832929d8ef2ebceb218de, 0x1066ffdcec141258df, 0x47e6b5041805658e0, 0x3ba4f9e0d7c8e1, 0x2000000a51f6f6cb3140ec8e2,
0x942caaa8153701cc8e3, 0x2b3a570f6c693146c8e2, 0x15905dd7f6359f4cfa18e3, 0x674aeefef1976665532a18e4, 0x2000000000000000000005e9c2b0ab4786308e5, 0xace95ddfcb633a9f4cfa18e4, 0x3ba57770ec6b146c8e2, 0x40000000000400001bba57726c6b146c8cf,
0x1d038018cf, 0x5fb3af0400d90c8de, 0x3b3aab0400d90c8df, 0x26840f21818e0, 0x26842ca1818e2, 0x2a4840eb0818e3, 0x12807655280bc8e4, 0x12807655283c8e5,
0x19037675e080068e6, 0xc835aaab6a80068e7, 0x940f916138028e8, 0x400352406add08e9, 0x2a07c8b9550058ea, 0x1497ca068eb, 0x2000000000000005a801c08ec, 0x200000000000000007828ed,
0x13a877d78ee, 0x2190061048ef, 0x261d543ac8028f0, 0x4000000000d00000625543ac8028f1, 0x22656a0b8f2, 0x42aa48400d468f3, 0xaaa82a12d5a295468f4, 0x9f4a3f4a68288e,
0x216a823b0018f5, 0x2000000003ac3bbb285a0b8f6, 0x420ac96432ab9a6da628f7, 0x8000000000000048028028f8, 0x2600000005818f9, 0x80ad55280001136, 0x20000000000000000000000000000f0000078184b, 0x800aa945000784c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0x194c94d00038fa, 0xaa8d1cf628fb, 0x400000000000000007a828fc, 0x10060820bc20210008fd, 0xdc80a592858fe, 0x11f3a0005aaec8ff, 0x100c2e95e6850900, 0x13e94001fa50901,
0x2951209821d5554b7484dd213902, 0xefa8406c075802903, 0x250b041d602ff66a0904, 0x98e55024f0905, 0x2e024c3aaaaf86ee030906, 0xa4a0057181296d907, 0x1768d0c1d6103e32bd907, 0x1b0011edd5561f23d90908,
0x360023d813c7e32bd908, 0x3fe54a82f5142c0840b909, 0x3e1a5410c53a8103323d90909, 0x1503c1041390a, 0x10041020404ba50907, 0x1f1a6dc372f482a6b909, 0x1f505823d8101f5f2bd902, 0x3ea0b0408101f5f2bd902,
0x2025823d8101f5f2bd908, 0x41020404ba50902, 0x273e803e803a50904, 0x42aa480d406907, 0x5e3d8101f5f2bd908, 0x4dc50ac807bd909, 0x9541903820090b, 0x1020404ba5090c,
0x200000000000002740004090d, 0x108016a6b90e, 0x20404ba5090f, 0xb8b32b2a283f5f2bd910, 0x200000000000602ad2a282911, 0x17553d5420aca6432a4d912, 0x2303c108410b913, 0x101261d55554e43771c1d0906,
0x8a1b9404ba50906, 0x8a1ac04ba50906, 0x3e305646a652b25910, 0x83ac04ba50906, 0x106aaaa60d795f2bd912, 0x547b960a64262914, 0x9e55a997a944805d4915, 0xbcb2a555b0aaa864080a1d90916,
0x22ad55361555492000917, 0x1509edceacc8000354918, 0x642aaa1059d0a15d9590918, 0x1f0a523e83450919, 0x102b2a040e40491a, 0xacab4a0720ad491b, 0x12cee0e149900491c, 0x44aa89550ea000291d,
0x1509d9dcaaaeccbd5524ea84a0691e, 0x4013c6f2fa50912, 0x42aa50595904a15dd90918, 0x80202f2fa50918, 0x152c39e3f35dd90916, 0x2a009e3f35dd90916, 0x54013c7e6ba5091f, 0xacad0ceb920,
0x9eedc4a9524940921, 0x43524a006dd4922, 0x1d042aa148fad91ba50923, 0x4aa52a40f5657f3000924, 0x2a009e3f7dd90916, 0x54013c7efa50916, 0x12e9555765564eaa73275433a0691e, 0x9ec173875500291f,
0x7d2a995ac8649d5000924, 0x27355539e19dd24ba5091e, 0xa80203efa5091e, 0x11aa16564b90001d4925, 0x974ee5554aaab954932aa129add4926, 0x104c6aaa5555ca86499550cea92dd4925, 0x40000000000000594a024b3c9db926, 0x80000000000000b5b70ab57435417dbb0927,
0x47e03d0c7efa50927, 0x4f7e03d0c7efa50925, 0x19b000192d928, 0x3eba0400f450929, 0x44c945928725000092a, 0x3e03d0c7efa50925, 0x4a5dd28000f40926, 0x419d5559d95e840caa81740926,
0x14aabd2e657338e67553ad5db97927, 0x210214a8b500292b, 0x133cbf75ccb271c9553a955db97926, 0x80000000000000d73400a672b927, 0x83e033c7efa50926, 0x80594d28725000092c, 0xc945928725000092a, 0x4b5d0207b20692d,
0x11aa4a84b500292e, 0x3e033c7efa50912, 0x4bbb2aaa555b0c9649904204916, 0x27ea82b96800491c, 0x1d95552aad8654324caaa42104916, 0x5e6b603dd294ba50925, 0x103f45fd968004926, 0x1552fdacaa966d765a6e8345092f,
0x1552fda9baa946bb2b7e4aaca8245092f, 0x7c0603efa50912, 0x80203efa50912, 0x4a5dd2a8000591e, 0x1067654aaaf55081d5000925, 0x41fb3af04d900492f, 0x83552aab54a8006930, 0x8003a640016a990931,
0x803a640016a990932, 0x12820b9c5a8566ddf74ea3f0933, 0x812820bfc8b5085f6574ea3f0934, 0x8000000000000be5952aaa4d54a0757575f774ea3f0935, 0x1d2820bfc8b5085f6574ea3f0934, 0x139c80278cba50933, 0x5655a50390f4e72d934, 0x10baae75096a3f4e5d935,
0x9c80278cba50936, 0x812a640016a990931, 0x7cba590ee43aa802a5590932, 0x1d2a640016a990937, 0x4a0e955628006938, 0x654aaa7951985550f3a75d73d0939, 0xd80b54e2a800493a, 0xf9654aaa79519c9aaa3f4ea5d0932,
0x9f5a997a9640805d4915, 0x10654aab3f2a590295095dd90915, 0xa64a24a78cba50915, 0x15041959dbd1bbeb45932, 0x7cba5555c9c1aa802a5590939, 0x14c80278cba50915, 0xc80278cba50932, 0x9d4d6c0d57524940921,
0x6c3d5550a9754ea69f46572d933, 0x40000000000001cdd5550a9754eb229df3a50923, 0xd80278cba50923, 0x2bf6d950e150e47933, 0x664d4a35550757acfbeeeb934, 0x4b90ab21e0c2eb936, 0x10810c84f08006939, 0xa492832b6c80a805d493b,
0x10f4aaaed909aaaaa0d5dd9093c, 0x87ba0ced93d, 0x8083c8cad1beb93e, 0x2080278cba50902, 0x43d04a0165d4915, 0x400000000000000000000000000034005675403d0082846, 0x10000000000000000000000000000005959d55e8dd0082847, 0x10aaaa52b2b2ea142156412d493f,
0x205c94039004940, 0x800aa94075004941, 0x8580278cba5093f, 0x80278cba50942, 0x41ca8595072aa0000943, 0xab96b2aaaafe935901501540944, 0xb9fa3f0c9a82ac8742285410944, 0x1572d75555ffecd42541b75ad40945,
0x5cfd1fa4d41743a10942a3f0944, 0xa5fd42a528001945, 0x40000000000000072dfa4d475555a87d5df26ea1d2d945, 0x747e9700404ba50944, 0x5fe9700404ba50944, 0x105c0124ed945, 0x4003d647d0a1000946, 0x9255266c28004947,
0x6c01a94070c8006948, 0x10000000000001fbe6cfa193550155557a4b3eb3948, 0x9a9700404ba50944, 0x29700404ba50948, 0x200d24a470c8006949, 0x5ecfe4aa1950e6640508c29db94a, 0x27e19d95995550e6640508c29db94a, 0x20f04a005ab450294b,
0x12d5c01d0a5df7094c, 0x23cb802025df7094a, 0x2000000000000517b3b65d93839fbe3794b, 0x4755700404ba50923, 0x479700404ba50923, 0x80610213c21000294a, 0x74de15d9955842015ca3579db94a, 0x137855556655547ab2035ca3579db94a,
0x4000000000000af0aaaaccaaa8f5646004751e9db94a, 0x4f700404ba50921, 0x202c94592872000469d, 0x3bb2aaed909aaaaa0d5dd90923, 0xddaa85565c332b216554519429db69d, 0x217557556128001d094a, 0x866840c101d00294b, 0x1132d6c943d0800694c,
0x10367042ab2aa70a84d55900094d, 0x40a2c840c5000694e, 0x1700404ba5069d, 0x11e6cea190d4a0e655d934, 0x32b33aaf00404ba50904, 0x85959d553ca55400dd0944, 0x9c2869404ba50904, 0x774ab20a842355555df1eba50363,
0x4ee7432e7f7b927574074a2921, 0x9dc9bafbaabd54324ea8254250932, 0x9752e73957b3ae4ba1096cd4250916, 0x4019740f021502921, 0x2000f2a07aca806924, 0x200f2a07aca806932, 0x9432339cd923929a5b32bfbd916, 0x845d819404ba50916,
0x845869404ba50916, 0x85869404ba50363, 0x12a640016a990916, 0x101327e941e5d4934, 0x10b00404ba5093f, 0x100404ba5069d, 0x119d20cc80003906, 0x12eecaac8ef53ab2b60577979db90c,
0x3e4cea813cb60b912, 0x12eecaaaef53ab2b60577979db90c, 0x3a3749764dd554f2e116990f46a172d944, 0x21f2ec9baaa9e5f545a7567d50bfbd948, 0x1571b9764dd554f2e116990f46a172d944, 0xbee9764dd554f2e116990f46a172d944, 0x8f4b2b26eaabb72e1169550f46a172d944, 0x2f2cac9baaaedcbea8b4ac81d50bfbd944]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x179656ed5657ef53ab2b6281d2bfbd944, 0x100f0f857642ae2840a80dd0948, 0x42daa796a800494d, 0x259e3ca03b3a5090c, 0x1b91b55646a652ee5944, 0x4bbb2aa72840aca801d094f, 0x4b3c79404ba50950, 0x92d5dd95529fc8006d6951,
0x800000000000256595d95529adcb743c87792d9db937, 0x800000000000032caecaa9d55ed7a1b950c877979db937, 0xbfeecaa8aa37e9caaabd664b66db951, 0x5ecb6ba6eaba001e5d4952, 0x4003d6407d5000953, 0x2f0134087b41b22454954, 0x10134087b41b22454954, 0x85765664feaa62754b22454954,
0x149b2a07aca806955, 0x2f7e15d95d570a842ab509a801d4956, 0x1bf0aeaaacaab8542155a8d55409d4956, 0x3e159555595570a857556a35554ee89d4956, 0x83bb2ab14009d4957, 0x523071ca03b3a50937, 0x100000000000001c9bac9d55ed7a3eca9f7d7951, 0x40952a4a51d40000952,
0x2aa571857647502a802d6954, 0x1012656fa5d2aa9c55356412d6956, 0x1011ef2cadbaaaaeed7ab2b63ceef20db948, 0x4b071ca03b3a50904, 0x200000000000000ab69d0739577c090c, 0x960e39404ba50363, 0x431aaa83ca0db937, 0x24caaaae80cb60b948,
0x7c08409e5b94b950, 0x3631eeac83523951, 0x148a76aaaba4bb9427bd952, 0x238c2fb2baad7b0d954, 0x2b631eea9b8a042192ab956, 0x1f18f6556450214adbab956, 0x8c04ba50948, 0x400404ba50363,
0x26cda8ec7bb7a591b3a50954, 0x10b2aa01e402956, 0x11a9d0b01d9d9d0958, 0x522ac83d002959, 0x40a072cfb3a50954, 0x2000000000000000000000000000000b2a675e8d950082958, 0x41c052cfb3a5095a, 0x6c00b2cfb3a50954,
0x36efa03aaaa80695b, 0x800b503ea00264055f, 0x400b2cfb3a5093f, 0x2166d5a349721d23954, 0x4f9b5b154a5c8cabaf363954, 0x409dd27740007d495a, 0x4090a69baa855f4d9552ca4159dd9095c, 0x8996e83d00295d,
0xaa9bea002640530, 0x203b3a50530, 0x8005d4a4c5000655f, 0x404ba5090c, 0x9c748a0a69bd912, 0xed8f504aee5559f1e9db93f, 0x107f63a452836e0e9bd95a, 0x1b1ea08f7f1e9db93f,
0x11ea08f7f1e9db93f, 0x11e28f7f1e9db95a, 0x8d5305448f7c095c, 0xa5e9480195e, 0x25001d25195f, 0x2a0f23801960, 0x209ea1801961, 0xba80063fbab962,
0x173001d251963, 0x4e018f7f1e9db964, 0x10c837b04965, 0x1b1ce9f1ee0e9bab966, 0x5e523c8e577281f0967, 0x2018f7f1e9db966, 0x85d8a02fbd968, 0x11d6b2a128030969,
0x1b7718f40975ebd796a, 0x1d0b22974b6e0e9bd96b, 0x431ca83ca0db937, 0x19000b92d96c, 0x40aa08f7f1e9db93f, 0x40a28f7f1e9db93f, 0xfbb8c0bfbbba764ab969, 0x228f7f1e9db95a,
0x3ba29dc12e96dc1d30969, 0x5e5c08653a0c8796b, 0x168f4080196d, 0x5229dc11ee0e9bab95c, 0x5e47c8e577281f0969, 0x5a08f7f1e9db96e, 0x774c4b8257728525196f, 0x521a5c158ae0e9bd970,
0x6ddc1c8e577287971, 0xa8ec01e96d972, 0x3360cbaff801973, 0x208f7f1e9db96e, 0x3ee35cb8ca57587974, 0x109c72a0405f0975, 0x4e03aa8b90801976, 0x212b3a2d4358aef2f30974,
0x36ee285c6558abd7977, 0x4e3d0202fdb978, 0x37a285c651ee0fbab977, 0x213a068f77979db974, 0x2f2f61cb8ca57587979, 0x6d5d45955494aee5559fb94b97a, 0x424048f77979db93f, 0x3b3a5093f,
0xa8c70761ba53974, 0x9c748a0b20bbd97a, 0x271e2974a194cbbd97b, 0x867c0124ed97c, 0x8f14aee5559971cbdb97b, 0x17970213d8f7fb990b97d, 0x1f3803f097e, 0x2a252a08f7971cbdb97d,
0x1770b21bb2bb952997097f, 0x2596a9e742ab50c84e902980, 0x9654a5579702b69b2bb95543a50b981, 0x4b2a4afb85934d95dcaaa14cbdb980, 0x2b38003f0981, 0x299d57b2a825915c3ea17b94b982, 0x13a4aaf6553dc9a43eef5997b990b983, 0x2092a25228f7971cbdb97d,
0x209235228f7971cbdb97d, 0x41240a28f7971cbdb937, 0x2052a08f7971cbdb97d, 0x23d228f7971cbdb97b, 0x4037fd7f0937, 0x9c748a0b232bd95a, 0xa8094f657734397a, 0x67c52a829574f097b,
0xa454afcdfbbb957647097d, 0x54a6e94beeee5999594cab97f, 0x4000000cc2e31ca8f729782983, 0x2739402b5a0e95990984, 0x134a00575764a650295990985, 0xaacaec820cbaa10985, 0xa4a00a15294ca06986, 0x134a06a191855664a65095990986,
0x8cb0c806ffa330983, 0x9c655024f0985, 0x250b496992801986, 0x8d4806ffa33097d, 0x20000006a51432a7b348af2a1db97f, 0xa450aa997fc7b21956bbab983, 0x20000a0000006a5143228f7956bbab97f, 0x20000006671432a7b2e955dcf0984,
0x20000a00000069143228f7956bbab97f, 0x8d4806ffa5095a, 0x4000015eec60294ee96d97d, 0x102806ffa5097f, 0x11fa53eb2f4c865430984, 0xb8fd29f2d32195f2bd987, 0x128e902523988, 0x1fb1d229532195f2bd987,
0x2b0a697747ea65b989, 0x1074690252398a, 0x54abf78e43eb360b23bb098b, 0x1283fd155432e79146f2350bd98b, 0x14806ffa50987, 0x4000000000012508e45f03e3bab909, 0x5c05eb361ba598b, 0x5c7e0099d2ed98c,
0x17196a15dfe873232bd98b, 0x3f62ac5f02f2350bd894, 0x107400696d909, 0x806ffa50894, 0x541042801987, 0x1b1801fa2b98b, 0xa8c748a12a37f098d, 0x9c748a12a37f098e,
0x554c21c3b2bbecf81098f, 0x1518e914aefb3f63bab98f, 0x138e900cba5095a, 0x11c89d281f0990, 0x2165409e51fdb991, 0x204007d55992, 0x4b26a949d931bd95dcaabaa37f0993, 0x10a957e903994,
0xa82056b3cba50995, 0xa4a00a14ce81810996, 0x4d0050a5574b52810996, 0x98ff616b865c54b430a5a2997, 0x1504085594ba50998, 0x15040853cba5098f, 0x80000354a164c232e96d5a50999, 0x2a9b2e42a10abb9542df099a,
0xa8056b594ba50982, 0x10000000000000000000070129423eca3993, 0x150085594ba50982, 0x1500853cba50982, 0x130c3a12b98f, 0x102853cba50982, 0x9e3d0202fdb995, 0x20500cba5097f,
0xbcd8e1914ba5bf4fdb997, 0xfd8e19142ba557f4fdb997, 0xd81a597998, 0x291e284ff71fdb997, 0x4971a4594940fdb999, 0x291e28ff71addb997, 0x9ac283a577287999, 0x1359fe294d5caaa71fdb99a,
0x100cba50997, 0x271c2ee0855dcaa54cbbab99b, 0x11aa180199c, 0x271c34f7fd7f099b, 0x1904ca64992d99d, 0x11ce9f0abb940adbab99e, 0x4e3869e5d7f099e, 0x2381237fd7f099f,
0x11c2e395df640adbab9a0, 0x9c70165d7f095a, 0x17196edd3a4ed99f, 0x4e00cf7fd7f0964, 0x14a407d5599b, 0x9c019e5d7f0964, 0x2a01637fd7f0942, 0x1380025d7f0964]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x3603cc8390801982, 0x521e08699080199e, 0x82a8dd4c84c5069a0, 0x82a9c7d52fdfc847bf639a1, 0x16801fa2b9a2, 0x21271f5767efdddd2b32e0db9a1, 0x21271ce395dcaab32a60db9a1, 0x270004ba509a1,
0x215dc09e5b94b950, 0x522dc109e5b94b950, 0x1548bbe1974a56fdb9a3, 0x1d1755d431ee0fbab975, 0x148baaea18f756fbab975, 0x4e285c651ee0fbab977, 0x29142ea18f7554fbab975, 0x2914e384f7971fdb9a4,
0x2914ee0f81791bfbd95c, 0x29142e3f81791bfbd95c, 0x4680b7fd7f095c, 0x5229dc139251addb962, 0x148baaea195dca56adbab96b, 0x800000000000000000002d36198430852ffa5975, 0x29142ea184fb54adbab96b, 0x2914e384ff71addb96b,
0x8d0165d7f095a, 0x1000001000016129142ee0fe8beb22b95c, 0x2917e472e952a6b962, 0x10195f0c16465096b, 0x4000006ba4950a6f782977, 0x11a02cba5095c, 0x1000e5d7f0950, 0x2001cba5095a,
0x40a1a5d7f095c, 0x40017fd7f0942, 0x80025d7f08c3, 0x20f7fd7f0942, 0x41e5d7f0942, 0x25d7f095c, 0x20a12ab8ce3fba53a4d962, 0x3e55fabb825d287964,
0x6de554801969, 0xfddafec72eec85262964, 0x41fec68fefbb2195f2bd962, 0x4ba50962, 0x2771aa835501410964, 0x15d7538beaa155f346f3096a, 0xaacba9c2b33f211a9abef3096b, 0x100000000002400003eca67402e4096e,
0x565d47957cc8d5dc15791e9db970, 0xf8ab207a0c29db979, 0x40000000000000000000023f2aceaf655e6b79dbb09a1, 0x5430212b9a3, 0xa82153d775e5f9db3909a4, 0x46bdbcac84d555559d0855dd90923, 0x404000ba5093c, 0x138fba18d5dc579d7f0923,
0x155f51f4791abbd9d65c1096b, 0x138fba18d5dc5fd7f0970, 0x2aaa7bf3aab32385e55f1e9db9a1, 0x12caaccaa9ca102b2a6a45d49a4, 0x80003eee52aa6a1d909aaaaaa54a45d49a5, 0x20000000000000000000000000000000000000000b772bb2b610accd86aaaab206fd494b, 0x2b6fb2e7361acaacb47e9dd9085f, 0x138fba19ddc5fd7f085f,
0x138fba19dcbfd7f0860, 0x1040015d901, 0xdbcb833541f0902, 0x4e3a43381fd7f0860, 0x1000017b7e55ddb48d4a93b71fdb923, 0xaaa82baba172c33bb21d52b93b, 0x555debaba172c32996addb93e, 0x27f2aeeda46bb2673b71fdb923,
0x138fba19ddec9d7f0923, 0x4fe55d3ceefa5d71addb93e, 0x271f7433bb83d7f0923, 0x1b19fa2b93e, 0x10d43225d43d4fbab94b, 0x4e3a433b89d7f0970, 0xa8fe740efe7d4fbab9a1, 0x1386d3e9e45d71fdb9a1,
0x23f2834f4fa3db9a5, 0x4e3a4338fd7f0970, 0x65603fbd9a1, 0x80000000000000000000002df81d5cc95ece3b94b9a6, 0x1000001ee7555d3c215a85409db979, 0x219547c802509a7, 0x40000000000000000000007fbb20d6573af9d7f09a8, 0x2eb55d1e4215a85409db979,
0x200001e55d6f4aaa52e469d79dd90954, 0x1bfd2b6d6743afa979d7f094f, 0x200000000000000000002df8ab3a1cd8415fb94b954, 0x2295a19ddc5fd7f0944, 0x105d24ed94f, 0x100000000020000000000060d8f91d42a52eab979, 0x225a19ddc5fd7f085f, 0x2303056a5d7944,
0x9dce1d54015dd90954, 0xaebfc847550aacad435d7d30954, 0x9f640075d95909a4, 0x114ad0fe529fd7f0954, 0x11854a3e4251a29a4, 0x200000247ed0fe529fd7f09a6, 0x8600000e19dd0d4332f37e9fd7f09a8, 0x237bbd08cb3f37e9fd7f09a8,
0x80000000000000000003d7f61d3fd7c7d3d7f09a9, 0x896872f37e9fd7f09aa, 0x225a19dcbfd7f0954, 0x100000e905a19dc36f1addb991, 0x200000000000000000001909250e7ddc1d71addb9a8, 0x9aba95ed4dcb55559d092bba509aa, 0x4a00000d40ac80039ab, 0x22c840c5005819ac,
0x13f03143e968498109ad, 0xabda85ed536b3aee10643a5070b, 0x44b433bb83d7f070b, 0x1f686f337e5d4adbd70c, 0x4255486a9909ca2ced923, 0x44b433b89d7f070b, 0x1340015d991, 0x81433b89d7f09a8,
0xa41686795045f09aa, 0x159857d79ac, 0x2342db864f6f5a0b9ad, 0x12fda19e4c3d71fdb9ae, 0x26ea8b70c9e9c60db9af, 0x94000000000375dcbb2aa369cdc2ad7d75b09b0, 0x44b4338fd7f0970, 0x814338fd7f09aa,
0x4000000000000000000055f51c1c9ddd5ceb2a60db96b, 0x15f50d41c9ddd5ab2a60db96b, 0x270d5219dedab2a60db96b, 0x15684f92bab9c26b9ae, 0x29055219ddd5ab2a1bab979, 0x100000000000476d1e3c9542d9ae, 0x20000000000b718e3fd333ab2a4ab9b0, 0x8000000b000000712af0ebca64ab2b259b1,
0x2000000e255219dedab2a60db979, 0x4000001c4aa43385ab2a60db9b0, 0x1000006b0cc69ddd43aab5d9b1, 0x2198d3bd832fa50918, 0x100000fbe1f1ef337f3bba59b1, 0x46e2828d5dd6d9b2, 0x896867713a509b3, 0x10b9296d9b4,
0x8968671fa509ae, 0x955c0bd2a646509b5, 0xfeca9425accc95d64f550df42109b6, 0xd801a5900f4209b7, 0x954ef25acc875fd429550df42109b8, 0x100dd3ca755c3aa029b9, 0x2024a8400b50029ba, 0x327f2a8df4b5555599d7f5080a109bb,
0x46017647928059bc, 0x1028671fa509b5, 0x2350d521aa5c5fd7f09b6, 0x13e9401fa509b7, 0x118ea93eaa5c5fd7f09b8, 0x231d521aa5c5fd7f09b6, 0x11400ba509b8, 0x5c6a1aa43caf55239bb,
0xa5c60f0829d79bd, 0xbcc00bd939be, 0x1d9d2caeaa439d3a55239bf, 0x13718ea972c965eceab7f09c0, 0x232d21b5c5fd7f085f, 0x23521b5c5fd7f09b6, 0x460d9b52a9fa509bb, 0x46a436b8bfa509c0,
0xa86a9020955239c1, 0x171fa839f502a0fbd9c2, 0x1d9d2eea954355b3d0d4f09c3, 0x203a7e9dd0d643ead959f57d749c4, 0xebfb521c94bfd7f09bf, 0xeac3412819c3, 0x6470d502d92d9c5, 0x232d21b4bfd7f085f,
0x2e5480f656fb94b954, 0x23521b4bfd7f085f, 0x171212a96819a9, 0x46a43697fa5085f, 0x2a1a8640a81d4fbab9bf, 0x2e3f05d0829d79c6, 0x3aaaeeebd5d3dcf65c1ddd79c7, 0x1d31bb97432f92cbd9cda29c8,
0x8cb48725707a509c7, 0x372baaa1f92a8085ba29c8, 0x8cb486d707a509bd, 0x29f05d029d559c0, 0x138e0bad2819c7, 0x3a7e55dd92da65d5cfa75d7f09c4, 0x9690e7654f7d75b09c4, 0x8cb486d13a509b3,
0x129fc1f647d71addb9bd, 0x118c00f92d9c4, 0x129fd52e0647d71addb9bd, 0x12a741f647d71addb9c9, 0x251552e0647d71addb9bd, 0x1292952afecad2e0db9ca, 0x843d94b212879cb, 0x8d486d13a509bd,
0x19b0192d9ca, 0x11960e6eed45fd7f09cc, 0x8d4860ffa5085f, 0x1db016ab9cc, 0x12c690c607a509cd, 0x11a90c607a509cd, 0x11a90c0ba509cd, 0x8c0b5552c8fa509ce,
0x800000000000000ca282aaa5aba1bab9cf, 0x405ab2cd832a7a509d0, 0x2050c0ba509d0, 0x214322854d5f1fdb9d1, 0x232d2295c75f1fdb9d2, 0x232d25fb89d7f0980, 0x465a4b289d7f098e, 0x252522854d5f1fdb996,
0x25252295c75f1fdb996, 0x23525fb89d7f0936, 0x46a4b289d7f09d1, 0x465a44b89d7f0980, 0x465a4789d7f098e, 0x46a44b89d7f0936, 0x46a4789d7f0936, 0x814789d7f0936]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x80860980, 0x20500fa5098d, 0x150c34128198e, 0x467ca4fe08fa50996, 0x1f38003f09d1, 0x13f86af85d7f09d2, 0x86666c7aaa100382009d3, 0x1939d655427e3aaccdea42ead52542509d3,
0xc9ab2aa3791d5666f526aeaead52542509d3, 0x64e70a941acaafea42ead534509d4, 0xc9ab2aa991d555556e5526aeaeab2152542509d5, 0x153b3fca847e3aaaaaade8554d6ed52a009d6, 0x153b165423791d555556f57554d5d6d52a009d6, 0x6d632947c80069d7, 0x45959554c8eaaaaab72a55357575590a92aba509d5, 0x5426964784ea48079d8,
0x1909a15948e19b555157e4029d9, 0x64d3b5559d91d65556d5553aaeab2152542509da, 0x109a15948e19b555157e4029d9, 0x2000000000000000000019a150c5555555b952a9ababaac854955d9d09d5, 0x3a00fa1ece8079db, 0x33363caaa664f08014509dc, 0x64995594c96aaaab72abb26aeb6b213542509dd, 0x22acaaca64b55555b955d553575b590a92aba509dd,
0x6664977555d7f1d54237ab82c509de, 0x64977555d28eaaaaab72abb26aeb6b213542509df, 0x21007d3caecea8059e0, 0x2000000000000000000018d50c5555555b952a9ababaac854955d9d09d5, 0xc9ab2aa991d555556f526aeaeab2152542509dd, 0x9a524aa92816100454c, 0x20000000000000000000000000000d9176555323aaaaaaba8d42a15590abed4250840, 0x101484aa901e1004841,
0x14986a9283d9f387ed64a00842, 0x20000000000000000000000000000d914aaa991d555555d5f542a15590abed4250840, 0x1555d3185ce991e66420a9564a00843, 0x800000000000000000006018aaaaaaaea35b750aac854955d9d0840, 0x8000000000702e941fa2844, 0x25fa8b51b89d7f0840, 0x25fa8b3b89d7f0840, 0xc8afeaa991d555556ce15b75590a92a19d0845,
0x1914aaaa591d555556ce15b75590a92a19d0842, 0x19096728f9f597badac9cb3fbd845, 0x4379643cc8006904, 0x6452aaa9647555555b3856dd5643ef55d7f0842, 0x1076b4000d5a009d4, 0x55574c6173a64799902afeb3b200843, 0x84d0a8fc70cdac8f5d7e4029d5, 0xa9d8a954c8eaaaaab7abb26aeb6b3aaa00843,
0x255552c8eaaaaab672dbaacbb855d7f0842, 0x2003d1876657da102843, 0x202a9d0800001845, 0x255552c8eaaaaab677baacbb855d7f0842, 0x432611a865323eac8215282009d5, 0x333261a8555323caacdb842b76ad34509d6, 0x9b9ad3a081c5004509d8, 0x3229555323aaaacdb842b6eaa952542509d3,
0xa5be7001d408620e, 0x401e433a01ea9029d09d6, 0x9a55552c8eaaaaab6e12dbaafb855d7f020e, 0x156b4000d5a009d4, 0x42fe6a6470c8450029d6, 0x255552c8eaaaaab6e12dbaafb855d7f020e, 0x4b18b3b89d7f020e, 0x468b3b89d7f0840,
0x1914aaa991d55566dc21f755dd5254250842, 0x560015647d500009d3, 0x25016676401610049d8, 0x9a5554c8eaaaaab6e17baaeca85d7f0842, 0x1550942d4c8e1908b76a0cd2d9d9, 0x4a718b552a85d7f0842, 0x4b18b552a85d7f09d9, 0x1001e8c3b2b3ed01d49d9,
0x9f46615156d4f7e43fa29da, 0x1ff1413d7402c869dc, 0x12812b3b20000fd45ab, 0x29507646aaab3635155ee54fabfa29da, 0x77d20c879dd, 0x4a718b54a85d7f0842, 0x14873fab47d7f09de, 0x200359185665643915a29df,
0xdb65a9553c25283fc509e1, 0x492aa403ca0002ea, 0x5554ab2104aa7eaa4af272cfb59e2, 0x2a7677216a9554755955295e547ab3e76bfbd9e3, 0x555327e0954b5d5495e4e58da509e2, 0x81c62acdb9eca85d7f09e2, 0x1595926dcc1aa8d7b979e3, 0x4b18b6a85d7f09e2,
0x5209b5577f07a509e4, 0x54a63852d50ad372d9e5, 0x9ce0ce0f92d9e6, 0x1001e8c2b32b3e509d49e7, 0x11c0019555d5f82977749e8, 0x2b91a3cccdbee5407d49e9, 0x10cbfcb411e5742907819ea, 0x5a991d55566ded665656c2aae5d57977775ab,
0xa40121529ca069ea, 0x200359185665557ca069eb, 0x32aa255a9d79ec, 0xd9fecb5aa784b66f2b7829d79ed, 0x157784a0aa85cdcaafacfd3231fdb9ee, 0x2a99508953c3ad285819ef, 0x6cfca594aa8f2aaabaab66f3fbe7faf9d7f093f, 0xd986594aa8f2aaabaab66f3fbe7faf9d7f093f,
0xdaa65aa5551d5664ba03818a4, 0xabfea8412aa8f333b25285819f0, 0x17baaccddd9f9d42aafa979d7f05ab, 0x155012aa35c093f, 0xdb65aa5551d5664b66f2b7829d79ed, 0x2a10a85ad51e43ad28a13819ee, 0x2538c53aa4bfd7f05ab, 0x4a718a75489d7f05ab,
0x4a718b5489d7f09b6, 0x292452c89d7f09ee, 0x2003d187655543da29f0, 0x9564201e82507819f1, 0x24e8c3362acdb9ecb83d7f09f2, 0x4b18a7689d7f09f2, 0x4b18b689d7f09f3, 0x54a908a655b5b13a509f4,
0x2a548491adbf83d7f09f5, 0x54a48a75489d7f09f4, 0x4a48a75489d7f05ab, 0x468a75489d7f05ab, 0x468b5489d7f05ab, 0x4a4a876921d7f09f2, 0x376907c921d7f09f4, 0x54a48b689d7f05ab,
0x4a48b689d7f05ab, 0x468b689d7f0840, 0x4326119555323eac8215282009bd, 0x92a14a823a64aa15282009c9, 0x1914aaa991e5566466af26afed57819bd, 0x5250a5411e432550a9417819c9, 0x3649400c90049d5, 0x29937931955b23eaa8a1501819f2,
0x6452aaa6479555591bbc9abfb7ca97779bd, 0x6452aaa6479555591bbcef8d33a97779bd, 0x4231a55323caaaaca5ed6eda1819f5, 0x801ae87d76757e4029f6, 0x5ecc34aa6479555594bdadda8dfca97779f7, 0x10079555594f9d565d2f9d7f0530, 0xa8454aa64795555990bdadd9dfcae37779c9, 0x8e0174af1e1029f5,
0x153eaaa82aebb89d7f0530, 0x9a5554c8f2aaab23772f8dd7a97779bd, 0x7c6d1a3a64055a009c9, 0x32fafa11a3caec9295194d7779c9, 0x4a70d51b89d7f0530, 0x19308caaa991e5557521501819bd, 0x81e68400ca90029c9, 0xc9a148a7864a550029f2,
0x2b316a0800039f5, 0x36013a196541b3879f6, 0x10102979555d2a8a1771d56509f7, 0x1002979550a450bb97fa50726, 0x21308d2a991e55556521501819f7, 0x5ecc34aa6479555592a855d7a3819f8, 0x2024a840b500029f9, 0xd986954c84eaaaaab23355add4d4fa97779fa,
0xd986954c84eaaaaab23355addd4fa97779f8, 0x278549e555564aa285dd7a97779f8, 0x5d4c34aa64755555599f3f3501819fa, 0xa9846d4aa8eaaaaba73f3501819fb, 0x36fe6a6470c8450029d6, 0x1b30da991d55555667cfcd4994d8120b, 0x251a8685dcbfd7f09fc, 0xa4a0509aa935d9fd,
0x1930ca0d8b2aaab33aa15081819fe, 0x4d1e2aaaaaacc84573f71d6d4109bd, 0x5250a5413c333aa1501819f6, 0x986954c8f2aaab33aa1501819ff, 0x3322852a09ebb33aa1004a00, 0x40ff3aaaaaaccea8a770aba50a01, 0x253869dcbfd7f0931, 0x8fc003bab9bd,
0x257d50d0bb89d7f09f8, 0x966d695001f09fc, 0x4a350d3b89d7f09f8, 0x400001acaff9bd2177937bf9ddd75d9b1, 0x159d7f30777937482fa509b1, 0x1294ced2bbc9ba417d7f09b1, 0x4a70d3b89d7f020e, 0xa4c234aa6479555599d50a41781530,
0x10d2a991e555566754294aabeca2530, 0x251abcf54a85d7f0530, 0x10d2a09ea59d525b333765d4841, 0x4a350d54a85d7f0842, 0x4a350d5489d7f0931, 0x13f295554b23caaaaccea8490beca29a8, 0x8333b2555531c8faa908495957819b1, 0x98655552cc955d5555766cd7cd72fab7bbfa509a8,
0x98655552ccceabaaaaaecd9af9ae5f56f57a509a8, 0x125429141ca550029b6, 0x2195554b333aaeb2abb366be6b3d95503a509a8, 0x251abdc96a85d7f0530, 0x251a8a4b57c7d7f0530, 0x9f94aaaa591d6555667cfcc959578190f, 0x20515540017c509a8, 0x8615904c55955599f3f3255555fe1d9090f,
0x8262acaaaccda9bc9daad555675d779090f, 0x8f1436820e9081501d49b1, 0x547aaab273f329655675d779090f, 0x324830c268254a5c815dd49fe, 0x251a86b57c7d7f0530, 0x4600549400069541ef, 0x4a350d68c7d7f0530, 0x4a350d689d7f0842,
0x5a01f432ca807842, 0x11e57642950b502100490f, 0x432aaa9647559999b35f3b1eaaaa83aba15090f, 0x4a712568c7d7f090f, 0x8f04bd0cb2af950ca84931, 0xa4a4eaa8037f09e2, 0x4a70d68c7d7f0530, 0x4a70d689d7f09f8,
0x4b0d689d7f09f3, 0x133e9411bca4a2fbaba01, 0x4c2e09064992da02, 0x4a01b57c7d7f05ab, 0x4a1e568c7d7f05ab, 0xe94e158790f, 0x80768c7d7f05ab, 0x807689d7f09e2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x404eca47d7f09f3, 0x9523bc9de8e473a3b94ba03, 0x4a0a6f8c7d7f09f4, 0x2d5e86ab47d7f0a03, 0x802f8c7d7f09f3, 0x268ee5db08e4992d9f4, 0x10018c7d7f09f4, 0x42e46504eceda04,
0x100189d7f0936, 0x100000000000016e5f8ff4c9542d950, 0x97e0a1718fa50a05, 0x130c2d8b2aaab33aa1508181a06, 0x9601baf8fa5020b, 0x9604af8fa50726, 0x10000000000000019450954b5a0b9fa, 0x200000000000000329c3d905542ad595d35d9fb,
0x12c0918fa50a05, 0x100d718fa50918, 0x101a718fa509ce, 0x200318fa509ce, 0x200313a509bb, 0x40000000000129fc7f8fc7d7f09cf, 0x25f965f1f8fa509cf, 0x8616c59555599d50a840cda129f4,
0x801ae85f767543f40a07, 0x430b62caaaaccea8542f3184d662a06, 0x2586fcdf8fa5020b, 0x233f86bd985d7f09cf, 0x4a7f0d7d0ba509cf, 0x42aa5095554b27840a8155250a08, 0x2ae3095554b27840a8155250a08, 0x10caaaa593c37ab5b3aaca7552150a08,
0x1007d3caecea9d400a09, 0x2570caaaa5903c9d6c810a0a, 0x252fd664d656421f32dbaab9a6cd5250a08, 0x190c9d39bd66edd55cfcaf75b0a0b, 0x9201e12415a2a0c, 0x5f7c504cd08004a0d, 0x2b92c866aed9232aca75a150a0e, 0x214c806aaaa369dca849810a0f,
0x2590c55959b77acd85567eecda150a10, 0x432e9647559904eb5cda50a11, 0x4a70df1f8fa50a0b, 0x4b0df1f8fa5020b, 0x2633955e7b507d7f09e3, 0x253fbabcf6a0fa50a10, 0x15c8d1e666df72a1ab5da11, 0x4e355470c8004a12,
0x37ab07b5aacc94ae70c25fd7f09ef, 0x9fa6468eaaab37633b955d942a935da11, 0xd95d56642f3866c5fd7f0a11, 0x15b4592aba13, 0x129d2f3f945fd7f0a11, 0x920090a756286a14, 0x218d2d66756f6754eabbd5dd77a15, 0x1065664ba5506ba481175a50a16,
0x3be2b54f08004a17, 0x8f0c555559d57ed856c2a35dd7f0a15, 0x4a70df047d7f0530, 0x10c68eab33615995955a9e43faa09e3, 0xfb5a01a74006a11, 0x863c5555555d57ed955c2abaa7b66a09e3, 0x94e1be08fa509e3, 0x961be08fa5020b,
0x807f948fa50996, 0x2634843bb2550ad372da0b, 0x263fb087764aa1147662a10, 0x100fe08fa50a10, 0x74b71ee67141dba15, 0x25386cfa47d7f0a16, 0x4a70d9f48fa50a18, 0x4a70d3a47d7f020e,
0x94e1a748fa5020e, 0x961a748fa50530, 0x4a71c2750faa8d3aa109e3, 0x961a78fa5020b, 0x1586165f2819e3, 0x100e748fa509fc, 0x100e78fa509ce, 0x2e5381ca2830a05,
0x10ad1caaccc84a10335d77755329f4, 0x94e1a71fa5020e, 0x961a71fa50530, 0x10cc03ced9f4, 0x129c3410ba509cf, 0x4a70d07fd7f09ed, 0x94e1a0ffa509ed, 0x133da991d55566c3a772ab16cda509ef,
0x129c35403a509f8, 0x2b3a282aa87ced92da08, 0x128d439c0ba509ef, 0x56565422e94a55bbf6bceda0e, 0x129c340ba509cf, 0x9babcba4aee52877bba59ed, 0x19bf4ac52df9c610db9ef, 0x12c340ba5020b,
0x100e71fa50530, 0x12a41d2bed3ad372d9ed, 0x2500c0ba509ed, 0x23583a52dda4992d9ef, 0x201c0ba509f8, 0x20017a509fc, 0x4fd540bf483dba08, 0x43205bcdf8fa50a0b,
0x1db00016aba0e, 0x2a70003dba10, 0x209b9f713a50a0b, 0x4e05f713a50a0b, 0xeaecdf83bca47d7f0a16, 0xaecdf83bca47d7f0a16, 0x10000000000001a171c7b9bca4bba5a18, 0x5d2057948fa50a16,
0x205f713a50a18, 0x27f2a303bf06420fbda19, 0x9c0d2bffabd7f0a1a, 0x4e06375358fa50a1b, 0x9c0c6513a50a1b, 0x9c0a513a50a0b, 0x40a513a50a1b, 0x2704003baba1c,
0x9c0c1713a50a1d, 0x10000000000f380e8050a1e, 0x10a57e007a1f, 0x13f86aff8fa509d2, 0x3a14a5277d09d55a20, 0x2faab26aeee1aeeee566777d52ba20, 0xc8d55f40eeee566771fdba20, 0x75ee1555957977e0c8f0a21,
0x9c0913a509d2, 0x4320deed20c87a0b, 0x201b89d7f0a1a, 0x1d0c865dfca53a7a50996, 0x403713a50a18, 0x204a85d7f09ee, 0x40950ba50726, 0x40913a50a1b,
0x429f70b679141dba1d, 0x9c031fa50a1e, 0x21de4dbbbb141dba20, 0x138003a50a21, 0x10000012305ca47d7f070c, 0x9e018fd7f070c, 0x9e0b91fa50996, 0x13c031fa50996,
0x4031fa509a6, 0x4c2b85bbbb141dba16, 0x4f0347fd7f09ee, 0x9e068ffa50a1e, 0x13c0d0ba50726, 0x56d37e033d22ba22, 0x83e9064296da23, 0x10169fd7f09de,
0x2003fd7f09c2, 0x4007fa509c2, 0x8003a50726, 0x99d21670427bab844, 0x267e85b3b8ebe0db9b8, 0x23835951ba85d7f070b, 0x265dfd06b2a307542ab9c2, 0x14a41613819de,
0x100001a55ea9fab73bb3aa992d9ee, 0x2eb0b3eec87a1e, 0xca9f9b95435d595939eba50a24, 0x3a0479dcbfd7f070b, 0x23479dcbfd7f070b, 0x9ddaf5239dd7ab2b20aba24, 0x468f3b97fa5070b, 0x274aa807514109b8,
0xa451e7713a50a25, 0x12af4ba505d7a3bd2ba26, 0x9ddefe83d3a4a763baba27, 0x800000000000000072aae355d28d532275410a28, 0x21d543ac802a29, 0x74eb1e7713a50a28, 0x86b1e7713a50a2a, 0x754d1e7713a50a2b,
0x55295d5953bdd43d4fbab94b, 0x56fd2109ce09743a2c, 0xe811e7713a5094b, 0x8d1e7713a50a26, 0x9419d3a025341baba28, 0xea9a05713a50a2a, 0x7657a021744aba2b, 0x11a05713a5093c,
0x2aa7e551e748fa509a6, 0xadfeac85b3baf64a51a28, 0x10000780e84dc2550d774322540a2a, 0x811e7713a509a6, 0x11e7713a509a6, 0x205713a50a18, 0xb8c035b535c3a50a28, 0x77451ed13a50a28,
0x1503e8050a2a, 0x52d91ed13a50a2d, 0x257f2ca4a9053fa50a2e, 0x5228f697fa509e4, 0xa451ed13a50a25, 0x13f75e85b2caf46e5a2d, 0x10925519e420830a2e, 0x7408f697fa5095b,
0xe811ed13a50a28, 0x20000000000000000000009280cfd94eceda2f, 0x2aaaa03aaaaa806a30, 0x4be5aaeb872f61aaaaa806a31, 0x940754d7c2b761aaaaaca9654eecda32, 0x1d526564bd93e7542da33, 0xabf856ec75555952c7d7f0a32, 0x468f68d3fa50a32,
0x20000000000000001dbbffd83592cbd7970a31, 0x468f697fa509e4, 0x27ae50d0bba5a31, 0x8d1ed13a50a32, 0x171cca974af95e81a34, 0x40000028d25687e08fa50a35, 0x400000000009000013aea159ddd0099c63f0a36, 0x11ed13a50a35,
0x214ac006a36, 0x3ba61ca4a95355e50a37, 0x170a55741468c10a38, 0x148a0b13a50a25, 0x8e0b13a50a03, 0x20b13a50a1b, 0x4ce9d1ef141baba1d, 0x54f2a1a33e81a37]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x27eebd0b6f141baba39, 0x2001ec0ba50a3a, 0x11a16c0ba50a3b, 0x10e8a1d0a606a3c, 0x3a1776c3293f63a3d, 0x276192ceeab8650e0dba3e, 0x4fdc25ca8c571460dba3e, 0x4ff4a3f4e658c10a3f,
0x757411e05d7f0a40, 0xeae823c0ba50a41, 0x1955bf07d3c87d7f070c, 0x32ab7e0fa790fa5070c, 0x195125e96c2fbfbd996, 0xea9a3c0ba5070c, 0x75499d5d595e9d5dd92ab996, 0x87411e05d7f0996,
0x10e823c0ba509b5, 0x400000cdd4b3a594e68c10a31, 0x84d1e05d7f0996, 0x109a3c0ba5070c, 0x3a041c2581996, 0xcca807dd3b25372da33, 0x11a3c0ba50a33, 0x234007a50a3d,
0x46eb950b6f1460dba40, 0x9c29dd00a46f60a41, 0x57c1d1ef1460dba40, 0x7f43aaa061add0a42, 0x23c0ba50a3a, 0x4007a50a43, 0x3a50a44, 0x8000000000000000000001a9683fe92f2bda45,
0x5d5af607e04aa5a46, 0x2b2b2a108f68ef2bda47, 0x2b2b2a08f68ef2bda47, 0xaecadcf8f68ef2bda48, 0x64dd5502c200a49, 0x932baaa1f92a9a15086a49, 0xacaeca42db4657bfbd5ab, 0xaeedcf85b68ef2bda48,
0x15d3cf85b68ef2bda48, 0x15959164db68ef2bda49, 0x15d93f85b68ef2bda4a, 0x15d7f85b68ef2bd5ab, 0x2b2b2285b68ef2bda48, 0x4a7b7a030f46ba49, 0x4dd33a16ffd6b29d7a4b, 0x94b497d5c08650a4c,
0x2f2945aa4a104a4d, 0x233e547c8050a4e, 0x2bb2285b68ef2bda48, 0x2ba685b68ef2bd5ab, 0x74081abb9e97bba4a, 0x3aba39f6aeaa2a8e50a4f, 0x56565410b6d1de50a50, 0x5765410b6d1de50a51,
0x2b2b2618254a99ef2aea52, 0x5fcf4e033c1dba53, 0xbc85fc004af0a54, 0x19374ce85b6be4af0a55, 0x576450b6d1de50a4c, 0x42ee085b68ef2aea52, 0x574d0b6d1de50a52, 0x4a28fb535b141dba53,
0x5765410b76255650a55, 0x5765410b606f2bda45, 0x2a7726185bbbb141dba56, 0x576450b606f2bda48, 0xe8107db141dba57, 0x56565410b7e15e50a50, 0x1b793f85b7b64af0a58, 0xa957c726ddddb641dba59,
0x20640ea15a5a, 0x200000000012aaaa108e56f557752a90aaea5b, 0x16aa42aa8eb2b3a02fc150a5c, 0x47aa8eb2aabbed55a9ef20aaea5c, 0x8003a656a91450a5d, 0xaeca8216c20de5075d, 0xaeca8216c0de5075d, 0x576450b722de50a50,
0x2930e4dbb39b141dba51, 0xaec8a16c0de50a48, 0x546e3f97fdfbd8af2bda4c, 0x4c384965a2fbda51, 0x2bba085bf0af2bda45, 0x577410b606f2bd5ab, 0xaee92ffbb50a55aae2a45, 0x400000009d0a46abbadd855565a0ba4c,
0x2002d49bd55d26450a51, 0x2a49554003684a55, 0x12b865597f903c19d6c810a58, 0x47e9200016b24e590, 0x20bba772a947a80a484a59, 0x82eac964abefaa7a80a484a59, 0x1016e8403d0002a5b, 0x92d59779555accaa890675b2b22ae590,
0x4d2ee95402a49ca02a59, 0x11fa040000d642a5c, 0x4ceee72ab34e75665b2b212ae590, 0x57741936c0de50a5d, 0xaee8216c0de505ab, 0x574d0b722de5075d, 0xae9a16c0de5075d, 0x5657411f25195e509ce,
0x577411f2550de509ce, 0x10b4017762a47, 0x577411f251de50a48, 0x574d1f251de50a50, 0x54ef41e1b762a5e, 0x577411ed1de50a5f, 0x2a0e0b46c80250a60, 0x20000000000000016aa48400d46a61,
0x574d1ed1de50a50, 0x577411f22de50a62, 0xaee823c0de50a62, 0xae9a3c0de50a63, 0x13160bad281a64, 0x87411f2550de509ce, 0x21b0021485a65, 0x87411f251de50a48,
0xfefaf98db504aaf6f0a66, 0x87411ed50de50a66, 0x2793ec80f086a67, 0x11aeaa84e5050922a68, 0x87410b6d1de50a4f, 0x87411ed1de50a48, 0x86c0fd155e50a52, 0x4fec3077533de50a69,
0x4fec30d5b50de50a52, 0x4fec49369041dba6a, 0x9fc94fea00e50a6b, 0x215551520830a6c, 0x20000032aaaa9eab250f5a0ba6d, 0x2000000000000000f535b30dabb86aaaaba53564250a6e, 0x8f196fcb36a5548004a6f, 0x25b7fca95524eaac80250a6f,
0x80878000056450a70, 0x84d1ed09de50a6e, 0xb9addafaa99333ad364250a6f, 0x84d1ed1de50a52, 0x4fcd07db15e50a69, 0x10ac823c0de50a6e, 0x2b302dba6f, 0x8740b6eaa1484323a71,
0xa5aa12915a0ba72, 0x2ff2a86754997a73, 0x87410b6f215e50a71, 0x87411fe30de508f7, 0x87410b7e15e50a71, 0x75456aa81217bda74, 0xd86af69d950ac0ad72da75, 0x87411fe15e50a74,
0x25dd2aa86a9272b740ea75, 0x104d9e5238aa0321aa94ea76, 0x273e6af6a391dce75665ae6b212ae590, 0x8741936c10de50590, 0x10e8216c10de50590, 0x10e8216c0de50590, 0x10e823c0de505ab, 0x10d860a91543238f7,
0x1f0c01ea15a58, 0x4fedea0d30de50a5d, 0x109a16c0de50a5d, 0x40000000000928000066ca8005a66, 0x45fdd2402d46a6b, 0x109a3c0de50a66, 0x3aad7ba9ba15650a69, 0x1d5d39cdd5a37294b75b0a6e,
0x3200994c9e400a71, 0x8015419bd90a9d4a77, 0xec94cea77ff7a3037f09cf, 0x8740b6e6752a8e50a6e, 0x85dc07afa15650a78, 0x10e823e41250a6e, 0x8401bb4955af0a78, 0x361bc9bf485a79,
0x3f60647bf752c8650a7a, 0x6c6bb212d555564a684212a7b, 0x21bc04a1e140340ea7c, 0x10877c63d41a506c8, 0x47a0400f450a7c, 0xbc2ec82c250004a7d, 0xac94106554c3b2a30f5402b210ce5c7, 0x9faa042d5400a7e,
0x564a0ab754c3b2a30f5402b210cea7f, 0x10ef8c7802506c8, 0x12aceecaadad63baca8482a7f, 0x6dcff423d740555250a7b, 0x86a68400da12a7f, 0x421d04780250a7b, 0x21d047802509b5, 0x10d8c0a9243262a7a,
0xcadc846bbff63d04237f09cf, 0xacad96badb7dd6a86509cf, 0xaed96badb7dd6a86509cf, 0x86c0f69752aa86509cf, 0x2ab2e3508eaad93555233097f, 0x820bed875500297f, 0x10caa480d6400a7b, 0x12acb8d541aaa56400a80,
0x109a3e41250a6e, 0x25d59d9555ca5499500212a7a, 0x1b70d9540dc06642150a80, 0x1595344b80250a80, 0x25594cd82d356564012aea81, 0xdb86ca0b2a3664250a82, 0x5655fe3d41a5020b, 0x19d99555b54d9004a82,
0x1f7d0ccd82a9356564012ae553, 0xdbead941640652150553, 0x1595347840250879, 0x15953478025020b, 0x15d34780250879, 0xdbeadac1c065250553, 0x2134780250553, 0x7408f9f71d565070c,
0x400003a411f6615878f4, 0xac84124e771d56509b5, 0xa95546ba82d239cf, 0x42a50bae775a85a6e, 0xac8411e771d56509b5, 0x7408f9f915e50a6e, 0x200001d208fbdd287a80, 0x800004ac8411e7355650a62]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x100000000000000000255564a51e771d5650a81, 0x56185bdb9141dba83, 0x3a53427db9154d250a84, 0x8000000000000000012aab252c97a7355650a84, 0x565e31e7355650a62, 0xa8e31e7355650a81, 0x2b276aad2cb631d425b0a84, 0x19bf0655aa15a85,
0x565e31ed1d5650a84, 0x8002000012a9243d9cd8aa7dba86, 0x5643e31fa1d5650a86, 0xac87c63c0d5650a86, 0x1d284dda5575742d1a87, 0x20e85554fabb26ea81a2a88, 0x10e85554fabb26ea81a50a88, 0x10b0a407a42484272,
0xc9f5565ccd55550cc92ef2aea88, 0x400009000010a89, 0x565e32caa3d5650a8a, 0x118cf9285a8b, 0x565e31ea3d5650a8a, 0xacbc63c0d56509a5, 0x151c63c0d56509a5, 0x4000000000db51a674aa5a84,
0x2000000034d608f5b949556509ee, 0x64318ff971d5650a74, 0x2b2b203aca806a86, 0x4d608fdb71d5650a8a, 0xc8631e771d5650a74, 0x4d6ad0b6a371d5650a4f, 0x26b568f51bbe55650a4f, 0x9631e771d5650a4f,
0x9631ed1d5650a8c, 0x5be31ea33556506c8, 0x2076ca2830a8d, 0x6428f75d9155650a8e, 0xc8631e7355650a74, 0x9631e73556506c8, 0x10000000000000000024ec95b1365155650a74, 0x400000c955506b250cec6ba81,
0x3a63aac8750d8aa7dba8f, 0x40000034db7529575523a90, 0x12c63c0d56509a5, 0x32115643c502a74, 0xac811ea371d565070c, 0x8d0b6a371d5650a62, 0xca8411ea371d56509b5, 0x275525208309ee,
0xada861be381a84, 0x132d754fd5198f4ed520b9c2, 0x8d1ea371d565070c, 0x8d1e771d565070b, 0xe811ea91d56509b5, 0x6d5e10d73d5650a4f, 0x8d1ed1d5650a62, 0x2977ae8fb52746ba8a,
0x10aabbd7545d9efb547a8c, 0x8d1ea33556506c8, 0x8d1e73556509c2, 0xc851eb6155650a8a, 0x8d1eb6155650a4f, 0x3a082dd95557575650a8e, 0xca811ea3d5650a8a, 0xe811ea3d5650a8a,
0x8d1ea3d5650a8c, 0x11a3c0d56509a5, 0x540612ba8e, 0x654cf5d386a1743a8f, 0x1537f0cf559bf51dd250a91, 0x7408f5b971de50a92, 0x8000075768c7d986c3bba2ba93, 0x195368c7acdb8e763dba27,
0x1d368c7acdb8e763dba2e, 0x2aa28474d9eadb5e5093b, 0x6422aaa8003a93, 0xca811ea371de5093b, 0xe811ea371de5093b, 0x8d1ea371de5070c, 0x1bb4955aa15a27, 0xe811ea91de5093b,
0x8d1ea91de50a2e, 0x468f739771caa5a91, 0x468f97971de50a91, 0x40000090a465ddea674aa5a94, 0x200000d953f047daca4bb215b0a95, 0x40000090a46ddaca674aa5a96, 0x74208ff971de5094b, 0x7408ff971de5094b,
0x468ff971de5094b, 0x8d516e12c84a55a48, 0x8000000000205dc7bb566564593a91, 0x8d1e771de50a26, 0x8d07ad1de50a91, 0x8d1ed1de50a92, 0x400003abb463ef7543bba2ba97, 0x10000072a6d1ae9f7b2aabbbb2a12ba97,
0x200001856e4eba13ecef543a6bea5a80, 0x8d1ea335e506c8, 0xe810b6b615e5070c, 0xe811eb615e5070c, 0x8d1eb615e50a4f, 0x1576be84a543bba2ba80, 0x176be84a542b3ba2ba80, 0x856e4eba191ecf6d43a6bea5a97,
0x8d1ea3de50a2e, 0x468f9f35e50a6e, 0x8d1f2e15e50a80, 0x4685bf935e5094b, 0x3e783db508bb215b0a8c, 0x43203b764a82a15a95, 0x195397047baa8664bb215b0a8f, 0xca811fe15e50a8f,
0xe811fe15e5070c, 0x8d1fe15e50a53, 0x8d1f22de50a80, 0x77451e735e50a8c, 0x200000000000000006190c8659095ef77a97, 0x8d5483290000d522a98, 0x1595559d555aa4ea49f664b2b212aea99, 0x475906b210000a9a,
0x4d2aa86a94a72b740ea9b, 0x16dcddaaad642b5ad9f664b2b212aea9c, 0x234ff97b55d0ad64206b65522a9d, 0x230d6a500003a9e, 0x3233eacecaa8faa074066b212aea9f, 0x32637573d55ad55ef56664ae6b212aea9c, 0x259757f1ead55eecd665ccae6b212aea9d, 0x800000000077d0e6d8022aa0,
0x234aaa0fdc98d56f5542aab5aab997664b2b212aea76, 0x11d9cbdaafead55ef56664ae6a92aea76, 0xe810b6735e5094b, 0xe811e735e506c8, 0x42404aa800281a26, 0x201596a552aab548190381a6e, 0x32637573d5729f5ce755565ae6b212aea6e, 0x400000a000079500b652454e764,
0xb4e5ed55e4319cd9aaa8ae6a92ae763, 0x3b6e990b635de50590, 0x85f12e15aa15763, 0x76df216c0de50590, 0xed8e16c0de50590, 0x3f6303a64a6fdb764, 0x1d023c0de5094b, 0x11a3c0de50a20,
0x65477a8f7f7674772f0a6e, 0x195b680cb9deaaee8650a6e, 0x20e95562faeb547a05a12a76, 0xe955272e1357d77568d66daaea92aea8c, 0x5454aa83c106a97, 0x14ceecaa9c5f4956295a2a99, 0x655554baa7554aa8655ae4caa92ae1cb, 0x5552aa7554aa8004a99,
0x272e71f72a31855a501cb, 0xd9664a92fa9cce9aba10aaea8c, 0x2001eca68250a9b, 0x74e43136e90d5a50a8c, 0xc8d2a82a756aa804810a9c, 0xf954153ac9554025a50a9d, 0x74e4176e90d5a501cb, 0xa8a93c0e61d4a9d,
0x332aab6d77b65cd5dff332ae2a9f, 0x6674e5a3ce5cd5ced5b2b2aea6e, 0xe9c82edd218250a6e, 0x6da282a9b, 0x1d3905d808250a9f, 0x3be30acde86542caa8056422aa0, 0x36fa6a30a8355970856ab210aaeaa1, 0x5ab1d5554c3bb721aaaaafd976b210ceaa2,
0x5a02b2a76fbb721aaaaafd976b210ceaa2, 0x4a5dd28f40000aa3, 0x16975ab2aa7abb2a30f5402b210ce5c7, 0x5a570d6554f5776e43d51d976b210ce5c7, 0x5a03aba6a37579949aaaaafab8d4b6b210cea7d, 0x3ae30aa83d70ccbf4250aa1, 0x1b7d3518541aacb87daab210aaeaa3, 0xb405654dd5c6f721aaaaafd95476b210ceaa2,
0x5a03ab2a6a37579949aaaaafab8cd476b210ce5c7, 0x3b6f551ee191da505c7, 0x11eb203ea8056450a70, 0x1b3674b95002a8c, 0xdbefbce9855590b52b210aaeaa1, 0xedbcdcf9971ea90aaeaa1, 0x1b7d397a83997f35552150aa0, 0x3b6f91ee91da505c7,
0x277555b54d9500412a7d, 0x3699bb512ab202ab210aaeaa0, 0x76c71ee91da501cb, 0xed8e3dd206505c7, 0x3217a494c94d2ba6e, 0xaab65421ca81546aa0, 0x154aaad52a6caa83412aa1, 0x435552cad54b24caa805642150a70,
0x23cbaf56800a12aa2, 0x941592bd652b0a4f206aa3, 0x76c71ee3da50a6e, 0xed8e3dc1650a70, 0x9c06a94952baa4, 0xabd40f21a982aa5, 0x1916aa3efb5d5a50aa6, 0x1b7596aaa8f9354aa6aeaa7,
0xca9ad55643cab9b8aaaeb22aeaa7, 0x5d20c81c1502aa8, 0x4007e920016b24e573, 0x11e920016b22aeaa9, 0xddabefaa81ceaecab212aeaaa, 0x76c71ef1da501cb, 0x372a02b8c6ab21dd550baa6, 0x1b93e66daafaefaab21957755910,
0xec800ad542d2baab, 0x6e43cdb575cd5cb21957755910, 0x19535aaac87957371555d6450aa7, 0x40019740f021502aac, 0x4040156407d5000aad, 0x20cba1a52961502253, 0x3659548d596dd85564250aaa, 0xed8e3c15a5093b,
0xc8f51f65daeeb7f0a6e, 0xa807729aa197aa5, 0x2003e740b501502293, 0x1f75aa8355559d5d87970aa7, 0xaaa9ad5747555595915327f0aaa, 0xd9800d25001aae, 0xa490c94368004aaf, 0x803bc3250db6928e41504502a8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x29396564b69b5779590553210aae2a8, 0x11bc3b2a7840aca82450ab0, 0xbac9cacd809acac8a990bdaae2a8, 0x566c71ef0237f0ab0, 0x2003e740b55002ab1, 0x7c991d55556745050ab2, 0x566c71ef037f0ab0, 0x76c71ef037f0ab3,
0x1d055539ca5d9df2aeab4, 0x32d53cb5406a683ab5, 0x1b19faaa9e52aaf592ddda7c35990ab6, 0xac0865f29006ab7, 0x152ca9e43ab61529ca902ab8, 0x82a63390c8cfd564df6eeecf6d435990ab8, 0x9542aaa794aad854a7295529d4ab9, 0x202aa475901e10aba,
0x82a98ce5c6be7eab26fb777b2bf695990ab6, 0x23392e7564df5d6cfa194accaeab6, 0x3b63e837969bb0ab6, 0x105c6721919564df5d6eecf6d435990ab9, 0x10c0554e2a8004abb, 0x467259564df5d6cfa194accaeab9, 0x3b638f7969bb0ab6, 0x8ce4b31ac9bebad9f420accaeabc,
0x109549481c5000abd, 0x76c71ef03bb0915, 0xed8e3de06505c7, 0xdc9f336d573b77d55559b75777915, 0x11d532b59081d50010a8a, 0x100f1d52aab5908150801d0aa6, 0xa8521555bd061681e12ab6, 0x4a90aaade830b40f0ceab6,
0xdaa9556f5567546197557350fb0ceaeaa6, 0x2aaa03aaaaa806ab6, 0x2a4ecaa80003abe, 0x66ce674ef5595968af619d0aa6, 0x2b2aea9f1f432b2a28450abf, 0xef8c2b37a1953856ecd42509d4ac0, 0x800ea561529ca06ac1, 0x134a5550be6430a94e509d4ac2,
0x807a957aa50004ac3, 0x1dfb55d99bd559953856ecd42509d4ac0, 0x1df18564e1d3856ecd42509d4ac1, 0x107d506f54f0a94f3aa04ac4, 0x3267064021529ca06ac5, 0x3b63879d50cf7f0aa6, 0xdca9fa0742b2b2957755abf, 0xaa55764e54aa6aaca8e533add93ac1,
0xaa9556564e5470adaea8e542b2b33617f0860, 0x1b301e4a83ac1, 0x5f4e434337376b3eeb7f0860, 0x3b63879d1cf7f027e, 0x3b638fd1cf7f0860, 0x2a0b08d403915, 0x556cbd955cdafb942b7f0914, 0x10801d5280e000551,
0x45122aa656a90000aa6, 0x1068ab3332b54819004abf, 0x2aa5555ab8dcb55555dd95d00eac2, 0xdaaecaadeaaccaa8c2b766a1284ecaea8a, 0xcd9c94ef0acadfea5ec250a8a, 0xaa455486a90000881, 0x76c70f20cf7f027e, 0xcb7f66dab66e6ae1599b757755910,
0x76c71e0cf7f027e, 0x76f4723c017f02a8, 0x5f5d7563c017f06e0, 0x5f6f563c017f06e0, 0x76f563c017f02a8, 0x154aacac9aa8d5ec7555595915327f0860, 0x101492125d0d2fb961502910, 0x20f552aa9d5552a1baab9a942150412a8a,
0xbed8e3c017f06e0, 0xed8e3c017f027e, 0x3a01eab9dbba77412a8, 0x4e434235264a6b6e0, 0x1501aa0b0e860, 0x1142a9f700ba5f96910, 0x23394a86b2bf2d3f82a10a60, 0x64c0b533fbcddeafc83d9d5b556a8a,
0x1593948c5f9b18aeb50bd908, 0x2b2720d9b5f15d6a10908, 0x3a720d9b5f15d6a10a60, 0x401cab25b2acb44ea60, 0x2bf65dbf552856ed2b3be50a8a, 0x42ee4d552ab777ee352a8ae692aeaa2, 0x92f6bc901aa7, 0x3726aa955bbb5934aa4feeb50ae363,
0x15d32efd6de915650aa2, 0x1001352ad0c9b9f8eeed64d2a5b15650aa2, 0xc9c9776b26375bf15d6a10363, 0x74e4352a915d6a109b3, 0x400000000002d53eedd53a54fe3f9b1aa2, 0x22aa9554eaaa555784edd06aaa, 0x8595554aaa79085c32a28250aaa, 0x159b1c780250908,
0x1db1c78025095b, 0xd806f0c17f09b3, 0x2ab26f08eaaaa1ab217b509b5, 0xac810f2e28e17f0a70, 0x564d50f3a0a17f0aa2, 0xac810f3a0a17f0a70, 0x6fd5dccaae3ca852a28412a82, 0x564d51fa0a17f0a82,
0x94aa52800d46aaa, 0xac811fa0a17f0a82, 0xac9aa1e40217f09b5, 0x5babee6e53b4bc82546aa2, 0x5d65de4a77a39d96bdd55229a4, 0x2abee6e7754bc82546aa3, 0x159021e40217f09a4, 0x159023c0217f09a4,
0xaacececc87b29d25469b5, 0xac9abcb574659b18aaaeaaa159b5, 0x159023c017f020b, 0x407c8407550029a4, 0x20365640755550009b5, 0x4ab20940e404a70, 0x65654035555000a82, 0x10168a4843d000212ab4,
0xab4baa195d7d5d59000212ab4, 0x552a3754dd4d5c52ad855e6af57d757755ab4, 0x1379543d75ead7755ab9, 0x4aa357775a07d25a2ac0, 0x13b53796543eab2be14ac85ac2, 0x23777b439004ac4, 0x26ea01aaaaa806ac6, 0x5212aa43ca00ac7,
0x201021485c290002ac8, 0x540553b3571557554e19aba54617f093c, 0x4aa03bbb252c2dd25a50ab4, 0x367601aaaaa806ac0, 0x40843f6a6b2af6f0c94568a1eac2, 0x4a1d9da9eacaa15b5955d29abeae2922, 0x1d023c017f0922, 0x152806f0dd65093c,
0xadd80602fbe5093c, 0x3a04780250ab4, 0xadd9565435555590f6aa6dbab9, 0x57de42a6eaf9d94abdd546ac2, 0x175797919b2b32951556450ac9, 0x1012b5aa0b56566d6f65fd979a923bb5aca, 0x102cb5547208006acb, 0x5ad6c965656d54baae5f5555579a86e3b755aca,
0x1008f54b504d50806acb, 0x11a3c0217f0a33, 0x11a3c017f0aa3, 0x23478025093c, 0x8526a983fdbab9, 0x15f1da9b78a6d7f0ac9, 0x742aaa86aaaab21d646baca, 0xe9baa84ab21aaaaace8cc6ab2f3e0bacc,
0x15509565ae159d1986f21bb0acd, 0x155265a7d78a7a17f0ace, 0x12aa8a76bb2ae5978ba61bb0acf, 0x2a49f955ce299d23dbad0, 0x2ab63b4378a7a17f0ac9, 0xbafb43e2e8c39d95d52bace, 0x2be385b78a6d7f0ace, 0x2ab638f78a6d7f01cb,
0x55425d0b6d5e81ac9, 0xaa811ed50caa5acf, 0x556c71e066d7f0ad0, 0xb5a1eaa581ad1, 0x80000000000000001855756423595d2d943e1bb0ad2, 0x9b86774235dd2d8afbb09cd, 0x32a150c8f4a8e6d7f0a50, 0x26ea548f4966d7f0923,
0x66c71e066d7f093b, 0x336385b4b986f7f09cd, 0xa9203769282a15a50, 0x54285b7a82f75b0a63, 0xbcda7c06a3481ad2, 0x2ab6385b4b8af7f09cd, 0x2ab6385b78af7f09ef, 0x20547555d5918c62fdba63,
0x1573cb55d558af75b0a63, 0x327238f78af7f0a63, 0x336385b78af7f09ef, 0x33638f78af7f09ef, 0x554085b6af4aa5a88, 0x554dca1508d65776f652ea5bb06c8, 0x327238f39af7f06c8, 0x64e471e06f7f06c8,
0x40000000000000005cbdaaee846db5142f7f09ae, 0x16a9dceac865990aa86f7f09ce, 0x12ca9dcee846d4a8eab7f0840, 0x952a2c08d42559ce, 0x66c71e06f7f0840, 0x1f187f093b, 0x27238f78af7f08f1, 0x3638f78af7f09ae,
0x1b7c85b0e8e74aa59e2, 0x12dd754dc0543d59529caaf762a5f, 0x6c71e06f7f0a35, 0x36b690d64a60b81bfaea42, 0x1755b05da5d4aa3bfaea42, 0x544a45b849eaea5f, 0xc84ad087b287a96, 0x546cae9323aaaaa806ab3,
0x407741991d555540a54eac5, 0x64e471ef037f0a63, 0x1795705da5d4aa3bfaea42, 0x66c71ef037f0a42, 0x2a5507654357d77283d0952, 0x179b4be54339ab94b7f0914, 0x4053b51dcca86aaaabb2102a12ae952, 0x291aab32ae5793b0d5555764204a25a7,
0x2901d37570abc9d86aaaabb210ab4a2a6e, 0x1034a1dd5999934ac844c80642aa8, 0x64dd552c20000ab0, 0xcd8e3c0175b0952, 0x6d6ff7cdc795995908bad6a6e, 0x2901599572bc9d86aaaabb21025965a7, 0x128e55e65439599548ba59d05a7, 0x206943baaaa1934aaa840aac80642a6e,
0xcd8e3c017f05a7, 0x12432a85914, 0xd8e3c017f027e, 0x2aa042dba4ceeebab262a42, 0xaad8e16c10de50a42, 0x2f36e085b4baa875523a6e, 0x5e6c6fe035f681aa8, 0x4d0bd5166bab2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x556c70b692de50a50, 0xaad8e16c0de50590, 0x32041ebcddabbe50a42, 0x3212e83d4baa875523a50, 0x2000000ea141edecaab542f0a6e, 0x554e5392f6f0ac5, 0x556c71ef15e50a42, 0xa8107b2151d427a50,
0x4000001d42a543b1bab54f0a6e, 0xaad8e3c0de50a6e, 0xcd8e3c0de50840, 0x251d251ac5, 0x1934041a4ace, 0x100000036b424481ad0, 0x14aa800951ead3, 0xa9f20ea5ad4,
0x4007c840755002ad5, 0x83dd2402d642ad6, 0x1000f3a05cac806ad7, 0x3602aaaaac802ad8, 0x10e4024aa83ad9, 0x4047664c, 0xa54b1dad2501ada, 0x10000000000000000000b792adc8599c52aaebbcbadb,
0x400000f0808081adc, 0x202aaaaac802add, 0x3a15d1f624ad1ade, 0x4a5dd280f400adf, 0x3b3a595d1f22cad1ae0, 0x9cfb2a2ae8001ae1, 0x216cfa631daea5431812aaddebae2, 0x742ba3c0cad15ab,
0x3a6fbaf6ba0fa07262ae0, 0x1d995d1f3a1a330ae2, 0x74df742ba0fa1a50ae0, 0x150f4128001ae3, 0x15524c3bf3d908403aa040eae4, 0x3207f37f0da9d8fa5d0d2ae98d, 0x1d004dd2ffa95d6ff964cef0ae4, 0x542f0c01faa06ae5,
0x20ff37fb7b5d065d0d2ae98d, 0x4df742ba0fa1a5098d, 0x9bee85741f4010ae2, 0xdc800b637ae4, 0x15342f4040ae6, 0x800000007b71c76ae7, 0x9bb2dfd968004926, 0x152f54008522bae8,
0x800000381ae9, 0x270012aa05ea806aea, 0x1000000000000004800c802aeb, 0x5d6a62dc05daec, 0x1b24a6340d0caed, 0x14aa895186aee, 0x8000000000000000000000000b454aab816, 0x2551bfeec0b662817,
0x265854c0aef, 0x320015554001c86af0, 0x4007c0006add0af1, 0x20401ea15af2, 0x115a4af3, 0x47e50b8c6f32a13387af4, 0x8e57b65c801af5, 0x8000000000000000000003dd70c2e31bccac836b3f5af4,
0x1d306715e65655b6b3f5af4, 0x6edc677b591566532d3f5af6, 0x1000000000000000000001e968fd64b23d615af7, 0x4cd709adac9665655b6b3f5af6, 0x4000000000000000000000d715554323c395af8, 0x800000000000000000000f595c6bf259dd28c395af9, 0xb8c01e195afa, 0x74c19cb90a72b3f5af4,
0x26123e967ecc6be4af6, 0x4000000000000000000001690a54b23ed21afb, 0xa74c1eab8af2df779b5d9d3afc, 0x98497214c56eaf4, 0x8000000000000000000000fa19d5550c8fffd0eaf6, 0x10000000000000000000001f4332aaaa191ed2ceaf6, 0x16b66555543214c56eaf6, 0x10105f18e71afb,
0x3ba56ac858cc56eafc, 0x98d02f214c56eaf6, 0x1900751aa5afc, 0x4c62491eef6eafd, 0x1b06a34c56eafe, 0x9859234c56eaf6, 0x1300634c56eaf4, 0x100634c56eaf4,
0xb84c0f524c56eaf6, 0x10000000000000001aebb2a084599524de1eafd, 0x138021524c56eaf6, 0x13802524c56eaf6, 0xcf80234c56eaff, 0x1380234c56eaf6, 0x40000004372a1312ed51aa5aff, 0x100e34c56eb00,
0x54d6a137de4a027b01, 0x56a50ef214c56eb02, 0x3a751aa5b03, 0x5690ee34c56eb02, 0x24ee820c61de1eb04, 0x830ee34c56eb02, 0x816a34c56eb04, 0x776411c0d6eb05,
0x80000000000000000a9ba9461541456eb01, 0x200000000000000000140000000865543cb70eb06, 0xa9a52240cc56eb01, 0x169e7801b07, 0x1b17f21801b08, 0x8f0234c56eb08, 0x81e34c56eb01, 0x258b214c56eb02,
0x8b214c56eb02, 0x1d076f801b04, 0x400724a6dd282b08, 0x10264272c97c086b09, 0x260032546044ceb0a, 0x87214c5d0eb0b, 0x87214c56eaf9, 0x10e807b30eafe,
0x3214c56eaf9, 0x234c56eaf9, 0x4ea0264b01, 0x82a3c56eb0b, 0x400000000000000000001d6c21aa7c309edb5348b7, 0x546aab849bd590e805b0c, 0xa49970937ab215993e4a6eb0d, 0x190933ae26cd0801b0e,
0x42394ead8e647d5d7aaadeb0f, 0x210816a683b10, 0x228dd5d3613b597575990d754a6eb0d, 0x21e75c4dc82a11d5575644b11, 0x4076b1e2dafe8b7, 0x20392f801b0d, 0x36b1e2ffeb0e, 0x40c2d1556aeeeba720b0f,
0x8403d49d3b4bb11, 0x555c1a800464b12, 0x15b0fa16aed56a35d3b7b11, 0x6d63c56eb0f, 0x3aa14853200acdeb11, 0x1018a3c5d0acb11, 0x1018a3c5d0eb11, 0x1d15cf60b12,
0x1018a3c56eb0e, 0x255d52a5742cb7dd2a4fb11, 0x8a3c56eb13, 0x200000000003de17d07de52a182b14, 0x13df7fd2d51ec264b15, 0x4f19ee3c5d0eb14, 0x9e30a3c5d0eb08, 0x80000000000185b8521e6c5b14,
0x1181799bf6acb70eb06, 0x9e0e3c5d0eb15, 0x1f0e3c5d0eb06, 0x574cf5d3ddaa0264b14, 0x4d79e12be33b16, 0x100a3c5d0eb06, 0x2af2b2a80064b14, 0x2ba67aef8e59515a64b14,
0xaead46ba15aa02671b15, 0x102102a3c56eb16, 0x130816a683b16, 0xbc2fbe3856554f6d3f5b17, 0x9efbe3856554f6d3f5b17, 0x1010a3c56eb14, 0x2ae195490782b15, 0x21b3f860cca8af6eb17,
0x12527801b18, 0x5ba96ab8000b19, 0x5bbfabb09f2a13d83b1a, 0x4018e190da3ca16eb1b, 0x563da3c56eb1b, 0x231c25b0e866405d00b1c, 0x125743b361d0cc8353f526eb1c, 0x4a00549543c0eb1d,
0xac163c56eb17, 0x100a3c56eb06, 0x55d5ab506bdda5b1a, 0x55c32aa8003b1b, 0x23c56eb1c, 0xd9d7671c1054d664b1e, 0x7c726d901e64b1f, 0x4ee7938e0aa555a64b20,
0x4ed938e0aa555a64b20, 0x325373a860ab55e4b21, 0x9c538e08a6d6eb1e, 0x46600a4b1f, 0x55eb9482176ba64b20, 0x9c512a08a6d6eb20, 0x275dc9ee0ab54cea5b21, 0x150640124bcb22,
0x1bd35822c9cf81ffacb23, 0xde9ac17b8fd47ffacb24, 0x6f451a08a6d6eb24, 0x9c51a08a6d6eb1e, 0x192c016a83b20, 0x115640049bbb24, 0x2048ecaab332aa7504d5d000b25, 0x1555599553a826aac8014cb25,
0x8584332ab142a40814c278, 0x5406a80003b26, 0x9dadba94dc7559d5083ba192eb27, 0xbddbc8de435977283ba192eb27, 0xac1908a08a6d6eb27, 0xac148a08a6d6eb27, 0xac11a08a6d6eb27, 0x252cf8d54a2b545555b28,
0x54a59518e2b54c395b28, 0x6cb202555e4b29, 0x2b765950107ad6eb2a, 0x8b1a08a6d6eb1e, 0x8b1a08ed6eb27, 0x17a5540005acb2b, 0x10342aa03aaaa8014cb2c, 0x16814271bf9a5aa82d04b2d,
0x2d0095ab270e85d5000b2e, 0x4002e4ab9928006b2f, 0xeaaceb000b30, 0x177d4b564abb6a83b31, 0xd875021f2482b32, 0x80ac942a58b2482b33, 0x742eaa8b5004b34, 0x81b1ae02d6eb35]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x14c964d4a7fc036acb36, 0x8b1ae02d6eb35, 0x42bb8a93fc9dd42b3e16eb36, 0x25875e93fc9dd42b2f6eb37, 0x4b6bd2a0c9dd42b2f6eb37, 0x2d79dcbb23b4aa83b38, 0x5af3b8323b52aa83b38, 0x10ebd2a3f49daa55e4b31,
0x4b6bda0c9dd4b2f6eb31, 0x2a1ab5e015165a15b37, 0x23ab7c32149fdecb2f6eb37, 0x25b5e94ec85dd4b2f6eb37, 0x4b6bd22c85dd4b2f6eb37, 0xda5212a864b39, 0x4b6bc6c85dd4b2f6eb37, 0x10a417e3cb39,
0x9c50132d0ecbb3a, 0x13382ca0cb3b, 0x8259cb2590ca0cb3c, 0x4b6bc6c9dd4b2f6eb31, 0x373aa34ab1d52a15b36, 0x19552c7904b6d6eaf4, 0x429d7d947d0eb36, 0x8b1a0ed6eaf4,
0x93a4bfa8464b27, 0x1277c118212bb31, 0x4e00925b6ffeb27, 0x1000000000000000e16b75b2f92bbb36, 0x400000000000002e554d692a6797cbfbbb36, 0x128ad53c23ace805b37, 0x20000062b54f0da55676c1124b3c, 0x200000f0215977bb33aacec983ad0cceeb3c,
0x865546b4e8e7b6ffbbb36, 0x8000003865546bddd054c751ffeb3c, 0x865546b4e8e7b6ffeb36, 0x10caa8d628e7b6ffeaf9, 0xa9543aa13fcb4ce3ffeb02, 0x4e008db6ffeaf6, 0xaa82e404af9, 0xa556c34e8d57fd39b3b36,
0x8071b6dd0eb36, 0xc85b45685b3c, 0x20360000ea6eb3d, 0x10b0832e124d555000b3e, 0x86a10cd4d555d55dd0640acb3f, 0x473d4d4d555d55482d6acb3f, 0x409f1b6d6eb02, 0x1b0c14ebbccebe33f5b40,
0x36182377714cebfea15b41, 0x8071b6d6eaf6, 0x236aca932aa53b85b00, 0x1b1874a55d16ef233f5b00, 0x218299516ef233f5b02, 0x1b1874a9d16ef233f5b3b, 0xa94baabba6fd1f5c21eb41, 0x6fc25595950814f20b42,
0x6c93502903ad6eb3f, 0x1060a0ed6eb3b, 0xea82ceb00b3f, 0x4000000da04c3d785dda4b41, 0x171801214b43, 0x100e0ed6eaf4, 0x13241a4b44, 0x208218caff2bb45,
0x2000000000d3860e265264b46, 0x13863c03b1eb47, 0x295052a37ddf585b48, 0x13863c036eb46, 0x1000000000010000000295022ba4b5ffeb47, 0x200000000002000000052a1045796b6eb47, 0x52a0d4920cfeb49, 0x1123c036e7db,
0x295052a37dfd585b47, 0x9a020d6eb49, 0x10caaa1f404eb4a, 0x8000000048000001f2a9d591f412a16acb4b, 0x10c0aeb036eb4b, 0x100eeb036eb4c, 0x201c1036eb4d, 0x40000000003b2ce0a1c81b4e,
0x200000000058b20a70e42fb4f, 0x4000000001af212ca89787293f5b50, 0xa5408ae370c3f5b51, 0x4000000001a5b6a89787293f5b52, 0x12d824036eb52, 0xba4a0ae0d6eb50, 0xbca0ae0d6eb50, 0x179414036eb45,
0x2043c0525b4e, 0x10bc8ee4f7d5ae4aa15b50, 0x17824036eb45, 0x2041c03d0eb50, 0x4000001479d2d554212a192acb52, 0x1020e48b6eb52, 0x2041c036eb46, 0x82dc2e38d6eb50,
0x49049e9cb6eb52, 0x860a4ee38d6eb53, 0x8624ee38d6eb50, 0x138abb1bbed3296fb54, 0x3a1654a4a6525b55, 0x10c4a8dc036eb50, 0x9f4f03d25b54, 0x800000000093820a8064b55,
0x20000000000ddc5ac06525b56, 0x21814036eb55, 0x9c720a70e429eb4f, 0x10841e80c83b55b56, 0x2aa0552d74cae4aa5b57, 0x37b6b506ee90e5261bb58, 0x1000001a0614036eb52, 0x1b30e4161a83b59,
0x100e38d6eb5a, 0x2021c036eb5b, 0x1524001f9eb5c, 0x43994b4eaa11a83b5d, 0x201c036eb46, 0x3e0d2d7cada1eb56, 0x4b2d50529ad6eb58, 0xac96ae05b5a,
0x82945538aa1ba140acb5b, 0x104a436152c807b5d, 0x800c83feabb55dd5682b5e, 0x2002296a5b5dd5682b5f, 0x7400276c09d0b60, 0x203545fd0a6da02b61, 0x15143655595756acfd0b62, 0x2dd08951f7740806b63,
0x2043ea05b64, 0x202a50aca8000081b65, 0x205ea604b66, 0x2659c20b67, 0x54b50a92a005b68, 0x124121db69, 0x4e7508016a6b6a, 0xe83c045db6b,
0x4c00000000581b6c, 0x25d4c9402d20b6d, 0x20000004802802b6e, 0x361808082b6f, 0x2d14fa1b70, 0x192c0f6182b71, 0x32581808630b72, 0x40124820850b73,
0x11867a1b2a805b74, 0xa813b5175c0e3cb75, 0x5e43f9c6b50d65b76, 0x14c940053bdb77, 0x400000000000000000035325075a8a956db78, 0x1d27c21805b79, 0x53215792b51525b7a, 0xbc8292b51525b7a,
0xbc82292b51a5b76, 0x2ea72f0f55122eceb7b, 0xbc8292b51a5b7b, 0x14c9456805b7c, 0x53257852d587b7d, 0x5e45d9c7ea0429eb7e, 0xbc82853fa025b7e, 0xbc8292b58e0db7f,
0x179050a56025b7d, 0x9f4204b80, 0xbc8292750169eb81, 0xbc829275016fb7f, 0x1fb38680250b81, 0xa4ee190a40295f0b82, 0x1790524ea025b82, 0xbc8292b6a825b83,
0x5e43caab16da3b84, 0xbc9ea142d5481b85, 0x19352a28022b86, 0x2f27a852bb86de522bb85, 0x17905256025b7d, 0xc9e75156025b82, 0xc9e7256025b82, 0x1905256025b85,
0x477492b2525b87, 0x7541592b31caa5b88, 0x176bdc3df31d25b89, 0x1b1d42dffa7c3eb8a, 0x42d553b86b31d25b89, 0x36d7b86b31d25b89, 0x25b85bdf31d25b8a, 0x32f3692b31d25b8b,
0x15b7aa9dc3ff1d259e2, 0x477b86b31d259e2, 0x36f90aa371ec2fa1a, 0x12554ee1ebaaa8a96fb89, 0x2a4aa9dc3d75551525b89, 0x2a4aa9dc3d7951525b89, 0xeb5561a87b8b, 0x93a2b87b8c,
0x2e5fd5f487b8d, 0x10b52dd7f51aa70b8e, 0x1f5f85d2a3f51aa70b8e, 0x93a7287b8f, 0x57d619d1baebfa8d53bdb90, 0x2a4c9dc3d5b5152b0b8e, 0x15866fe4bbada99f525b90, 0x363b2b9361e76fb91,
0x46b5537f70ddd6d4cfa96fb90, 0x2bebdd594aebfaa4554fb91, 0x152554ee1bbfa99f525b89, 0x1b02001d6cbb89, 0x2534662b8e, 0x1143d802b90, 0x1d702d802b91, 0x3f638f03dd72dbb92,
0x54a0bb03dd96bb93, 0xc85e523c2b4821b94, 0x4aaa90b615a74a30b95, 0x14f86d969dd5dbb95, 0xcdeac34281b96, 0x29b30fb2bc3ba2bb97, 0x2beeb320367d0743590, 0x53661f60c3ba2bb97,
0x53661f607ba2bb97, 0x53a1f607ba2bb97, 0xa6407607ba2bb98, 0x520bb03dd5dbb95, 0x5d56fc0047e60b99, 0x520bb03dd96bb9a, 0x1f2aa42d969d596cbb9b, 0x520bb03d59d4bb9c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x14baa86d879deaefb9d, 0x520bb03ddd4bb9c, 0x3a077b0eaa1d4acbb9d, 0x2000000337550db03d9552acbb9e, 0xa417607a762bb9f, 0x113209ea12bba0, 0xa417607b2a2badb, 0xa417607ba2bb98,
0x6c0ee4b9a, 0x4954a980022b9b, 0x54c321ec0eab0b9e, 0x54d21ec0f650ba1, 0x25929feae0b8545b6ba2, 0xa95c3d80250ba2, 0x2d3c62ba3, 0x27b8db7b2db650ba4,
0x17d7df509ceadb3fba5, 0x1d25e4baceadbb5ba5, 0x13c0ece08362ba6, 0x566022ba7, 0x8579211d474eba4, 0x4f70ddd685ba5, 0x260822ba8, 0xa41763d358e2ba9,
0x1087ba485baa, 0x94c66d802bab, 0x207b74b479d0bac, 0xa643d8022bad, 0x21923d4a8e2bae, 0xb40f63d358e2baf, 0x674e305d03ba5bb0, 0x2006ba7ff53802bb1,
0x2956aa4ebad514677eeab6d3fbb2, 0x85551d55542fea128ff4e6d0aaebb3, 0x86d6a8eaab2b2fdd1f52d0cebb4, 0x2d4aa8eaaaaab2fea28ff4e6d0aaebb3, 0x235aa3cccfffc8c240ebb4, 0x4300e5547329551aceea55212bb5, 0x16b547555555b553938e7774e7a10aaebb4, 0x8201aaaaafabced8c0cf450a0f,
0x11201aaaaafabced8c0cf42150a0f, 0x4aa2c91efda8e2a0f, 0x1092b8c29141ca55002bb2, 0x8495c6148a3aca85f4c676f55a87bb3, 0x1092b8c291475950be98cec35a87bb3, 0x9545923d4a8e2a0f, 0x11b543f4081bb3, 0x101923d4a8e2a0f,
0x923d4a8e2bae, 0x2a3557a2bb4, 0x41f7bafc62a8ea10b9e, 0x1f7bafc62a8ea10b9e, 0x26bafc62a8ea10b9e, 0x26bafc62a8ea0b9e, 0x5aab09c1b3fbb5, 0x5aab1f543612bb6,
0x2000000f06bf0fa57562bac, 0x26bafc3a8ea0b9e, 0x835f8756ad5df09e2, 0x20d7e11d47779ae, 0x2b4921d47779e2, 0x86915522a85bb7, 0x9732ebff51564aa5b83, 0x26bafc3a8e29ae,
0x4ec1923154777b83, 0x4ec082a71d4770fb9e, 0x470b609cb7f0bb8, 0x4ec1921d4777b83, 0x47ed392150d474eb9e, 0x366b921d4777b83, 0x16ad9c9f5f0caa5bb9, 0x96172462a8e2bb7,
0x5c539211d477f0bba, 0x26b921d4777b83, 0x7c19211d473fb9e, 0x921d46a85bbb, 0x5e4d7243a8e2b9e, 0x9ea709d7562bb7, 0x42b2d508bf31c362bbc, 0x20000035c2b2d39211d7562bbc,
0x65a17243a8e50bbd, 0x2e14be8aa9f556bbe, 0x64d7243a8e50bbe, 0x1938b5a86ad569ebbf, 0x170c1f9bbbc0, 0xe9fe429f753d79956ddefbc1, 0x64d7243a8e2b9e, 0x21dc96ad473fbb9,
0x26b921d473fbbe, 0x20000000000000160000005b00dbcd7bab650bc1, 0x4d7243a8e29ae, 0x3601b6ade9650b83, 0x1549c96ad479d0b9e, 0x153c96ad479d09e2, 0x64d29243a8e50b9e, 0x20c96ad479d09e2,
0x64c092d5a8e50b9e, 0x56600022bbe, 0x32d392d5a8e50bbc, 0x64192d5a8e50bbc, 0x4192d5a8e509e2, 0x83243a8e509e2, 0x83243a8e2b83, 0x1064b0bfbac,
0x4d4bae5263cbbbc, 0x4c31f651ca550974eb0ebafbbd, 0x6450a453c333a55002bc1, 0x804630a453c333a55002bc1, 0x496ad473fbb9, 0x1d0b7bb0c84325fcfbbd, 0x49f065473fbbd, 0x49f25473fbbd,
0x20c7e4dfb98cb23f3bc2, 0x20000163414d081bc3, 0x5e09402c15002bc4, 0x403a550a451f743a55002bc5, 0x7c1a53451f75a550025b1, 0x4936d473fbc2, 0xe8075fcd14a395d69540aae30ce202, 0x106ebf80170a82550bcc63571fde202,
0x190a8fb73425bb5bc6, 0xbe9ea080003bc7, 0x921d473f202, 0x130801fa4805bc2, 0x40f31d42005339d805bc8, 0x40f16d90499cdd4e13a8e2bc8, 0x812fea14b641655002bc9, 0x4ff243a8e2bca,
0x2078014548423a8e2726, 0x207800948423a8e2726, 0x25f243a8e2a0a, 0x4e00400bf2423a8e2bc8, 0x800948423a8e2726, 0xbc01248050bc8, 0x100600385214c866d0aae1e9, 0x400348423a8e2bcb,
0x8500f09216a5a2bcc, 0x2148423a8e21c6, 0x148423a8e21c6, 0x42075454fadb621e9, 0x4028522a564c33252a87d7fdf762726, 0x4028522b6d7574a550faf9fa5a45, 0x1559912af6a50641b77a51, 0x4028522a564d75564a550faff9362726,
0x26118d370f95657fe13ef650bb7, 0x74a6de80d5002bcb, 0x14843a8e22e7, 0x812d02b23eac800470c, 0x80329928000081a51, 0x846f253de47080781bb7, 0x1083ca7c32b3b804b62bcd, 0x811ab26be785c2b1bee2e4af0bce,
0x11643e002bf243a8e2bcf, 0x42c00492943a8e2bce, 0x2a008554a2de5c0f62bcf, 0xaed6b6307de47080781bd0, 0x40092943a8e2bcd, 0x23d295d3f050aac340eab0bce, 0x4784fc12ca56f564140caab013b, 0x85015908000081bce,
0x210255c2295fc0f65013b, 0x7403558006ab0bcf, 0xc80550190dd6a807bd0, 0x80e842ca555c219dd4074b650bd1, 0xf80c1ff02aac01aeab0bcf, 0x5f41652aae10ceea59f4b650bcf, 0x12943a8e213b, 0x101c7a1647555555df6a80c0ea0a,
0x21950b23a740040ebca, 0x404e8591d5555577d2aaa1e4cea0a, 0x200095b14275f757ff79575fbf70a0a, 0x2000db14275f757ff79575fbf70a0a, 0x1243a8e2a0a, 0x290c200427bb6, 0x20206c05d650bba, 0x9f6f4ab8250bba,
0x1f68fb6b5e50bbb, 0x3e01bb6b5e50bbb, 0x9f6f4a8e50bbb, 0x13ec3a8e50bca, 0x219ce63503bcc, 0x43999d571ca99d657423d0bcd, 0x150b55092905bcf, 0x832db1ca932af5d0bd1,
0x14e80e0c87bd2, 0x2ed3bca8ab2ab9d0bcd, 0x1769ffd6b2ab9d0bcd, 0x2e0ffd6b2ab9d0bcf, 0x250069287bd1, 0x20290c1d650bd3, 0x40cffad655650bcd, 0x5c1ffad655650bcf,
0x44ffad655650bcd, 0x44ffad65e50bcd, 0x896ad65e50bcd, 0x95437a7556508f1, 0x41e90a4aa59b755b92, 0x1121d65e50a2e, 0x1121d6da50bcf, 0x432692aeea555abfafd9eebd4,
0x5eb6ad47bb0363, 0x10000007992aa5c124a00bd5, 0x896ad47bb0363, 0x6ddc0b7481f90ebd4, 0x112d5a8e50363, 0x2243a8e50363, 0x113e925201a63, 0x103508f655296508f1,
0x536552a8e50abc, 0x8e7501b62bcd, 0x817d2e968e50bcf, 0x80bbd365339650bd4, 0xacd0f6515e50bd5, 0x41c3ff765339650bb8, 0x642e079b254b75b0bd6, 0x1b2a547bb0acd,
0x83ea8103ceaebb8, 0x101b654a8e508f1, 0x2b1c58e50bcf, 0x219540072aebd4, 0x13812f33a8e50bd5, 0x1319ac25061ef0ae2, 0x325f084792aac72aebd6, 0xc860e1d472aebd6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0x860e1d472aebd5, 0x20000979085ee4bd6aadaa5bd6, 0xbac3211c329650bd7, 0x400007704243a8e50bd6, 0x6561ef4a8e5098d, 0x654e11ed59650ae0, 0x2e2c9439004bd8, 0x3e35bc8d7c66aaaaa80657d,
0x27757826aaaaa806bd9, 0x3f2eb184792bc72aebda, 0x1700002db8c97aaaebedbda7bdb, 0x32eb184792bc72aebda, 0x8121d472aebb8, 0x8000001b403766a8e50bd6, 0x10aa83c3a8e50bca, 0x10c83c3a8e50bd6,
0x15d700072aebda, 0x21d472ae952, 0x9cc301eae43b91bdb, 0x5454aaaa657ecdca1ca8407520bdc, 0x10000000000000000000000000000095152aab2134cac8555508082bdd, 0x2f5bafacc8e4350aba766c153dbdc, 0x2b55f9b85fd64350ab9aca8ae96dbdd, 0x2130143a8e50bd6,
0x19b0143a8e505a7, 0x230143a8e505a7, 0x5e01aaaaa806ae0, 0x40fd027b2000636c, 0x2e0043ab825036e, 0x400fd027b20006395, 0x106fe928007bb8, 0x459500d555542fc50bd6,
0x22b450032a07aca806bdc, 0x1174dde6c10d555542fc50bb8, 0x74dde6c10d555542de450ae1, 0x26ef2eef9d9014af0bd6, 0x200001d4a5d1f63587bdd, 0x9bbcd821caaeebdbe5e450ae1, 0x195306943a9c250ae1, 0x19706943a9c250ae1,
0x800007485747d8d7a5992dae2, 0x170694a1a9c250bd6, 0x1706943a9c250a33, 0x8000017485747d8d7a596dae1, 0x12a8a75d90721f2bd9ab, 0x2e0043a8e5098d, 0x1977141ecd817bfbd923, 0x19771abd9072f2bd923,
0x100e1d65e508f4, 0x201c3a8e505a7, 0x43a8e5027e, 0x10000480000e923, 0x1731d40e3a839ab, 0x250068675690002a2e, 0x6c2948eab29682cea33, 0x4b900d555552d1412a80,
0x2b2a90c86aaaad68a0cea33, 0x2b3201aaaaa806ae1, 0x320f600003ccebd6, 0x115566555f210000bd7, 0x138ad90000003bde, 0x8081ea00002bdf, 0xa64016ee00004be0, 0x2152c829003be1,
0xb556fe0000000be2, 0x16aaca000000013a, 0xa55a012d00713a, 0xa5baed00006be2, 0x2020994caa800281be3, 0x2aab000155be4, 0x195ad800355be5, 0x92d7dbe6,
0x64a9087246ae4be7, 0x1779016541682be8, 0x200000000000000016a062be9, 0x4fbaab270740122cbea, 0x8e4a49540554dbeb, 0xce94525cd081bec, 0xadfbca5001bed, 0xc829292c1aebec,
0x955e482bee, 0x641497d0a642fbef, 0x250c14d081bf0, 0x6415457d06642fbf1, 0x1905252185bec, 0x190525206b86, 0x372590912d6abbef, 0x232c9c9b12f53dbf1,
0x54379519290843d7bf2, 0x8cb272520922624, 0xcbde4be93296cbbf1, 0xdc964aee55dd70c70bfbf2, 0x8cb275152122bf2, 0x2b73ef2127461c830bf3, 0x32568bb65c8610bf4, 0x6e7de42ba9d1ae65a70bf3,
0x6e4b275152185bf5, 0x529f95141aac81bf6, 0xdabfbc9d7e195a82a5bf7, 0x2a5977f0a6f42c81bf8, 0xc97c14d081bf9, 0x135754c8771a5595f0bfa, 0x8cb275152185bf5, 0xcbca4a87bf6,
0x8cb27515206bf2, 0x8caf51520688d, 0x17195d2e1802bf2, 0x373eef25206bf3, 0x6e4af25206bf3, 0x656af252185bf4, 0x8c2af25206bf4, 0x8caf252086624,
0x2b77ef2172521921bf5, 0x8caf25216188d, 0x8caf25206624, 0xa92ab25218e288d, 0x423a5406beabbbf2, 0x5f542f6e6dba9c732d53bbbf3, 0x4284db75295565523bf4, 0x8ef25218588d,
0xa8ceab252082cbf3, 0x209d44abdfac956abbf5, 0x8ef25206bf3, 0x200001234e4d9d98e54e7dbf5, 0x2000013a04e4d9d98e567dbf5, 0x419183ea1a96dbf7, 0x155b5e974aaf6a9463bf8, 0x5566d6a7252083bbf5,
0xaa8caea7252086bf5, 0x200000000000000012a14e49ce576f4dbfa, 0x200000000000000012aa6a9c939caec3dbfb, 0x155021b6581bfb, 0x400000000000000025429c9dd93a80dbfc, 0x15d144aea94c6aa2efbbbfd, 0x800006ae8a255dd5fcc6ab26b3aebfe, 0x200000000000000012a5ba9c9d599585bfc,
0x57cf2a155dddf4aab2a95ebfe, 0xaaf9e56cb571bcac55ebff, 0xaa8caea7253202bfa, 0xe8a9d0a8009ebfc, 0x108525206bf5, 0x21d7ac971abc6adc00, 0x43af592e35780dc00, 0x1752ab4ba55d1abc5bdc01,
0x84b592e35780dc00, 0x554285574abc5bdc02, 0x4b592e35780dc00, 0x956ca185c03, 0x2a93b85574abc5bdc01, 0x2f633bca4ad4a52a3c02, 0x152aa8c125f499fb6fc04, 0x829295780dc00,
0x82929507d590, 0x5429c94aa526ec00, 0xbab8db292b529dd54cbc01, 0x325b84e81dd6cbc05, 0xaf8367246e185c06, 0x105252a900c00, 0x10dceb8cdb1a65752a3c01, 0x105252a04c00,
0x1751af5b5d4b65215c07, 0xba8df25cef6ff525c08, 0x1754b67c91bbdf8a5c09, 0x210c6e706c0a, 0x2ea969c91bbdf8a5c09, 0x1087f6e06c0b, 0x85092371e8a5c0c, 0x17b1b64d2ca7752a3c0d,
0x10dc8c66d8d32ba9597c0e, 0x1b718c66ab8ddf7455557c0e, 0x1082923778a5c01, 0x124126c09, 0x2d68557bf4c13dc0c, 0x41497d7782dc0c, 0xa85392a5787c0d, 0x829237787c01,
0x1f05246e00ec06, 0xa46923d1429eba9, 0x105246e00ec0c, 0x20000000000000000000005d80374b41533adc0e, 0x36e318f571bb9c756dbf8, 0x105246e06bf8, 0x10525206b86, 0x2ba76d393654bb81c01,
0x800006ae9db42abb8642abb7ea3c0f, 0x3327695392105f46bc10, 0x86754008522bc11, 0x15593b69c90fa5dc6bc01, 0xfbf64dbd1a5dc6bc0f, 0xa65461c87c10, 0x1972ce4bbaf865dc6bc12, 0xaaddb4e4bdda86746bc01,
0x16b40c4b81c13, 0x1b9b69c90f86746bc01, 0xabdcb42abf9da86752a0bc14, 0x36369c90f86746bc01, 0xa8539216dbb81c0f, 0x10986b26dba94abb7ea0bc14, 0x664e436b3212eefca996bc15, 0x642a5d4956357590c16,
0x10a4067b52c17, 0x1551bce4eadaa746bc07, 0x3679c90fa746bc01, 0x148556487c33b66bbc12, 0x13ce4bc9f8676c1bc14, 0x200000f7525564f9da867740bc15, 0x13ce4f9f86746bc12, 0x279c90f86746bc12,
0x279c90fa746bc01, 0x1000000000005b26424b87fe65d43251c12, 0x400000000003c9908cee3c95e2c14, 0x1dd7a8254376a1552ebc15, 0x1773c24b86d4fea15531ebc12, 0x8000003891e13b85d427c14, 0x800000000003890da39dd427c15, 0x450e84a01ed6c16,
0x333a19d532a421ad6c18, 0x200000000000000000001c0e48022c18, 0x80a13ffae40922c19, 0x100000000000000000027d229a56420caf2055ecaa095b, 0x8000000000000000000009e7f5c9e64b65cb95b, 0x4f3921f16c1b95b, 0x1748614805b7f, 0x26c9fd6bd9f7d96acbc12]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x54284557fdd9f7d9552acbc14, 0x4f3921f146b95b, 0x93a584d1c01, 0x173c2abf9d94ab2b21cc14, 0x279c90f8ba7f1c19, 0x815087ecbaa5595d95957c1a, 0x4f3921f17451c19, 0xe9546b6a93facedcc1b,
0x4f3921f145d1c1c, 0x1d33ce4d965aaeeba11b7a, 0x9e7243e2811b7a, 0x4f393e7e2860c14, 0x4685b7529575523c19, 0xb96b322abbabf9655552e10c1d, 0x4f3936fe2860c1d, 0x9e7243e2860c1d,
0x9e7243e281c1a, 0x2ee784292f8ed6abc1d, 0xba9e5d28de533a9592abc1e, 0x80000000000000000000006c5092e05f57c1f, 0x1000000000000000000000f3b1424b9dcebb72ea3c1f, 0x13ce484181c1f, 0x5e47084aa90373662c20, 0x4081cbc9237d7c21,
0x191c2e4818c0c20, 0x276284557d79246ea3c22, 0x95ec7ad7642375377c23, 0x15b1424bebc9237597c23, 0x100000000000006800000908072aeaa7e9d7754fc24, 0x2f6284557d79246ea3c22, 0x800000000000000000014c0c97fd246f60c23, 0x200000000000000000005242ff49dd6cbc24,
0x13c2e4818c0c20, 0x179064a807c22, 0x2f62c92a959246ea3c23, 0xba800d594bc25, 0x1b1652153bc9237597c26, 0x2a042def93ab2a0bc27, 0x2f62c92b639246ea3c23, 0x2b6385b1c93aeea3c26,
0x19b1e774a77b1e45c28, 0xee85575fd4593f592dc29, 0x363cee85575de4993f592dc28, 0x1b3001e4abc29, 0x155b1e495571d8f636dc2a, 0x13ce4818c0c23, 0x66c702b6077762c26, 0x556c739239242a2abc28,
0x556c739239242a2dc28, 0x2ab63fc923924a1acc2a, 0x556c739239242a7c28, 0x2ef2381557df242aaa0bc2a, 0x191ce481841c2a, 0xd99e7240c5cc2b, 0x1752554e48e49f77dbc2c, 0x1d91ce48181a1a,
0x19b1fe49187fee0cbbf1, 0x36384557d7265e2b9f, 0xd8e1155f5e49f7554cbb97, 0x19b1ce4ebc93ee0cbb97, 0x2ab639c91c93ee4bb97, 0x200000000005b0d47beaa86754aab0b9f, 0x191ce48181b97, 0x3a29c9d7924af0b9f,
0x93a5820fbf1, 0x2a76289719b929533fc08, 0xe8bee6f3da9255533fc26, 0x1d142e4ebcade5e2c2a, 0x133ce48181b9f, 0x3e07fba5eaa62c08, 0xfcb47efbecaaa62c08, 0xad839240e0fb85,
0x26aea285b1cb97caaa62c26, 0x15095742dadcbe5552afc2a, 0x4f3922e42fb85, 0x9ad8a16fd65cbe5554fc26, 0x9e7240c2f9fd, 0x1f041075427c2a, 0x26b6285b1cbecaaa650a53, 0x83e7244d81c08,
0x3aa619c95b9f4a7c2b, 0xa9fa767c95b865d1bdc2c, 0x153f90e9c93a925d1bdc2d, 0x9e7244d81a53, 0x153f90e9c91c83257bdc08, 0x549d7092315643ec2c, 0x10f4e48181c08, 0x13ce48181a53,
0x20a48181b87, 0x26808082c2c, 0xe82d4fa1c2d, 0x2ed792f533921c2e, 0x3eed36d954570b85c2f, 0x6daf24585c2e, 0x2e7d52c94db655b3aadeaaa30c2f, 0x250cc72a805c30,
0xdb5e4802c2f, 0x96401eb3ccc31, 0x10dc8324486c32, 0x2aa55595f755187cec35921955cc33, 0x554aab2aa15518249d556fd5cc33, 0x15094a1d2ad8d5561f5555cc34, 0x564ab2bef230d506caecc35, 0x94aa5280d406c36,
0xaa55655426e3f5dd2ab5556e95555cc34, 0x154aacaa84dc63d3c6aa697dd553ccc37, 0x154aacaa84dc63d3b2ab5556e95555cc34, 0xdc8324486c33, 0xd8b24486c34, 0xdb8524e0b2c37, 0x53276a15705c00790cc38, 0x4000000000000000000057abca5d4e71accb422caaaacc38,
0xdb85242c5c38, 0x4205ea8fda5350c39, 0xdb852540d2c37, 0x3eee519b60e92dcc3a, 0x1b70a4802c37, 0x250466d802c38, 0x10a94091bdc3a, 0x100277557540b5d0c3b,
0x7d6af485c3c, 0x5433aa192a705cf32c3d, 0x155053f6a52e80ce9abdc3e, 0x5576753eb6b5382ddd32c3f, 0x1007d3caecea81c50c40, 0x8a001d5043c2004c41, 0xd9252e8324996eeacb42cc42, 0x14857579f518e66d5d4eead973b29ec587,
0x8355332ab6e537d93613d054150c42, 0x82a54997573aaee5f55d4ea6abf575f7350c42, 0x107680003d5a00c43, 0x456a800003c16c44, 0x3a38395555b2bee5339babb9beadadfa8aaa9950c40, 0x16c8e780c5fd0a6c3aa00c44, 0x8be0e90aeae751cdcbeaba8755672aa9950c40, 0xd8b240f32c3d,
0x56c11666ec1d5541c3f, 0xa8bfa959575517cfd0c44, 0x36b67eafc1701ec45, 0x6d6cfdd68012c44, 0x1517f52aaaaead09d0c45, 0x56cfdd68012c32, 0x1309f74c185c44, 0x15133277bbe0c2aaba1c45,
0xb9fa1017421c46, 0x1004d8bd684012c47, 0x2ebef2304951a6acacc48, 0x1004d8bd68012c47, 0x155b79183eb16e1daecc48, 0xd8bf58012b62, 0x2006ebee7504e351a2caecc48, 0x1b1648012b62,
0x1b164802c32, 0x9320ed5583c3d, 0x11564033c83c47, 0x17b501240f3c49, 0x1957b2cac95a9bd2970c4a, 0x3261f025d4369550a9ccc4b, 0xdae8c32410f51c4a, 0x2aa0a87655246edfb70c4c,
0xdae8c3240f51c4a, 0x26100210d83c4c, 0x1f5d0a486011c4d, 0x151f677f6150c952ba1c4e, 0x155b07a76929ad9badf42130c4e, 0xdae8524281b51c4f, 0xdae852428b51c4b, 0x261702654d569550adcc4f,
0x86bdcaccaa9d5642a04eb40ec50, 0x33ef27eeab215282a075b24acc51, 0xdae852407951c4a, 0x155707a765529876c3aba1c4f, 0xdae85240f51c4a, 0x2ab60f4ed2535b305f42130c4b, 0x155575b0276555d982f53b51c4b, 0x2aaaeb604ecaa0a982b57b51c4e,
0xaab8b53b2a8a6b23acaeadcc52, 0x106b554caaaa555fdd2a805c52, 0x412082d0d95d57b5bd0a8b22aac29d, 0x41c1686caeabdade85555b22aac29d, 0xa65b2aaaeb66ae954a6eaa63dbaaaacadcb1d, 0x29d6894c9656aa50375b24acc53, 0x532d955755b3574aa595537cdbaaaacadcb1d, 0x557dc635529ccc54,
0xda80927b0f51b1d, 0x469e552a3abfdaeeac8ce40acc4e, 0x148baaeab66ae955766b250faacadcc4f, 0x15ff3964979456dcb75, 0x1b501241d0351c4f, 0x2b2d3f755b3574aa55f5b595fbd5951c53, 0x4ab2d0baad9abbeea55f5b3b5fbd593c52, 0x66f5203bd57c55,
0x4ab22aabaad9a2abfafadeafdacacadcc52, 0x7fc5241295d1c53, 0x52d93aaa9554752daeeaace40acc56, 0x134f0c000da102c57, 0x20e55917d554ae72eefb76b6aebebbf6a4aacc57, 0x1b5012410f51200, 0x5c04953aaa743a11b1d, 0x20356ae94a595daa642293,
0x1b501241c951293, 0x1b501240f51293, 0x923925f338491b75, 0x65c0495cbec91b1d, 0x17021b017421b75, 0x12b86914fbff25487903c4a, 0x3211567c5002c4b, 0x5644a42aae3707c4a,
0x12a42902ca9002c4f, 0x861435514a90cfaa9bd8e1ec52, 0x1b5012470d1c4a, 0xa45d5575246765514d57a5509ccc52, 0xb9faba55f1ab9eab21c56, 0x1d4c97575fd74c6ae4facac9ccc1b, 0x32a992caae957c6a6a4daaaaacdcc1b, 0x45a82b5568004c57,
0xdac97e48031c1b, 0xa6542cd82c52, 0x2b3256c964f2add047534bd0595, 0x8fa5047b405d010cc58, 0x47e9969d5552bb6171957f4634acaac595, 0x20a65a75554aedaebfa957f4634acaacc59, 0x52285d556ffced74abe9579d30fadb9ccc59, 0x100a2f853b6dd04c5a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x7c0aaa7154e1481c50c5b, 0xa45d5755590ad9dae957c6f7b261751caac595, 0x3a17406100c5b, 0x1b591248031595, 0x1f3ea532a299e4eca51b1d, 0x36a0248031293, 0x36a04248a100595, 0xaab9faba55055c7d555b52b1d,
0xaab9faba55055c7955555572c1b, 0x410007764bd04c54, 0x41e2bf76547d04c59, 0x102caac819931c854d47ef60899504c5c, 0xa9b610d27383c5d, 0x5557cf931c85d552af6092155504c5c, 0x574a10920a8ff412c5c, 0x47a040000f4501c3,
0x407a040000f450c5e, 0x406404c80003c5f, 0x323da1644c879242006152, 0x36a042482a00152, 0x36a04248202152, 0x4268329d029156d6c81902cccc595, 0x21905de814cb57256c81902cccc595, 0x2026f40a65ab92b64d59082cccc150,
0x1bd02996eaab9ebf6515cb0c9eacc150, 0xda9e324125a02a7, 0x2702996eaab9eba765505cb0c9eacc150, 0x193b8905a4eefa155b6f8c5955028a, 0x194ab5a0006a0d5552595, 0x41d22eaaba96ba765505c1b0c9acacc150, 0x29264a3400075555028a, 0x1b53c64820a0150,
0x5e75ad9afba5506e9caec28a, 0x36049dfb7fab6a4bee95402b3a602a7, 0xc834537555707f6a15054c17d9509abd595, 0x5601b6a024820a02a7, 0x32eaaae0fed4a0a982fb2a1350595, 0x102925a96aaceb801e765c8de, 0x201b6a024820a028a, 0x75a0931fad32a7,
0x655a0b1b8f2b2538de, 0x9292929141ca0050cc1b, 0x41c2555d497f256e5ee9eecc5c, 0x3273b869165555aa9f06705b350c60, 0x8326b869165555aa37f06705b350c60, 0xa82a37d3bdd09c9755dd3c61, 0x8320c348b2aaaf3e77f06705b350c60, 0x20e90565555d5457d3b2a82e4fac9eecc60,
0x36a024820a028a, 0x10c837b004595, 0xdad8a32410f329d, 0x203551c27524e9140acc50, 0x2000d4002c0acc51, 0x2f0adb4aa4195c240acc5c, 0xdad872410f329d, 0x104fd01c13c60,
0xb403a96555007c61, 0x202d68d997952f654a5aacde413c62, 0x75ed0555f51a77c68f3293c63, 0x5a36555e5469d952a8eab39794dacc62, 0x3697008d469fb2a805c63, 0x16bd2d9d5b552fdd5fd43c0acc63, 0x8e0023e4a7dd2a805c64, 0x6f4056f4c9656aa53ee95403cec65,
0xda80920923dec4e, 0xd86894c9656aa539de98d403cec62, 0x1142d24fa82a57958005c63, 0xa802a64b33aeaa539d9d98d403ce67e, 0x1256740125550f4806cec62, 0x40064a7dd2a805c63, 0x4000099004c65, 0x2004a64b33aeaa539d9d98d403ce67e,
0x10805955f25000012a, 0x966c7224064aaa6d52a52000c66, 0x46ed0d182a5f58005c67, 0xda8092087de200, 0x3600d5056a90000c4e, 0x15801aa9656aa50000c68, 0x46a95a0a86b53bdc69, 0x23575dc2a8cb5991cc6a,
0x155513aee63055d41acefcc6a, 0x11800c2ee906ebbbbdc6b, 0x1b5012410f3200, 0x563a82794af853a164ccc29d, 0x8aa90d54a7dd2a805c6a, 0x5215d554a357d5abca55666ccc29d, 0x36a0248202129, 0x1b367400b95212a,
0x3200155540001ce29d, 0x1b006b64c6eaa539d9d98d403cac67e, 0x8034531baabf9cececc6a05caaaacc56, 0x2aaa0a840d540152c58, 0xda83f240d4c56, 0x1b501240d4b1d, 0x36a0424802152, 0x320380e400070ccc56,
0x32485d02bb6f27592c852000c66, 0x9dda80eb42d60c67, 0x9dda85dd680a067e, 0x192428d56aa854d5a095042eaaac5c8, 0x12428d56aa854d5a095042eaaac5c8, 0x13bb501d680a067e, 0x1db501d680a0593, 0x1b501d680a0593,
0x36a02480a0593, 0x41ef4503fd3ac67e, 0x36a024802152, 0x36600215982293, 0xa80922cd7593, 0xeb8c2a93b2a9fdcae9d57c49, 0x150124077593, 0x2ee154217a56999519744ecec49,
0x3a5da8437aab3321759dd9519744ecec50, 0x8010a54e4a807c62, 0x742ce8e7555c377fabeaf9e8375d05c7, 0x4000000990cc49, 0x409681d1f54000eaccc50, 0x2123a8093a6865c7, 0x40087476a81e10c66, 0xa8093a6865c7,
0x2dfb1faad675436b4dd5e795b0ccc67, 0xeb5250af754000caaccc6c, 0x75a9284afaeea73bd0aa9dd54c62aabaeaac2f6, 0x2df12eaeb3aa7f27cdd556fd32ac2f6, 0x16fd82ab539d80dd5c32f5b0ccc50, 0x16a64db5909c3da84a2ca9ccaacc67, 0x8016a55567556b213ee954f096610c6c, 0x3204b41594ebac85de4beedcb30ccc5c,
0x204b41594ebac85de4beedcb30ccc5c, 0x205b4000034cc6c, 0x1007bb2f080dd121027d, 0x207ae85244862f6, 0xac007b555593d95ba9686ff0aec5c, 0x2dfb9d0c8d6fddba9686ff0aac2e3, 0x40f501244862e3, 0x8d290a94948052f6,
0xc8ee4aab3aeb7ee1dd2a805c5c, 0x20c8f5cb6371977c90baa9a5d23cc67, 0x1501244862e3, 0x5460f0836a960a105c7, 0x77fd3275d08a48202c34, 0x5b6a955bd55900010ccc5c, 0x7d2aa75d0a4802c34, 0x8caaa75d0a486015c8,
0x1b0052ac964eb2a13ee9540b0ccc64, 0x27800e400070ccc67, 0x4014ab3b337ab2a13ee9540b0ccc64, 0x3bb32759508a482025c7, 0x1376556f43eb5405cec64, 0x21592eca0d7f280b52c6d, 0x8caaa75d0a48025c7, 0x8cb275d0a48025c7,
0x10635d0a48025c8, 0x11835d0a48025c7, 0x9e32540c04ec34, 0x1035d0a4802c4d, 0x15d0a48025c8, 0xdaa95556aa53ee9540b0aacc37, 0x943d29404e585c6d, 0x11a56a0248025c7,
0x276aecb272425b861c6e, 0x20aa0248025c7, 0x2a0248025c7, 0xeb7746184a5015c8, 0x85dc07fd3acc6e, 0xb7564ecb2724360b82c6f, 0x927a1b4805c70, 0x92e30a490782c71,
0x3a59d78675b685c72, 0x32b25dd1867b53582a3c73, 0x252564ecb2724360b82c6f, 0x40aca932a146785c74, 0x8184ef242585c4d, 0x11836b26f55392b1c4ec74, 0x80852f240433ec75, 0x11836b26f9392b1c4ec74,
0x818ef24258588d, 0x66c6ab2aab3b3a1d37a9dd55caf553aacc4d, 0x1599d9d0f867b5907c6f, 0x3a284ee5bbb765341d3ec72, 0x1031de4840288d, 0xaaace8ad365c5feaec4d, 0x74a94940e355acc6f, 0xaaac977461b55d2f553aacc72,
0x2aab3b3ad3b4a555ef5551aacc72, 0x1d2400b0bdc73, 0x10aaab2765792397c82c72, 0x42aaac9dcecaab873670153aacc74, 0x85f1cda4802624, 0x8092ab2467861c72, 0x1031de4802624, 0xb8dc94940591aec72,
0x642a1f98b05d1ccc74, 0x17b25a48c01c75, 0x155b76ea4a1dd041549cc76, 0xbaadbb5276551be86f549cc76, 0xad8c37e76551bca82d551bdc77, 0x11aa77a9d2a86b53bdc78, 0x1013b3b4ebfa86b53bdc79, 0x3a925e7d4dc7a,
0x20dd564c3592391c5dc76, 0x5cd2c84a1fe283c77, 0x9ca2cce85c7b, 0x15592b40ebbca9b98353aacc7c, 0x8c97d56c85c7d, 0x17068af2c8070ec7e, 0x42b930497df900ec5d, 0x215c9e9491fd87ec7c,
0x8345796403ccec7d, 0x2026542f6c09d0c7f, 0x224219fdc92ee504ec80, 0x8308292fbe02c81, 0x5a2c95400074cc82, 0xb526854dfb79b979a2aaaaaacc83, 0x10610525f401c81, 0x100424afca6850c83,
0x43da13aee8557f400c84, 0x3e032b965be15c054cc85, 0x20c20a48c01c76, 0x2193b8046b8eaae107d3acc81, 0x64007c2d7f897aec85, 0x217bc1baadb4bbad0f89d3acc81, 0x22ddaadac6ea128582c85, 0x190a83b025230c86]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x4d35755932cde4eca28e7d5cc87, 0x85ef06eab26d075a1b1c4ec81, 0x9a1590941a283c88, 0x9aeeab269184ed208a9951b9cc89, 0x42f7830f87d6802c8a, 0x207676671fa86b53bdc8b, 0x85ef06105d6802c81, 0x4d357559358664eca28e7d5cc8a,
0x1194015d07676673da86e553bdc8c, 0x10e976043a1c8d, 0x204005256404c8e, 0x5ef06105d6802c81, 0x46524d357559358427655d75b50dcaa3c8c, 0x86a0b7524f430d802c8f, 0x11bde0dd564cb193ab6382c8c, 0x11bde0c20a4802c8c,
0xbd92df5802c8e, 0xc84a1d94e2c32a1c8f, 0x4234f575593343ebd5b1dc7c87, 0x1492e36ac52d9407ccec7e, 0x42f484efdbe9efac211c7c90, 0x754a71bcfa1c91, 0x5ef06105241c7c87, 0xbde0c20a4802c81,
0x14b4006d1805c87, 0x4ee906eab62cecaa7b50d4ea3c85, 0x4d35755935a64eca28e7d5cc8a, 0x5e0c208a4802c89, 0xbd86ed241c7c8c, 0x2e3712ba59074aa35b50dcaa13c90, 0x27718975d77e9e921b1dd45c92, 0x5e0c20a4802c81,
0x2a16eab6b1f9d9546a05c32a1c85, 0x542dd56d63093ab6382c85, 0x203ba938de7d76c89, 0xa542dd564d66eb2436382c85, 0x17b0dda4802c8a, 0x542dd564d66eb2436382c90, 0x107f94c1275402c8f, 0x10412eb930fe9546a04fa1c92,
0x1bdb39721f60807c93, 0x664aaaba0628b60807c94, 0x826b06eab2e737df256e082c93, 0x20c21864802c81, 0x46ac84aa3d6283c8f, 0x20c20a480288d, 0x19b75f3e9da4150d6a70c76, 0x19dd568c9587eaec81,
0xaaaceaaa57c958dd3acc8e, 0x15dd96aa45292555acc90, 0x55567554efba905435aedaec90, 0x1021596c80003c92, 0x1794dd0eaab7c9955b1c954c93, 0x85555977552cf92b1c4ec8e, 0xeceaac676551fa86f69cc90, 0x3e3e9401ed54c93,
0x740864a60b56765512b61bebdc94, 0x81dd2f5ad241a831dc94, 0x40d7f63515418131db7d, 0x819da324077c94, 0x20608c64802c95, 0x4dda950436973b6a95904c96, 0xaf42e83d68004c97, 0x456a742cab4f2a0002c98,
0x20608a4802c8e, 0x2b36f9552c996552abd9005c90, 0x8a195569e552abd9595b6e8dd0c90, 0x10cc8373571a842b5756e836b21b7d, 0x366ea914abb957d0c90, 0x3a17400610c95, 0x40f5c5f255a02c99, 0x81eb83255a02b7d,
0x418345f0b407cec99, 0x406a84ea528d406c9a, 0x75a55d2c80c504c9b, 0x103d7064a800b7d, 0xc854209d9401d5cc9c, 0x15556c8fcecaba5512aaa1c9d, 0x151aa77a9d489591ccc9e, 0x100f796aa878ad680caaec9f,
0x8555597792c9e92e63f482c4d, 0x467acb643ae0002c4d, 0x8555597792c9e92e631c4ec4d, 0x10aaab2ef2593d25cc6382c4d, 0x2063064802b7d, 0x6ec00b21280003c4d, 0x4c77f56a9c52d9407ccec78, 0x360059094000bd0c7e,
0x40c3ffadc1e0c9f, 0x8187ff580a0c9f, 0xb4321d552c292800aeccca0, 0x1030fe480a0c8b, 0x1030fe4802c8b, 0x2060a480288d, 0x1f0c61254037c9d, 0x1f0a1254037c9d,
0x2aee607aeb65ceb0c9f, 0x3a90bb84036b4eb0ca0, 0x1f0a124077c9d, 0x1092d242c5c9f, 0x10a124077c9d, 0x1083193a0b7ca1, 0x1093fe4802c8a, 0x210524077ca2,
0x861193a0b7ca1, 0x86193a0b7ca3, 0x450bb9fadd291fa8955553cca4, 0x8293a0b7b76, 0xaae9d82bba55d489595cca0, 0x43aaac9df8d7c9fd1c77ca3, 0x9da324077c69, 0x170edc75575516eddc6a1c81,
0x106324077c69, 0x10524077593, 0x49973d27c03c81, 0x4997f27c03b5e, 0xfad642861c81, 0x932fe4802b5e, 0x98f77a96ec8007d2c94, 0x1f15baa50ffd07c96,
0x98ca552e80003c9d, 0x75dee7a48202ca0, 0x75defe48202b7d, 0x8defe48202b7d, 0x7c5684a1fe283b7d, 0x2011877e128679773b378e4bfa5aaecc94, 0x817f241906c5d, 0xae4f4a4befd87ec0c,
0x41b02fe48202c0c, 0xc9cd997e402741c7c, 0x102fe48202c0c, 0x102fe4802b5e, 0x5a7d5795ccaac6ae1a5c334cc5d, 0xaa4e1795ccaac6ae18ddc334cc94, 0xe943f24be01624, 0x10141b5a943774aa05acaaec94,
0x1005b5bd529dccb3ea77a155b5570809eaaec78, 0x45397be48601624, 0x4d6090ab2ba95f85d30aacc5d, 0x4597be48601624, 0x97be48601624, 0x97be4802624, 0x10fe4802b7b, 0x20033bdaaedb96416aaef47eaaacc78,
0x81203aaaa0003eaaacc80, 0x103019d538542006cacacc84, 0x19d0101aa584004cec8a, 0x6ed33270acc856fc607caaaacc8b, 0x401e5dd9938542154800caaaacc8a, 0x400841b540fd50c94, 0x4060a48601c78, 0x40a0a4802652,
0x92265bfe0bf42006eaae94c, 0x20a4802652, 0x16bc780188d, 0x16c89680194c, 0x4f06fb326f617adcd87aaaaaec78, 0x983457b5405cec85, 0x5f664dec2f56a9a7aec78, 0x80aa9c57a555401acacc8b,
0x25496754006d010cc94, 0x101becc9bd85ea09a7aec77, 0x2024000000000000003ba990b4901d7c78, 0x3ff675005ed2aba550c942f0c94, 0x8606d09cd0801c9f, 0x1ffb3a96fcf33ee38421924230ca0, 0x2037d99375bd4105aec94, 0x2037d9995bd4105aeca0,
0x400000000009000000776407701d7ca3, 0x32d53cb5406a683ca4, 0xc921551ca000ca4, 0x560015343d4a000ca5, 0x40035240006add0ca6, 0x10d2a1a119ba2accaf1, 0x40412bdc90, 0x1036efa2ca6,
0x15f9878fa34198c2d37bca7, 0x119c6e165e2ca8, 0x15800e9296a0212ca9, 0x2aaea030cafa8ee4a5b55b5287612caa, 0x9c176fad281cab, 0x17805d16dccb7763528762caa, 0x2003d16dccb7763528762caa, 0x20bb7d697462cac,
0x3a2dc96ca3518b62ca9, 0x12bec175e6e43ba5caa, 0xaa82de300cad, 0x1d1c03f407001d2cae, 0x980000000d04cae, 0x42062bc590801caf, 0x2fe928d2002cb0, 0x2121486c29003cb1,
0x1096576d01cb2, 0x490ff0aaa0003aaaaaecb3, 0x20f0aaa0003aaaaaac1c5, 0x202d0aaa0003aaaaaacbd6, 0x20d0aaa0003aaaaaacbd6, 0x4040002aaccb4, 0x40aaa00001acaaaccb5, 0x4047600001acaaaccb6,
0x1060b21140007acaae1df, 0x412a00001acaaac1df, 0x4a01a37007cb5, 0x1529402a9017ccb6, 0x9ac1eb7ccb7, 0xb8c190801cb8, 0x4e148081cb9, 0x95450de0bcba,
0x1528c502cbb, 0xaa8bbe755d596cceb831cbc, 0x155177dc33ab2d305e51cbd, 0x95478ae1cbe, 0x2b6f1be7565a3082cbc, 0x1524a34046bcbd, 0x2a5280ee501cbf, 0x1592c5000cc0,
0x19f9b4aca41ea10cc1, 0x1000001a1fcdb652b1413fcc2, 0x67e6f7565201f575cc1, 0x17fd92addefcc2, 0x8000001e4f7aeea08f1fdefcc3, 0x2a51555f5419bdd0e805cc4, 0x100168399d9fd902ecc4, 0x9aa17c20af9d854c7260a829d4cc5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x452d460ffb5cc1, 0x118c7a1550c9742a5dfecc3, 0x8c63d7b94f8cc6dfecc3, 0x320ea53cc6, 0xc8d4680aacea15cc7, 0x8c63d7b94f8c7dfecc3, 0x764172707cc7, 0x85665b2194f8c7dfe9a0,
0x76740d9182cc8, 0x8a2dcdff8c7dfe9a0, 0x8a7cdff8c7dfe9a0, 0x20822cc3, 0xfbcaa905d555d0dcc9, 0x457865201fb0dcc9, 0x8d595d374842d9d5bb5cca, 0x5c53c8652101fb5cca,
0x8741b2195903ccb, 0x5c578652101fb5aff, 0xbb866674039b182c0a, 0x4a2cce861004ccb, 0x42ab33a184e0955eccc, 0x453c60ffb59a0, 0x3eab32e348a04feaff, 0x642ac95e0806cc1,
0x400002d212dca4b6b256801cc9, 0xca75f7755d60155374dccd, 0x6451eea820155995ccd, 0x8a7d2fcce, 0x1000002940000000100000000014e1dccf, 0x100000000000000001e44aabcd0, 0x8433a00d4e9ccd1, 0x2b5040016a0ccd2,
0x10394ca8f42e1bd2413574dcc9, 0x6451eea82015d95cc9, 0x8000014a000000008000000000b76abccd, 0xc8a78fc0295aff, 0x100000000000000000000a7eb22954f603f4dcc9, 0xac8195040aaaa1cd3, 0x20000000000000000a7eb229561275374dcd4, 0x13f59f1a954f609990dcd4,
0x42b3e3dd50402190dcc9, 0xb47eb3e3480b41d55cd4, 0x10acf8f754f63c6195cd4, 0x55c55f528a6b0cea15cd5, 0xb9a529c29002cd6, 0x5c51eea823c6195cd3, 0x8a78fc0295cc9, 0x363077552e92c36e1cd3,
0x5ad0ae87b042ba1cd4, 0xdf8aa9172181cd5, 0x17147b2aaf030cccfecd6, 0x2e2facaaaaa80219995cd7, 0x2e28f6555e0619995cd6, 0x2e28f6555e039995cd7, 0x12432adcd8, 0xa8d500c32adcd9,
0x2750b32f59b821d52aabcda, 0x4eb3ef997acc709daceadcdb, 0x2e159f7ccbd663aeeaceaabcdc, 0xbb8a7bacacadc70ecaedcdd, 0x5c53c6389dd5cdb, 0xae8b702ba1cdc, 0x11cf81559593a4ab72adcdd, 0x1000007bcdc8f559593cab74dcde,
0x400001ea6391eab2b25594eae1cdf, 0x153b781559592aca751cfce0, 0x1535142acacacaf775795cdf, 0xb8a78c71295950, 0x2b5040c12a4cdb, 0x2ea628f754d52951c2eae1cdd, 0x5dc53c6487bf5cdd, 0x5c53c6487bf5cd6,
0xcb5641ea4b081cdd, 0x5c53c60fbf5cd6, 0x2e75246bab2e351d741cd7, 0xb8a78c1e95950, 0x9d57542d1c126cd6, 0x15957554db548181cd7, 0x15f559971ed52d1ce35cdf, 0x255d5536d52d1c95ce0,
0x211611c21ce1, 0x9faacc947d593cadd5ce2, 0x3eab32358e0975555ce3, 0x8745955d0ea0d421ce4, 0x1f559973c7a03d595cdf, 0x153040412a4ce2, 0x17f93790aa87d540cab7dce3, 0x1f559908a3d0edb795b6c,
0x8a78c1e95950, 0x200000000000000000001be4a3ca7d3bdb3cfb6c, 0x65efe08f4076e1b6c, 0x2e97f047a2d36e1cdf, 0x5d2fe08f4076e1cdf, 0x10acc9432aaf13610eedce3, 0x2000000000e000007baadfc32aaf0f5757d3ce3, 0x5efe08f4076e1b6c,
0x159916641feb2633cdf, 0x11a1e09f410801ce3, 0x100000000000000002aca2aabce5, 0x82d835d4c840c56ce6, 0x20b765bb5d999fb0cd82eaa1536ce7, 0x10ce01e957ce8, 0x21ef7970ccca43360dabdbbfcce7, 0x1d939d7e0a4edce9,
0x66ca4a841a4edcea, 0x2f7f4c8de036e1ce7, 0x10977bfaec87ee7554bee14edceb, 0x21ef7f486d6e7554bee14edce9, 0xc9c764a4a027ceb, 0x2f7f4c8c1f6e1cdf, 0x40000000000000000ddee3d4c86764bed1fcce7, 0x5ef2ebaf7299dfff1dbeedce7,
0x2f7f5d7b94f95a3b7d3ce7, 0x159900fe561bffce9, 0x400000000000000025ee1e551cea53cec, 0x5efe08da076e1ce7, 0x74f66abd72d41ce9, 0x400000000000000025ee7123cea53cec, 0x6dd5490801ced, 0x2f7f0460fb74dcee,
0x5efe08c1f6e1cdf, 0x1997f15520d69cce7, 0xcbdd6d6e615b7a9ee6aff, 0x14faf407fd5ccee, 0x1081486e96dcef, 0x57ab591e1000cf0, 0x983d2bc21004cf1, 0x560012643d21000cf2,
0x803ea821e103422ccf3, 0x2f7f047ef53c21aff, 0x1000000000000000097b9e0fbe96c35ccec, 0xa94172e07cf3, 0x4000000000000000065eff291ffbe8d573bcf4, 0x10000000000000000377b9e0975ef56bcf5, 0x5efe08fc33c21aff, 0xbdfc11813c21aff,
0x64a108b573421cc9, 0x2b3250466b9baa1cc9, 0x2000000000016612e525d782cec, 0x5666ed6e33fabbc61356cf4, 0x4c7482554eeae0cf5, 0x1599282326cdd576cf4, 0xbdfc1183c21cdf, 0x2a17d1846781d576cf4,
0x542fa308cf02176cf4, 0x946b00ba633cf6, 0x54235c80b776cf6, 0xbacc8df42d7c5596dcf7, 0x15997d1ca81f8ab23cf8, 0x13a85495016a6cf9, 0x15fd4b402c56cfa, 0x55ba5592805820cfb,
0xb40a12c8000c56cfc, 0x1001d400e2a84cfd, 0x155997d1caa8f06176ce4, 0xbdcf183c21ce4, 0x1503e8022cf4, 0x4ba2cf6, 0xe8a35485e314362cf7, 0x4516c60ff5dcf7,
0x36f7196653228391dceb, 0x4000006ae67c1e43822cf8, 0x5ee78c1e4dceb, 0x17bcc9d7e0955ecec, 0x4e5ee384ce05555ecfa, 0xdbdc79183c1cec, 0x36f4b4002c50ecfa, 0x80104fa0840da2cfb,
0x87827d4c840c56cfc, 0xbdc79183c1cec, 0x1b7ddb2c002c50ecfe, 0x5ee7cdbc041cfe, 0x2f71bdfe06ce2cf8, 0x5ee7cd83c1cfe, 0x2f7187ad16796cf8, 0x17bbddd55a13ece2cff,
0xbdcf183c1ce4, 0x453df41fe29a0, 0x52a0a55c1a8297770eceb, 0x2159772eeabac02176cec, 0x2152557554699ea171dcf7, 0x10a92aab2aa3c1dbbfadcf7, 0x94d95950102ba1cf8, 0x10ace99efba035d71dcff,
0xcb5641e82416d00, 0xe94e95f03d01, 0x21597733df41e171dd02, 0x8a7be83c19a0, 0x10a92aab2aaf01dbbffcec, 0x124fc0e39081cf7, 0xa86b1c12a4d03, 0x2dd3f0ae871a42ba1d04,
0x85674d6b2aaf01dbbffcec, 0x85674df2ab2701dbbffcec, 0x210e90c21cff, 0x94ef9553738564eabffd04, 0x94dfaa6e2abcd92176d05, 0x2159d33e6f40676cec, 0x2152986a1fb4abb9de3d04, 0x10a94c7abb294abb9c7aa1d04,
0x98c590801d05, 0x80000000000000002dbaaaa8a5040176d06, 0x5c2aaba6f0ca40276d07, 0xa8555544cb8c076d08, 0x52a6aec89905d09, 0x21f2dd75ea1d3d0a, 0x114f183c1cec, 0x171eb9a0208c21d04,
0x1718cdb0e08c21d07, 0x1714db0e08c21d08, 0xa8d5948e000d08, 0xa9bf9a0082d0b, 0xacaa843124828cc, 0x52a0eaa4bb02a3cd0c, 0x10accbbfecf70c7a3d0d, 0xa554387d507d0e,
0x955e6d0f, 0x5655400dd7d10, 0x2159977fd9e48c1d0d, 0xbbdcd0568c1d11, 0xbbdc3d868c1d0d, 0x85555438b95582d12, 0xbaec77b0238c1d13, 0xd840b3d6d14]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0xbaec3d868c1d13, 0x32e3e84bcaf60d15, 0x2a15553b07edc1bc7360d16, 0x2b207fbc6e6d17, 0x42aaa15ec4bc6e6d17, 0x542aaa760fdb8378c1d16, 0x17143d868c1d0d, 0x55c020181d13,
0x17143d83c1d0d, 0xccaa83b0481d16, 0x1143d83c1d17, 0x15595508600828cc, 0x4000000000000000f95d9a002d18, 0x800000000000000075d9a0181d19, 0xaec04392e35d1a, 0xaec043929560e,
0x10b577e00d1b, 0x576024bc9322bd1c, 0x7576027c9322bd1c, 0xeaec0439322bd1c, 0xeaec043932560e, 0x1d5d808724160e, 0x2bb1e6593a12add04, 0x75763cc1e2bcd12,
0x522841f52ebba1d1a, 0xeaec041e5cd12, 0xea8305faa7d1a, 0x75760278baba1cc4, 0xeaec0407aba1cc4, 0x1d5d8080f421cc4, 0x74e7e4cbd04, 0x564090827ea2cbd1c,
0x1d5d8083c21cc4, 0x1d5d8083c160e, 0xa8d500d26cc4, 0x15d8083c160e, 0x228083c160e, 0x53a599c2da4d12, 0xa74b00c764cc1, 0x200000528000000020000005cba80d5928323d12,
0x10000029402000000100000024e5d424a0e96cf23d12, 0x53a5a942de3d12, 0x14e96018c1cc1, 0x5554c71841bd6a13d12, 0x100000000000000035554c7185c715e3d12, 0x2a1555d2c833ad0d2e3d15, 0x53a4a9c2de3d12, 0x157f28bbefa770de3d15,
0xabfdbc3befa770de3d15, 0x5d3a1e770c7a3d15, 0x5d3a1ed0c7a3d15, 0x5d3a1e3c7a3d15, 0x8576743728e282d17, 0x200000000000001f32e0d52d016dd19, 0x200000000000001c2ab32eeb91da023d1c, 0x53a1e3c7a3d15,
0x1d280266d17, 0xa9414a729724323d1c, 0x5cab3a1e92541d2d1d, 0xa740347a3d12, 0xa74f078c1be7, 0x56499529aa103d15, 0x14e8068c1cc1, 0x3691218081d12,
0xa7401f6464d, 0x8a797405a3d1d, 0x6dde1a8db1d23d1e, 0xcca94294c6a3387d1f, 0xccaeef9d64e7d14557d20, 0x14e9e5324e6ea77552dd1f, 0x29d3ca032a7752cbd1f, 0x53a78164a12cbd20,
0x171ca9e531f2ad33cbd21, 0x29953ce3e4a2cbd21, 0x20000012a5753906be4a2cbd22, 0x29773ce3e4a2cbd22, 0x4b2074a1f864e11cbd23, 0x29d3ce3e4a2cbd21, 0x4a9025574bd64b62d24, 0xdb64f2aba5f2af51cbd23,
0xa5dc3d2abfc26eaf3cbd25, 0xa74f2aba5f2af51cbd23, 0x800000000000000d3a7815a2cbd23, 0x1d2800bcd24, 0x36286b25097664c752fd26, 0x3629e515a6aed52fd26, 0x200000b2ac851dcb77eed6dd27, 0x3629e515aeed52fd26,
0x2928ba53f525524fd27, 0x12563c903d28, 0xa743d29ff8e555c64fd27, 0x53a782852a12fd29, 0x53a78285a12fd20, 0x53a7815a12fd1f, 0x2a7a78a0296dd20, 0x3a180aabd26,
0x2aefa33ee94208524add29, 0x76742b196f5e6524fd2a, 0x53a7498605a61fd25, 0x53a748a05a61fd22, 0x4031ac8002d25, 0x1000f59d58add594d27, 0x4100077640bd4d2b, 0x1001c29d58badd4d2c,
0x205559d6caacb9c2429d5aaaa7546d2d, 0x53a78a05a61fd22, 0xd9f2d1a543a1b7a652b2a9d4d2e, 0x8fa5042c202b45d4d2f, 0xbc12b32a68a60095501d4d30, 0x4000469dd95396fdc63595fb51f1c9, 0x53a78a05a2f681, 0x292fd93ed55bc33,
0xaaaa9e9d25b507ad37bb83, 0x864a50a64029351fc33, 0x53a7815a2fb83, 0x3aaaaa1adea1fac262c33, 0x14eec86c03ff3f1c9, 0xd83548aa95d1f, 0x10aaa9d997d67dd7654cea7f3b33fd21, 0x14eecac03ff3f1c9,
0x1000001f676bf821d531d422cbd21, 0xa77dc4a5ab5f3cbd21, 0x29d2ac03ff3f1c9, 0x53a55801f3f1c9, 0x1b707ed001c33, 0x53a5032147a4abd21, 0x8565ae3786b793fd6abd22, 0xba77dc6f1af7e14abd22,
0x2a5df703215e14abd22, 0x54ba503215e14abd22, 0x5649d0a8d6503d15, 0x856401eb97d23, 0xa74ab0022f1c9, 0x150acbba54bb36fb7ea53b5d4fd15, 0x2d17755647f5184d21, 0x2a159774a764e52a37f3b5d4add21,
0x2a159774a764e5277f3b5d4add21, 0x1b728e4abd22, 0x8565de12fee9fd6abd29, 0x2a3463a56b7a3d2a, 0x150acea7566ecff5c693b5d4add2d, 0x542b2ee9494e52df3f3b4fd21, 0xa4a1e57fd29, 0x29593ce1be61fd21,
0x20cf859dbfb424abd2d, 0x2a15996846fffff3fd6abd2a, 0x255937ff08e9ff793fd6abd2e, 0xba667430ec82820d31, 0x2b26ee74dd9c85f3f3b4fd2e, 0x29d3ce1be61fd21, 0x8764a0296424abd2e, 0x10ecdd8790beba4abd31,
0x564f76d2f143ea96dd32, 0x2a159142683e3dd6dd33, 0x564ddce93c85f5dd6abd34, 0xccaa4a15786604d35, 0x2abab3a93e47ff5dd6abd33, 0x53a79c1661fd21, 0x53a79c162fd33, 0x20940741285d34,
0x3a5375ba9741fb5dd56abd36, 0x12accec82557137b320bb84, 0x362bc8255d1a594fb84, 0x400000154068abbaa0bd37, 0x53af208a1a2fb84, 0x67492e95774a555d596fd36, 0x675452e9574c3ff6a19533fd36, 0x2000000aa01c8d76a19575bd38,
0x4000000aaeacb412abb9fe1954fd36, 0x4aa0f7fd39, 0x53be08a1a2f681, 0xa77c10022f681, 0x646fa7a413b07b84, 0x420427fcb839b5bd36, 0x53a7861e2fd36, 0x6dc05e4b548aa95d37,
0x45a8200b55684d38, 0x102191d3a7dd2a805d3a, 0x4530bebbbafa9ab9ddbaa87d56c72db34d3b, 0xe954092fd3c, 0x114c2fafa777dbb5d1aad8dea62d3b, 0x20c80a41903d3d, 0x29d3f45b1a822fd15, 0x36faaef908b2a0d9c60d3e,
0x8b094b095a37aab65a2d3f, 0x874e9e61555a74ef950, 0x10e9d3cc2aab4e2f950, 0x10e9d3c3aab4e2f950, 0x29d3c3aab4e2f950, 0x53a78755062f950, 0x53a78750e2f9d7, 0x553a9552805820d2a,
0x81e9d3caecea805d3b, 0x13c3508e9d1e92b56a86d3e, 0x8e0390564a807d3f, 0x653a787b022fce4, 0x53a787b022fce4, 0x12ac9b827ee7641537bd3e, 0x53a7835162fd3b, 0x53a787162fce4,
0xa74f0022f681, 0x150ac986950abbfb9af5360b84, 0x5e7a0fa0b5523ce4, 0xa8564c5955dca63861020e, 0x1593d3caaee343ae1020e, 0x10000001ac9e87a55b296bba70315, 0x1083f30c3741b84, 0x1593d3c3bd2476e10caa,
0x564f4e92abaf5aa193bda54, 0x2b27a7955c0c3ae1020e, 0x9ad6c802315, 0x3b2549ba87b68421a54, 0xa74f002a7a54, 0x109fa4db81, 0x14e9e004120e, 0x14e803c164d,
0x228780841a54, 0x6d5e3bb88, 0x2159928790be1d92abb9e, 0x2f7f0e14e17f4bbe7, 0x400000000000000006ab2aa51e055f7c2b, 0x2f7f0e1617f4bbe7, 0x400000036cf9595d77fc2b, 0x15482d2f2ba4dcaa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x5ba992abcc1, 0x8be00217f0fbe7, 0x80000006dc8f2b2177fd1d, 0x200000061d685b256177fd1d, 0x8be002177fd1d, 0xd8600f6abd2d, 0x856404c8296dd2e, 0x43ab29524a3570741d33,
0x21d594a94a51d83a12add34, 0x75565652badb1c1dd52add34, 0x2a354f687a4abd36, 0x85654dd2972e4d37276154bd37, 0x3aab2a6e95d6dd86c33bd554bd37, 0x12ca9ba54a52dae87a152abd3b, 0x3b3b29524bad01d3e, 0x8a01e177fd3b,
0x6c1a4d3e, 0xb8eb3140e2dd3f, 0x856428e0615556dd40, 0x77c7d703d41, 0x9ad1404ed42, 0x11470242aa5d43, 0x76f6fd576325542a36d44, 0x8777ed94319a5557ed45,
0x1140a2c2aa5d46, 0xa8d50a800b54d47, 0x23a494800f515a268a, 0x43bbd66c0bd8ed57eaa0dd48, 0x410ccc8e0aaebfa5ed2d00c8e, 0x114e50142aa0dd3a, 0x114b0142aa0dd3a, 0x114b0142aa5d3a,
0x138135df50dbc215935554d15, 0x11403c2aa5d15, 0x32aa2c99e54d6eaedabafd33, 0x6555baafbe3dc82b215d3a, 0x177cefa7453790251d45, 0x463285451e41590ccabd46, 0xbe8e7f7740aa896abd48, 0xbe8e7c59b7cc82cabd48,
0x118c5501c32e2d33, 0x8e6c35297ea97dccdd46, 0x1d9254a264af5dd48, 0x8c6480e197b5d46, 0x118c901c32e2d33, 0x2a6ea0703dd533aabd49, 0x1682abbad093f4eac5595ddd4a98, 0x80a0aaeacb5c0cd9f9decaad41595ddd4a98,
0x2b2aa6a5a6c0c26ee2a98, 0x65554774d8edd53dd4d4a, 0x2b2aae5a6c0c26ee2a98, 0xe8e0cfd4a, 0x10aaaac9a9b1c9592cadd4b, 0xcaac805502191d4c, 0x11403c32e2a21, 0x23b93eace810a8763a98,
0x1599254a264ad6abd49, 0x114140b94325d4b, 0x11414394325a98, 0x100000032aaa8eeee552833ad6abd3a, 0x85555477d2a8ff3aa556abd3a, 0x118c0594325a98, 0x1140594325d4b, 0x109403c325d4c,
0x11403c325beb, 0x22807841d4b, 0x11526d4c, 0x3268a002d4d, 0x40000000000000000000011645006e6d4e, 0x400000000000000000000116400ee2cd4f, 0x943c666d50, 0x114003ee6d51,
0x45352719dae6d07, 0x114021d2e6d07, 0x11401d2e6d07, 0x114d006e6d4e, 0x11401ee6d07, 0x1141f002a0fd4e, 0x33611af4a16756fd4f, 0x12a85ba09fa5a1d55351fd52,
0x2bd73fd13231fd53, 0x856555bba5243b9556fd54, 0x41aa5b69142482d55, 0x89954b6d2000d56, 0x6552b21b48a08dd2d57, 0x81c729aa7242696400d58, 0x453a469b2a0fd53, 0xe9477782d54,
0x8a78132a0fd53, 0x10bc080615d59, 0x8a7c812a0fcca, 0x114f002a0f681, 0x114f0022fbbf, 0xa82942c66ea3d4e, 0x114f0024abd4f, 0x11653e0041d5a,
0xbbcf0026bd5b, 0x10ac9ff74a486fb2a3d4e, 0x1d28e282d5c, 0x114f0026bd4e, 0x114bfa0041d5d, 0x10acaa65df4c6192e17ccd5e, 0x1717cba0041d5e, 0xa86d68482d5f,
0x2287a0041d5f, 0x229e004120e, 0x139fa002d5a, 0x322803c1d60, 0x3ab2aaa0c4fad760d61, 0x565540dd07d62, 0x17b803c1d11, 0x1000400001abbab279cc11ea15d61,
0x800200000db75959334e60bcac7360d0c, 0x1000400001b6eb2b261d9c338c7360d0c, 0x10a6401fb3d61, 0x400000001000400001b6eb2b261d9c3247360d63, 0x11401e57d63, 0x2280e5141d64, 0x11401ea764d, 0x22803c120e,
0x3229a008274c, 0x259002d4074d, 0xeccc936008428cc, 0xeaace98760084a0d0c, 0x3ab2be1d80177b0fd64, 0x1779a00828cc, 0x856400bf97d0c, 0x114d00477d64,
0x4000000edd555541803fa633d65, 0x114d005664d66, 0x114d005a4d66, 0x4000000dc50f1e972afd67, 0x4000000edd665cd005e3d68, 0x229a00828cc, 0x2e29a002d66, 0x229a002d16,
0x4000000000000000000015655428203e3fd18, 0x667400e72dd69, 0x322878081d18, 0x5566741c0277d6a, 0x1f5593773de07f65ce4, 0x12c89d29fa4add6b, 0x3eab26ee7bc0fc2ce4, 0x555fe523d1db290afd6c,
0x15595573de07f3a0d6d, 0x7c94bca73fd6e, 0x80286555b36e970942aa14c871adfc8e, 0x4a0054ce8c10002c93, 0x10050234a942daa0d6f, 0x848d5959968de6aa05540ad954524, 0x2b177ad37d3eb6f5501d4d70, 0x322807860524,
0x13aacaab9ef039f5af68a, 0x32280781524, 0xba5c71c0c5768a, 0x1d06e861decfc8e, 0xbbc71c0c57cd7, 0x8565dc29508e1ecfdaccfce4, 0x21597731e74607e70fce4, 0x10afc8f36503f7355fd62,
0x741a9d701d6d, 0x9a2641a4d6f, 0x2000e4203cc806d70, 0x5532064a0721d7d71, 0x3ed9032a1172e3d7d72, 0x953279cacc8b97f71cfd73, 0x5c2e8203e33d6d74, 0x5b238e2e457d71,
0xb6471c0c57ce4, 0xa895551cf37eecfd62, 0x154b424dd96eafd71, 0x11471c0c57d71, 0x114702457d72, 0x8a1e029d7d73, 0x1143c04577a3, 0x11403c57a54,
0x77c7aa76f90fbf39ae, 0xaef8f5454f95db62d72, 0x7664a1dbf0ff92cdd74, 0x114502cd39ae, 0x23565ede550673fd72, 0x8b5042429d5caa49d4d74, 0x150140caa865460a42ba6aaaa521954d75, 0x228c60581346,
0x228a0581398, 0x2159f08d65e3b4a0f9ae, 0x3fea532b84ed7f255b1fcca, 0x11403de2cca, 0x129401ed71d45, 0x117c0d281d75, 0xa867550c0e1ed76, 0x1140595a3382,
0x2280b281bea, 0x5c70de0d74daec, 0x8a01e937dd49, 0x11403d264b49, 0x11403d649ae, 0x2280781d4b, 0x5de07d2fd62, 0x228200ae3d77,
0x1914049ae3d78, 0x322800ae374c, 0x22800ae374c, 0x17143da02a1ce7, 0xb82a05d23b1d63d67, 0x25298c3a6e90852d552bed77, 0x17140ba5a023cfc, 0x17143a5a023cfc,
0x17143da023cfc, 0xb8a0ddb1e0d67, 0x37726bbabac21528a51d77, 0x17142ac5123d77, 0x5c50f0f5cf5bd78, 0x17143c1a3d67, 0x1143d6063d77, 0x1000000000000013eab32e0dad1aa3ccc,
0x1143c1a3ccc, 0xaa82bc04eaa3d78, 0x74a0ca980b57ed79, 0x200228b0023327, 0x12494afd4a6bfb00ca0d7a, 0x100000140d64a083c1d4d7b, 0x20000700a6e67d4ebfb5e8655aa52ed7a, 0x17b80163327]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x2280163d7a, 0x2600000076eb207411ffe33974, 0xaa64e240536d06, 0x2a086e100432d, 0xa8219ce07f75ad, 0x1504339c0575ad, 0x2a086738015ad, 0xad6523b524827a3,
0x127756642a1c81e633d06, 0x10ea0867004d06, 0x2a086700432d, 0x17594a774086a3dd3d06, 0xb5d492801d07, 0x15043f00e5d63, 0x2a0872e000d7b, 0x4000000da04c32d66d7abb41,
0x2a0872003b52, 0x5250254d56f7b60d7b, 0x2a086007974, 0x544ebc052a4d06, 0x10810a5453816d1d7b, 0x171433c04a6d7c, 0x15314303ca6d7d, 0x1714303ca6d7c,
0xaec303ca6ce6, 0x114303ca6d51, 0x1570e00a633d7b, 0x2286007d7c, 0x450000d7e, 0x135daf3000d7f, 0xcb8c1e195d80, 0x54a3f807ea635d81,
0x1b28e004aa4d81, 0x1b01cae3d82, 0x178f2a002d83, 0x178e004ae3d82, 0x178e004a6d81, 0x66c3cc6e3bd82, 0x646da80baa654d84, 0x4000009000001d5fc77500d26d85,
0x80001614eca9972d92382d86, 0x2f1ed41f7ea4d87, 0x5e3da83d2a4d87, 0x800000f028081d88, 0xb56f1d7261ec8f52d89, 0xab4152aa800752d8a, 0x4000030b496eb003d8b, 0xbc7f00ea4d89,
0x197fec806e3d8c, 0x1fb557cbe8246e3d8c, 0x100001e5776beaf3d8eb2b7dd6dd8d, 0x114b63cb83d26d8d, 0x2296c79700e6d8d, 0x1f904821d8e, 0x5ea1dac81e6d8f, 0x5ea1da83d26d84,
0x2296c7f00e6d86, 0x5bea597fd81d466d87, 0x22bc7f00e6d86, 0x2000059433c8e0e382d87, 0x94675281a5182d8d, 0x5e3f83d26d84, 0xbc7f00e6d86, 0x178e00a6d81,
0x1509401a15d87, 0x832090644fd89, 0x178fa0082d83, 0xa652ab27f02c83d89, 0x117edcc377d1291cea5d8c, 0xe96c7034ef0d8c, 0x4b61383af4ef0d8d, 0x4000000000000000d4edab20a3cef0d8f,
0x96c27071cef0d8d, 0x96c27034ef0d89, 0x1000000153b90aa95542a1d4aabd6aa1d8d, 0x400000000000000154ee4a9494370cef0d8f, 0x20000002a7721557f9490ceb230d8d, 0x40000000000000015752aa534714fa30d90, 0x20000002bb21557f942ceb230d8d, 0x2000000000000000abb254c8554f70cfa30d91,
0x20000002bb21557f8d0ceb230d91, 0x20000002bb21557f83ceb230d92, 0x20000002ba9557f942ceb230d8d, 0x10000055d4aa94c6ab65aa964ceb230d90, 0x1000000000000000015d71aabfc65abceb230d90, 0x2000000000020000002ba9557f8d0ceb230d90, 0x2000000000020000002ba9557f83ceb230d90, 0x98d4d49490ceab0d91,
0xb854aaa54a85504ceb230d92, 0x27ea5557f9490ceb230d93, 0x96c70c2cfa30d93, 0x6cea5556843bec3b52d94, 0x2152aabe5c62927db90d95, 0x20000002152aabfc6292e1db90d96, 0x400000042a5557f8cb0ceb230d92, 0x96c7034fa30d90,
0x214a8014362d92, 0x2ba9557f8d0ceae50d93, 0x2ba9557f83ceae50d93, 0x4371ff64370de0bd94, 0x400000e1bcaafc686b53755d94, 0x400000fa677b9531bfec86a28250d8b, 0x96c7034ef0d89, 0x6cebb26e68928cea5d8b,
0xcfa9640338cea5d8c, 0xbc7034ef0d89, 0xa64a95049940d93, 0x170a554a928a9d35cdabfd94, 0x5d76fd54adb50d54ba6756fd95, 0x10414aa800752d96, 0x15d4aabfc0cab5c32bcd97, 0x15d4aabfc4a86b92fd94,
0x15d4aabfc686b92fd94, 0x1778e161861d90, 0x1f5779978586756fd94, 0x1397a860e382d95, 0x1397a8606861d95, 0x96750aaa8003552d97, 0x178e161861d94, 0x178e16182d94,
0x178e0682d95, 0xda400949aaaaaacd97, 0x1918099285d98, 0x150807e35421d99, 0xc9fa96fef30d86eb2ba1d9a, 0x800003564fd40d863750cfa30d9b, 0xac990adbadf4a28d595cd9c, 0x1b002bb0d423d9d,
0x3263751ec32aa89d1ccd9e, 0x1b0d42a483c357d9f, 0x64c6eae09a5550cfa30da0, 0xaa84553863b2a55421da1, 0x3630a8540d2b8c21da2, 0x1931bab9618dd664769f50da2, 0x2f2637572c31ba84769f50da2, 0x64c6eae0d86950cfa30da2,
0xac990adbadf44a89d1ccda3, 0x64c6eae09a950cfa30da0, 0x64c6eae09ad0cfa30da3, 0x1bf5d16c32aa89d1ccda4, 0x327ebaa09a5550cfa30c9c, 0x2a2a4e1801da5, 0x64fd4397fb28ec233efaccda6, 0x64fd745b578ec233efaccda7,
0x5f26ece85da8, 0x193f5d16c31ba8467df50c74, 0x800000327eba2d863750cfa30c74, 0x295095c60801da7, 0xc9fa872fef1d846e1d1ccda6, 0x64c6f609a950cfa610c9c, 0x64c6f609a950cfa30c9c, 0x64c6f609ad0cfa30da9,
0x1b93fb5f4d8755053a610daa, 0x1b553fb5794d8755053a30daa, 0x2aa1276c31d92b2b2a60dab, 0x64c612aa801421dac, 0x1555abca6c31ba89d30ccdad, 0x64d2ae0d86950cfa30da2, 0x1495736001daa, 0x5252e9d8a101d5cdad,
0x1507aaa1b5794e8555053a30dae, 0x64ee43ef228913321daf, 0x64d2ae09a950cfa30da0, 0x85293fd0ba30dae, 0x4204206db0, 0x2000000e9ff6485dad7aedb1, 0x64d2ae09ad0cfa30db2, 0xeceaac17d807f0ccdb3,
0x107534bacdfd86555052f0db3, 0x195b7ce431d89d30ccdb4, 0x200000000000aaab7594d863750cfa610db5, 0x64d360d86950cfa30db3, 0x193f3f5074ba555053a30db5, 0xaa9a0172f543db6, 0x64d3609a950cfa30c9c, 0x64d3609ad0cfa30da0,
0x3619546d8082da9, 0x15501ae1d541db2, 0x1593215773cbe80abb251db3, 0x10393f57770f96b50cfa30db3, 0x1550766dd4a0bb8b2bbe0db5, 0x64feec10550cfa30db3, 0xaa82b3baee57b9ed432b21db7, 0x1f15640f45050db8,
0x155fd75054c558ee1d30ccdb7, 0x54d03ba8fc9f0db9, 0xc9a6c10550cfa30c9c, 0xc9a6c1090cfa30c9c, 0x4000000000000000024a00001aba36c370b8677aedb1, 0x193f29a0aeea9643dbdb3, 0x8000002a1cbec370b8677aedb1, 0xc9a6c1090cef0c9c,
0xd9a6c35a1850db3, 0x1b554a8eb50cef0db7, 0x9a6c1090cef0dba, 0x4dcd2a3d86950cef0dbb, 0x2aa69550ec32aa829d1ccdbc, 0x64c6ea3d86950cef0d9b, 0x1000004aaa87fd3618dd52abbba610d9e, 0x64d2a3d86950cef0d9b,
0x800000327eba2d86950cef0c74, 0x64d25d86950cef0c74, 0x10000004dcfc61e82950cef0d9b, 0x5542be1e825550cef0d9e, 0x3210ba5055ad5595cda2, 0x654d90996555049f0db4, 0x554fc61e825550cef0d9e, 0x1550a8ba776e6954d3d50da2,
0x24c95d417f9708ec395adaccda3, 0x554af219d823750cef0c76, 0x554af21e823750cef0c76, 0xcb8435776a8aa679bff0ccda2, 0x2aaa7e60cec11baa6cfe10da2, 0x400001aaaa7e60f411baa6cfe10da3, 0x64d259a950cef0c76, 0x675463080e941d37b0d9b,
0x100000000000000004dcfc61d86770cfa30da3, 0xc8461d873b283a610d9b, 0x2a9790ec32c867d5f0dbb, 0x6c9f3b0ba30dbc, 0x64d25d86590cfa30da3, 0x327e16c2aba9653a610dbb, 0x80000000000000b931bc87618ed52dd5f0dbd, 0x200000d5553f30761beab867d5f0dbe]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x64d25d86d0cfa30da0, 0x2195400072aedbd, 0x64c6e5d86590cfe10dbe, 0x291b9fa8095485dbf, 0x4000001550c83b619dc3bd7aedc0, 0x1552bc8672194dc3bd0faedc1, 0x2aa5790ce4329b8670faedc1, 0x64c6e5d86590cef0dc1,
0x130b80123bbdc2, 0x200000d5550c95272194dd3677abbdc3, 0x64d25d86590cef0da3, 0x2e7002aeaa40aa34dc4, 0x64c6e5d86d0cfe10dc5, 0x854a0bf485dc6, 0x1571be8f6c33b8670fabb8c4, 0x2aa15f1984b1ad89d1edc7,
0x325842d864997dc8, 0x10000000000000000b56db9a3ce3b30dc9, 0x12bb65d5c309da96ce1d30dc8, 0x64c6e5d86d0cef08c4, 0x200000d5550c9527219dd3677abbdc1, 0x64d25d86d0cef0da0, 0x64c6e59a590cfe10da3, 0x14a816ab601dbe,
0x52a2bbe8277514323dc0, 0x64c6e59ad0cfe10ab8, 0x22803f0da3, 0x3257978413bab521f0dc1, 0x15531bcaa5cec11aba850faedc3, 0x2a5515dd64f67750af0dc5, 0x64c6e59ad0cef08c4, 0x195b4bc0801ab8,
0xe84a00d7bbdc1, 0x555ee4149ecf601dc3, 0x64d259ad0cef0dc5, 0x854a0bf782dc7, 0x40000000000000002aab6dd24ab6cfa30dc8, 0x40000000000000007f55bb90a4a5550cfa30dc8, 0x3ea192a6cb2945d30aedc9, 0x20000000000200000bb3f55b0ec36abcfa30dca,
0x40000000000400001767eab61d86d0cfa30c6d, 0x40000000000400001767eab61d86d0cef0c6d, 0x400000000000000132a6c85252aaa6cef0dc8, 0x10aaa0003aaaaaacdca, 0x200000000000000093753f936c34aa6cef0db3, 0x20000039b3f371decb2a85554cfa30dc8, 0x40000000000400001f67f361d86d0cef0c6d, 0x367eab61e82950cfe10db3,
0x367eab61e82950cef0dc8, 0x367eab61e82d0cef0dcb, 0xba4957382a5dcc, 0x100002855599136e9026e56faeaaccae, 0x1f2ff66664eee6aeb2590b9d270ccdcd, 0x4d25a4a950cfe10cae, 0x4d259a950cfe10cae, 0x32a9240801dcd,
0x17533812683dce, 0x4d259a950cef0dc8, 0x4d259ad0cef0c6d, 0x5ddcfd416ab6b8a10dcf, 0x23b5b4bd60eeeaa5dd0, 0x64fd5cb0550cfe10dcf, 0x5400a2aa8000c50dd0, 0x1002aca554e2a801450dd1,
0x439dee7d4d9295d4d56732e3d0587, 0x64fd5cb0550cef0c40, 0x327e610d644a829d30ccc42, 0x64fecb0550cef0c40, 0x200202aaaaaacdd2, 0x64d25a4d50cef0dd3, 0xc9a4b0550cef0c39, 0x9a4b0550cef0c40,
0x5574a76a557cc85d7ed53a610d57, 0x9a4b090cef0dba, 0x64fc2d865550cfe10dd4, 0x55cdcfc00949caaccdd5, 0x193fd0618ecd49caaccdd6, 0x64fc2d86950cfe10dd6, 0x1308c127583dd7, 0x64fc2d86950cef0dd8,
0x327e16c4ba9653a610dbb, 0x193fd26c33ba95553e10dbb, 0xccf807247f0dd9, 0x547dc986e170cef0dda, 0x64fc2d86d0cef0dbb, 0x9b9fe85052a18c30b75, 0xaa76563052a070dd5, 0x564fc509a950cfe10ddb,
0x564fc29a950cfe10c42, 0x64fd410a92950cfe10d9a, 0x64fca109a950cfe10d9a, 0x64fc509a950cfe10af1, 0x64fc29a950cfe10b75, 0x273e17416899553cc86, 0xa5652f7a08f3eafccd9a, 0x2a61185ef44a9aad3a30d9f,
0x64fc509a950cef0d9a, 0x193f31f8f44dad2a5da2, 0x64fc29a950cef0c86, 0x291b9f80d5485d9e, 0x2000000721597de82770dc323da6, 0x64fc29ad0cfe10da6, 0xc84a687b281f0daf, 0x215971e8416ab49f0dd5,
0x64fd409ad0cef08c4, 0x64fc29ad0cef0dd5, 0x20000000000eaefb211bc986555d3850c94, 0xc98c0d865550cfe10c94, 0x1001864249caaccdd4, 0xc98c0d86950cfe10c77, 0x20002aaaaaacc94, 0x151f66e61dda84e7f0ccddc,
0xb4baa15538542154800caaaacc84, 0xc981d86950cfe10c77, 0xc981d86950cef0c74, 0x1077b928bb322fccccc8a, 0x1004eae8c3a19f34201eaaedd6, 0x2ae97b95384d6e42a13d5524fe10dd8, 0x437b957949fc85426519cfe10ddc, 0x7c5684be0f015ddd,
0x5b77a55538542154800caaaacdde, 0x1590c3abb3e6b72150b6542df0aedde, 0x25d52d87433e2c84035d0ddf, 0x152dbdca9c26b6abaaa13d5524fe10dd8, 0x12ea6c3a19f0aeaaa840be10de0, 0x37be4d86770cfe10dd8, 0x23abae8b214aa774b295d3cddc, 0x400000000000002875f2f725354aaa90fdbde0,
0xc981d86d0cef0da0, 0xbffa4680610dbb, 0x2aabe384cbdd1be10de1, 0x557c70e8255153a610de2, 0x2b3fe909a3750cfe10de1, 0x11a13b2e6c3759d54dde3, 0x401babaaadd917ad680acede4, 0x10052854aef7ae6e9306e665ef562caaae939,
0x10002c2bc5fd54acc9e8ba6acacca0, 0x807da8ae1d5d9f35b30d9fb6542df0ae2fd, 0xcea8ab21a6587dd6, 0x2eafbe90e8423750cfe102fd, 0xc98309a950cfe102fd, 0x66564de39db05a182939, 0x15d28774ee5255530455d0c79, 0xc9819a5550cfe10c79,
0x2159378e6f414ac95cea1cca0, 0x744a55439f50741cbc, 0xac9819a950cfe1067e, 0x40000000000832c8bbf6aa9b9f558c1c42, 0xc9819a950cfe10c42, 0x273a38746899553cc77, 0x32a7be909965550c7f0c79, 0xc98309a5550cef0c79,
0xc98309a950cef0c76, 0xc9819a950cef0c74, 0x565a93fe4a18a10c79, 0x33fe90e825370cfe10c86, 0xacb52d04ee18a10c79, 0xdae952a77a1dc4feaccca0, 0x8000000000018af3f8c14b82d9f, 0x21eb20003eaccdd6,
0x8013be0002eaaacde1, 0x897b77794bdee96e55c33fccccde2, 0x807daebdd5f54be6b63b0debc8543be10dd8, 0x2172553cb400d4cdde, 0x10002150aa8ca01552de4, 0x2b7babea866b7a10dcab867f990dd8, 0xc98309ad0cfe10c79, 0xc9819ad0cfe10c86,
0x5ffd235a023ca0, 0xcbcfa46801dd8, 0x2b2d4bde82770ce1f0ddf, 0x12de4f5e52bba109ddab210fccde2, 0x12de4f7d2bba109dd4aab210fcc6eb, 0x544bb40bb4259b2de2, 0x7cb7b77794bdecaa846ae9559569aaaccde5, 0x25bc9efa43a109dd4aab210fcc6eb,
0x25bc9efa43a109dd4aaa90fcc6eb, 0x40000000000002cb793df4874213ba955521f06eb, 0xc98309ad0cef06eb, 0x15353aa35a9d57b92, 0x2a37ee96420557bbdc5, 0xc9819ad0cef0dd5, 0x200000000000000473321d0d8b513e10de0, 0x361ddd0d86d0cfe10de2,
0x3a7e31dbe842950dc2f0d9a, 0x7cfc61e82d0cef08c4, 0x4fc509a950cfe10af1, 0x4fc509ad0cfe10d9a, 0x1d0941ce283da6, 0x9830d86d0cfe10da0, 0x33bffab2352a08e10dcb, 0x98309a950cfe10dcb,
0xeb52364a50610de2, 0x21567557553a0f8d2e75b4cde5, 0x98309ad0cfe10d9a, 0x756909c8655575870da0, 0x74d6190996555049f0db4, 0x98309a950cef0c76, 0x75a909be1a81f0da0, 0x98309ad0cef0c6d,
0x5cc0cd4a867f0aeda0, 0x2155451875da2aaa41d30aacdb4, 0x26b615a14a867f0aec5c, 0x2635d634a867f0aec66, 0x27e14d4a867f0ae8c4, 0x100127cb55acec72515d54c32ff0ccaf1, 0x43caf96dc6d0a55727f0aeaf1, 0x4f996aacabebb43e381eb75,
0xe981b42950cfe107f2, 0xe9819a950cfe107f2, 0x9819a950cfe108c4, 0x9819ad0cfe10af1, 0xe9819a950cef07f2, 0x9819a950cef07f2, 0x9819ad0cef0b75, 0x54e47290a465750dd4390c50,
0x2aaae72abda9b64a6defccaacc5c, 0x5542079508795593ec66, 0x157737282edbbbae0c86, 0x2aa905654b079557ecae, 0xac98cba10550cfe10c50, 0xfbe92efb20d5d95c5c, 0x49157643b03aa91da0, 0x4014b2a77d5f75991cdcfbaadd4d6134aecc387]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0x564fd7610550cfe10db3, 0x5555dcfd42552c36d0ee9ccccdb4, 0x5554c72abab6ea6e57d89f0aacdc8, 0xaaa64a153156f41d5955932edcc, 0x80019652aa08a5342aedcf, 0x564c9b082a867f0aedc8, 0x200c53d755c055d0dcc, 0x400e43a8566c09590dd5,
0xac986f610550cfe10c9c, 0x21daa9ca9556c291fe8e7d30b9cddb, 0x1b553952aad85c5538e7d30b9cddb, 0xac993610550cfe10c50, 0x36abaa128540543bdf5590c9c, 0x36aa07974b5aacaacdb3, 0xc993610550cfe10387, 0xac98fa10550cfe10c66,
0xc98fa10550cfe10c9c, 0x12dd554d6aa6eab6ee2ecd829f0aacd9c, 0xbac983082a867f0aec8b, 0x155556a840e404d9c, 0x15930610550cfe10c50, 0x1930610550cfe102fd, 0xffbea42a63b9538dd30aac387, 0x1070abe7f46faacaacc39,
0x20e152dcf9da89d30aacc5c, 0x3fe3d59b757caeda829d30aac387, 0x130610550cfe10387, 0xa9cebca83caa9daee9f4c5c, 0x2ab63548b26b4826e32ec8b, 0x564c76a4d50cfe10c5c, 0xac98ed0550cfe1067e, 0x17f0692807c66,
0x100013759396aca4519966fa1aec86, 0x556c373b5a6e1283c9c, 0x10001959391abac8dc519966eb211aec86, 0x2655554afebdc8e5d4f5e62cccc28a, 0xc981a4d50cfe1028a, 0x400e43a8656c1089d0c5c, 0x193030550cfe1067e, 0x11981a4d50cfe10c42,
0x1003e95fa0850c86, 0x7cf9155655425fec65aacaacc8b, 0x7d4aab2355fd5593bd2fbb86473dbaacc9c, 0x7de5753eaaa570e85755dd6efe5acaaac27d, 0x13030550cfe1027d, 0x5555fe774e2fa987955951e67e, 0x555fc50551295d1b5e, 0x5554b3ba1528fd640bbeafaec37,
0x564d7ba1717d64154eafaac67e, 0x4c7d082a8677bdc37, 0x98fa10550cef067e, 0x4b2d5045f532cc4ec37, 0x5aa3555740801810c42, 0x10b2aa05e4002c6c, 0x10155555fe4aa15314be674aeafaacc8b, 0x555d6e5baa6e6a849775951ec9c,
0x200724fab4e40ef0cae, 0xe983082a8677ae929, 0xa827556aad2aaae09ecd0cc37, 0xe983082a8772af0c8b, 0x15067d5476bbe95557055a6bdcc37, 0x17d3551d87dc63285661abbc9cc37, 0x1d315e93543b777bd28a, 0xe983082a877af028a,
0x4a15275fd5283cc37, 0xf9a52801e412c74, 0x844ddc8d4299295d4d56732e3d0587, 0x56ee46a1b3954ea9b9970fbd587, 0x6e4d55be17097d4cd3eacbbd9b3, 0x1d30610550cef028a, 0x130610550cef067e, 0x13030550cef0587,
0x801d4aaaf524d550929, 0x1b56eb54b361551ccd5509b3, 0x400a9af742fea3d5551cc555550c37, 0x74e5be17f51eaaa922aaaaccc40, 0x4e477e17f51eaaab862aaaaccc40, 0x1392cfdc0af867fd50c37, 0x3addd3f51d3ea73feaccc40, 0x1fdd550fa5a919cd4c5c,
0x20004fd52f2a51ea352c6a, 0x2b63dd3f550c32fa73feacc363, 0x8ce265f2305c40, 0x40a7634153b96d429296400c5c, 0x93ba14a80003c6b, 0x1b91df9cbca6d656493feaccc5c, 0x15a8d55085c74, 0x3260c20afc3bdf0ccc5c,
0x2b6ee5bf35bfff2a8ce2caaaacc76, 0x1596df8013f548ca01552c84, 0x472a954942aa76992800610167, 0x2aaad49a6ebbb215535b593f1947e9eaae167, 0xf955403a9200d4c596, 0x3260c229fc3bdf0cc167, 0x3260c22fc3bdf0cc363, 0x3ad5682add90ca000596,
0x64c1845f877be10596, 0x1900b9285597, 0x75e731b85500494a, 0x16b83d742ecd8155002c37, 0x6e4c18453f867f0cc167, 0x1d5550726ea8010ccb2e, 0x22f6554b08001d0c40, 0x6e4c1845f867f0cc167,
0x5a6e31bf800194e, 0x821085a6ed939b0e542192454cab0, 0x10b05a6080ca8054cb2e, 0x1493a766984250d91aa90ae58d, 0x1d010ba4b43d000a10c40, 0x101f5965ebb26cac81a10c40, 0x64c1845f867f0cc167, 0xc98308bf0cfe10363,
0x4e74716970dc32354d, 0x36eb6d52927f0aac58d, 0xaa855dd5164fc5d5f4c596, 0x1570ab57bddaa425b0eab0, 0x1012165554aad852350a926caacc40, 0xac983084867f0cc596, 0x82096540001cec40, 0xe9a1052a298f3a72800aaaaaec5c,
0x56d7f76fed4b867f0aec5c, 0x42caaa955b0a46a15242aec5d, 0xadafed5dcb1bb867f0dbc76, 0x1570ab57bddaa45b0eab0, 0x1593061090cfe10985, 0xe9536eb6d4b867f0aacab0, 0x1bd2a6dd654230baa84217aec06, 0xd829b756da5e567f0aacc06,
0x193061090cfe102fd, 0x89b751d765e567f0aac54d, 0x15485400a6b58d, 0x1952742a3865e567f0cc54d, 0xdab776dd6da1925c2f0bba, 0x3b26ca8a9507c06, 0xdab75aadb0cb86e17ae9b3, 0x56767555422e4a59f5b2acc50,
0xfe84bf65a493fcaaaacc5c, 0x36b3aabaaaa15b6865fca7f0ae254, 0xfe84a95b95559493b6a59b3, 0x159d55d5555d5b2c865fca75934c167, 0x13061090cfe10167, 0xa8949a593b9ff97c254, 0x5557de4aab2ab6bbb7772773ef2f02fd, 0x40194af864b2166aae387,
0x564c9b08bf0cef02fd, 0xac98308bf0cef0363, 0x5752aa11d5557452450387, 0x2aa354a4a800c5054d, 0x1954aeaaa84b0cb8670fcc387, 0xe98308bf0cef0363, 0x98308bf0cef0387, 0x40483a55538aa573ba82c5054d,
0x1001365554aa95ceeb65525745054d, 0x74c9b082338677cc1c2, 0x74c9b08248677cc1c2, 0x2a13a7d7485d5551e6, 0x2a05cab9542ea9eae54d, 0x4038e0a9d64aaa79c09d0591, 0x100032aaa554ff9f5351cc9d0591, 0x74c9b0848677cc1c2,
0x5555a90e98b6feb3eafaac54d, 0xe9830848677cc54d, 0x2ee6068ddd4aaa90fae591, 0x5522a980b4aadae596, 0x24a42a549d847f5995908, 0x20241592aa9d652a573d807870, 0x207701054ea0a8004872, 0x200065554aa95cf76552540ae870,
0xe993610670cef01c2, 0x1055aa0ad652fd280720b, 0x20a82b5948d6742a35906ce2fd, 0x3655d0afaacffadcaca92ab20aae596, 0x1d30610670cef01c2, 0x1500ee501930e596, 0x15092d5e754aad0fae6eb, 0x1d3061090cef028a,
0x130610290ce3d0363, 0x54907f6924ea1554d, 0x92d90ec9435550cea92bd55591, 0x4154ece391d55554340cc870, 0x5c52cad56566565473595adaac591, 0x5e4a6e50d55556675495953adae870, 0x1fd50255f95528ad577ae8fa, 0x9830ad270cef0870,
0x10003f264bd59dd0c842ae8fa, 0x202546aaa9dfebc9ba8faa56b644985, 0x800b34201629644a9c, 0xa9200fc0006ad06a9f, 0x209500554dd56e55e4dd435d50aca864aaaa2aea9f, 0x1b950a00ea6eaa5, 0x130610670cef01c2, 0x152401faee936280ad0642257,
0x20f793b53ac7d4c964aaaa2ae1b5, 0x13061090cef01b5, 0x8d4752da5ba301c2, 0x4e5376644c87250, 0x10acfae0d955e562aecc250, 0xfe84a07ba1482257, 0x13030490cfe10167, 0x2172c1d0250,
0x13030490cef0167, 0xd853a0b174900428a, 0x1303090cef0167, 0x8283a9314ef028a, 0x435973002714575550363, 0x81d74ae55d28004387, 0x11a00bad50801573, 0x21d55c24deac8747c850591,
0xda983d539176e4f219aaaaae591, 0x26062edf27d35d0591, 0x2a0b61a4c633faecc594, 0x2d30ada94a14ecb4a35b0, 0x46b8a5b3573ba84d54046eb, 0x21d55c24deac87405ae870, 0x4c0c5d8e7d35d027d, 0x109201e957591,
0x2000000000036b3ca9bad8c2f367e7756fcc594, 0x21a81955000055b0, 0xa40c57ea96436ae0724f, 0x11c4aaefba4a3085a8d572ce, 0x12400000000006d679775390fecc5754afcc24f, 0x92000090000026d4d9d5390fecc57590afcc24f, 0x4c0c5d8e7d7d024f, 0x1973700099b027d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x9818bb1cfa3024f, 0x197301e1281f02ce, 0x10a540b6e7363, 0x1303051cfa3024f, 0x10a52e90022ce, 0x130dda50594, 0xcb983d501532c2ae25b0, 0x40000000000380aeca562828af,
0x1176695f3398ae1edb8fa, 0xf85d501537142ae12985, 0x11a340b53eeccecfec926ea9c, 0x200000000000000000000000aa35c95519d97de4f76553a90aea9f, 0x200000000000000000000000a0ef637555087ed43bb2a9d2accaea9c, 0x1303051cef028a, 0x40000000003cc0cceabab7b8c1587, 0x566403fdbc3755505b0,
0x96aea6e24080418fa, 0x98198127d7d0587, 0x4bf31ead0ec9d9421d9390985, 0x13033024fa30a9f, 0x13030394fa30aa9, 0x74c34bf2902175550ab3, 0x7d4fc094a521355550ae5, 0xda983b752a9fce9d9554a175550ae5,
0x11d5d40cbdc8553aee159dd3aaccaf1, 0x4c0da1e7d7d05b0, 0x549d30770afcfda5457590ab3, 0x19737015f8030aba, 0x9818167d7d05b0, 0x1d0f9df9494d9390ab3, 0x1b5338ef7fd0655459b0ae5, 0x130302cfa3024f,
0x214a814362985, 0x1d30d1856f7e6fdbaa9, 0x9819bc2cef0ab3, 0x130339004ef0ae5, 0x3e60f54dc2774941b9d0af1, 0x13033024e3d0587, 0xcc87a49485af1, 0x1010c84321901c2006687,
0xaa553e10556ceddd56764f6565414eee687, 0x13f0a77a6a12a8aebb390687, 0x13033380dc2f0687, 0x3e61e1ecb6adbb0a9c, 0x13033024ef0587, 0x8005ac972b200263, 0x36a60f6555dcca5515d650263, 0x40674592817203a04265,
0x33b2d92817203b200265, 0x100000000003fde6dc5bb5553731995457dd3d44a3, 0x15b370013e50a9f, 0xf981ebb80dc2f0263, 0x7cc0d6652b0ccea54a3, 0x7cc3c3d96d5a50912, 0xf981e83cef0263, 0x981ee80dc25b0265,
0x40000000000bd015d0562824a3, 0x1753380126b912, 0x1528a955359ba52ee9b6a8a, 0x2d002aeaa940aa5a9c, 0x4a3c25caeaa940b6a10ab3, 0x9830ee80dc2f01b5, 0x981ee80dc2f01b5, 0xe82aafc0c6f0265,
0x3a606a39256aa9bbb0687, 0x3a60d7667420bab262a8a, 0x981e83cef01b5, 0x3e60ef32a12a8aebb3904a3, 0x981bc35c25b04a3, 0x1f3073a57f94942b9d0577, 0xa894ccedb8bba9b6687, 0x981bc35c2f04a3,
0x130302dc2f0577, 0x981bc34ef04a3, 0x12ac35034930687, 0x11a00a4a84b502977, 0x190a82b2057f8397b, 0x12bda9aaef9f8642aba752f985024b, 0x130302cef0167, 0xdf86148524b,
0x25f198f0d2827387, 0x4277a5baa56432624a3, 0x97c633d33ae1e7577, 0x7c1774a725c36504a3, 0x42761dd52b2192eb577, 0x1d2ffaa9a1db35d52b21b2ae687, 0x4be31b5f5a170f57bb977, 0xf82e82725c3650687,
0x954605ef4392e1d9390977, 0x400000000000002b40785edb97b, 0xedf835285a8a, 0x7c28774a725c2f04a3, 0x8c08741392e1d9b0977, 0xf850e82725c2f04a3, 0x11a490cce801aab, 0xf82e82725c2f04a3,
0x836a30403cee2ab3, 0xf82e82724ef0aba, 0x755561e82772425b0af1, 0x40eae85dd29dd53a1bbb0a69, 0x81d501dd29dd53a1bbb0a69, 0x745d5d0bb673baa7425b0b0c, 0x41741392e1bbb0a69, 0x400000bd5d19f74ba770dd23af1,
0x400001c0842e82725c2f04a3, 0x82e82725c36504a3, 0x42ab1dbe8272547650687, 0x3aa67db9d943b2a85a69, 0x8450e82724f650687, 0x6642e82724f650a69, 0x842e82724f650a69, 0x850e82724f650687,
0x3aaa538f41392757b5a79, 0x75d69fb04e1b82af1, 0x82e82724f6504a3, 0x850e82724ef0687, 0x82e82724e5b0a69, 0x82e82724ef05b0, 0x96a301b03283650af1, 0x547dd86e170cef0b0c,
0xf8429a724e5b0b75, 0x11957fc7775370aa4f5d54ba1d9390b8d, 0xf829a724e5b0b8d, 0x13081fa4dbba, 0x2a192a4e43929542bba610bda, 0x7c214d9f24ef0bda, 0xf8429a724ef0387, 0xf829a724ef0aba,
0x1d5786721cfba955af0af1, 0x82a92724f650265, 0x829a724f650265, 0x414d9f24ef04a3, 0x829a724ef024f, 0x4fb953186ff41054adf0cc265, 0x54da3dd06df545d5d9b04a3, 0x4ff5717a0d8d52a9d30cc4a3,
0x9fea03a0a55aa9d1cc4a3, 0x850e823cef0687, 0x3aa78f41052dd1ccaab, 0x1000003cab5aab58ecd61df7b0ae5, 0x82e823ce5b0a69, 0x2b23774b21cef0ae5, 0x5ced4e40070faacccaf1, 0xa82e8321cef0ae5,
0xa82e823cef02cf, 0x82e823cef02cf, 0x15579d0b62d5aa9d1cc4a3, 0x15b55d0b62d552a9d1cc5b0, 0x100000257cb22d8691cea5687, 0xf8429a0bcef05b0, 0xf829a0bcef028a, 0xdaaea81390d2ad590ebecc4a3,
0xf8429a3cfe104a3, 0xf8429a3cef0387, 0xf829a3cef0387, 0x8000000000000000000000000ca941d1cea55b0, 0x829a3cef02cf, 0x118096924ef0687, 0x234a43a5518d521955995717, 0x1b5552bda9c92bcbed541718,
0xf85086bcef028a, 0x1f0a102cef028a, 0x1f0502cef0387, 0x195fd585614ba9555215b067e, 0xca85555d5486ed52d59555718, 0x546a8db70415bb7f2, 0x8000000000000079554a8543550ddaba9555c6f0820, 0x200000000000001e554084b4ba95552f067e,
0x3a01740610820, 0x32be28cb2ad955525b0821, 0x200000000000001e55404b4ba95552f067e, 0x3ab2484394ba95552f0821, 0x1050324ef024f, 0xca99e571a75a5d2dae67e, 0x32aa0425ad5aa9d1cc821, 0x414fc6bcfe108c4,
0x418c35e7f7b097f, 0xa8299c3027f7b0a69, 0xa8299c067f7b0a69, 0xa8298127f7b0aab, 0xb4a12c8c5006aba, 0x9800d67764bd04abc, 0xa828167f7b0ae5, 0x1955b2d2a7ba822afccb0c,
0x15fd173abb35a83b75, 0x546a95c3404e3590b8d, 0x15053380cef0a69, 0xaacb3024ef0b8d, 0x1bf15a9d54dbda, 0x15053024ef0aab, 0xa82a42bcef0b8d, 0xa8286bcef0b8d,
0x1795539004b66bd0faacccc06, 0x150502cef0821, 0x332b65e85b0c, 0x563ea8fd000210c06, 0x1019552993a759dd92f44caaaacabc, 0x15569bbba98fd2a9426b54e9bdccabc, 0x1053380cfe10c06, 0x1053024fe108c4,
0x828167f7b097f, 0x1b3c6a51a9e5e7f5d0abc, 0x8286bcfe10abc, 0x82ea9c8750acda9dc3faeccae5, 0x52e7af0f6baa6f3fdf6c06, 0x10502cfe10ae5, 0x432514c91ea99c57cc1b, 0x756c65099e545355982c42,
0xeac98c53bd9514d4ea6f553c087, 0x1053024ef0087, 0x9a902ce5b0aab, 0x10502ce5b0aab, 0x10502cef02cf, 0x7c2dd48b0cc6aa15c06, 0x3e169fc6863fb5c1b, 0x7c2d3ad83c6aa15c1b,
0x1ff783d72597b5bdb, 0xf980ad8b146aa15c42, 0x400000000000002ffbc0104be50c48, 0x6d4dca3ad9f2e18c60c53, 0xda9b9475b0ee18c60c54, 0x800000000003823fe854b82c55, 0x1f295c601c5c, 0x15358e0dd7dda2ccaac12a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x1b53729767faba4fe10c5d, 0x3e60b678de7f7b0c53, 0x7cc16cf027f7b012a, 0x400000000002cc044bcdb4ea15c63, 0xf980d85d92a83c6a, 0x7cc16c1e7f7b0c1b, 0x1d12928c21a10c42, 0x21be876e0714357390c54,
0x74c3ca38a7f7b0c54, 0x1d12928648a10c6d, 0x100000000001fe03e55daabcea15c70, 0x3a61e535e7f7b0c76, 0x3253f06b6349dd595c77, 0x32a0210402195c79, 0xd952fe03c7f, 0x100000000001f2a6b1d6cfb50c6aa15c80,
0x179010c550dc25b0c81, 0x4c16c1e7f7b0c54, 0x4bf3015b24628a10c76, 0x1f3015b0ea28a10c76, 0x36a6ce9f8931455590c77, 0xf980ad8c91455590c77, 0x5ed14a2c965a5c80, 0xf9a7f28a628a10c80,
0xf982d8b14fe10c76, 0x540d5a2b929b6c77, 0x7cc056c3b86e9b6c77, 0xf9a75b18ea18a10c80, 0x6d4c16cf1bcfe10c53, 0x9f835753fc4e9aeccc5d, 0x219554005c850c84, 0x3e003380b5d0c85,
0xda982d9e04fe1012a, 0x1f39725250eeb565a30c72, 0xda9cbb77ecadd0643a30c72, 0x400000000006f980d85d6b82c87, 0xda982d83cfe10c72, 0xf982d83cfe10c8b, 0x400000000000007a9bbeea534b255b9d0c99, 0x1953015040d5590c9c,
0xaaa980ad80c9c335590bf2, 0xca980ad8b14335590cbc, 0xa8c2ddd8143770cc5, 0xa982d8b14fe10c99, 0x982d8b14fe10cbc, 0xa854e3485d1f, 0x54c16cf1bcfe10c42, 0x1000000000003507b016b82c53,
0x32add53a81a982aecc8de, 0xa982d9e04fe1012a, 0xa982d83cfe1012a, 0x982d83cfe1012a, 0x6d4c3c58a7f7b0587, 0x80000000000d70bf014b82820, 0x100000000001b6a602f22dee39f6939, 0xda9878b14fe10587,
0xf9878b14fe10939, 0x80000000000db5301791a18c30982, 0xf98783cfe10982, 0x1000000000003507f014b8298c, 0x2dd3075d4102523bdb, 0x200000000012fd0ba13e5682bf2, 0x54c3c5bdcfe10c06, 0x100000000001eaaae38a2db2faaf0c1b,
0x16e9ba92ba550aa6efe6f3aaf0c42, 0xa9878b14fe10c1b, 0x9878b14fe10c54, 0x400000000007ca980bc8d0df430c5d, 0x98783cfe1012a, 0xda980f809555213d0c5d, 0x6d4c07c2bb955521f0c5d, 0x5d409ec4a9ae521f0c76,
0xda9878b14ef0c5d, 0xf9878b14ef0263, 0x32a603e51dcaab7ea5939, 0xa9878b14ef0939, 0x9878b14ef0263, 0x2f2602aea35aef97c5d, 0x6d4c07c6b5c7f0c5d, 0x80000000000000000005aabb853d806f97c77,
0xda980f8d0c7f0c5d, 0xf980f8d0c7f0c77, 0xaa98783cef0c7c, 0x800000000000007375390d65b5ceb7e1f0c84, 0xa98783cef0c5d, 0x98783cef01b5, 0x5d54d3e8d7b8a10c77, 0xda980e8d7b8a10c7c,
0x5c2cfd82e5cf0c81, 0x1b5301d1a28a10c7c, 0x1f301d1a28a10c7c, 0x5a0e292b003c84, 0x276603a00a101df, 0x1300914fe10c7c, 0x400000000006da980e8ab6b8c308fa, 0x400000000006da980e8f0df4308fa,
0x1530034fe101df, 0x130034fe108fa, 0x5d409ecc3bb955521f0c8b, 0x6dc06cc3bb955521f0c99, 0xdb80d98d14e1f0c76, 0x1d30b372c95dcabfe1f0c99, 0x42a06856c3bc9c, 0x654c0743bb955521f0cbc,
0x15301c314ef0c99, 0x15300914ef0c76, 0x17307e003f0cbc, 0x292ac6e00cc5, 0x130034ef0167, 0x170bb50178a10820, 0x200000000000eaaa129fc58afaaa2bc81, 0x1b5008b14fe10587,
0x155008b14fe10c81, 0xcaa8555a55579f948a17aed9a, 0x26ea590b72718ae17aed9b, 0x55a16cd514fe10d9b, 0x2e76a96a42ac85f0ccda0, 0x54b2145bdcfe10dab, 0xa4001fdd81e108a9, 0x1d506c32d4fdd9c21210db1,
0x405325b4b6757dd52a0d5d08a9, 0x82865533abf69908a2acaae8a9, 0x54b1c5bdcfe10d9b, 0x54a345bdcfe10dab, 0xa8045bdcfe10af1, 0x2130c952c99edae15b5bbdb, 0x27e51554ad2ca87c06, 0x2bef3bba17f575afceea5f4dab,
0xa9638b14fe108a9, 0x15008b14fe10af1, 0xbaa81e8d7b8a10af5, 0xaa805bdcfe10af5, 0x15500b14fe10af5, 0x20000048f646b56282c06, 0x7d5e4a5acf14ea5c1b, 0x4001380b5d0c42,
0x14941d2a805428010f3, 0x400f1b80bd4c77, 0x4a0e957c08d42801c85, 0x4091437d034a2d9b, 0x1500b14fe10910, 0x148003f281e10c1b, 0x19008b14fe1026b, 0x85638b14fe102be,
0x1975d6ea55ab146aa58a9, 0x840458a7f7b08d5, 0x400000a000002f64bf0d2282c42, 0x10808b14fe102be, 0x80458a7f7b08a9, 0x80194f7f281e108d5, 0x2d0b2dd2aa57f65a01084ece97f, 0x8a11bcc034204264,
0x1008b14fe101c0, 0xcbae83091466b264, 0xa9d8fd01c2ae28d5, 0x1080b14fe10264, 0x100b14fe10264, 0xd941da8d578a1097f, 0x17483f2807c1b, 0x1b5083f1a18a1097f,
0xa874280bcfe10c40, 0x1508080bcfe10c40, 0x100000000001eab2ee0ed42a2a86faab21c42, 0x2e76a00fd46fcaaccc54, 0x173755dd694a4a89d30ccc72, 0x9baa92778aaa6f4faecc8de, 0xd95eb603c80, 0x1508083cfe10c42,
0x4fd5542a10bf24cea5c72, 0x1b50080bcfe10820, 0x1b50083cfe10587, 0x400000000000d556c2f80bcea597f, 0x5402175e7f0db982, 0xa8042ebcfe10c48, 0x25cfa98c0b38cea34c72, 0xa80405e7f0db97f,
0x150080bcfe10820, 0x1550083cfe1097f, 0x173b5b027d46fcccc982, 0x150083cfe10587, 0xcba8f034ea5982, 0x200000000000001ddd5a0417f9508be10d8d, 0x190080bcfe10d8d, 0x1b5d5716d2ebc66bd9a,
0x80000000000f3575d07e1655efab23d9b, 0x80429dbcfe10d80, 0x8042ebcfe10c48, 0x6d64820ab85d5bbd9b, 0x108080bcfe10c40, 0x10080bcfe10820, 0x15696a070abc, 0x1900852cfe10d8d,
0x1080852cfe10d9b, 0x100852cfe10c48, 0x4000000ba4a77824b82c54, 0x108083cfe10d8d, 0x10083cfe101c0, 0x155003cfe10820, 0x4000000000006d741d84e3370c6a797f, 0x1508052cfe108de,
0x100000000000001f3765d98f13e10da0, 0x1000000000001750359c21682dab, 0x15003cfe108de, 0x200000000000660aa0561850da0, 0x10052cfe1097f, 0x85a7b1c2ae18c1c48, 0x1003cfe108fa, 0xc843da4314e5b026b,
0x2d2ed2f514e5b0087, 0x155008b14ef0087, 0x47a0ad58abd726b, 0x9d804a3f324ef08a9, 0xd846a8b14ef0abc, 0x57efc017ea5c06, 0x8520bf027ea5c48, 0x15008b14ef0087,
0x4beeb3a0c0002d1, 0x4aaaba0d6c68679972d1, 0x36abfa02a2439f5d7939, 0x13b00941324ef0af1, 0x15080852cef0939, 0x1508083cef02d1, 0x6d56c2858290faec42, 0x1500a41cef0c81]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x150083cef0c81, 0x11a05a9c95080149c, 0x100fba118fec2aaa1b957d250c84, 0x150824314ef0c84, 0x15080b14ef0995, 0x36aa3ded0bad2a5c84, 0x3b2e2d94d0cea15c99, 0x150803cef0995,
0x15003cef0821, 0x846a8b14ef02be, 0x153bd07e7ebb52f0abc, 0x37a725cf9514f650c0a, 0x10808b14ef0087, 0x1d90aaa151439f997263, 0x846a852cef0939, 0x400000000000004fec891ef553fef0abc,
0x846a83cef0263, 0x80000000000000b9093211aa016fd, 0x2eba06dd6c07595553939, 0x1908083cef0abc, 0x108080bcef0af1, 0x108083cef0087, 0x1b5d553257238b3ea5263, 0x10803cef0087,
0x5dd523d89772821f02d1, 0x10a4017e3d08d2, 0x2eea93b8dc2bb947e1f0995, 0x100b14ef0264, 0x401edf3ef02d1, 0x803dbcef024f, 0x400000000000003852d4a85509f08a9, 0x1003cef0995,
0x1592c941f801abc, 0x95552aa365249410af1, 0x130ab0e48a10913, 0x98f083e5a10ac7, 0x15f5f685e35055643a2baf1, 0x130f0e48a10913, 0x130f078a1012a, 0x800000000001be6e91fca5ee96dac7,
0x2a0104e48a10c0a, 0x2a010478a10c40, 0x150ad0e48a102a8, 0x2a010e48a102a8, 0x2a01078a102a8, 0x20104e48a1024f, 0x2010478a10587, 0x20d590aaadaba043b2a1210913,
0xaaa557ddddfdddef4ea12932dd501c1, 0x201078a101c0, 0x130f0478501c1, 0x46e27c11e57d724f, 0x3e0104785024f, 0xca8084f6b1435726b, 0x2a0104785026b, 0x1008fc78502d1,
0x201047850587, 0x1055bc04a3f08af, 0x154940b61838e6, 0x155909754a2dd2b25952ab911, 0x54201aaaaa806913, 0xbcde9613590ee92e6b23b2942, 0x25d04a1aaaaa81452948, 0x17900b8a15cb50942,
0x212c2fd3df536967, 0x2faf23bb0d55554a103256978, 0x4baf23bb0d55554a10325697d, 0xf987b825cf0911, 0x201a0a99cdd564f5cfd43950eaceb764029c, 0x1f30f7048501b5, 0xfb5b2193a55cb2d95729c, 0xfaa5a93674b2d9572a3,
0x1f0083cbb069f, 0x4a772a7ae50d555540aaa5d0942, 0x3e0107850168, 0xaaae942a5b5d5999749e463229c, 0x15348770485029c, 0x15556a855eab2b2e721ac42a3, 0x1552ac83555559991ad669f, 0x100032cb546c809408af,
0x1530f71c185069f, 0x1530f7048501b5, 0x7d74ba06d17541269f, 0x2165574baae13a1412911, 0x15348707850933, 0xcab53baa7395dd3f6a1942, 0x5e54e7d56ce37f9155c776791967, 0xbca9cfaad9c6ff22ab8c2a758af,
0xaaaa555421ebc103967, 0x19535fde84dce0257d5562d, 0xaa842194b960b6c108af, 0x3a0009565e90000978, 0x800429550ada6c1c81541297d, 0x100137eb69b0732d17541297d, 0x1530f0785012a, 0x1558770485029c,
0x32aa971eeabea9e7754bf6a162d, 0x195539f4bd7564164908af, 0x13a8545a9524940935, 0xa8d50a8b500497d, 0x2a017048501b5, 0x155870785029c, 0x2a010785026b, 0x2efa03aaaa80629c,
0x3ba01aaaaa80662d, 0x2017048501b5, 0x400035a00069f, 0x20026f4a97172951754150911, 0x815d4a40c506927, 0x201078501b5, 0xda81f435cf0587, 0x406751aaee96d90c,
0x1b503825cf0933, 0x2a16a5000935, 0x5d54275ac9dfbf766dd23942, 0xda9f80c35de101df, 0x1f0c3df801984, 0xdaac2435cf0ac0, 0xda9f80c35cf01df, 0x1b5300435cf01df,
0x1b500c35cf0587, 0x2a0e2d801937, 0x1b530035cf0942, 0x3eba12b3a577287ac0, 0x1b5003dcf08c6, 0x19b00192d933, 0x36a0186850ac7, 0x1b53f0a05850af1,
0xaa819e0d92db32, 0x36a6006850af1, 0x36a007850c0a, 0x15300435cf01df, 0x1530035cf0894, 0x2a600685012a, 0x1500c35cf01df, 0x15003dde10587,
0x191c3b39bddcaab3f6a18d3, 0x15003dcf0894, 0x10e8a14ce95dcaaa779958c6, 0x2a007850894, 0xf866c00f9b08c6, 0x3e007850168, 0x20078508c6, 0x203a1743e8d3,
0x54000612b90c, 0x525074ba5075a3942, 0x55416cfa5074aa595c, 0x36a004a02f0983, 0xaa84a03a5075aa1942, 0x36a004a0f0989, 0x404b499a, 0x5c487a9ed92daa9,
0x6d4008030aa9, 0x10000095d0074b90830ac0, 0x1b500c30f0aea50, 0x17481295087c40, 0x5d203dbd34be10c42, 0xf8407a701f0bdc48, 0xa9210a94975387c54, 0x36a101861e109b0,
0x2ab6383dbd33c2f0a6e, 0x36a018603e10c48, 0x36a01861e10c5d, 0x55454a8db787c6d, 0x1755080c3017aea50, 0x400005c9f81087b282dacc, 0x129ba11acaea64fbeea72c81, 0x2eaa1018602f01cb,
0x36a1018602f0a50, 0x2eaa101860f01cb, 0x36a101860f01cb, 0x43435555d771dac95919, 0x36a018602f09aa, 0x224a1aacacedfbc579b0, 0x4aab250a8615939ab823f57a35, 0x25559285430e9cec15fb557a50,
0x4aab250a8461d39ab823f555a35, 0x400000000000000014e94a11aeeed9ba823b5555ac0, 0x866554d7a6f6f5080ea990acc, 0x100485764cafa6f6184d66402a990c6d, 0x2ab250a83d3e9723f0a35, 0x67552f70f6a1a50, 0x1133a1aaaaacedc8ad92dac0, 0x200000fd4c942d200c84,
0x5564a1507a70f23f026b, 0x200000000000000000001baa5664a79c1d5dd552ab970, 0x19bdd90521a35, 0x36a01860f01cb, 0xba41e5f508f0970, 0x4000000c483d59db4c830ac0, 0x175500cf0be10acc, 0xaa84107a5d1c2f01df,
0x1506b1ca183650a42, 0xaa8407a5d0fe101df, 0x2eaa01807e101df, 0x36a01807e10aa8, 0xa4a165f28f05a7, 0x5403cebaa89551e596, 0x1755020cf0af06c8, 0x2a15509566646b2ab3a50eb21acc,
0x2eaa041806f06c8, 0x2d042e80509ef, 0x2eaa01806f0ae5, 0x2a04072381c6d, 0x2ea6e1d90f95709f0c8b, 0x36a01806f0ca0, 0x5d540830010d80, 0x6d40830010a81,
0x5d540300210c5d, 0x5d540300109d0, 0x6d40300109d0, 0x2eaa040a03e10ac7, 0x13ac35342021f0c5d, 0xa9641074aa5d8d, 0x2eaa040a02f0baf, 0x2eaa00a02f0d8f,
0x170eaa42ab8218c210d9b, 0x17550271e0f0d9b, 0x5d540800c210d80, 0x20000000001a247eeb986a96dda0, 0x400000000034d0b4b99e54763dab, 0x2eaa040a60d0db1, 0x2eaa040a0f0ab9, 0x2eaa00a0f0530]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x20000000000f6a00a03e10ab9, 0x80000000001a92cae1685421f0ac9, 0x36a040a02f0ab9, 0x36a00a02f0983, 0x4f7d9cbbaa9552dac9, 0x36a00a0f0530, 0x8d57e02b4aa5989, 0x1551654efb2abf5523ac9,
0xbaac92701fe10ac9, 0x1198fd2807b93, 0x2a04061781c28, 0x175502701ef0bfa, 0x2f32bf4b6c703a61027d, 0x20000000004eb644d97cab2557ec5d, 0x40000005d75ba16f655d55abaaf0d57, 0x2ff20d950c81d9b,
0x843d75f6dba64b2b2aaf0db1, 0x175592400be1027d, 0x5c2bf486b45f0bfe, 0xbaeb742d97d4b257aec5d, 0x175590dc00af0612, 0x32ae31dfee4b250fae9cd, 0x175592400af0612, 0x175502071fe10bfe,
0x2eaa0400be10ac7, 0x2eaa0400af0591, 0x5ca715f65f04be10612, 0x2a0ef7aa9d43a766c8, 0x17550c501fe10612, 0x17550701fe10612, 0xa86b1c0ef06c8, 0x2eaa000be10970,
0xad8521beca78309cd, 0x2eaa000af0a42, 0x4bba16ede5f775523ac9, 0x1b553400be10ae5, 0x1b50701fe10612, 0x1b50fc00be1027d, 0xba98720757c83a9f, 0x36a000be1027d,
0x7d54290b6557902f0baf, 0x47bf015a9d7bbb, 0x36a0400af0ab9, 0x36a000af0983, 0x6d4000610a42, 0x6d4080030b95, 0x6d400030baf, 0x1559241807e10bfa,
0x159241807e10bfa, 0x2aa0418603e10a6e, 0x2aa041807e101df, 0x5d451e18b2baab260a6e, 0x2a041807e10a6e, 0x1d02141913e1097f, 0x42549564ab609c2, 0x15502071fe10a90,
0x155021ae781a90, 0x2aaa04a6fb2da75432a1ac0, 0xa890a531b64be10ac0, 0x2aa0400be101df, 0x2a040a03e1070b, 0x11b26ddfba75523820, 0x13b02143713e10820, 0x13b0214a550be1097f,
0x554d03b1d9be109c2, 0x1502706a13e108f7, 0x4685bb3199f55239c2, 0x2a7be9274aa5a94, 0x1502121be10820, 0x2a0400be108f7, 0x116e1902432397f, 0x2a01807e109a5,
0x1dd0dc003e10aa8, 0x6cb236470cf967643c9a10ac0, 0x155012317e101df, 0x1750718350fe10612, 0x15012317e101df, 0x150121be10612, 0x138372b282f066e, 0x15501213e10910,
0x1501a13e10910, 0x2a000be1027d, 0x432a2e8461d6af4ab218de, 0x8000000000000000c26ea6b9d5d0f43433910, 0x15020d650af08af, 0x15020cf0af08af, 0x2a041806f08de, 0x654141d2bb974aa595c,
0xa81187b20df0970, 0x32a2e941d91af4aa570b, 0x202d141bd95c, 0x15020321af070b, 0x2a04040af0999, 0x654085bb1af4aa5a2b, 0x1502e10b0af0a69, 0x15021290af0a69,
0xaa9a121af0a6a, 0x403fc9aaa000eb22ae198, 0x80739aaa000eb22aea5c, 0x10163355435674a728ab22ae198, 0x3a052dbbd930e1f02cf, 0x150212a12f0922, 0x2ed9b0b76eaae67596efbbac0, 0x92e1eaa581ac7,
0x85f12e15aa15aca, 0x1502121af0198, 0x27524aa52cf, 0x2a0400af0764, 0x1d335f430010a2b, 0x1500c916f0a4c, 0x15d3043d4030a5c, 0xa8383f516f0a6a,
0x130c2d8c72aaab33aabbb9057452da7c, 0x6425080eaab2ab3abe76f6c86ac0, 0x150706316f0a6a, 0x15012316f0a7c, 0xe9e14e5121f0ac0, 0x800509215175a2a0c, 0x150706a50af0a69, 0x74aba3db0a8bad72dac7,
0x257f2a5b23eeb4aa798c2d37baca, 0x2954c8eb2aaa1771ed8555cce766b374bac7, 0xac8f06a12f0a06, 0x13243807a69, 0x1507061af0a06, 0x150121af0ac7, 0x2a01806f0ac0, 0x150701ef0821,
0x2a000af0821, 0x24e974a5d75ca81a06, 0x2a00640b0970, 0x54008030942, 0x497709d753e81a06, 0x2a0419c61210844, 0x2a10419c609096b, 0x57cfa12be090a06,
0x1d69414e381a6e, 0x542e83733c8df0ac6, 0x2a0419c6090844, 0x2a10419c0b0a06, 0x2a0552020e10aca, 0x1553419d4070a1d, 0x2a0419d4070a1d, 0x10000071aa90dd25081a3e,
0x152dc19c0b0acd, 0x57deaa78c320701cb, 0x2a0419c0b01cb, 0x2a6800e1026b, 0x2a04246090ac6, 0x2a04241610aca, 0x327b974a55274152dacd, 0x200000026edfcabb2597ae5,
0x2a104254070a06, 0x1375694ba52954ba3b97af5, 0x2a04254070922, 0x2a04240b0922, 0x5408006106fe, 0x5ed4d0803f578f7, 0x2a041ac070905, 0x1081aadb8e9952ab979,
0x540830010979, 0x2a10416090a06, 0x2a0416090a24, 0x540800309bd, 0x2a019c16109a5, 0x2b21df4a3a9d2b25a15, 0x2a0241610612, 0x21d5ab85649d4c9425a28,
0x1955d5abeaac923539425a28, 0x199d69b8564d9b38a5a8f, 0xcaaebdf556491adef21a28, 0x1042e8050af5, 0x2a019c0b01cb, 0x665657fba4aca5a9579a5, 0x800e928d2a102bc9, 0x74aa900d556525045581bca,
0x15013ae0909a5, 0x4007538642b2b9686bfa, 0x14fa9c32baaab619548d0bfd, 0x803ebd7675562a540bfe, 0x150ba246090a28, 0x2a02246090bfd, 0x150a91dc6090bca, 0x41825aaacacb2af92c869dc,
0x150a3dc6090bfd, 0x100072555c10954d0bff, 0x13400a19287204c14, 0x150a93461c30bca, 0x2a1460c61c30a6a, 0xa8a099a11f655f202bff, 0x21aa2aeb5aa3eeeaabb9d4db2084c1c, 0x21aa4eb52aa3cacaeaabb9d4db2084c3b,
0x495d0aaa3eacefb54da286c3e, 0x8482413d76dedc6b2b969640c48, 0x4132555556c2efaaaab5550ce6410c5d, 0x21268b2084bdb9c39568640c8b, 0x424696411e576dede6d439568640d3f, 0x2685a9551f566cfdaed9686d44, 0x11a594aa8f2ab366b6f36aed950edcc0d57, 0x153c055412a1005d80,
0x2a141461c308a4, 0xa83f4dd8996fbda6a, 0x1342155475955f0ff804f54101c3, 0x100950a0a378b0bb7, 0x269a9551f566cfdaed96b40bca, 0x2012a14146090bca, 0x21aa2aeb52aa3eeeadb9d4db2154106b5, 0x150a0a378b0bb7,
0x4130dd5566c2efaaaab551ce64109d2, 0x92a02aa3eacefb54da2b40c3b, 0x2a141460908a4, 0x2a02460909a5, 0x5d425524d550d9d2, 0x3a117422add87b557a28, 0x654533aac0a5c, 0x235a098b2ab367fbaaaab5948740a6a,
0x2d04c595555b3fdd5555ab99fd7410a5c, 0x6dabb97a6a, 0x1185551d55555490781bb7, 0x2a14140b0a5c, 0x2a0240b0612, 0x40424614210970, 0x199d7b85647794c94321a8f, 0x150a792090a2b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x150a05329070530, 0x150a49e0901c3, 0x2a140e0901c3, 0x2a05f0010530, 0x2a016121026b, 0x2a01609027d, 0x8b73f4f2070587, 0x45b8b3ca47bab6b5,
0x5400030530, 0x1f00cfa02f0612, 0xc8c0512d35d6b5, 0x64aa91f720b650591, 0x1f00cf20b6509aa, 0xc85413ce1ba6109e1, 0xf853ce316f0612, 0x1d0a78076509a7,
0x420a9e718b7ae9aa, 0x9a107a734ab219e1, 0xaee9dcec97aab2af36e9bd759555a08, 0x10000f0bb9e9f55e1d579b5adebacaafea08, 0x10000010000f0d08f576e4293baccfea15, 0x40a9e718b7ae8de, 0xe9ee7806f09aa, 0x3a60000bda08,
0x6daf61224aa15a48, 0x7409eaa31b863d1bd8af, 0x853ce316f08af, 0x7c080026108de, 0x7c083004109a7, 0xb86a48055bbe13a159509ee, 0x1f0a79c612109ee, 0x4033c80050a42,
0x1f0a79c6090196, 0xe8f6a79d47ed6fbd9ee, 0x1082a79c609096b, 0xada6c219c624109ee, 0x5532d08b5b421a1d, 0x102a79c60909ee, 0x75745d3d2aa02a1d, 0x10a79c6090196,
0x1f023e6c0301cb, 0x3b205ea5a42, 0xf853ca1ef0a4c, 0x853ca1ef0a4c, 0x42f59e0b30bda5c, 0x3e0194a2410a8f, 0x1082a792090761, 0x102a792090762,
0x10a792090a2b, 0xf810bb21b650a4c, 0x1f0214a317650591, 0x1f02a0a316f0591, 0x8554ee0520936509e2, 0x1f0a0a316f0612, 0x1d08214a1b65070b, 0x1d082a0740ba30999,
0x1d082a04a1be10a4c, 0x25b1ddacd9f4aa5a5c, 0x1082a0a316f070b, 0x1df18546801999, 0x99ea0a317e101df, 0x9a11e734ab21a4c, 0x2601dabc842eafaea5c, 0x99ea0a316f01df,
0x14b743fbb1ad5aa15a5c, 0xeeb7c1fbf092dbda8f, 0x102a0a316f01df, 0x1d3b0c00ef0591, 0x10a0a316f08af, 0x7c0800c10a5c, 0x3e140e2410aa8, 0x13f800352daab,
0xbb84151a02994dac7, 0x124aa0c87ae2, 0x2105414609070b, 0xef86a0a0b0bab96b, 0x13f80352dac7, 0x205414609096b, 0x214146090196, 0xf811f21ef01cb,
0xf80bae1ef08a4, 0x3e140e090612, 0x8d51ae2d259e2, 0x102a0716f0aa8, 0x10a0716f0aca, 0x1d50540e090a19, 0x1d5354204c581a25, 0x40000000012000000c9908001b94,
0x210540e090761, 0x20540e090902, 0x2140e090916, 0x3e0428c0d08a4, 0x3e016090612, 0x2000002000024398f91af5a3970, 0x67c135e8d9281a19, 0x8416e9da30e101c0,
0x20419c6090761, 0xab4c7052821844, 0x210424609070b, 0x10212316f09ee, 0x1914b29411bda19, 0x20424609096b, 0x204056090970, 0x204072090a19,
0x2041920901c0, 0x40000000001ba047fe9a87ba2b761, 0x20416090762, 0x1300916f0a19, 0x17b2d40806f0a62, 0x8241a877aea91, 0x82418bb2bd931, 0x1012316f08af,
0x100c904bd931, 0x20246090196, 0x100b16f013b, 0x2016121026b, 0x2016090196, 0x4080803066e, 0x7c083001075e, 0x3e04001ae75f,
0x3e6780030760, 0x7c0800301cb, 0x139de14b1323840, 0xcfbda0048a4, 0x3e000af0840, 0xaa802de308a4, 0x7c0300108af, 0x7c000308af,
0x40080308de, 0x408300108f1, 0x210400af0931, 0x9d825e06f0983, 0x1021205be1026b, 0x102a0a05af01df, 0x81090d7ae26b, 0x1020057ae983,
0x102121be10820, 0x102a0a1af01df, 0x102121af0198, 0x20400af01df, 0xe813602bd26b, 0x2347fb75299f5523820, 0x2104240b070b, 0x2040dc0b0820,
0x204240b0198, 0x4080030198, 0x260006f026b, 0x20001ae591, 0x1d5000af0087, 0x3aa00030087, 0x4200030087, 0x40003013b,
0xbd828fdff53ab2ae587, 0x2a1470d801591, 0x5ed41047eb04ae587, 0xbda82082b04ae70b, 0x200000300003eded7c61026904abb820, 0xbdb94bb7b6eb326aa04ae2a9, 0x1908ab21e5c836eb, 0x417b72976f42b326aa02aae2a9,
0x6ded4107eb090ae4a1, 0x6ded4107eb04ae587, 0x29281462827db, 0x74041ae820, 0xdbda8202b090ae2a9, 0xdbda8202b04ae2a9, 0x1000001d0160904a1, 0x1b0a8202b04ae587,
0xa407ad14ef02be, 0xab4c08b282136e, 0x8b9f3542a5820, 0x2fe10a9fbe1430ae820, 0xa95410f765d56ed290fe870, 0x5ed4107ad04ae820, 0x5ed411ed04ae870, 0x1b0a820b04ae8f9,
0xa554212b04ae8fa, 0xa41ed14ef02be, 0x4aaad07b37f2fb2baab21905, 0x66d55520b04ae8f4, 0x1d280e2828fa, 0x80000061a1743e8d3, 0x15a820b04ae612, 0x4aa176412a6c2ae1b5,
0x1d50609fe108f9, 0x6d41047ee70c12ae922, 0x36a0823f6a6c2ae1b5, 0x150a8540a5487922, 0x200000000000002ca53f95567032ae250, 0xae495d9594b, 0x2000000000000006caa12eaa56750130ae962, 0x2000000000000001cfcaab3966ae97a,
0x2f6a083f6a6c2ae983, 0x5ed410416a6c2ae1b5, 0x5643eb4801995, 0x2a254ea0a8f5dd5205f9909a5, 0x263cc0002ae9a7, 0x805ed41016a96c50ae250, 0x805ed41016a96c2ae250, 0xdbda820216c2ae9a5,
0x2f6a10adcba3c31aac1c1, 0x400000000000005a8542153f4943abaee49ccaac9a7, 0xdbda82023c2ae2a9, 0x4041ae8d3, 0x36a3c36ae4fa309a7, 0x21b5040401ae2a9, 0x436a0f7a6c2ae9aa, 0x86d41ef0c2ae197,
0x21b504001ae197, 0x1d0591c7829aa, 0x1750a8202e06ae587, 0x172a8202147ae587, 0x15a8202147ae587, 0x2b5040401ae2a9, 0x2b504001ae197, 0xee940401ae2a9,
0x800000140de50587, 0x2f04001ae197, 0x21d00c01ae587, 0x4b51810b405bd90612, 0xb47684270d0ae840, 0x542a8654154b5ba30962, 0x5ce3b42139d06ae840, 0x5c4b547f604ae977]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0xb896a82147ae840, 0x8f6a82147ae962, 0x54605ecec1567bd9028a, 0x5ce0737e147ae28a, 0xb9c6b82147ae28a, 0x11e082147ae265, 0x1738ee384030ae28a, 0x171202147ae28a,
0x11e02147ae265, 0x23c0401ae265, 0x8000781136d17a3027d, 0x5ddf4604652cc2ae12a, 0x21d004042ae12a, 0x213c001ae12a, 0x6cdd70f5cf3e9cccc28a, 0x2b3624a5d0a19ccaac28a,
0x24e96ae2aacaac1c5, 0x9d42a5925349541c5, 0x23b004042ae1c5, 0x3aef50b65950cba302a8, 0xa932a1ae1e81587, 0x170e9c0765081612, 0x2b2aef51ef30caf0717, 0x23c001ae1c5,
0xdbbc8202b14ef02a8, 0xdbbc82023cef02a8, 0x100000000000001652942605e54dda9b2bd717, 0x17f08e5ee98a77bd717, 0x17f084e5ef8a77bd717, 0x2fe1080ef8a77bd717, 0x1357864480175f, 0x4a529840f94d7bd840,
0x5fc210158a77bd717, 0x4fa555f9cb07850840, 0x9e1f0bdbab86526d05f43024f, 0x8d7095436f6a159d0b675b9524a3, 0x8d7b750830acebb8cf67f95504a3, 0xdbf82023cef024f, 0x1b7f040478502a8, 0x7c7096b7c8304a3,
0x36fe08080302a8, 0x1000000df9084ac57d57bd4a3, 0x1000000df90848f7d57bd4a3, 0x43e08080304a3, 0x55d674281677bd387, 0x2013da1850573, 0x1b282023cef02ca, 0x1d0a0802970387,
0x36504040af02ca, 0x66f4011e77bd573, 0x2f04040af02ca, 0x1d2805940573, 0x4df41283ab5e81387, 0x159d0404041bd387, 0x5e08080302ca, 0x21d00c01bd387,
0x745075d1d4a14d840, 0x15d15636daba930bd840, 0x1d6c80409828c4, 0xdca9420a057bd840, 0x32aef051e51fbd894, 0x47808030265, 0x153f25c290d854b207aaaacc387, 0x83d0a546a28006840,
0x54ff430a977c559b5682aaaacc387, 0xa9efc559b5549d275d0150, 0x27fbef2753dad8b2b6a040aaaacc6fe, 0x431ecafa941f24602aaaec894, 0x27fba350a9ed6dd2eb36a040aaaacc894, 0x1900503a0003eacc1e8, 0x54ff430a9ed6dd2eb36a040aaaacc148, 0x10f8203cef0148,
0x2e78f68e5f0bd1e3, 0x5215d09f7e811e4, 0x3e08f3b8e50fbab1e8, 0x134aa50a80072be, 0x20167d94551b2aba16450387, 0x8d0a42e1cc975655b3fdb1e5, 0x6dfc1058b7db1e5, 0xdbf820b16f01e5,
0x1b7f0400af01e5, 0x21f0400af01e5, 0x209401e8, 0x42a47919a87ba2b387, 0xa8555a91c0a10bd700, 0x2780b7aab33e9dd3b92eab73a, 0x5fc11e77120bd73a, 0x5fc11ed120bd73a,
0xbf823c0a0bd700, 0x43e08003073a, 0xe823c0caf027e, 0x8548f2550c610bab73b, 0x956654250aa89753bc10183, 0x2ea50416090183, 0x3ae91430bd1c3, 0x5d4a080030183,
0x5add590a1426f604a1, 0x20000000000000000000299d553ab23b4753d794ab4a1, 0x5d208003073b, 0x5e080030197, 0x427800302ca, 0x11e03cef0687, 0x23c07850168, 0x654550d73caf069d,
0x654551e0657bd69d, 0xa932a0395e8173b, 0x654a51e736e41075e, 0xa815019e2fbd760, 0x1975b2a9741cfa463f0764, 0x47800301c5, 0x56a680021cb, 0x20e96c00e769d,
0x12bc1e07075e, 0x6ca00030760, 0x3675b800dfc87764, 0x2ab7950b2f430894, 0xa556eaa024f085f, 0x5e00030197, 0x800010760, 0x5fc10158b7ae70b,
0xbf8202b14ef024f, 0xbf8202b16f024f, 0xbf82082d03ae1b5, 0xbf82021417ae1c1, 0xbf8202057ae1c1, 0x17f0421040af0250, 0xbf820fc0af06eb, 0x17f041040af01b5,
0x17f04040af01b5, 0x149421529e31821c1, 0x1f04040af01b5, 0x148a135628cc101c1, 0x103c041db20e, 0x3e08080301c1, 0x3e0a9e48b7ae250, 0x1f0c8dbfd294af02a8,
0x7c1058b7ae12a, 0xf820b16f012a, 0x4ff5666c2a9d5b266c0590c183, 0x9fefbd8554bbeef59b5b023aaaec183, 0x7c1ef0cfa30148, 0x1f0400af0148, 0x3e080030150, 0xb9e02b16f01e5,
0x97f403184cf65024f, 0x9e02b16f024f, 0x1000000f7025a070250, 0x13c040af01b5, 0x278080301c1, 0xba4e0b16f020e, 0xbb460b16f01e3, 0x56a12e5e1908b0250,
0xb9e0b16f01e3, 0x16b4064b811e5, 0x9e0b16f012a, 0x856416f0cef024f, 0xba4e016cef0250, 0x3a5a9b95a7f273e9eacc189, 0xba4e03cef0183, 0xa864205bb48720e,
0x2fbe03f0a96cfa30264, 0xb9e0096cef0264, 0xb9e016cef0250, 0x6e7cd31467f273e9eacc264, 0xb9e03cef0183, 0x17241a2830250, 0x8000000000a50f9db0554f0264, 0x173c00af0183,
0xac852ceb211e3, 0xce802f0cfa30167, 0x13c00af0148, 0xe802d14be30167, 0x172416090183, 0x553aba126e8124f, 0x12cbd6003264, 0x13c192090167,
0x9e0b2cf026b, 0x13c1609012a, 0x2780030150, 0x1901562850183, 0x8007970196, 0x40404af024f, 0x448080830250, 0x105abb4597026b,
0x11405609026b, 0x405628502a8, 0x4056090265, 0x19180da18502ca, 0x100000000000000092940cb9e18250315, 0xec828fda18a10343, 0x640dd5554a3, 0xec828fda18502d1,
0x1f9015a1850315, 0xddee94094d822343, 0x12a8403254d850594, 0x6ef742a5853a682658, 0xc81fda18502d1, 0xd85d2a3dc2ce7659, 0xee94d280766e, 0xc80ad4d850594,
0x19015a1850594, 0x11c60fc78630658, 0x11c60fc7850199, 0x1120fc78501b5, 0x238c047850199, 0x2240478502a9, 0x40478501c1, 0x8080302ca,
0x238c1628502d1, 0x261b4d4fbaa9c210315, 0x4000f4a97172951754150594, 0x1282a7ac62850594, 0x81f64a19c210658, 0x45065f772c9c1026b, 0x2514162850183, 0x224162850183,
0x1127a868a101c2, 0x1127a86850169, 0x13a540334d5501c2, 0x2241868501b5, 0x238cf00850169, 0x238c078a1026b, 0x238c07850169, 0x10ce0eb78a10189]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x219c0178a10189, 0x199fd0ba5196, 0x219c078a10189, 0x25154b0f552d0dacc199, 0x128a7bb7552d0dacc199, 0x2a72ba566ef5af028a, 0x219c07850199, 0x224078a1028a,
0x22407a8102a8, 0x224078502a8, 0x41868502a9, 0x40178502d1, 0x5d20215054c73a169ae315, 0x8c078a1026b, 0x203c7f0315, 0x407850168,
0x400000a3a800301c1, 0x19d3800301c2, 0x41807e1026b, 0x2064a1aaaaac802315, 0x560c970af0553, 0x20c916d30553, 0x20000052c0607b01c1, 0x41806f024f,
0xb5a070d0bd28a, 0x471830010169, 0x4338300210189, 0x5420c37716543028a, 0xa84192e061028a, 0xa84192121028a, 0x4483002101c3, 0x433830010189,
0xa825d5596e2410183, 0x1120c9714f0183, 0x255d0577067b012a, 0x224192e03012a, 0x1120c92cf0183, 0x22419209012a, 0x4483001012a, 0xeec940046f60167,
0x211830010169, 0x419e0610010, 0x20000000000000000000009319664f2cb8237957011, 0x419e030010, 0x830010169, 0x1380030183, 0x10a5400b6e7189, 0x224010af0199,
0x460f0ef01b5, 0x420ee092f01c0, 0x22400af01c1, 0x44802030199, 0x448003012a, 0x7df65f2871c2, 0x400af0148, 0x802030010,
0x1180030199, 0x8003000f, 0x1d00090010, 0x100090010, 0x2f0087, 0x4a0003012a, 0x20b001012a, 0x10005012a,
0x10004, 0x19955556a547e0e8ce7005, 0x1757aaf823f91be8ce700f, 0x10832e9ccf62010, 0x1757aaf823f5be8ce700f, 0x8c2d1864aabe96805087, 0x4ef63b2c8756c2ab33b650a92e12a, 0x1000000000000002400c0564a3c1d413b,
0x8a593f5b50c855556c2ab33b650a92e148, 0x2f6955f047e0e8ce700f, 0x2f6955f047e0bce700f, 0x42aaaad0c981bcf62150, 0x2f27ead1d6096ceee115a, 0x1793755554aa4e560bce715a, 0x6dced4d57d5272b5bbcf62168, 0x2f6955f07e0bcf62168,
0x86416bbe01169, 0x19b75568643a496cfa1183, 0x2f6955f07e0bce700f, 0x2e12801822197, 0x42955f07e0bce7198, 0x1795595571aa6d60bce7199, 0x10000012ab2aafe02bcf621b5, 0x4955f07e0bce71b5,
0x2f26eaaaa907e0bcf231c0, 0x3219d0841dda67bb51c1, 0x95524df8011c3, 0x17937955dd07e0bcf621c5, 0x2a52eaea9ab14f621df, 0x2f6faea307e0bcf62168, 0x5edc6a307e0bcf621c5, 0xbc9bcaaa5e5f6a8f4e4b24f,
0x2f6faea307e0bce7168, 0x5edc6a307e0bce7168, 0x1f09542478221c5, 0x5ed2a307e0bce724f, 0x852a307e0bce7198, 0x92a307e0bce7198, 0x175d538d2d054cead52e9c1b5, 0x2ebaa71b8d5239ec2ea09c1b5,
0xbaa9baa8e6ddf55239ece3c1b5, 0xbaa9baa8fc3b6b79ece71b5, 0x10000000000000001ae95548eb1ed73e1c5, 0xbc9baafaf83f79ece71b5, 0xec852014c6aa633979b5509b3ef8ca0250, 0x5454aabc1006265, 0x2f6e6155f07e3ce1e26b, 0xa5401ef5c27d,
0x2f6e355f07e16ce71b5, 0x40000000000000000d2b631c363c34d27e, 0x2e1555571b6d6a550cfa128a, 0x2f6e355f07e3ce700f, 0x2f32aa0840a5439fd3e26b, 0x36149c290800428a, 0x1f25c290da97dce7f7012a8, 0x17b75f51b4fe16ce71b5,
0x57656c65375daad5a7537d2a8, 0x17b75f51b4fe3ce71b5, 0x2f6ebea307e3ce71b5, 0xbaaccaaa41fa541bfd3e26b, 0x2000000000000017aad4b415046ab2a8, 0x10000077559955dd07e950cfa126b, 0x2aa949dbea96852a9, 0x5edc6a307e3ce7168,
0x5ed2a307e3ce71b5, 0xcccaab43655ac8a9d3e24f, 0xb86a307e3ce724f, 0x56c23f07ef04e72ca, 0x92a307e3ce72ca, 0x4000073af85a1b64359001e2d1, 0x4c2f0c8fd000328, 0x8000162aee855572555f2ac96c102e2d1,
0x2f63b2c8756c2ab33b650a92e530, 0xdbebaaf83f1e7b4e2d1, 0x1b71aaf83f1e7b4e2d1, 0xcccafff8be096cfa1553, 0x15340e1583577, 0x36e355f07e3ce1e2d1, 0x11cc5d553, 0x159995b5f07e3ce2d594,
0x200420d523ee825a7, 0x400f04b65d28260e, 0x8a1d0941a283653, 0x3a4dcb987d6ed65aaf7ebbb7e6124, 0x36e355f07e3ce7124, 0x4000000000000000142a7cba8b24e1e2d1, 0x541dd42c6a7fae2658, 0x19559f5f492724e7658,
0xaae8b4807a1659, 0xaca9b8fcaab2d6867d52d65d, 0x42355f07e3ce7594, 0x6dc6a307e724e71c1, 0x800000000000007599d683f48b7e7658, 0x6dc6a307e3ce7124, 0x846a307e3ce7124, 0x5ed4a0f24e741c1,
0x200000d597b5f7907e3ce1e594, 0xeaece9365d, 0x3a610b8bff0d55ceae267e, 0x2b26b661717e724ea5687, 0x2dd4b54168056c8, 0x2000000ab27e61704948e7b4e6c8, 0x2bad5692950ce1e6eb, 0x400001ab26b637907e3ce1e687,
0x200000000000001d4aaa0864205d637d4d6f7, 0x1593f5f7907e3ce2d6f8, 0x415d6f9, 0x5d557552a1cb04c5d6fa, 0x1548540a6836fb, 0x400001ab26b637907e3ce76fc, 0x2b2f6a15907e3ce1e1c1, 0x2b26b655907e3ce1e1c1,
0x400001ab26b69907e3ce71c1, 0x2aba356728995e6fe, 0x2000000aaaa180fcb86aae7b4e6ff, 0x2000000aaaaa7637907e724e1e700, 0x14dbb7dc950770b, 0x2000000aaaaba37907e91ceae2717, 0x2b32a992aa8a3cea6e173a, 0x159954ca5451e7773e73b,
0x200000d597bf5f07e3ce1e594, 0xe95401ce7687, 0x2b2baa5907e3ce2d700, 0xa5522b4094d717, 0x86bd4e5d55bb3b38255d673b, 0x4bea307e3ce7717, 0x5675248205d4d73a, 0x2b326a83bd773b,
0x102d4e0aaa84c10456751, 0x155970adc95565a3ce61d751, 0x86a307e3ce7124, 0x5299997f684b4c4bb1c1, 0x3a610b8bff924eae2594, 0x13753f90a87f1e7b4e594, 0x9d9fcbf87f1e7b4e0cb, 0x191cc1eb67e,
0x32a190a87f1e7b4e700, 0x15183f1e7b4e0cb, 0x1b0fc86bf1e7d3e700, 0x9ba85ad596fc927d3e73a, 0x26ea190a87f1e7d3e73a, 0x854a0f24fa1751, 0x100005bc972915a182753, 0x2a307e3ce1e0cb,
0x2048af51bb6ca082700, 0x159b07e3ce75a7, 0x6552150fe95046e7700, 0x43d91d40104c5d753, 0x564bbb06d175d, 0x2a307e3ce70cb, 0x5c3591bad14f622ca, 0x2af7215952ff57df567a92e087,
0x5c359b17c34f62087, 0xb86b360c34f62148, 0x10003a9406552e148, 0x104a4361529ca062ca, 0x1007772f72ab609eea97743a92e24e, 0x4359b17c34f62087, 0x86b360c34f62087, 0x10d460c34f62087]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0xafe431c0e7530, 0x430a43c8242125a7, 0x5460c34f6275e, 0xfe84a06b1566760, 0x2aa6f3205656f04c36b762, 0x426eab651ac801d49c764, 0x94070835d90037a8, 0x86b211acac04fa1762,
0x43593ff404fa1762, 0x200000000000003ddc2d4b415046ab764, 0x5c6333b43422d7c0, 0x86b237404fa1762, 0x642905656b5052b21764, 0xaa89551a12a537da, 0xaabdaa86430ebc4acede7ea, 0x5aa6a3061a757e7ea,
0x26eaaf7215595eaeeaa4e9593bb820, 0x12822caaaa853216a1285642821, 0x429aaaaa190c86aaaaa550976642821, 0x5543215507a027593bb820, 0x4aaa12ac86aaabba16b21821, 0x826a3061a757e7ea, 0x5542aa1907a027594d821, 0x642aa1907a027594d821,
0x104d460c34ea57ea, 0x2a51dad94032eb21821, 0xaac94b25f5595d51e6aae1e85f, 0x10d460c34ea5870, 0x13f97b05566c75052d1879, 0x152aa97fe5618a617d4d894, 0x10d460c34e7087, 0x5764a90a9ba46ea535db,
0x5601aaaaa806762, 0x2950854a170a85540aaaaa8068a4, 0x5a17f15c2b32aa0555555278518a9, 0x5a7f15c2b32aa05555546e78c318a9, 0x10115ded42aaf21aaaaa8def523b2de8a4, 0x5460c34ea58a4, 0x36676956449bcc2ed18a9, 0x98d521aeacbcc1b2bfcd8af,
0x1000000000000002d40046ab8b0, 0x10aa86435dd01bdd0c9c8af, 0x14a435d590da9aee7718b7, 0x2152ae4028b9, 0xf947270ea81d50008c3, 0x9a155508f5564230a41ea4a68c6, 0x404c85615281ca68d2, 0xce86555f5f66ab20e8cd4aa432c,
0x40056c95c500048c6, 0x403d64007d5000301, 0x6415f5ee557c3d5d58e6c72a48d3, 0x102b2a9480018de, 0x2a335c32ce78df, 0x2a335c34e732c, 0x1954a43559590f9bb21518d3, 0xfa866dd47559590bdbcce6a3518e5,
0x5e500d555552e02d18e9, 0x5460c32ce7515, 0x2bb25494dcad4ac9c8df, 0x5460c34e78df, 0xcbe6c046b2818e9, 0x64aa907e33d258ed, 0x6420aa4ef27790a858f1, 0x2aa14ca9fe3595258f4,
0x321f1a85fe694aa58f9, 0x40f8081900, 0x643e307e694aa58e9, 0x643e307e694a78e9, 0x5460fc0a78e9, 0x86a353c331e748f4, 0x2000000000000000e194abe5575ddc0818f9, 0x86a357853602a58f9,
0x126401da2902, 0xabd46a78602a58f9, 0x10d46a78602a58f4, 0x21a8c18602a5911, 0xa55c1aa899285916, 0x524a469746d71918, 0x190aaa43d55979746ea91922, 0xaa5d46a7806a5929,
0x2a13771954fd5b04aaa0b931, 0x2aa13771a747255b04aa5931, 0x294b8df2f284aa91936, 0x2aa13771a9565653caa5931, 0x8df213ea593b, 0xabd46a0f806a593c, 0x9e54faaaaa918e4ad5d7942, 0xc8499559010aa5952,
0x1509aa12ca0c1954, 0x524a41d95ed7195a, 0x20000000000200000000000000000000000000000181b407818185a, 0xab4d46a7806a57ea, 0xabd46a7806a57ea, 0x10a9491b80585b, 0x10d46a0f806a585c, 0x2000000a495d1fc7f32bed48f9,
0x5540172f595a, 0x20000000000000000004a43f0665556295c, 0x4000000000003400000190aaa55e159f5b0d4aa5962, 0x4dc3e31e53c5c964, 0x8000000000006800000321554abc2b2591caa5962, 0x4000002521bcdea977b966, 0x40000000000034a00001a6e1550cabc3a53caa2b962, 0x8000000000080000000d2b15522b968,
0x1000000000010000003baa0aeca86590d4aa2b96a, 0x10d46a7806a585c, 0x21a8c1806a5911, 0xa5552a1595026821962, 0x642aa950ac8c334e696b, 0x9555aa1555502682196e, 0xb5d46a7860278f4, 0xaa5d46a78067970,
0x14abde001977, 0x16ba8c180678f4, 0x2aa0542a504281970, 0x10000000000000034000035228bdb34a66979, 0x1000000000000000000012aa1ff5528e734a66979, 0x2003e61697a, 0x100000000000000000001321378f7f786521197b, 0x6427a353f40ca66979,
0x80000034273dda542797b, 0x21a8c18067087, 0x10aa899b0008f4, 0x542aaa8d052597b, 0x800000542aa28fa7d04aa597e, 0x2000016ea1552ae8fa734aa597e, 0x755540aa8c33b04aa5981, 0x200001761552ae8fa734aa5981,
0x42aa15507a5f04aa5983, 0x2000016ea550aa8fab25d0caae298d, 0x4950fb3a06a5990, 0x100000000034000001c5548001997, 0x25556aacc952530e59199e, 0x20000000000000800005ba85542aa0f40caa597e, 0x400000000000000000bb2aa5542b2bbbd0d2e298d, 0x8000000000000000016ae1550aa8bfa53caa598d,
0x1000000000000000002ec2aa954865950d2e29a1, 0x10000000000000400002ec2aa550c2b3670caae29a5, 0x20000000000000001f55542aa1a8640fc61997, 0x20000000000000800005d85542aa0f40caa597e, 0x400000000000000034a19ecfb2eed1981, 0x12542f40098d, 0x200080000000000800005d85542aa0f40ca79a5, 0x200000000000000000000214a87773e83eea59a6,
0x43216a9eb0aa59a7, 0x10aaa8a9052a39a8, 0x20000050ca64bdbdd04aa59aa, 0x800000543215507a7d04aa59aa, 0x2000800001529484e7b0caa59af, 0x1000400002dd43215507a734aa59b2, 0x214b55546e12aa96ea59b7, 0x1b5952a9d5ce7e4755997a95654179b8,
0x17755954b95ce7e54355992da95dd42179b8, 0x2a31f4f0aa59b8, 0x5460cf0aa59bb, 0x2a190aa955546ebd0caa59bd, 0x5463e806ae275e, 0x80076b5f420000397, 0x8076b5f42000055e, 0x1b30ba43595590a9ef2ea50f8,
0x8000000000000003ecc2e91f566dd6e743eea919bf, 0xba99d201f0d259c2, 0x80000000001400002ecc2e91f566dd6e743eea59bf, 0x5463e806a575e, 0xa8c1806a59b2, 0x40000000000000001aa19ecfb2eed1981, 0x4006b8ddaea1f420c82a49bf, 0xa8c180679a5,
0xe9412cf629cd, 0x21a9365d2ebcea59d0, 0x1557c84e599555b51c7acac9d1, 0x401ab21555accaa9f5aa07cace9d2, 0x400854ea528d4069e4, 0x107664f53a8aa135346ce9ed, 0x104d465390cbafbd974c9ee, 0x435194cb2ebcea59ef,
0x7664b5cac9752e757bb9f3, 0x8072a756ca840d469f8, 0x20000086b3feb55d2ebceae29f3, 0x10d66d7d6a12ebcea59f3, 0x29282ca29f8, 0x4295d94d578229fc, 0x32b7bf615556eb4cf62a01, 0x200000000000000000000004a52bb31aefbebceb21a02,
0x43519cb2ebcea59d0, 0x43519ec11fbce7a03, 0x84dc2aa528574d612ba05, 0x200000d90f8ca727d1fbcea5a06, 0x8000000000000007495a4962a08, 0x1555d905dbf85d3ea0a, 0x816a756ca84d5a00a10, 0x86a33960bcea5a03,
0x200000000000000000000b75494eb65d05a9574ea06, 0x1000000000000000000005d865fd765d2ebcea5a06, 0x4a00000e2a8e6fd2ebcea5a16, 0x1750c967d6aa0eb4ceae2a18, 0x94f0aa809905a19, 0x6c32feabeb55d2ebceae2263, 0x800000000000009753380151a31b9fc, 0xba864b3eb55d2ebceb219d1,
0x1519cb2ebcea5263, 0xb87c05f7828bb, 0x1750c956fd1fbd6e29d1, 0x5d52591b9a150654a3a06, 0x1750c954a6fd1fbcea5a06, 0x2a33960bcea59d1, 0xab412cea5a16, 0x4351bc32ebceae29f3,
0x86a3012ebceae26c8, 0x86a3012ebcea59d0, 0x32a190ab5ba52ceae29f3, 0xd865fd52dd2ebceae2a01, 0x2a3012ebcea5263, 0x2000000004864abaa90ce7a01, 0x12f82ea7906da7f2ae2a02, 0x1550cb8caaaa5d6abceae2a18,
0x4000001550f8caae7d3da5ceae2a19, 0x1550cb8cab25d6abceae2a18, 0x86a329a0bceae2a19, 0x10d46020bceae26c8, 0x54be3d956e9ef75ceb21a1b, 0x190f8caaa37d1fe8ceb21a1c, 0x86a32c8a0bcea5a1c, 0x86a329a0bcea5a1e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x10d46020bcea56c8, 0x6ca92879d0, 0x1750c95ad7fb4ceae2a20, 0x5d4326a890a552a5a24, 0x86401ebb4a28, 0x40000162a8eadd1fbcea526c, 0x546020bcea526c, 0x128d3f25995559351c7acac9d1,
0x55ea3299652cea59d1, 0x86a3299652cea59ef, 0x2aa196844bba82959b52a24, 0xceabaca6e9d92857ceb21a05, 0x2aaaa35d995555d35d0b5a4a2a, 0x40755db7baa84c1044ca2b, 0x55ea329b8a3cea5682, 0x55ea329963cea59d1,
0x4a39b8556fca6e9d3bd508dc3a1a05, 0x86a329b8a3cea5a05, 0x8556c73679d4974a5b4a24, 0x86a329963cea59ef, 0x2aa192d6cba55530eb21a2a, 0x4a000012b7353a98e65554705634a2b, 0x4a00001a09ab655fa5b04ea5a2a, 0x151f36a55ffb04ea64a2c,
0xa5be7b06a2d, 0x4a00001a1ab655fa5b04ea5a2a, 0x4aa0dd76a2c, 0x664a6abf790ac8ecd6dd57a31, 0xb8069f6b41c2ca32, 0x10ed00000f4200a34, 0x2024a1e949efa1142c2d7, 0x80000000000000003d219f2acbe85a753795a34,
0x86a33963cea5a03, 0x2af51955454ab5ab21a2a, 0x55ea329a3cea5a2a, 0x17e82b602b437b4a31, 0x86a329a3cea59ef, 0x12800006ae5567ea6e159782bd76eb, 0x10d46023cea56c8, 0x4009b2a1939d550aa9f5aa07cace6eb,
0x5ea32c8a52cea5263, 0x800000016ea192a94dd3a3d04e76eb, 0x5ea32c8a3cea5263, 0x4dc106fc77aa5745, 0x43229b9bc55902b218ce, 0x5ea329a3cea5263, 0x8b0c864155092a349d2, 0x400000014b79afa653a950ceb219d2,
0xd9553b20e96fc77aa5745, 0x2a329a3cea5745, 0xd843dfb802b219d2, 0xa4a1628d2a539ed, 0x1750c974aaa1d2aa9bd2b219fc, 0x100d0c9ace6defff7e4e0d0fcea24, 0x190028aaabe044ce4a5, 0x4a00000eef51564faf056344a5,
0x42000016ef5155fa5b04ea54a5, 0x10c80037b49e4, 0x9400002ddea287a5b04ea54a5, 0xbd46023cea54a5, 0x1b0c977dd4a0aa9bd2b219d2, 0x4000000000000063ab865fceae67d2aa8959b4a24, 0x4000000000000063ab865fceae9d2aa9bd2b219d2, 0x495d2c9f60982a24,
0x1527dcea00a2b, 0x10b577e0a31, 0x85542a779f7055d56959d3a34, 0x1570cbf9ed3af04ea59d2, 0xa52152801ca0a34, 0xbe55c2aa12a854de41570eb21878, 0xaab9a707504cea5a37, 0x546023cea54a5,
0x643fa2ec04ea91878, 0x100000000000000000000b954b55ee5fd47aa1482801, 0x32197d76a6c04ea5306, 0x17b971d5a1927577b800, 0x546d00cea5306, 0x80000000000000b908b7b06a01801, 0x86a6aec04ea5878, 0x54603cea5878,
0xc8412ef404aa59a7, 0x5465340aa5745, 0xc841187a694aa55d9, 0xa8c040aa59d2, 0x20000000000000000014321b61b54ad1a20, 0x80680000000000000002aa194b5361b54aa5a20, 0x55ebaed050aa5a37, 0x5543290b6d704aa5a38,
0x2aa97f53b8c2f14aaa0ba39, 0x20bb4b854fda631a3a, 0x2000000aaa5fd5a9b7aadcaa34a3b, 0xab4d46d050aa59c6, 0xabd46d050aa59c6, 0x100000055432e36a6c10caa34a20, 0x4176e1494aa53a39, 0x401b55e1081d002a3b,
0x41b55e1d50000a3d, 0x202e0e402aaf0c890381a3f, 0x177d33a9d5665540ca80de26cd, 0x807fa742aabd08107816a1, 0x25ddd9550d524e5240ea3b, 0x403c7950aaaf42041ef4e6a1, 0x25dd2aa86a9272b740ea3b, 0x5dd6542aa755909d4e3395aee94e9d3,
0x56470001081d002a3b, 0x3ab202409e1d50f4f5cb684a3d, 0x400175d2aad2155565a4b8154a, 0x5426a94029280c0ea3f, 0x8455559d50d49439240ea40, 0x5aa078c1e1d00025ae, 0x5dd652a75599555ce9cab9e55cdae6a734e5ae, 0x1396a142ca0229d3,
0x32001555401c806a3d, 0x201aefa6755acea9d4fae652b740e6cd, 0x3ab2a6f2aab5909d4e3395aee94e6a1, 0xabd46d012a5306, 0xaa8410b6d7084aa919d3, 0xabd461290aa34a20, 0x157a8c010aa349c6, 0x157a8c00aa34a20,
0x1909321010aa53a38, 0x157a8c00aa5a3f, 0xb5aa1480fb81a41, 0x21a8c00aa34a43, 0x1305561c304aa53a44, 0x82bd167a4b, 0xcb87e01029d7a4c, 0x9b97fe77c651af94aae2a4e,
0x1370fc36cdbaa86557f0ba4f, 0x26e152c85b6af94aa53a4e, 0x10565067a4f, 0x4dcbfe5042a24aa5a52, 0x21a8c00aa5a44, 0xaa5250471ca7a4e, 0x149402c51ba53, 0x2000000000000000005ba864aa16c0caa34a56,
0x1b0ca42ddbfae94aa53a57, 0x1775b3adeaa8640cac8581a59, 0x8000000000000001ca4aa86401e2a5c, 0x8a01bab255549dcd9d493cec9740ea5d, 0x2615b755790e6eedd55ce4ae6b21f3a5c, 0x130fbaabc97776eb66edfb53f3a5c, 0xbba82b7abb2aa1e9cab99655cdaee734e344, 0x5dd6ceb6159955f95eb9ce95aee94e57a,
0x8025dd654aa935737755ce9aad9e565aee94e5ae, 0x6c035ef52ae1599900006a1, 0xbd4612e0ea5344, 0x1754a4020522b57a, 0x17a8c00aa55ae, 0x20000000000000000015251376514a746a1, 0x54612e0ea56cd, 0x1000000000000000000a9289bb374a74942,
0x546121aa5942, 0xa8c00aa5878, 0x3a03aa9e6542aabb7204a69a1, 0x2020d54f32a1555db9d054a69a1, 0x2af5194d96ace4b49a, 0x2a13672854de467969c976, 0x2af5194d96ace749a, 0x435194d96ace7976,
0x5666fab9a1, 0x40000000000000006ba646ea7e0eb4fc765549ca39, 0x2aa191b941d95d8ce66a39, 0x2aa1971941d95d8ce66a39, 0x55ea329b21ce749a, 0x86a329b21ce7976, 0x10d460321ce7a39, 0x151c19c133edfaba40,
0x14aaa5420eb5ec765549ca56, 0x2aaabb268278fa66a59, 0x2aa194941d0ec67377ca59, 0x55ea329a1b4f23a59, 0x2aaa1503673ec55d5ca5c, 0x4155756d5476af67d71abd8d44c682, 0x55ea329a1b4e7682, 0x1550aab8d4292b9e5679549ca10,
0xe878469d903a5c, 0x1550cb8ca0ebbe467377ca10, 0x55ea329a3cf23a10, 0x55ea329a3ce71ee, 0x86a329a3ce749a, 0x64a0a66fab682, 0xfdb40569c976, 0x10d46023ce749a,
0x6dd4325483a928526649c, 0x400001f6197f483a3ce6649c, 0x36197fd3424ce63b8c2, 0x22dba864a70c24ce66a10, 0xaaddc83fa83296da39, 0xbcd56f4d297c66ebb2a11a40, 0xbcd56f4d241375d950cda39, 0x546023ce70cb,
0x42a0ff9349a, 0xa8c040a749c, 0xa8c00a78c2, 0x11407597a39, 0x84107e68ee5a40, 0x6420ca4ba69520aba59, 0x643e32e8268ee5a5d, 0x4fa69525a5f,
0xc87c60268ee5a5d, 0xa8c04125a5f, 0x12e4ef1a62, 0xaa523f75be9535da66, 0xa812a94d28552a0ba6c, 0x5ea306906d7d4a6d, 0xabd460c2da34a6c, 0x552950a95e1196491a6f,
0x29481cebbde4a51a75, 0x2a92aa85542f02977d4a78, 0x23f0fa0f35aba7c, 0x2a6801c20a81, 0xabd460c077d4a83, 0x157a8c180e34a85, 0x149290ca06a88, 0x2500000d90aaa6547df0a97d1b8f9,
0x9400003642aa906b20577d48f9, 0x9b5546d005a5a89, 0x21a8c180e348f9, 0x1550cb8d497d3c2777f3a8d, 0x55ea3525c585ae2a8d, 0x4000035543295487a08ceee2a8f, 0x55ea3525c2dae2a8d, 0x157fceeaa401535aba8f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0xabd46a4b80ee2a91, 0xabd46a4b80e5a92, 0xabd466b80e5a85, 0x86a335c2dae2a92, 0x10d466b80ee2a94, 0x10d466b80e5a95, 0x10000000000000000035540aa43f042a953f0ba95, 0x400003554329550fa1184ee53aa3,
0x400003522a97af04eee2aa8, 0x55ea353c2dae2a6c, 0xaabfd567429ee975aba8d, 0xaa8652af55959d08ca9d93a95, 0xabd46a780ee2a83, 0x157a8c180ee2a8d, 0x157a8c180e5a85, 0x5521aaaaac802a91,
0x10d460c2dae28f9, 0x21a8c180ee2a89, 0x21a8c180e5a92, 0x20000000000000000004a4309eb6337ba94, 0x171baceaba8eab2b21951fc12a2e, 0xbd460c2dae2a6d, 0x5d4329529461d386f1a95, 0x100000000000000000000dd43255550a84610cbef1a95,
0x8000000000000000016ea192a86bab213433a2a95, 0x2a92aecaa843c6eee2a78, 0x2eaf2eaeaa5caceabb82557d93223f, 0x100000055d5e5d5d54b959d5d04aae5267, 0x17a8c180ee2267, 0xa8652a1529ea181381, 0x2ea197f50aaaae820ef21a78, 0x5d52feabbaa92f81f56aba7c,
0x10a83f342a3a95, 0x400001eea197f50ca87e0ef21a78, 0x17a8c180e5267, 0x52990a879e42a3a78, 0x40000000000000000025521aeacf833b2537ba7c, 0x320237aa3, 0xa8c180e5a78, 0x2a10546e9b979501535aba7c,
0x800000000000000001aaa105529bf0d535ab387, 0x4000002a94a8dd37a12eea0a7c, 0x4000002a194a8dd37a12ee2a7c, 0x4000002a94aa537a12eea0aa8, 0xa525d29c2381aa9, 0x1000000000000040000355432954a6c0aee2387, 0xaa8150a652152a0baa8, 0x2a194a8cf37a12ee2ab0,
0x80000055295037a12eea0ab3, 0x2159d9396f77779ac, 0xaa865c6a06c0aee2387, 0x10000005542eb5037e0eee29ac, 0x40000000000000000000000a810b90b6abaa8, 0x775de1d282606ab0, 0x5542eb5037a12f60ab3, 0x3baef0e94f607ab4,
0x157a8d400ae29ac, 0x5543e34c94ce0ef21a83, 0x940000000000000000000002a841ef0fe60ab4, 0x157a8d400a5ab9, 0x94dd637c1c20ac0, 0xdac7597ac3, 0x2a137583bf37528ee5ac0, 0x80000000000000000001540ffd16f60ac6,
0xabd461a1ae2ac0, 0x400002555420c9b7a12f60aca, 0x10000095550ca64dbdd1aee2acc, 0x2000012aaa194cb437a12ee2acc, 0x2000012aaa1064dbdd1ba2ad9, 0x10000000000000000000146015a8d56abaf1, 0x157a8c012e2a8d, 0x157a8c01259ad,
0x20000050c944ddacb54992aba83, 0x2000016ea192aa81bfb1aee2ab9, 0x5d52fe0952424abaca, 0x80000006df9db9caaee5acc, 0x4000000000000000002865a06c2ead95bf537bad9, 0x200000f750cbfaa81bf91eee2af1, 0x400001eea197f55037e0eee2ab9, 0x2000016ea192aa81bfb1af21af1,
0x400001eea197f55037e0ee5381, 0x5d432b1e95272340ab9, 0x219077542b1ca597af1, 0x400001eea197f50b7e0ee5381, 0x8000005525137ab2e1c0ab9, 0x17a8c0125381, 0x1929640e3420a7c, 0x100000d957755485bf39035372abaf1,
0x10d461b6065af4, 0x800000000000000000024907fd16f60af5, 0x80000000000000000050cb40d86c55bf5374bad9, 0x40000000000000000028652a1fdfe8aa95374b95c, 0x10d461a1a5ad9, 0x26e1f185bdd1ae5af7, 0x25b85bdf252a0baf8, 0x21a8c0125af7,
0x800007baecddaa81bf9303592abafd, 0x40000004ddbaa972597b08, 0x2000016ae190aaa81bfb0615372abafd, 0x2000016ae1550aa85bfb0615372abafd, 0x100000374630fefcdd5aff6ee2944, 0x100000374630fefcec3fb7777944, 0x1000000000000d000000dd766fd40dfe81b7777944, 0x80000000000069400002d5c2aa1550b7e0eee2944,
0xa8c0125944, 0x400000000000000000000000840171bece1ab95c, 0x4000000000000000000000095508203a0ea695c, 0x1000000000000b2e4ea6a23, 0x2af518080181f, 0x10000005543e31fe0ea693d, 0x554208fdd1aba095c, 0x200001b2194a9fae137284ee3a23,
0x86a307bb6606a23, 0x200001a2540ded9c8976aba78, 0x157a8c0e0695c, 0xa8411eb50eba0a23, 0x800006a45486e19284ee0ba78, 0x4000035203d70aa9427794ba78, 0x4a7b5712e51a92, 0x2af51800193d,
0xa865fc1404ee0ba78, 0x400000a1145baeb55fe1a92, 0x4000002a105521ba92af5f7a92, 0x100000b750ca41eba92af5f7a92, 0x2000016ea192a8ffb1aa6a83, 0x100000000000000006a8675708e4a51a92, 0x10f4ef1acc, 0x1750cbfaa9eb91ea6afd,
0x2a16aa5546d5717e1b08, 0x5d432fea0d60ea6afd, 0x2ea97f4ac941570aa6b08, 0x5d432fea1a0ea6a83, 0x2ea19365463497aa6afd, 0x2ea192a65463485d56bb09, 0x5d4325507ae37286a6afd, 0x2000016ea192a8fdd1aa6afd,
0x361f0d5652d5094db0a, 0x2f518001a83, 0x1518001aca, 0x40000b25632da5dd6c2aaab3b2655174aa0afd, 0x10000f49216862f9564af484eb08, 0x200000000002000001eaa1937391df5e4dfc9dbb59413b, 0x2aa1b3823fdb24eae213b, 0x554367041db24eae27d9,
0x32199023f48e757b91afd, 0x52eae045e9cdc3631b0a, 0xaa86ce083a0ceae2afd, 0x200000358eeed2eea3955372d956743a92e732, 0x10000005b550aa9b9aaec8675edff743b76a012a, 0x55436701db24eae212a, 0xaa86ce03a0ceae22ca, 0x86403d50ccf62731,
0x1550ca4ba3f931a955aa53732, 0xaa866425d1fdeba955aa53b08, 0x202ac84759007b0a, 0x6c70c800e954b0f, 0x8e14ac57ec80e1954b27, 0x20000000000d550cc84ba3fbd24eae249e, 0x40000000001aaa1990823fbd24eae249e, 0x55754212e8fef6de7552bbbb27,
0x80000000000000b9d573f47e775282aa13b36, 0xaaeabd84ba3fbd24eae2b27, 0x554367047e724eae213b, 0x400420d7554a334ea549e, 0x150cc84bb3ba724eae2b27, 0xaa86ce082724eae27d9, 0x15508c1f06edd73bb62b36, 0xaa86ce0823ceae2afd,
0x100e12d56554a3524ea5a9c, 0x100000000000000000000000000007800000282851, 0x8008c1aaf0d1afaee852, 0x40004600162aeeb41, 0x200f0104800001725, 0x10000e01a40ea1f6a92a351eeb45, 0x554326707e724eae31b51, 0x554326707e724eae2b53,
0x1908202924ab21b56, 0x54a09549bd2cab21b5d, 0x15508253404ab21b5d, 0x2aa1040404ab21b60, 0xaa84107e72caa5b62, 0x1550820272caa5b32, 0x2aa1040404aa5b72, 0xb86191c21002b73,
0x5542095fe7f02b21b74, 0x10000000000000000000003550ca41fb55d2b9b488a, 0x2aa19495fe71eb2115a, 0x5542095fe71eb212a9, 0x4b3a82b50401244e88a, 0x9645292191c21002a0a, 0x5238c1aaf0d1afaeea1c, 0x4d6cde5d2e579b392a359b710c0,
0x4a4aeccbc21002a0a, 0x55432929a71eb210c0, 0xaa84129a71eb219c6, 0x1550820271eb21a1b, 0x4041ae94f2aeebf6352546a3449e, 0x2aa19496cfa71ea512a, 0x554329283a71ea549e, 0x1555d14b67d0b67574e2ca,
0xaa841283a71ea52ca, 0x2aa194bcbe71ea57d9, 0x55432929a71ea911c1, 0x55432929a71ea51c1, 0x5576006ddbe49e, 0x17d9977a07267bb34732, 0xa95ec2a1550bf8425573abeee8f1, 0xa95d655532f8425573abeee8f1,
0xaa8412d8671ea348f1, 0xaa8412d8671ea5198, 0x4000000000000000000000002a097df47e0a5ceaa37d9, 0xaa84129a71ea513b, 0x150a3b30c0aae21c1, 0x1550820271ea52ca, 0x1550ca4b67d4c96cfa16ff, 0x2aa19b0d5c371aabceaa37d9,
0x5543292d9f410ab216ff, 0x80000000002d543f2ab86950ceaa37d9, 0x235e30801824, 0x5543292d9f40ab2112a, 0x100000000003e812ab8691cea56ff, 0xaa8412ab9f40ab217d9, 0x100000000005abce5390d4582825, 0xaa8412d9f40ab217d9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x80000000000000b550c9b65f4a8959b4825, 0x2000000000000015d33634b41505cf21826, 0xaa86525b0c0ab2112a, 0x80000000001f4096cbe91cea5825, 0x549d50aa84a950cea12b9ee, 0x54294dcd36d0cea12ba18, 0xaa8412d860559b4825, 0x1550825b0c0ab21198,
0x11957e951aa37d9, 0x55432929a0559b415a, 0x554337e55240ab21250, 0x554337e5340ab2100f, 0x327e52bdaa8fc6ea083328, 0xaa865255240ab21250, 0x80000000000000b554a4a677f4a837ea53758, 0x1f167dc3f60a823b96b7d9,
0x80000a4ccb8c7629bcdd238f1, 0x80002dd553baab21f1a5c199759d38f1, 0xaa86525340ab210c0, 0xac8412bb8205db412a, 0x943b2aae803d0215a, 0x10015df276c506250, 0x10b6a9d3aa3aceac20026b, 0x10eeed54d5dd6dd5e554e6ec2eeab3df09beb250,
0x1001d4e2a8004505, 0xf9a529e41002758, 0x2005596a9d3aa3aceac200153, 0x46002bbe10ced820026b, 0x420aa0acbab6190e806148f1, 0x202aaad5856656ab26eef6d5121426b, 0x55423f29a0559b4153, 0x20000005554cf2bb82371cfa1250,
0x1593573faa94fe1d378349d, 0xaa847e5340ab2149d, 0xaaa84129a0559b412a, 0x15550825340ab21250, 0xaa84129a0559b412a, 0x17551ee4ed6652909ceb21153, 0x1527542d0a5641b75f732a9, 0xbaa8a6eababa08ddc17b7597735b0,
0x5d5453750aeca52f677b759d32a9, 0x155082571c0ab210c0, 0x197b56c9baac820feb21153, 0x15508255240ab21153, 0x3327e6e355ab7ea53168, 0x15516555ecdc51ba98332ea532a9, 0x109664ed4dd414a873ea53168, 0x1755098ca766ebe3aa82959d3328,
0xaa84de5340ab21168, 0x152a847e6ea305dd6b7ea53328, 0x2a55937085a0f7597735b0, 0x155082534606b212a9, 0x20000000000000140cfcdc6a837ea53328, 0x1550825340ab210c0, 0x200000000000002d2aad09b987d296212a, 0x1550825340aa512a,
0x98461494d7583153, 0x155082f0c0aa5198, 0x523394759633f341b5, 0x20000000000000000b2118ed5d553291ceb211c1, 0x564231a946a836399341df, 0x20000000000000001a13b354cd9657af33accade250, 0xaa847ea340ab211c1, 0x10000000000000000050aaaa84150d7211df,
0x15508fc040ab21250, 0x1000000000000000095308e65fd554a0a9bcd7212a9, 0x2ea4cac89783fa535b0, 0x5490a5a1ead66c8, 0x8000002a83d808675b757d9, 0x155082a340ab212a9, 0x2aa104040ab210c0, 0xaa847ea340aa51c1,
0x8000002a83fc8978a02a9, 0x15508fc040aa52a9, 0x2aa104040aa512a, 0x32137bfa9a86724eb21168, 0x3215ff50a92724eb215b0, 0x152401aee7d9, 0x6423f2a9a86724eb21168, 0x6423f2ba86724eb21822,
0x43f2ab8691cea56ff, 0x332aa90ab9c291cfa1825, 0x6423f2ba863ceb21825, 0x3e5b0c04aa58ce, 0x576dc2f2eaa6f63392a359768f1, 0x2eeba0bfaa98672546b218f1, 0x6576cf2eeaa6f631ab86a35f698c, 0x6423f2ab8671eb21168,
0x6423f2d8671eb21168, 0x6423f7fb0c0ab21183, 0x10000005999556a946a86b9b45b0, 0xc847e5b0c0ab21168, 0x87ea74f801183, 0x2b27e3f07e91cea55b0, 0x193f1fb4eb6f04eb2127e, 0xc847e5340ab2127e,
0x5c23f2d9f40aae249d, 0x56420964cbe3ceae2124, 0xc847e5b0c0aa5124, 0x54dc23f50bb82724f62150, 0x56423f2b8e724ea549d, 0x56423f2b8e3cea55b0, 0x6423f2b8e3cea5822, 0x2b211ffba92770cea549d,
0xa5ddce2dbca8b14eaa3825, 0x56423f509a724ea5150, 0x56423f29a724ea51c1, 0x56423f29a3cea51c1, 0x195595537413dbcea5150, 0x29b79995697413dbceaa313b, 0x6423f29a3cea5005, 0xe817f340aa5313b,
0xc847e5340aa5150, 0x2a48030e199, 0xa9b4328b76851c0, 0x10793a00162aee1c1, 0xc8411e86724eb2149d, 0x6423f7863ceb21168, 0x1000005eeb2b2a190f238732e3649d, 0x200003dd4dd75ec7f6eb61e73eb2149d,
0xc8411cb823ceb2149d, 0x21682caa005b0, 0x19f7e9e337536822, 0x205ea15825, 0x6423f4923ceb211b5, 0xc847e023ceb2127e, 0x6495d91d400049d, 0x1b3ea5a30cc87a503820826,
0x74002eaa80b548a5, 0x6423f7863cea5124, 0x9b841cb823ceae2826, 0xb84defc6eabe3709275796117, 0x3211fa491e75f68bb, 0xbae85bb3e18525957b58ce, 0x6423f4923cea51b5, 0xc847e023cea5005,
0x1908fc040aa5124, 0x40001b75dccf5586d0cea51b5, 0xc8417863ceb21168, 0x19082023ceb21168, 0x52373f28007198, 0x19082023cea51b5, 0x13709740404ba1343, 0x17eb9f94009975d9,
0x32104040aa5343, 0x847e0202994ab5d9, 0x321040413215d9, 0x740bd7202ced826, 0x1908fc041258bb, 0x10857408406e58ce, 0x8c05a0b8d5, 0x321040412564e,
0x2add2aa9c5f276da028bb, 0x77574aaa756af956676da028ce, 0x801d5d9d553a8757cab33b6d9068ce, 0x21acc94ea1d55b0c876da028e9, 0x1bb57553d552fdcabba8755642d6e15a, 0x403152aa5b05ad6e877, 0xddaa9eaa97ee55dd43aab359fcbbb15a, 0x2a005d4aa800038bb,
0x554231a1013acdee15a, 0x55423b53c027593e820, 0x55423f3c027593e820, 0x2005594aa9c552e75611214877, 0x10a01a90e806148ce, 0x40352ab3b6d512148e9, 0x82554103bbb2baec82ba535a48f1, 0x55423f3c02759b415a,
0x2aa7e49556c5756a83938, 0xaa847e7804eb2115a, 0xc847e7804eb2115a, 0x4696bd6423ea82c50e820, 0x42d0a864a1ed06939, 0x119cbcd93ea61252a357954957, 0x64fc7ee52804ea34957, 0x64fc7eb2804ea34800,
0x20f0969559bd0a7b95496f, 0x6555321791ad902971, 0x193f1fb9278675f5496f, 0x5a01a992d8200975, 0x8bd2be5230a94e509d498c, 0x8f4aabc1014aa09a7, 0x1001590abd552be15599db2ee81d427c, 0x327e3f724f0cea3427c,
0x327e3f3cf0cea3427c, 0x19397194f32368a757d4148, 0x193f194f32368a757d4148, 0x64fc7e7804ea3424e, 0x7742651be40eaa5127c, 0x80000e167d902b590151afaee6e7, 0x55dcfcfe42799185e751bbe6e7, 0x2e00f4a8069d46fd,
0x200da75dd99bd90a9d4731, 0xc847e7804ea3427c, 0x19080da830aa536e7, 0xc847e7804ea5800, 0x32118ff5a82959b4957, 0x6424b56b5052b2196f, 0x157d15a61b98c, 0x20241554c9d55321ba142c9a7,
0x41aaae195554b25b75f4a5552a9d141200f, 0x86ce8bfe997a400b3a5214a, 0x2335575f51de5cf66cf746733a0c00f, 0x66dc6b602aceb2114a, 0x8000000000000076aac94d6bbb65a2b151, 0x66dc6b603ceb2100f, 0x66dc7e03ceb2100f, 0xc847e03ceb2100f,
0x64fc7ee024ea34148, 0x64fc7e03cea34148, 0xc847e03cea3414a, 0xc9f8d47aaaaba08b29574e151, 0x7d5ee7dfd4b25dd0a420ce1c7, 0x2aaaf73eebf7720b536a6eae121c7, 0xfabdcfb8cb25dd0c8420ce1d9, 0x564d6cdfefcb20b643f2ae121c7,
0x65aa796a80041d9, 0x555542ab21f28a0b5a1224e, 0x64d6c7e03cea51c7, 0xcaa95536a51410624e, 0x64fc7e03cea5148, 0x104006ad80212151, 0xc847e03cea514a, 0x327e503612bab552b211c7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x855521caaac80224e, 0xaadbaeae872a1d934eee127c, 0x3272e6f2f61caaacec9b33a44ae, 0x116754cdccfbd96b2590b3a454b, 0x64e5cf67804eb2127c, 0xddfbf9a932b325342eee14ae, 0x409dd2774007d0454b, 0x20dd1ff419549f9bf4dcd557cd2b79f77d0b801,
0x204eefac100d5555429d0454b, 0x10d0a777542a9316c5a803b20821, 0x837757fa09857cc26aaaaaf98ddcbf366454b, 0x4090104dec67e761eaeca941997596b54b, 0x64fcf67804eb211c7, 0x3e184cf0b9b358527c, 0x5b327ea596bea8366bf9752de283, 0xc9f827804eb2127c,
0x292814382257d, 0x55fca07f404eae317db, 0xc9f827804ea57db, 0x190827804ea5821, 0x292ac660285f, 0x2a487de8ad3f2b8fb, 0x1955bb35da5541aaba0c957, 0x840eaeca8b0feab647d1412958,
0x207576564187f55b36dd1412958, 0x3f2a5929ce856aaaff3fb66f39975d509c958, 0x2a485764a370a9bc6ea539c6, 0x64fdc365814eb21957, 0x6554ab21b480b2992958, 0x64fcf65814eb21957, 0x64fcf603ceb21957, 0xc9f8203ceb21168,
0x2afe5587ef0ceae227c, 0xc9f8203cea5148, 0x1908203cea5148, 0x1908203d6527c, 0x400000000000000000000000554256a4ee914aa6e1735, 0x4000003ad75555d74b5546b7db, 0x10000000000d12a7ebb8ef6fea5916, 0x4000003ad75555d749ae4d3957,
0x64253b0f4f12b21958, 0x12ccaa854b216526429c6, 0x16caa84ab3aa0282b219d2, 0x6425d0f4f12b211c0, 0x4000000000000280000000006aa84ba1486312b219d2, 0xaa811fe14aa59d2, 0xaa8407550029ee, 0x20000000000200000000000000000000000000000381b404781819ef,
0x4000000000090000000000072e060f55212ba02, 0x4000000000000003caa842b2a959355559d286f3a1ba03, 0xaa84a6ea959355552956b73661b1c7, 0x400000000000160002ba094b54aca95aaba0c55d, 0x64253b0bcf052a6e11c7, 0x4000000000090000000000072e067684aa12ba04, 0x64253b0bcf12a6e11c7, 0x64253b0bcf12b211c7,
0x64253b3cf12b211c7, 0x1909542d5bdaa9596b735, 0x642559146389596b735, 0xc84ab228c712b21735, 0x6425d3cf12b211c0, 0xc84ba780eb21198, 0x4000000000364235b14c3b5ab21735, 0xc846b6148512b21823,
0x80000000006c846b6128912b21823, 0x55423f15428959b4250, 0x6427b16cf12b21823, 0x80000000006c847e29841eb2193c, 0x642084b67b5ab21958, 0x400000000036423f14c3b5ab2100f, 0x64208b67b5ab2100f, 0x944aa9a506ea5735,
0xc84116cf12b21250, 0x40000548fc3590ba5b3eeb21958, 0x6427b1e4f12b21823, 0x554208f27b5ab21958, 0x64208f27b5ab2100f, 0xc8411e4f12b2100f, 0xc8413cf12b21283, 0x190823c80eb21823,
0x3a0542a6c93a55f693c, 0x19082780eb2193c, 0x100000034ab5b27bae914aa5958, 0x2aa129db64f46912ae296f, 0x2aa129db64f4b12ae29c6, 0x554253b6c98712ae29c6, 0x32129db64e4f12a55ab, 0x64253b14e4f12a59c6,
0x14943ca06a03, 0x2aa12acb64f4b12ae2a05, 0xa4aa4bf80747b, 0x6425d14e4f12a59c6, 0x20000000001aa4ea5654fa314aae2a16, 0x12864802a19, 0x20000000001aaa2ea5654ef14aae2a16, 0x3212eb66cf12a5a16,
0x6425d16cf12a5a16, 0x2ab6e5d0d649346a5a1c, 0x32129db6e4f12a51c7, 0x190aaeec8eaad5712a55ab, 0x3212eb6e4f12a51c7, 0x6425d1e4f12a55ab, 0x52fe12a808d7968ed, 0x6425d3cf12a51c0,
0x290ab2af9df082ae2486, 0x2aa11fa564f4b12ae28ed, 0x2054ab27f6ee314aae2922, 0x6423f35aa8379681931, 0x55423f4ac98712ae28ed, 0x55423f6c98712ae2922, 0x4dc3f2aac98714aaa3958, 0xc9473603a1c,
0x24840e0d81a1e, 0x64109de569714b23a37, 0x4a31e56426735730941006a38, 0x2e90c2d0001a3a, 0x32ba2acaeea42d00db3add41ed, 0x10aa8c6195370800038a8, 0x406ae815d03c200630e, 0x402aab22aaac9426ee1684235b3add430e,
0x251a872b2133bb986ec10066a7, 0x6495d901d4006a7, 0xd870b41ead026a8, 0x6420b64e4f12a5958, 0x2a3adacea929152e29a9, 0x2aa13da55f4f12a59a9, 0x55420a56e4f12a5306, 0x55420b6e4f12a58ed,
0x2b21084210e5819a9, 0x4dc20a55f4f12a5150, 0x92154a955ee281966, 0x6420b6e4f12a5150, 0x15908420a98ba5811c7, 0x64213f054ddfa7281966, 0x540a7646b294aa5a37, 0x2aa11feee9b8092ae2a38,
0x155084ff567dcb392ae22a9, 0x800000000004aa811eb514aae2a43, 0x55420a7e4f12a52a9, 0xaa8411e4f12a52a9, 0x64213f5ba9f867281306, 0x133f83530068ed, 0xc84114e4f12a5306, 0x210210e902958,
0x13708fd75774b7095e31a20, 0xc8411e4f12a500f, 0x6432916c9712a5150, 0x5642108b6dd03ea5a20, 0xaa84116c9712a5a20, 0x57540eb4aa5a38, 0xaa84116cf12a5a59, 0x159086640e581a65,
0xc84116c9712a5150, 0xc84116cf12a5250, 0xc8413c9712a5a59, 0xc8413cf12a5a6c, 0x642150567c73b04aae2a76, 0x55425d3c91ea51c0, 0xc8427e0a98ba34811c7, 0xaa84116c91ea59d3,
0x137097415302a381a20, 0x17020ba9481a76, 0x6425d16c91ea5a96, 0x15370842071ea5a97, 0xc84114e491ea5966, 0x1938cf55005a9c, 0xc84116c91ea5ab7, 0x2e6e12e8a69f5b1cb62a20,
0x2a677fd14d2a172522bad2, 0xc84ba29c80ea5a20, 0xc84ba2d80ea5198, 0x65c3f1e3924aa5a16, 0x2fb3f1d257252e2a96, 0x1908229c80ea5306, 0x2e10e370802ad2, 0x190822d80ea5198,
0xaa8413c91ea5250, 0x9b842ba108751de2adb, 0x4dc25d0d642951cb62adb, 0x927e075384b62ade, 0xc8411e491ea5952, 0xc8413c91ea5ab7, 0x173f56b5e55741d23adb, 0xc84ba3c80ea55ab,
0x190823c80ea5306, 0x19082780ea5198, 0x20f7fa313a15ab, 0xaa842ba2981712a5800, 0x93291d80b62821, 0xa564cb9530069cf, 0xaa84ba2981712a5800, 0x1550822981712a5800,
0x52a0757577a0196f, 0x15508229811ea51c7, 0x55425d24f1eb21168, 0x4b2bd1f86486, 0x55425d24f1ea5168, 0x15508fc559fdd2cba11c0, 0x178cf55005931, 0x54908aa7b3d2caa59c6,
0x5452954094d7255796a05, 0x1555694ab2ab2bd714aae2a05, 0x1550822831ea51c0, 0xa4a356c0f62931, 0x19094f5bfdd71279c6, 0x42174fc748ca79d3, 0x155082381eb210c0, 0x2ea51fa877fa32852e2a05,
0xc82550ed6330de2a16, 0x155082381712a52a9, 0x1550823811ea5800, 0x108fd4dfdd73184a7a05, 0x5e423f243978aae2124, 0x155082071ea5168, 0x4dc208f7e92cba12ca, 0x1908229811ea51c7,
0x64e3f50b563284aa5637, 0xc8411c5d712a5637, 0x52509be9728b62966, 0x2d6a877ee9284b629c6, 0x16b543bffb7284b629c6, 0x290c2d001a05, 0x19082381712a500f, 0x190aaeea9be95384b622a9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x1790823811ea52a9, 0x190823811ea52a9, 0x99c03e9713a12ca, 0xc855a283712a5150, 0xc841507d712a5124, 0xcb8463167c0eae21c0, 0x26e1fa9beea5284aa51c7, 0x19082a03712a500f,
0xc84de071ea5124, 0x2e156a87664751cba1150, 0xb9b854167c0eae21c0, 0x19082071ea500f, 0x155082381ea5150, 0x5540933eb24aae21c0, 0x2aa10400aa512a, 0x4ce6f03eb514aa51c0,
0x190820d12b211c7, 0x190820d12a51c0, 0x19082381eb210c0, 0x4c3a85ad7724aae22ca, 0x19082381ea5150, 0x3210400ab210c0, 0x3210400aa52a9, 0x1755098f006f21306,
0xb5a172a58c0637, 0x80000000006891e972ea8c0764, 0x8d03cf9525800, 0xaa8413c971b21283, 0x10000000000000000000002dd4a60d4b8d535ab823, 0x10000000000d123d2e0a8c0844, 0x3a610c3a5d98b95374b922, 0x20000000000000000ab2130c5d9eb8a37777931,
0x55426f03bbdee2931, 0x20000000000000000000005d810371b8d535ab952, 0xaa8413c971a5844, 0x1d020afb281964, 0x554209e77a5f21966, 0xd94d606b0175ab96a, 0x55426f052da5ee29c6, 0x2a0403d1819d3,
0x292ac662a16, 0xaa8413cf1a5387, 0xac84102bd71b21966, 0x1550820771b21283, 0xaa84de0771a5823, 0x1550820771a5931, 0x1550820d1a5966, 0x8000000000055ef2a3f754faa9535ab9c6,
0x4229619f3b584a1b, 0xaaccea43909ced7696da20, 0xbaa84de7920659c6, 0x80000000004ac811e95386425a20, 0xaa84de792065922, 0x15023f754faa9531cab9c6, 0x4000000000355408f4a9f546ee29c6, 0xaa8413c95925250,
0x1550827920659c6, 0xa4a0ebd8a6b01a20, 0xaa84de075925a52, 0x155082075925a6c, 0x15509bc0e065823, 0x2aa1040e06596f, 0xac8211f2f2ae35dbf554aba76, 0xaa84de781721306,
0xa9210bb738522b93c, 0x55426f3da3925a76, 0xaa84de781925a8f, 0x55426f3da1e5a96, 0xaa84de78165306, 0x100000000000000000000aa8542c2b312f21922, 0x362ae8e958642977ba97, 0xbaa8413da3925ade,
0xaa8413da39259ac, 0xaa8413da1e566b, 0x2dd08f06ba94eb9ac, 0x15508278165198, 0x55543fea161e5306, 0xaa84de161e5306, 0x15509bc00925922, 0x15509bc0125823,
0x155082161e5306, 0x2aa10400925198, 0x2aa1040125198, 0x3215d09e4aede566b, 0x26e1378f4b8ad6ab8f7, 0xc8413c972925844, 0x1242a168ee508c096a, 0x19082077292596a,
0x190820771a59c6, 0x4dc26f2e872c4ab8f7, 0x98e103a9f544ab9a9, 0x190820355925a1b, 0xc84213c9592566b, 0xc8413c95925250, 0x19082075925250, 0x321040e06566b,
0x4d2f04a42956ab844, 0x99cde0a8a6b571818f7, 0xc84de03b1a58f7, 0xc84de0d1a596f, 0x1909aac060e5a1b, 0x753e0c87a4c, 0x26e13703dae947f555a52, 0xac8d5a6d74b21f7d7a59,
0x1909bc060e5a1b, 0x20000000000000000001aa6e17b0ffd246e91a65, 0x1909bc021321a52, 0x46752c87a6c, 0x1909bc01321a52, 0x1909bc09025844, 0x1909bc0125844, 0x169c0016aba52,
0x3215549746bdc7e1a65, 0x4ea07429c2ed35da6f, 0x190820d1a5966, 0x190bac0125a65, 0x855400bf95a76, 0x170aaa40047e1a7c, 0x32104060e5a8f, 0x173772cba05533a37dd165b,
0x190820109d765b, 0x321040212565b, 0x26b5487ba856746ee2a59, 0x200000000000b5ce3c3659d4eeeb9ac, 0x135aa4785d4b3a37d5919ac, 0x32104012565b, 0xca8411e9714ab219ac, 0xa85d607714ab21a59,
0x542eb1e372caaa0ba5d, 0x95df5abe28d2ad57f3a89, 0x32577d91f672ae9d7f5777a89, 0x20ac7943d7feda96, 0x2a1758f2ab8a55d77f2, 0x10562aeed5e43a557f3a73, 0x4000003542eb1e55714aa57f2, 0x5426ab1e9714aa57f2,
0x1d02e2c0aa5313b, 0xa84d5607714aa5a73, 0xeaca8321d2ea081a89, 0x84d5607714aa5a73, 0x200000000002000002563568eb5054aa61bab3, 0x10000000000000000004adbbb8a7af5a553757ab7, 0x5426ab1ef14ab21ac0, 0x1274053598a2ac3,
0x24e9ab5ac964aae2ac3, 0x5426ab1ef14aa5ac0, 0x41692525ac3, 0x84d560d14aa5ac6, 0x173558362ad9, 0xa85d60751caa5ade, 0x2ba487b1b974aa5af1, 0x84d56072caa5af8,
0x109aac004aa5afd, 0x5426f1e9714ab21b02, 0xab94dd23c184aa2bb05, 0x1d0ca47dfb98d74aae2b06, 0x3a1948fb2a85654aae2b08, 0x332a19f751e19712ae2b0b, 0x27e6791f6eb6aaeebbeeaa3b0e, 0x15099e47badda8574aae2b0f,
0x5250d254bd4b10, 0x27e6791f6eb6ababbeeaa13922, 0x749ff181ea53ac0, 0x5426f1e55714aa554a, 0x5426f1e9714aa57f2, 0x5426f1e92cab21922, 0x5426f1e92caa59a6, 0xa84de072caa5124,
0x3abb3211f72104aa59aa, 0x3abb3211e92caa55a7, 0x84de072caa59b7, 0xa84de3c0cab21922, 0x15729b940d602e29b8, 0x5426f48e794aa59bd, 0xa84de3c10caa5344, 0x540a7646b24aa59bd,
0xa84de3c0caa5922, 0x1509bc004aa5124, 0x1786a135423414, 0x426f1ef30caa5344, 0x4265b1ef14aa52ef, 0x426f1ef14aa52ef, 0x84de3c0caa530e, 0x109bc004aa5124,
0x2ea15358f2f975e2823, 0xadc06792a8362844, 0x542eb1e92caa5823, 0xa4949ed68a8, 0x566411e9714ab21922, 0xda8411e9714aa57f2, 0xaa802e44922, 0xda8411e92caa59a6,
0x2190ca47b2a8574aaa139b7, 0xa8411e9714aa59b8, 0xa8411e92caa5168, 0xa554169714ba19c2, 0xbb9d65043730caae2a37, 0x2ee159d90b637b05e2a4e, 0x42eb1e9714aa5a37, 0x2ee159d91e37b052597b,
0x42eb1e92caa5a4e, 0x2f32aa91e9712b21a57, 0xf8411e9714aa5a57, 0xb9d4169714ba1a59, 0x8411e9730caa5344, 0x8411e37714aa52e3, 0x13f948fb2a8574aaa13530, 0x8411e9714aa5344,
0xf8411e92cab21530, 0xf8411e92caa55a7, 0x1d28003a1983, 0x9540094d9aa, 0x940d29a19aa, 0x14c8002939aa, 0x20c8024139b7, 0x654002ed9b7,
0x65402eda59, 0x644c8093a59, 0x6404c893a59, 0x94d281a1a59, 0x5406a80da59, 0x5546aba59, 0x1d2803a1a59, 0x94d29a1a59]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x20820827a59, 0x954094da59, 0x12524a43a59, 0x16a802d1a59, 0x546a80da59, 0x546a8d1a59, 0x2f6aba59, 0x644c893a59,
0x20c82413a5d, 0x14c80293ac6, 0x10401dd3ac6, 0x134a6945ac6, 0x29281521ac6, 0x208208027ac6, 0x16a8002d1ade, 0x546a800daf8,
0x95494daf8, 0x2a481543af8, 0x808087af8, 0x6542edaf8, 0x292801521af8, 0x564002ebb02, 0x1d283a1b02, 0x14c8293b05,
0x24a9491b05, 0x5642ebb05, 0x5406a8d1b06, 0x24a81491b06, 0x125248243b06, 0x554006abb06, 0x16a82d1b08, 0x14ca8053b08,
0x2600000000000000000581b0b, 0x2929521b0b, 0x2f70d21b0b, 0x24a801491b0e, 0x17f06d1b0e, 0x24c840bb0f, 0x124124a43b14, 0x2a49543b14,
0x20ca413b14, 0x1340a6945b14, 0x6404c80bb14, 0x2a4801543b1e, 0x24c80040bb1e, 0x8000000000000000000000000b456abb27, 0x151be164ebb27, 0x11564005bbb28,
0x20c9612b28, 0x5421b61694db28, 0x150640127cb29, 0x2a480030eb29, 0x12434db29, 0x100000000000000002aca4abb2a, 0x100000000000000001e46abb2a, 0x20000000000000000000005d80374b41535db2a,
0x114fa1b2a, 0x233a410bb2a, 0xb8f287ba6db32, 0x1d2803cb36, 0xf929794e2b36, 0x1d1c13b36, 0x940bba1b36, 0x9541e6b40,
0x3a182abb40, 0x99d214db40, 0x8411e372caa597b, 0x8411e92caa5b42, 0x400000000000000000032a17701b9565a559d3ab7, 0xa85d63c0cab217e4, 0x854cea01970d26e1823, 0x2e7ea6b4a877530d321ab7,
0x85d63c0cab217e4, 0x21537d91e525da0b823, 0x85d63c0caa52e7, 0x150aaa4bd9bb7514ba124e, 0x8411ef14ab211c7, 0x10823c0cab210c0, 0x8411ef14aa51c0, 0xab98ca01b2d5e224e,
0x10823c10caa524e, 0x10823c0caa52ef, 0x10bac004aa530e, 0xe85332484e581887, 0x2104004aa5124, 0x3a177d91e92c7e12a9, 0x6c6ab1e9730c6ee230e, 0x3a1500340942,
0x426ab1e97152530e, 0x6ceb1e9730c6ee296f, 0x7466b0912d6ab97e, 0x42eb1e97152530e, 0x1b3ac79657ad35ab823, 0x42eb1e92d252a9, 0x1f7cba8f749423797696f, 0x1f0a4017e199e,
0x7c3291ee68532196f, 0x800000000000003cc7bb03f652814d9ce, 0x8411e92d32196f, 0x7c27b1e9715259ce, 0xfb75400eb3a37, 0xf8411e92d25a4e, 0x95f607730d2a62a73, 0x4dd642990e5575046ee2a89,
0x2599908f2bc2975aba96, 0x333671e552d25ab7, 0x427b1e971525a89, 0xe811e9730c6ee2a96, 0x152647dbada775c0ac9, 0x1952647dbada747a2ac9, 0xa8411e971525ac9, 0x56400040ae5,
0xb81b49752a3af1, 0x8411e37715252e3, 0x3a4c8f287a1f5ab30e, 0x8411e97152596a, 0x427b1e92d25ab7, 0x8411e372d2597b, 0x8411e92d2523f, 0x1f0823c0d25250,
0x427b1ef15251ed, 0x8411ef1525414, 0x248061590, 0x20000000000000001aa043cfe98cb21957723, 0x2000000000000000000000c1213814076b, 0x117b2aa5e80508676c, 0x41203b2b2aab0e86b6e6b22accc867f8, 0x85d63c0d3217e4,
0x10823c0d321723, 0xa520b4f817f9, 0xb4073a280d, 0x84f63c0d2597b, 0x8639034a86d35da1a, 0x3a51802c0a2e, 0x85d63c0d252a9, 0x40000000001b2a92aa8b59a869774b761,
0x200000000000037408f7298ca9d7788, 0x655a56dacaca9ca597b5377789, 0x9f823c0d25761, 0x3a047b94c73a9d7788, 0x20000000000000000e421aaaaac802789, 0x10823c10d2524e, 0x10823c0d2523f, 0x1d0202d146e524e,
0xd8f602b1c4d2a9, 0x11ae58412530e, 0x2104005252a9, 0xace12f0cea5788, 0x1b39f0ca7d5556754b56aebcbb7e4, 0x8411e9712a50c9, 0x42eb1ef12a2b16c, 0x15954864355556876e464bb1f8,
0x8411ef12a2b16c, 0x26eb6ee390e5422d52ee11f8, 0x8b735f4202aaaaa370e8a6c6a7, 0x85d0b5f420000397, 0x8411ef12a51f8, 0x10823c0ea555e, 0x9406a7, 0x1f09ec0e062b7e4,
0x427b03b8d96b26c, 0x3b26e9490ed420b823, 0x7427b2848d55bb343, 0x84f60c571a2b117, 0x84f60771a2b117, 0xa97eaa1bf254a6c82361c1, 0x84f60771a5169, 0x1f08d6c12025263,
0x400000000000004fa800a8295f3b343, 0x2000006dc84ce72d23826eb, 0x84f60d1a5263, 0xca8178609d93722, 0x9f820771a2b722, 0x2b6ba90793fa2b724, 0x2767d7991326352a8a3725, 0x1d032fd5b9295ba53788,
0x108208771a2b788, 0x10820771a2b724, 0x10820771a5751, 0x10f2d6e7e4, 0x219554004c7b823, 0x9f820d1a2b16c, 0x2a00315a2b722, 0x400000000000003a5a00a9bda0ab887,
0x85d60d1a50b887, 0x85d60d1a2b2d0, 0x400000000000003e866dc37e0aa414acbbeab27e, 0x3abb210a41b186b376b27e, 0x10820d1a2b27e, 0xf9f820d1a52d0, 0x21b8d4016a9861343, 0x25e9d85c6aa02d0549c49b,
0x12dc32aa8c60021515, 0x9d85c6aa02d0c35c2cb, 0x5d4321514ba950d65343, 0x9ba8642a1fd2a18249b, 0x9f820d6820d515, 0x2e1955448582724, 0x9f820d6825724, 0x5290a940094d823,
0x74ecfe42482950d60d887, 0x9f820d1a0d8cd, 0x97a767f212532950d65343, 0x9f820d1a516c, 0x3baa900d6dfd343, 0xa775777437180c3a60659, 0x6d75c612950d61c343, 0x1f0820d1a52d0,
0x3aba6f6ea17f1fa54de375f6659, 0x276ba6751414ab5d609c5fb, 0x20575543228ec014d5fe, 0x4000000743360f82950ec56cd, 0x108208d1a0d4a5, 0x84178f1a55fb, 0x10820d1a5343, 0x1b080750cd655fb,
0x10b9d40125659, 0x10bac048256f3, 0x4000000000000000000000006a6ddcfee4bd6a36ff, 0x10bac0125659, 0x3a7f21514149bdd65005, 0x74fe42a282931565005, 0x1d02f0d253021b5, 0x6cfe4482b1565005]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x21040125005, 0x92000000000000007ce9ee752b26b2b3a50d64197, 0xf8ab21f434522f6, 0xaacb4dd52b26b3bbae76155bf94ab197, 0x655459655bbf72b38c, 0xf9c369d5a5daaa5594ab197, 0x1f386d23a5daaa5594ab594, 0x1f386d23a5daaa5596b5fb,
0x3e70da474b82a5596b659, 0x200000000004800000000004937507a5aac9bddaeaaeab6f3, 0x96479b7846ff, 0xf9c369d5a5cd7255990ab70b, 0xf9c369d5a5cd725594ab70b, 0xf9c369d5a5db25594ab197, 0x1000001eaa9bba6e4aeb2ab3b36f7b5bfd73a, 0x1f3286c7a5cd7255952ab73a,
0x4486d1af77e079f, 0x1f3286c7a5db25594ab197, 0x1f3286c7a5db25596b594, 0x3e650d8f4b8a5596b594, 0x42e4ab99280065fb, 0x372955387d4dc012e83659, 0x664ab992800673a, 0x10401d0a9610002823,
0x1b952aab86557644c8581829, 0x1dd0aaa9f4322643a78184b, 0x1f3286c55a5cd7255952d55d, 0x2000000000000000b5d04a580294c70b, 0xdcc8554ee555373d4f28434c36a, 0xdcaa8555c3abb20555543aa581659, 0xbc2ec82c2504829, 0x1f3286c55a5cd725594d55d,
0x1f3286c7a5cd725594d55d, 0xdcc8554d43abb20555543aa581659, 0x1000743aaaa6577793902ab21d56f8184d, 0xdcc8554d43be723c9aaaa8755e5e7c34c84d, 0x1f3286c7a5db25594d197, 0x3e650d8f4bb64ab21197, 0x7cca1b1e9714ab21197, 0x20000000000000000000005ba932dd5eeba85575d36a,
0x100000000000000000d00007ba932dd5eeb8b76ae236a, 0x52d09675e66eec7818155d, 0xcaa9c8e4dd435550acc92eea54e54a, 0x6564075555000594, 0x10f52d8754bfa49d40084e, 0x8080866554e1280581887, 0x800ea7141a4848d0, 0x403dea8555c32aa5355555cea781911,
0x7cca1b1e9714aa5197, 0x1d02076f8136a, 0x1d3941d4d911, 0x40000000000000015518691ecf5d3a5594d920, 0xba6412cab933, 0x1d020a3716ca2966, 0x891f6736aaa37bb96d973, 0xac9d63f75c5bbb5d982,
0x11c82775d329b5d9c5, 0x10000000000000005554eb48e9714aa0d982, 0x800000000000000055502905efddb2559959c5, 0x100000000000000002aaa678974b8a5593e9c6, 0x3aa1553caaacc9aaaaae7525de2272, 0x2650d8f4b8b76a5272, 0x523d4ba8554a, 0x4ca1b1e9714aa5197,
0x100000000001000000b20523efa8a5594d844, 0xaa8148eb514aae2887, 0x4ca1b1ef14aa58d0, 0x100000000000000155546b48e9714aa0d982, 0x100000000000000155546b1e9714aa0d982, 0x100000000001000000b2047efa8a5594d844, 0x100000000000000155546b1ef14aa0d844, 0x11dc8240ea5982,
0x55554d482ef14aa59bd, 0x4e1b1ef14aa5844, 0xd8ec02b55a0ab9c6, 0xa541f275c9f3, 0x64294e8e775c5bb53749c9fc, 0x742a6bc0fa64a02, 0x4b212ab5d5676575cb32bf0da04, 0xda99d21e775cb2aa55374d9fc,
0x250c94da04, 0x175533a43ca5daaa55374d919, 0x2a9d4b6414d9fc, 0x175533a47a5daaa5594d919, 0x175533a47a5db25594d919, 0x2eaa6748f4b8a5594d919, 0x5d54ce91e9714aa0d973, 0x564a2b652a39c6,
0x80003dd54ce91e9714aa5596, 0xca9aa0a37152e2966, 0x1555023f75db2975d9c6, 0x2000000000000000aaa8148e9714aa0d920, 0x20008000015293382fa314ab21a06, 0x2000800006aac852905efdd3a5593ea06, 0x4c5b1e9714aa5197, 0x1000000000005594a523e9d4b25594d596,
0x4c5b1ef14aa5a0b, 0xfa9a3c0caa5989, 0x547b48e9714aa5920, 0x547b1e9714aa5197, 0x547b1ef14ab21596, 0xaaa811e57514aae2887, 0x547b1ef14aa5887, 0x5dd4bf6072caa59bd,
0x37257b2aa9a514aa5a3f, 0x47b1ef14ab21596, 0x47b1ef14aa5596, 0x40000000016e70c0405259bd, 0x8f60d14aa5a3f, 0xe94d3d006a40, 0x2ba5914c595b4a81555a43, 0xeaeaaa9f4326ea810c84a59,
0x1f4a800695484a5f, 0xa552038a95484a5f, 0x6c1553bbb9b9c9b2aaa15d954b81a6d, 0x747003a9613742aec84275, 0x103fb42aa0384ad4b8123e, 0x43aa15570eb9b9c9b2b210eaecb8123e, 0x3e650d8f93b6532123e, 0x74a6ca80555555275,
0x3e650d8f7b6532123e, 0x7cca1b1ef1532123e, 0x7cca1b1ef152523e, 0x7cc5b1ef152523e, 0x3e3da474bb6525685, 0x8174b8779578d0, 0x7c7b48e971525685, 0x7c7b1e9715259ce,
0x7c7b1ef1525a2f, 0x8d03ba5646f21a59, 0x129a0bdfb9437957a6d, 0xcbea6d23dfba746f219ad, 0x191a6d23dfba746f219ad, 0x65408f4bb646ee2966, 0xaaa8112e97146ee2a50, 0x23099c008522ba73,
0x547b48e971525685, 0x172a6c7dfba75a0b966, 0x47b1e971525685, 0xca83aa095146e5966, 0x5c1b1ef1525966, 0x47b1ef15251ed, 0x8f60d1525a2f, 0x5a033324aacbd76747b212ecceba50,
0x7c08f4b8a55376b7ea, 0x7c08f4b8a5594aba73, 0x7c08f4b9425596b79f, 0x7c08f4b8a5596b7ea, 0xf811e9714aa0ab973, 0x542b3635550c3a07654e9c5, 0xf811e9714aa2ba22, 0x11554161a83a50,
0x2f2d28f4b8a5537da73, 0x3e047a5cb325537da75, 0x40000000002dd4c39034ad654a7a80, 0x9a548540b08620a, 0x3e04f0a5ca1bb537da87, 0x3e047a5ca1bb537da87, 0x7c08f4b9425537da73, 0xbc811e97284aa0d919,
0x5d4d72aaa3dd7dcaba5969ca75, 0xf811ee37284aa0da75, 0xf811e97284aa0da73, 0x92a0b4f83a75, 0x1f2aa47d94aba5536ac936, 0xbc811e9714aa5919, 0x37ab195494964157c9af, 0xf811e9714aa523e,
0x80000000000000009576fc8474b94263594d936, 0x2a73a8f4b9425537ab936, 0x5533aa91cea5ca1f7596b79f, 0x2a6a8f4b9425537ab936, 0x55c7548e97284aa0ab9ac, 0x5250d2556d1ba06, 0x1d09401ce2ba73, 0x54d51e97284aa0ab9ac,
0x1590dd29fb3ecaa5486, 0x1000007957d9b8fb254ecaa5486, 0xa811e97284aa0ab486, 0x8000000001a000000d6823d95543a5593ea87, 0x6cdd5523ab9542ba557ea89, 0x541d548e97284aa2b79f, 0x32a6b95948f6d5d537bb53f5910, 0xa995ca950d2f277bb536e272,
0x54d548e97284aa2b272, 0x1243a8579f, 0xcab56ddaa34eb9420fce8f6, 0xa811e97284aa61b920, 0xcab56dc7eeb942591ce8f6, 0xa811e97284aa2b79f, 0x127403c19c8f6, 0x235a1dfb95765219c5,
0xa811e97284aa50f8, 0x4d51e97284aa0ab9ac, 0x2000000000000000000000ee10615900e4815, 0x8a001d504003c24a89, 0x20035dc6e7717aa5076424a95, 0x2e1d7c85656182b757a96, 0x400003cfcdc2b323c854a0dddbdceda95, 0x811e97284aa0ab486,
0x4d51e97284aa61b973, 0x4a1f6550a83239ac, 0x811e97284aa2b486, 0x811e97284aa5a9f, 0x3a6a8f1bbb6520ab2e3, 0x1d9525547dc84ab25536bb57a, 0x6f40012eb910, 0x32a4aa8f4a46557bb168,
0x4d51e9714aa2b168, 0x92e12d6812e3, 0xa811e9714aa2b197, 0x80000000000000004b647d95542b25593e57a, 0x20035dc6e7707529b216e9b8, 0x20000000000000003dc3af90a86182bb79c6, 0x811e9714aa61b9c6, 0x811e9714aa2ba22,
0x811e9714aa5a87, 0xa811f2714aa2ba96, 0xf811eb24aa5989, 0x22aaa8000bab7, 0xa6755372aab20c3eea2bab9, 0x2a6a8f79425537ab936, 0x552551ef284aa61babd, 0x54d51ef284aa61b272]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x1000000000000000000006e83a9d76a937ab936, 0x564dc3959953a425537ab936, 0x400000000000000000001520353aed4aa61babd, 0xa811ef284aa61b920, 0xa9a001aefbac8, 0xa82148ef284aa2bae3, 0xa8211ef284aa2b5c8, 0xa811ef284aa2b5c8,
0x563551eb5054aa61b6a1, 0x54d51ef054aa61b6a1, 0x1569434318179f, 0xa9f7d2f9b28dddcab21844, 0x54d51ef14aa61b6a1, 0x1000000395f1ea8fbb68da0b844, 0xa811ef14aa61bab3, 0xa811ef14aa2b197,
0x8595506b217c6b5c8, 0x80000000000000004b647d95543a5593e844, 0x3673a9e17aa874aa61b2e7, 0x4d51ef284aa61b272, 0x4d09e1551a754aa61b844, 0x14ddc9b8f570aa74aa61b973, 0x2000832aab6142c8581544, 0x811ef284aa61b1eb,
0x12caa8f5a8fd4aa61b486, 0x4d51ef14aa61b168, 0x2e3b759371eb518caa61b272, 0x7774320fb62812e7, 0x5c655537a876512a91486, 0x14ecc9bd4fb6512a1916a1, 0x811ef14aa61b168, 0x811ef14aa2b168,
0x108aaaaa0d641ea811eb, 0x811ef284aa51eb, 0x1995b59b95506b256fa81272, 0x1995f9b95506b25b1fa81272, 0x4000000000014ea18f2bacc95252e7, 0xa811ef14aa5272, 0x81156f14aa52e7, 0x811ef14aa5168,
0xf9aa077146e51c0, 0x9aa077146e51eb, 0x56ce11e9715252e7, 0x200000f2adf7697d2e5081844, 0x400001e55bee07d2e5081844, 0xa811e9715252e7, 0x811e9715251eb, 0x811ef15251ed,
0x8aaa0b1d46b414, 0x92aa0272caa5414, 0x9320272caa5414, 0x1020d14aa5743, 0x1020d152524e, 0x800000000000005bd1404a822b764, 0xbc8211e9729264887, 0x2faf23bb2c1912192ac920,
0x75aa3540007a4936, 0x3aee63b754acbb56549d5d94c96a, 0xbb9acb9cbacb4e66656549d5d94c1f6, 0x3f7a1b1f21729264973, 0x3f6db1f21729264973, 0x152542aa01aaac8069c6, 0x575fcc697cd955754157ac0f8, 0x25a9a0001ea54c1d0,
0x1052d037d04a3a8094c58e, 0x9baedd8552b260849d5d94c58e, 0x15598042925664a02, 0x26eab2a10a8a699093aba0ca06, 0x960b5a84595553a22, 0x23df47e630d555540a6ea2f, 0x2f3a28f4b9493f5a06, 0x7c7b1e9729264973,
0x5e408f90b9495d5a06, 0xbc811f217292a39af, 0xb8d434be6caabab2957ac887, 0x9fa06cac83a06, 0x40bd84a6e6191dd86aaa0aa5ad2ac141, 0xbd84b261919cd86aaa0a8772d2ac141, 0x7c7b1e972925141, 0x7ce57eee5a699d5487420c147,
0x1fb1dd8f90a42b3f5147, 0xe9400d3d61f6, 0x5e742515721485664254, 0x25d04a1aaaaa94502369, 0x3edbb1f214856640c9, 0x4093755952eaa74e429bfffb76ac147, 0x654286aaaaa5152a6ac1d0, 0x2f2b38f4a42b3f5147,
0x3ebdb1e971a64147, 0x7c7b1e971a640c9, 0x7c7b1f2171a15147, 0x7c7b1e971a15147, 0x7c7b1e971a50c9, 0xf811e971a50c9, 0xe8207afba5555fb593e141, 0x75aa50a9a76108aa64147,
0x32b7eaaf6720946765557ff6bb15a, 0x55c1b1f21729264147, 0x547b1f21729264147, 0x15554c945da42aaeb999115a, 0x553216daced98d5764a5972165, 0x5417b1e9729261b254, 0x5417b1e9729264254, 0xaaaa9c8eecb4cc8555d92ac257,
0x155537319cd8fb39527420c257, 0x2a3d8f4b957e64257, 0x547b1e9729264147, 0x1d243c218538a, 0x155504a2efdcbeb9991558, 0xa8211e97292671558, 0x1956e8251da549953f556f, 0x54108fdd72926456f,
0xa8211e9729264254, 0xa8fcc69f0cddda854157ac0f8, 0x5408f4b957e64257, 0xa811e9729264147, 0x1245d58e, 0xa825b480aaaaa8040e685, 0x811e972926484e, 0x5555a4aade8cef543259593e870,
0xacaa54a72ad004887, 0x2ed5056aa95185674fa01d28a4, 0x195790dba73b3aae5ff0dcfb8ec, 0x2ae58f90b94996b141, 0x7429e3d0957c920, 0x55cb1f21729321936, 0xe80ca93a12a3294e, 0x2aaaa9553f02b602aa90ce163,
0x1015272954064ce966, 0x1002a8ab72b21a1296a, 0xcabaa7c7caeafe46a6214a, 0x55cb6872172925163, 0xacaa642007a9928ec, 0x4a54ce800c12973, 0x55cb1f217292514a, 0xe81efba5dfb5553e163,
0x32a6e102bb63d05643aa0b20b, 0x155597005cef542aaeb553e163, 0xa811f2172925163, 0x811f217292520b, 0xa8211e9729321115a, 0xa811e377293211558, 0x4e002554b081d000820, 0xae8554cb2b2e726aaaa8014c380,
0x36390e943aaaa82520571, 0x7d4e57ce6c35555d0aa93a94c380, 0x55408f4b957f210f8, 0x5408f4b957f21267, 0x5408f71b94996b380, 0x4002caaf92a8006558, 0x81c1daaa756aa800456e, 0x2aeb084f4b94996b254,
0x2ae58f4b94996b141, 0x5555325b48323454254, 0x4a0eecbd2000571, 0x5408f4b94996b254, 0xa811e972932115a, 0x2a1566564c331b4baa32165, 0xa6421aaaaac80412380, 0xa811e9729250f1,
0x811e972925147, 0x9290a9527610aa6e115a, 0xaadaaa55c0fceaee855542415a, 0x5408f90b83ff2115a, 0x15952aaa84c555004a0165, 0x22800655aaa756aa806400635, 0xa801760000ea6e718, 0x2b2a5555098d7e41aaeb6084e,
0x15800e83d68004870, 0x22b5415ac9547d802872, 0xcaba8e3e5749d5b755b11a, 0x7ddcd6fd4d5599d95487542a0194, 0xcad8e3e57521df755b11a, 0xcad8e3e57521df77b11a, 0x5408f90b9fe2b148, 0xaaaab5421629546194,
0x6cfa05164772b4f3, 0x3e552406ad0654d, 0x128035aab337f326912bb7e979d9565c, 0x55aaa6f2eaaa952a7542b2b7ef9d9565c, 0x5408e990b8d96b65c, 0xaca9554bed00484e, 0xcabc86a29e6cd5e57e56b87c, 0x195790c93ceab8c3e56b87c,
0x5408f90b8d96b26c, 0x25006b55666cf27f625753f6ed2b87c, 0xac0165a6555568004908, 0x12ac89000000591f, 0x4a009592aa9d554aaa54ea4502296, 0x32977953555fbf0f5665752f21d5d2b296, 0x2b2950a9aaafbabea9dffdcab98c3219574bb2fd, 0xbca9aaafa434c8521fd77b296,
0x2aa10a96d2f3bd0423b2b87c, 0x55ce550d32171a2b87c, 0x1d0060820b92d, 0xa8150d32171a2b934, 0x5555533abe495dfeeeab3b936, 0x10255554ceab6eb7613b9a9fc36177b966, 0x102555552aa15287e5cd5c3e1b5d77b936, 0x2abb7ba82895790e966,
0x155554aa85453c8521fd77b936, 0x11de54d556d6de453b9ab9436b790bb9ac, 0x100682efeaabeeab7761bd735a8a15b69af, 0x11de54d556d6fca13b9ab85436b74bb9ac, 0xaac955452f80d439af, 0x55cb5172171a2b936, 0xa815172171a2b9ac, 0xa8109d32171a2b165,
0x555552aa105777a469b3, 0xfa9cafd8d4d3f736febfd77b2fd, 0xcad8ca7a94c8521fd77b19b, 0xa811d32171a2b19b, 0xacaa55427208e0c5922fd, 0x4105df4d554aa399d5b9d99aae17992165, 0x655d46531fe66cd495bd77b165, 0x8000000000033c8b09ca6822fd,
0x400e67470cad80212635, 0x1192928e404502663, 0x55cb1f2171a2b165, 0xa811f2171a2b117, 0x3a1aafa3dd681c148, 0x74285563d055f0ac26c, 0xaca9554a01e5942fd, 0x55cb1f2171a514a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x1375867d5462b8dd574a51165, 0xa811f2171a5117, 0x6542a55f46b3abf63b5995165, 0x1556a85434eeb9fe6e12fd, 0x803a64b60896e56f, 0xf8006168c1d02635, 0x2a01d4b2aa943c0e663, 0x1556aeaabcfb8d4b25757553b5fb5bf6be731,
0x2aae72a8694b83fe6e1257, 0x1556a85434eeb9feaa10f8, 0x55554aaaa1f0412a9942fd, 0xf8616800c1d02731, 0x1557395434a5cff96b0f8, 0x157395434a5cff96b0f8, 0x4a00d5fb97a42a9a5502257, 0x94012ad5532aaa9554d506400259,
0x1dd0676400c12e280, 0x155579f7f54daced9cab8c22bceb259, 0x2ae72a8694b8d96b0f8, 0xfe96aa6ceb552a12b141, 0x32a6e52a8695739575f755fbd3e283, 0x2b252a8694b83ff2115a, 0x540a8694b8d96b0f8, 0x2aad508f2159d71a12b165,
0x115203a1565a7596800419b, 0x255552aad92faa5241d4254, 0x2ae5a8694b9fe2b267, 0x22a4040565a75556800419b, 0x80364aaa655552aa8004283, 0x555cb50d2971a2b165, 0x55cb50d2971a2b259, 0x2ab252a869dd71ae217a,
0xa8150d2971a2b0f8, 0x45004aaa964eaaa5000017a, 0x402caaf92a8006259, 0xaaabcddfa99cfaea7ae30822267, 0x564aab592a800629b, 0x2600e155552b555480062fd, 0xa801c7516a900004f3, 0xa800d56a9d552a13ec041d4165,
0x116a0ad543aec803d44f3, 0x804855554a9d554aa13ec041d4165, 0x15553590d53a7753d7184954193, 0x15553590d53a7b3d7184954193, 0x155535550d4cbe777d4841954165, 0x2aae72a8a7dd71a514a, 0x10f6552945165, 0xa81516971a2b0f8,
0x9c7b2a94157e14a, 0x15556a8555eb3b67b7eeba1d95193, 0x195751d5439dbf485cb21193, 0xa811e971a50f1, 0xabbbcda94c99d90a42dd60f8, 0x64aaf92a800615a, 0x8400d5d528000313c, 0x1000b2ab2aa103c1685d6193,
0xbbbcda94c99d90a42dd60ec, 0x42e8595d0201fa40f8, 0x155d6a820cabbb8e4d6cc09565a5dd9561e6, 0x1b26427c8010e164, 0x157779b4981599086421dd60f8, 0x400cb2aab6a85004164, 0x4000f2aab6a850041ab, 0x8107b2171a50ec,
0x4b22a980b57b50f8, 0x811f2171a50ec, 0x2e76021dceb552a150f8, 0x54770937b2b3f4baaaaeb98d7efc0e169, 0x100154b6d20000193, 0x100603e140340e1bf, 0x54d970a01aa6e1e6, 0x2e7e8be56800420b,
0x55f67fde5eaabaafee30a80169, 0x811e971a15169, 0x811e971a5147, 0x742a7d7ba50114a, 0xaa812cb27298e10d165, 0xaa811f27298e10d165, 0x19554a47aa9e75ba522e, 0x152aa435550afec95c34d258,
0xa9ca7c752aa9e75ba0d22e, 0x15307c752aa9e75ba0d267, 0x54cf1eaa7298e0d267, 0x54cf1f27298e0d165, 0xaac974201e95642267, 0x2a67aa877dd1a8e0d267, 0x2aad2a8e5553cd9610d279, 0x15514abbaf6054afe6371d295,
0x2a723a8e5553cd960d258, 0x54cf51cb2738e0d1cf, 0x54cf2cb2738e0d1cf, 0x54cf1f2738e0d258, 0x657c62aaadc8cef4cead5379c267, 0x9c04ca8591279, 0x5555325b482ad904295, 0x134aa2a801c522e7,
0x642aaaaaec9e742b6968052fd, 0x3601c11cea8640fa52123, 0x20951aaab3b275556800449e, 0x1701504f2080044f3, 0xa9c8e13a95546db59bcbdd515, 0xaaaaddca87da95686ec532, 0x190de5e47fed30cfa9a2fd9c559, 0x54e471d4b2729210d279,
0xaab6545a955a00515, 0xa40377554b609ba41ae, 0x6d555fe6f4afeeabbabfe1d749c1ae, 0x55d555fe5d5dd7eeabbab2fe1d749c123, 0x54e4750d4b272920d123, 0x2abb3a6f86ba50122e, 0x54cf1d4b272920d123, 0x54cf2cb272920d123,
0x54cf2cb271a0d123, 0x2b0bd59550d163, 0x54cf1f271a0d165, 0x3a0308f40122e, 0x1555b0eaab2bacd843536e258, 0x54e472cae6738e5258, 0x2a35437547b3ce267, 0xaaab5421cceaaabce9417e279,
0x15553957db7b71cfbaae9ad6ac559, 0x54e472cb2738e5258, 0x327668564f753d8356d, 0x54cf2cb2738e51cf, 0x1555b0eaab19bac8d536e56d, 0x54cf2cae671a51cf, 0x4e410bec9eeaf985ad6e56d, 0x554e413cacfeaf985ceb36e56e,
0x1524aa4800dc572, 0x100254b3b3608a4ce192, 0x15391c5352aa8ec76b373e192, 0x54e4715cb271a5192, 0x15556a84399d555970417e258, 0x54e472cb271a5192, 0x64ecd0ac9a6ea083258, 0x54cf2cb271a5123,
0x1d681577719dcab55a15148, 0x54cf1f271a5117, 0x4cf1f271a50ec, 0x8ef469685148, 0x155552ac8401e42165, 0x2a67c877dd1a5192, 0x2a49575a484b7ea91279, 0x2aad2965597d2c65267,
0x15513aaaa1baacac9552b21559, 0x277e964eaaa5557ac80f4c56e, 0x153597f97b5b96e4ed36d74d152, 0x404ca8ebb2abb360ea40e1a9, 0x54cf15ca3d1a5152, 0x2ea4eed1a9, 0x54cf2ca3d1a5152, 0xaaaa955542eaa968200165,
0x2a084aaa9cdca9aabbaaa52a10b5a4192, 0x2aaa6bf2a1f4b8d5ec2dd0bdfd165, 0x54cf1e3d1a5192, 0xaaaad8d754355959770772f3258, 0x2aaad5d56baaceba964aa3d74d258, 0x2aaad5d56baaceba964aaf74d258, 0x55554b2a10e56e346267, 0x5554d6b6ed7559d7575b0da4267,
0x554cf2cae91a5258, 0x2eaaa083552ae554f2394d267, 0x7400ae35501f540b252e279, 0x86eaaa72706aa55caa9e4721267, 0x8002e3557a40ec824a0279, 0x800255557a46c806559, 0x2aa723965595b1e466e1267, 0xe94d3d6306,
0x2b2b2a19085656b37d56d, 0xa8e16b7764952de56e, 0x554cf2caf1a5267, 0x92a10d555564144c56d, 0x2b2a955d50e5416a452c56e, 0xababd5776e5576dcefea6a737d57b, 0x195391acaa86aaaba168dc2e58b, 0x15954aaea872a0b46fa9656e,
0x54cf2cae91a51cf, 0x3adddd00a77d258, 0x125429b95559fd2c6a60c56e, 0xacaa64207a990257b, 0x2a4aa965577f1a0d4a5, 0x13753551a8435555d5d52cc4e0f7, 0x54cf2d42f1a50f7, 0x40d537530d95741caab8ad99522f,
0x54dd4e4e1595047aae7f35ccfe22f, 0x5d4e471d5fd76ce15ccfe1f8, 0x54cf1d4af1a51f8, 0x54cf2caf1a50f7, 0x2aab635d507a0f5d5411b123, 0xaab65421e8154541f8, 0x575555b2a076a5541422f, 0x1005e83d68004267,
0x2000a55676ee5dcb59554a564326e397, 0xaaa9ca8c32b573559b752a8cd64214123, 0x102b2a0400e441f8, 0x5655a50f6a64422f, 0x4000002490c1db, 0x54cf1ee91a5123, 0x2b2ad2eac9413b2fc11cf, 0xcaad8e5593b3bbab8a55599534a,
0x2eaaa7276823577b1d66e1397, 0x2a000a555e900004a5, 0x3a2b4501aa001e6e56e, 0xca64ed54d555ff7a77b6ef7abd799934377, 0x2aa7239a3577b1d66e134a, 0x54e471ef1a534a, 0x54cf1ef1a50f7, 0x4cf1ef1a50ec,
0xcaa95549555752f9bab55c6b210f7, 0x56c751ca3d1a50f8, 0x56c72ca3d1a5117, 0x5564cb99555b2f9bab55c6b210f7, 0xea95ce15123, 0xa8151ca3d1a50f7, 0xa812ca3d1a50f8, 0x10016e84003d02117,
0x15305d6dc7559d0564aaa6e117, 0x10d499b56ec8004152, 0x202b2a07aca80616c, 0x100f686d48004192, 0x81505ca3d1a5152, 0xd8575d7b196aaaaba75939bb3cacde27a, 0x8151ca3d1a12b117, 0x1d155f257c850afc141]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x13402a90a8327a, 0xaa8aa10e54aa344c341, 0xa6404014cbd2000034a, 0x2abaab32abfb2a1535564a28ba4259, 0x26ea721b5d555757cedd66b21f1c259, 0x8151ca3d1a15117, 0x4001aa4035d000141, 0x4601aaaaa806259,
0x8151ca3d1a50f7, 0x812ca3d1a5117, 0x32aae35086ab2b212dda4152, 0xe80356432b59081d002306, 0x2353550599592e82dd634a, 0x812cae91a5364, 0xeab9c21aaceda996eb3f5152, 0x812caf1a150f5,
0x812caf1a50f5, 0x156bb811af9bab55c6b21152, 0x811ef1a5152, 0x3e0675746b771a5171, 0xf815085c7771a5171, 0xf81509c7771a5171, 0x5ec2e0fa895995364, 0x2b250cbd85c79504d65364,
0xbba8d5d6fa1861371, 0xf81509c7d1a5364, 0x2000000004867dd74ee182371, 0x81509c7771a526c, 0x81509c7d1a5371, 0xf8129c7771a5171, 0x8f649a8c21485374, 0x812a84c7771b21377,
0x8000000000070210ca421782397, 0x812a84c7771a5377, 0x2b14635385dd2ad57e52a, 0x8129c7771a5377, 0x1000000000000000000001fa3b50ae7d53c237652a, 0x810a9c7d1a552a, 0x8129c7d1a552f, 0x800000000000005ff1ffc10bba95552a5558,
0x1950bf6a10dcabaa5aa1555c, 0x56b291d20d25a4239, 0x2a6a802895b0a01aa6e56e, 0x5401432ba15b04a01aa16e1fa, 0x19592a6d5c670bb86b9951be, 0x32b254dab8ce1770d7211be, 0x32b254dab8ce1770d651be, 0x8151c7771a51be,
0x7fc50f821770d651bf, 0xe82119cce17243761e1, 0x74108ce73f6e171851e2, 0x800000000000007d6a8467351eabd95553a601fa, 0xeb5423399c2e48611e1, 0x1000004cac95b6f3290b92b9951fa, 0x8148c7771b211e1, 0x8000000000000073b75a52a6bd95553621fa,
0x100000000000000faf218ae70bba9555362239, 0x8000002b251dc4bb826b5d526c, 0x3b2e15c670bb86b7b526c, 0x564a3b8c70a42bae2374, 0x8148c7771a51e1, 0x812c7771a5239, 0x8dcf7d358526c, 0xf8151c7d6825374,
0xf8151c7d1a5364, 0x36a605efcba1d6b861374, 0xf812c7d1a5388, 0x80000000000000003a51cfdd1d65558, 0x80000000000f95928f65deb54e46555c, 0x8151c7d1a50f7, 0x54129bdbaa82950d651be, 0x65552b205527427364,
0x55cb48c7d35825371, 0x541386d416b5c39556e, 0xcab9d46f7e5d0ca9add615572, 0x55cb2c7d35825572, 0x55cb48c7d6825364, 0x55cb2c7d6825364, 0x106f436a0b5aeb99556e, 0x195929c3e0aeeb5e4721572,
0xa812c7d68250f8, 0x800000000000000000000f5318543376a0b5aeb995364, 0x42d06e8bf6b6055c, 0x2e5a57c7d358215572, 0x5cb48c7d358215371, 0x29282c660252a, 0x2e309c2ea0755aa95f6572, 0x8148c7d358251e1,
0xc809ed6a83371, 0x2a630a866ed414ab5d615364, 0x812c7d358251e1, 0x85a3bd55579d55a95995572, 0x40b7c7d68215572, 0x812c7d6821557a, 0x40b7c7d68251e2, 0x812c7d68251e2,
0x14aae562b572, 0x10000000000000004caf977e0eac8ee595c57b, 0x655adbf05755aef21d7658b, 0x10000000000000004caf8af7e0865f2b95c57b, 0x214aa52a2ac8de1d5c58b, 0xebbf8af7e0855556e95991c5aa, 0x75642a2c7d242365bf, 0x812c7d1a50f7,
0x6c6ee2ba955a3c117, 0xdac9377ba50bbb5c6c57b, 0x100000000000000000000b2df772f63d6155aa, 0x7c3f50cec85521825db, 0xf8128d776825171, 0x5ddedc57d685230, 0xf812e81d6825230, 0x4295066554a9599526c,
0x965b93f2dbcaaa5d61526c, 0xf8128dd6825230, 0x1f0201d68251bf, 0x7417654a10a5aa1526c, 0x10000001df50655d250bbb5d721374, 0x40000009698d55540aa5ece257b, 0x40dd8d776825374, 0xa8128dd682557b,
0x177568c7ba50bbaa5aa13426c, 0x8128d776825171, 0x8128dd682526c, 0x3a01555d90b86ebd7374, 0x150201d6825374, 0x1000000177d28c3e3f3bb5d615377, 0x1000000177d28c3fa53bb5d61552f, 0x102017768321377,
0x10201776825171, 0x40b6cbd358215239, 0x811cbd358215239, 0x10201d3582151e1, 0x177d2867aeeb5d615239, 0x20000003a0c3e3f33cbd615377, 0x10201d682151e1, 0x10a4017e36239,
0x10201d6825171, 0x4ecbb021d5c1e2, 0x9b665ddb4a19549c26c, 0x1f0201d1a5377, 0xe82e82551aa1c388, 0x77d6da953555ef215991c52f, 0x150201d1a557a, 0x10201d1a50f7,
0x2a06520c95542ba1d99152f, 0x1f020771a5377, 0xf812e8d6821552f, 0xbdac8aa3506d22832cd, 0xf811f8d68255aa, 0x13b37551d7dad955c65c, 0x4ad3b952d6d5ad55572c65c, 0x6f4a1fb953ed5aa9597665c,
0x1f0208d682552f, 0x1f0208d1a565c, 0x4295cdc855995663, 0x8000000000397bd2874a50cbfcaec21567d, 0x1bd286432150fdab5d615663, 0x2f6b22aafab8a956a832cd, 0x1f020d68251bf, 0x1f020d1a52d0,
0xeb4aa364a50152f, 0x1020771a1565c, 0x1020771a5377, 0x102a091a552f, 0x11e805d95558, 0x32ad595beb7ed4d6ad3fb663, 0x1956acad27b5f353a8367d, 0xa92aa37183682567d,
0xa93237183b18250f8, 0x1502905682150f8, 0xca93336bed97f6851df, 0x15020d682151df, 0x49dbbd550f6d5ad599556e, 0x2e30a84d62fdab5d615364, 0x8520b9b1aa1556e, 0x2192b5de5450aca52a55aa,
0x21928ce6e4bda82959955aa, 0x1020d682151e1, 0x15029051a15364, 0x15020d1a15364, 0x1020d1a151e1, 0x1025091a5388, 0x1502950168250f8, 0xc82387a05d76374,
0x1502d011a50f8, 0x102d011a50f8, 0xeb4e191fed5aebf61be, 0xb945bd91e6d57e15976371, 0x2e53dde5450ac825f657a, 0xb945b7727dd556f215976371, 0x1020d1a50f7, 0xf811e0759950f8,
0x2000000000000000006ada860b1ca5911be, 0x1f023c0ea151e1, 0x1f023c0eb21343, 0x1f023c0ea5371, 0xde94a3a76f64b7955552f, 0x1f023c172155c, 0x10000000006404ce8157a, 0xae96754be90d9777758b,
0x3218521b3a25aa, 0x37a528e90d9777555e3, 0x1f023c1655e3, 0x8d1e7716b21651, 0x8ef61224aa15663, 0x26a8f486d5992b67d, 0x14b5de65ab482975376b685, 0x2d0a8f48f5992b685,
0x5cecd2c9a4a836a1, 0x5ba6eaad5a536bf6b211e6, 0x2d28f486d5992b1e6, 0x2d28f48f5992b1e6, 0x2d28f48f5995380, 0x26a8f16d5992b5c8, 0x408f582d5992b67d, 0x177b540c1a46a5,
0x80000000000000000001e3c20ea8f5157eb2b6ad, 0x5a151e075992b685, 0x5a51560753792b16c, 0x5a5156075992b16c, 0x5a51e075992b16c, 0x5c77503b5354aa151e6, 0x5a51e075995380, 0x800000000000000000001aba99d51e303eb2b67d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x811e075992b16c, 0x1d2f75ba90242d5c8, 0x811e0759950f8, 0x74083e96a9f3b1e6, 0x14b4006d629c, 0x811e07596b16c, 0x149495d5db6d7a5380, 0x1023c0eb2116c,
0x4d548e53caa15380, 0x4d51e53caa15380, 0xe810d02bba12b5c8, 0x811e53caa15663, 0x15b593a8e968e5bb51be, 0x47751fa1caa1567d, 0x1b593a8e968e5bb51be, 0x4d51fa1caa151be,
0x9aa3c0caa151be, 0x1023c0caa15168, 0x9aa3c0ea151be, 0x6ce11fa036a1511a, 0x6ce11f2a16a15194, 0x155514ef6427755d5296, 0x3677b1fa16a15380, 0x1959d94954e3d1f6e267d,
0x56491fa16a15369, 0x6c71fa16a1511a, 0x9644caf6cc7aa7755d5194, 0x811fa16a15257, 0x1023c0ea151be, 0xb647fb87ba1b3b1e1, 0x1023ca06a51e1, 0x2000005e811e7351cb62254,
0x540aa62edcbba8543280, 0xca82ac8c7abb3aabab2ae2280, 0x412fa1977b90845296, 0x1023c0ea51e1, 0x1023ca08e15254, 0x811d25503995280, 0x1023cae10215380, 0x5291e50de17547c,
0x811d250799547c, 0x811e5503995280, 0x232caaadf986ec2c858167d, 0x800000000000000000001e7e72ab76e19b73555950caccca540685, 0x1000000000000000b5155425a945066ad, 0x3b2dfd9680046e0, 0x200c8b09ca50866e1, 0x4083d289f995685,
0x811f773bfba16ab6e1, 0x811e507995254, 0x3a0414e708147c, 0x20000006b6ba543b4ac952a3685, 0x408fdd03995685, 0x3a04146a3816fe, 0x811e9181995718, 0x811e903995280,
0x74085b864bf95718, 0x408fd0f995723, 0x9aa1aa92c0724, 0x5cb1ffa10215380, 0xb9754242c0725, 0x8000000000000000000007a6bb33b2e9b9555954acc965540731, 0x4042abaaa1a8640d086732, 0x8107a309995739,
0x811e30999573b, 0x11b9860a495a0b73b, 0x100000000000000020dcc9f617e1746, 0x2a5284239959b0bf95749, 0x4000000000000000000003d35d954b87aab2aeeea7ad955fb4731, 0x8107a0b995731, 0x811e0b995254, 0x10291dc0a5731,
0x7408f52a89f76732, 0x8210b089f76739, 0xda861be38174a, 0x1023e407211e6, 0x1023c17211e6, 0xc8211fba065296, 0x14c840e3481751, 0x5aaa0d3782d758,
0x5cb1fba06517b, 0x8211fba065758, 0x2ab2599552fa40725766, 0x4e1b1fba06150f1, 0x20000000000000000005642a51fa58a15369, 0x811fba06150f1, 0x811e91da15369, 0x1023d20615169,
0x6c71fa1e1511a, 0x811fa1e1511a, 0xb963c1615257, 0x1023c16151be, 0x4d51fba065254, 0x811fba065254, 0x75dcc31e951256280, 0x1023d2065147,
0x811fa1e5169, 0x1d2ea86ff97a2280, 0xb963c165257, 0x1023c165280, 0xbc86037aa381369, 0x102161caa513b, 0x1b7a46f1369, 0x102161d25380,
0x1790c04ea3815c8, 0x102072caa5124, 0x102072d2513b, 0x20400525412, 0x229e7e7c60a5d615414, 0x1591d9cd1dba9dc9d6155c8, 0x2b2d3c8a30bdbd65414, 0xb9617a0651fa,
0x100000000000000a77003a822b610, 0x1904217a06155c8, 0x4ec025ba9da552a15685, 0x5649570d13656fe, 0x10217a06150f1, 0x450010e199, 0x1df18406dd7642efb0e171, 0xeb4aa3424a515c8,
0x10217a0650f1, 0x1f1db80ea9bf762171, 0x200000000000001f5a551ba49621fa, 0x32040e302565c, 0x2040e3025685, 0x32040e065171, 0x2040e0651fa, 0xef8c2036114962d1,
0x102161e50f1, 0x20401250f7, 0x8000000000000002e4a1aaaaac8022d1, 0x80000000000000074e947bb8db2559952d1, 0x5e4af8712aa13377, 0x360a853e9771b554aae23c2, 0x376728fdd7054aa153c2, 0x275503bdb25d95414,
0x4a728fdd7054aa153c2, 0x200000000003b4abacaebeeb554aa61b596, 0x2550847eeb82a55995344, 0x4a58fdd7054aa153c2, 0x17257400470e61c, 0x4a58f4b8a5597665c, 0x4a58fdd7054aa565d, 0x4a58fdd714aa565d,
0x129401e1d466b, 0x2908474beabba64aa5336c, 0x4a58fdd2caa5395, 0x12aab436eeb82a559952d1, 0x967754236eeb82a553795344, 0x11e3f75daaa55992b2d1, 0x4e352adeea5db376a53551, 0x11e3f75daaa559952d1,
0x250a7a5d7655995344, 0x23c7eeb8a559952d1, 0xedb8020757b5344, 0x478fdd714aa1523e, 0x219285edd18195976344, 0x3b603eeb895976344, 0x86411e06557962ef, 0x5c48fdd714aa5344,
0xab42c0ea53c2, 0x478fdd2caa5685, 0xa4037489d956f3, 0xc85228ee912a156fe, 0x258fdd714aa5723, 0x15b75905eeb8a55995724, 0x8fdd714aa15724, 0xb5a073a581735,
0x152c8925203743, 0x8fdd714aa5724, 0x258fdd2caa517b, 0x8fdd2caa517b, 0x8000000000000009b02a9f55559db9146e7236c, 0x5d2108fd1b64c2f2136c, 0x4a58fdd7152536c, 0x9d5216f0ef21651,
0x5c36f1e97146f211c0, 0x17123f75db29995275, 0x20d4017e12d1, 0x800000000000000ad6c874baec6f21660, 0x5c48fdd715321275, 0x2a58400522b660, 0x478fdd715321651, 0x1d2800777b665,
0x36fad1e97146e50ec, 0x10000000000000000000002ce03ba5ab77b5723, 0x5c48fdd71521523e, 0x4668f709be8646ee2723, 0x5c48fdd7152523e, 0x478fdd715250c9, 0x5495d0bd7147e136c, 0x26ae8f4bb647e1723,
0x36578fdd7147e1758, 0x448fdd715321275, 0x492ca43bb646f2136c, 0x42bb252a9a16846e575a, 0x8fdd71532136c, 0xa92ba3d2e28c045b, 0x12f540046e5651, 0x178fdd71525758,
0x448fdd715250ec, 0x2f68f7b646e5275, 0x42bb251ee192846ee245b, 0x8fdd715250ec, 0x4178fdd2d251eb, 0x86d1fa11c6f2136c, 0xbbab87a40aee245b, 0x5c3ad1d27d06ee245b,
0x5c48fdd2d2523e, 0x478fdd2d250c9, 0x4908fdd2d25296, 0x42374339aba54ee52f8, 0x178fdd2d2536c, 0x448fdd2d25296, 0x5ed025292ed45b, 0x8fdd2d250ec,
0x2f1e92caa5254, 0x400005548754aaeb2bae6e1359b8136c, 0x363d7b52abaeeb9bae98e64aa536c, 0x5fcb1e9714ab2145b, 0x176b47ba5b25575d52f, 0x5fde138ae164aa1558b, 0x5fcb1e9714aa552f, 0x1bf08436b8ddb25594d637]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x5ef5f421b5e575b25594ab230, 0x2e4847b8ddb25594d230, 0x1754e8543dd908d2990bbb637, 0x5c908f71bb64ab21230, 0x1d38d527d71bb64aa5551, 0x5c48f71bb64ab21230, 0xb8491e90e4aae2551, 0xb9a1f760665c,
0x5c48f4bb64aa5230, 0xb891e9714aa5344, 0x65ad4deaaccd99d2553f0ab344, 0x54abbaa1e5ceec7bb53790ab344, 0x54aba11ee776f9bb53790ab344, 0x10b4ba95b5955147ad52ed12f, 0x150ceeaa96d65564763d975b556ab65d, 0x54aba11ee776f9bb5990ab344,
0xa9201277c1665d, 0x54aba11ee776f9bb594d344, 0x5d6cb1e90e4ab21663, 0x5fcb1e90e4ab2145b, 0x553a152a86e776f9bb57b0d530, 0x5d6fda3de56df2557b0d530, 0x1000000000035d6fda3df6fc23b5791d663, 0x5d6fda3de56df25575d530,
0x2950b0b9d9b3aaa12b663, 0x10000000000d4aba1686e764afdabdfe724, 0xbadfb47bcadbe4aae2530, 0x2b595d0252596d724, 0x133aacae940d5f2596ab735, 0xa55523caebe93a152de758, 0x99e642d0dc6af9bb57b51e4, 0x52ab216da5f6df3b2a53150,
0x5fcb1e90e4aa5150, 0x542aba14be5e56df25594d1e4, 0x4a5d6dacaacc95ed52ed12f, 0x150ceeaa55c2b2f2b6f9bb537d395, 0xbab8f421965e56df255374d395, 0xba94211e90e4aa51e4, 0xba8a11e90e4aa51e4, 0xb9211e90e4aa5395,
0xba851e90e4aa538c, 0xb891e90e4aa5150, 0xb891e92caa5230, 0x320040ea52ef, 0x4000000000000001c1d08f7d0a64ab21138c, 0x8a11e90e4aa545b, 0x211e90e4ab2152f, 0x211e90e4aa552f,
0x8631e92caa5230, 0x11e90e4aa5452, 0x11e92caa5230, 0x200000000000000012a5047beb8729957551, 0x5d4fe11e90e53211c0, 0x2a635d08f79b0e47e11eb, 0xba8a11e90e53211c0, 0x54155d0db2c7a21eb,
0xba8a11e90e5251c0, 0x5cc75d1ee30e47e11e4, 0x92a01d2473a21eb, 0x263ae86d86abafa2551, 0xb9211e90e5251eb, 0x10c61a146e5381, 0xb891e90e525150, 0xa92ba3d21c8c01eb,
0x891e90e525150, 0x891e92d25296, 0x211e90e5252f8, 0x11e90e525275, 0x211e92d25011, 0x11e92d250ec, 0xd8a11fba07211d0, 0x1d3800b62275,
0xd8a11fba0650c9, 0xd9217e52d8612f8, 0x1b1423d20650c9, 0x13c23d20652f8, 0xde9ca2c610ba1395, 0xc9861e925721452, 0x11423d2065194, 0x15294950df7542acfce452,
0x1531d42f655d4aad593e551, 0x5d56c034ba55aa558b, 0xba861e925721452, 0x423d2065202, 0x23d2065147, 0x10ce847e9572feb21452, 0x4a108f70b25594d344, 0x4a000000000000000d40ac800336c,
0x250847bdb25594d1c7, 0x20000000004000001cddce6ae0e5542a03255636c, 0x2002595552d44caaa8581551, 0x800000000100000097535f75771fe7556cc75575fb3ab1c0, 0x80000000010000003502b23ca806c551, 0x5e553b29764aaebbb257ca9fadde9c55b, 0x21a09d9d553942264552f8158b, 0x3628478b92aceed55b,
0x6c508f1725594d1c7, 0x9411e42fa4cddacede344, 0x4a108e970b25593e0c0, 0xd8a11e2e4ab211c7, 0x2a14062d81344, 0x1b1423c0caa51c0, 0x13c23c0cab211c7, 0x153ac85423e47bbb5d343,
0x155908f2bafa7abd3f574e36c, 0x1000000000000000062ac83d002414, 0x13c23c0caa52ca, 0x847e9f25594d343, 0xd8615492914a736c, 0x8a11fa1cab21371, 0x8a11ee34ab210c0, 0x1000000000d996a845aabe8325594d395,
0x65a11e065594d395, 0x800000000000000f50ceaca8f210353f77339c414, 0x8a11e0655990d414, 0x152c8551bf4ff5f6452, 0x8a11e065594d395, 0x200000000240058000ccaef547f893f5932ac45b, 0x11423c0cab2145b, 0x108fd0e5594d343,
0x290c1cfeea952a547b, 0x3e11e065594d254, 0x2a7ab0aa4928aa5594d47b, 0x3b32af5955950f376a10d12f, 0x755e65f6655eb2ab206fe29c0f2, 0x5e15160655990d0f2, 0x215160655990d12f, 0x2eaaf2a43fd01f6168,
0x21516065594d168, 0x211e065594d254, 0x10a8bd0e55995123, 0x2f0a8b71a559950c0, 0x2b2af5955916aafe3c17b, 0x5e151606559950c0, 0x2151606559950c0, 0x42a2c0cab210c0,
0x423c0cab210f2, 0xaa84554877252e20f8, 0x1142a2c0caa0d0f8, 0x42a90c0caa0d123, 0x42a2c0caa0d0f8, 0x42a90c0caa5123, 0x42a2c0caa50c0, 0xaa8a13587724aae20f8,
0x11423c0caa50f8, 0x42d0c0caa512f, 0x423c0caa512f, 0x1d97a4c0168, 0x1b1423c0d32117b, 0x152421611c6f21199, 0xaa8554817731c6f211c7, 0x7ce1516771d321254,
0x4d5d1f215c6b343, 0x1142d0c0d3211c7, 0x5495d1e35c6b254, 0xaa9e9ca06c0352d36c, 0x800000000000000000003272b281b686aa9552ab36c, 0x11423c0d32136c, 0xc871e0637957371, 0x190e3c0c6f21250,
0xa9abb9c21b40be1371, 0xb8e1687e04ef21371, 0x423c0d3210f2, 0xba8a11fa11d2523e, 0x2bee108fff1d2523f, 0x196aa4397f0d426e5371, 0x115640037b38c, 0x1b1423c0d251c0,
0x152421610d46e5199, 0x151423c0d2523e, 0x11423c0d2523f, 0xb9211ef15252d0, 0xaac842c2381371, 0xb9211e35d251e5, 0x172423c0d251c0, 0x12423c0d25199,
0x423c0d2512f, 0x23c0d25167, 0xd94c6be17ab1c0, 0x10caaa001f44e1e5, 0x10ba90e800061423e, 0xf87e77554ea0a8004250, 0x3ea7f2b2b2aae15056e656ecd42e864214296, 0x55d5d5efcd6e76ecd76564bbaaaa10ee1e5,
0x3a50847eb45f93e296, 0x6c508fd01f96b1c0, 0x54a01aaaaa8061e5, 0xa801d4b7546d0004296, 0x4ec508fd0f971ab296, 0x6c508fd0f971ab296, 0x6c508fd0f94ab0e2, 0x22ab92b332bd95ff3b93e1d3,
0x4ddd556eab5bd90e952aa37e21f, 0xe99d656555ca28002140ed, 0x6c508fd0f96b0e2, 0x40ea9527aa500060ed, 0xd8a11e0b96b1c0, 0x9bbabec9954aca4b326c1d3, 0x3655509a932b325343ae121f, 0xd8a11fa1f210e2,
0x6400a01aaaaa806166, 0xf8598b35940e73d1831d0, 0x20754a93d5783d0020ed, 0x13775f09aaeb2f334349c0ed, 0x3ab2a5909abddc7555509d4ded2fc1d0, 0x804eaca95546a2a80041d3, 0x366187ac7df949c0ed, 0x1b1423c17210c9,
0xaab741ca954042c0e2, 0xeb560000354060ed, 0x7e57de4fcd556e6aaaa8575d4df6ab660c0ed, 0x10cafbaa84d556ee3aaaa84ea6fb5f36ac139, 0xc98c21eb1d72117b, 0x3a0a854355092d51cffb184, 0x652a11e12396b184, 0x64c3a055a829596b188,
0x65a11e0b96b184, 0xaa9bd8c555506ead5bf595c1c0, 0x10a55755ea90dbd5c1c7, 0xcb423c17211c0, 0x5490f38ad3f2b1d0, 0xc9840153a829596b188, 0x43e6ba30f21538f2395c0ed, 0x64d5e1eb1e47210e2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x1557b37d50eabaa1714ec2150ed, 0x555b2a0f4aad904139, 0x11423c17210c9, 0x2b1d6e20e2, 0x2900d6ad54accbfb0ed, 0x5e3c162b139, 0x12a43950a9adfd5517b, 0x2f1e1be15184,
0x129a155f285d4d5d9555188, 0x940095d91c200194, 0x15738bb0a9c7b5dd51c1d3, 0x5e3c1615184, 0x520d557c33751dffacbcec1e6, 0x94d955555b2d46b59dd3221f, 0x5e3c1651e6, 0x9e3c162b139,
0x17358755eb33207d5c1e3, 0x9e3c16151e3, 0x9e3c165196, 0x2594161517b, 0x2ae71761538f61d55163, 0x1d29cee102184, 0x23c16150ed, 0x23c165163,
0x6d6a7a95cfa1188, 0x200000000000002d47eaa342154ba51c7, 0x194a86ec34aad593e1c0, 0x8c72e871eb211c7, 0x118e5031eb21117, 0x8e5031eb211c7, 0x158c04ba11d3, 0xaa420ac671fa121f,
0xa4a134277e82123e, 0xb870b4272cab2123e, 0xb9e5031eb211c7, 0x150a5031eb2120e, 0x10a5031eb21207, 0x839a72cab2121f, 0x10000000000000009125031eb21117, 0x4e5e49a724ea520e,
0x25031eb21207, 0x2071eb2123e, 0xd9e0a32d2a0b250, 0x11250232caa5250, 0x1125032caa521f, 0x25032caa5124, 0x6fece5031ea5230, 0xdf825031ea5230,
0x32eea59d92e555457b282250, 0x5d7439d46724eaa0b117, 0x54285742139272ceb250, 0xd9e5031ea5117, 0x15374818c0b6228a, 0xac9a55abf552d574e24b, 0x21774f655abf552d574e263, 0x4e72b4e11ea5202,
0x14825031ea500f, 0x1125031ea500f, 0x25031ea5202, 0xb829e71eae2207, 0x2071ea51fa, 0x25034aa5124, 0x4350ab7f402759d3207, 0x376ab320ac691ceb2120e,
0x75e6e41a950d62b21f, 0x1f75295251d60323e, 0x4000000000000000df7535579577412e7d3ac24b, 0x2eab24ea348e759d324b, 0x5e6e664090e85250, 0xdaca5580eb2120e, 0xa9213f596ad5bf537d324b, 0xab9e5580eb2124b,
0x15f4b5631e759953207, 0xd9e5580eb211c5, 0x2aeb509405ff59d31d3, 0x2000000000000000000000005aacc0b50d653207, 0xabaca500159d31d3, 0x1b904fc26c6a635509fab263, 0x55de12803f59b41df, 0x542dd9820f5992b263,
0xabaca5007eb21275, 0x2b3016a08328a, 0x157594a002b21275, 0x6d652803f59d31d3, 0xdfe94a002b211d3, 0x1b594a002b211d3, 0x1573ca002b211c7, 0x1b3ca002b211c5,
0x1573ca002a5010, 0x9caca705156e20ee, 0x1b3ca002a50ee, 0x2000000000000000fa9f1ab552a31b117, 0xa9b80ac691cea5117, 0x21565aa34225ceb211c0, 0x2a14a002a2b1c5, 0x85a0bbf4c1c7,
0x2a14a002a5010, 0x8000000000000000557d505a2b117, 0x224a002a50ee, 0x400000084a002a5117, 0x80000155d2d3d4171d651bf, 0x10a5580ea51bf, 0x3614a002a5142, 0x214a002a5142,
0x4a002a50ee, 0x829e91ce7117, 0x400aa5124, 0x2294a060651bf, 0x224a0606500f, 0x4a0a025171, 0x4a00a500f, 0x40125171,
0x1d27c261bf, 0x209416a1811c0, 0x36b55d1e91e71c5, 0xe94304209f71d0, 0x6d6aba3d2061d3, 0x327e15d3c2b514a71df, 0x53255167954271e0, 0x37faaba7840ca71df,
0x2ab263559552c2f14a550b197, 0x4000003aa1aa85dfd5b2fe1931e4, 0x400005257543550bbfab64a193123, 0x32075551e4, 0x15d2aaea961df514a1553123, 0x2ab25559552c2b514a553123, 0x1755ff55d52c2b514a93123, 0xa811e1a64a17197,
0x155694342811eb, 0x155ff55d52c2b514a931f6, 0x2000003aab5565547599950b7b741fa, 0x1556aacaa8ea17b64a1741fa, 0x2aad559551d42b514a1740f5, 0x1755ff55d52c2b514a70f5, 0x155ff55d52c2b514a70f5, 0x155ff55d3c2b514a70f5,
0x155ff55d3c2b24a70f5, 0x64d6aba7840ca70f5, 0x125401726123, 0xa842a11eab0542a1551f6, 0x1064007d61fa, 0x153f37955d1eb514a71f6, 0xa8251ed1c2a7202, 0x2aa054dfdf5142a7206,
0x554d6aba3c0ca7206, 0x55d6aba3c0ca71df, 0x6d6aba3c0ca71c5, 0xaa84ba7856a284c01f6, 0x155ff55d548c2f146355207, 0xa810b18c6d9720e, 0x8000001c23cea908121f, 0x2aad55d52c2b5146371f6,
0x175ce80084c20207, 0x2aad55d3c2b5146371f6, 0x2aad55d1eb5146371ed, 0x55d6aba3de2811ed, 0x2aad55d1ed1c6371f6, 0xc8422f7cdc15d77952b230, 0x86667545acc75dd952b230, 0x1d08fdf31c7624b,
0x866557545acc75dd94b230, 0xabad574781811ed, 0xdad574781811c5, 0x1553f3f50961df5052661f6, 0x2abfebaaa1c85dfc79bbb7230, 0x46869770aeb2e6263, 0x3214ab72779750ee41272, 0xcaa8ed42af595d7346e6ef200c,
0x2aa61b55d52c3a01b71f6, 0x2aa61b55d52c20db71f6, 0x8546f806157263, 0x557fd42a1c85dfc79bbb7230, 0x54c03ff7275, 0xaa9655754b0ef8edb7169, 0x5cf2c20336e6230, 0x2aa6b55d52c20db7169,
0xaa8ed56554b0e8cfb99700c, 0x554c36abaa58407700c, 0xa9655754b0e8c1f75993c1f6, 0x155573a854395df1b253c272, 0xaab65406ad0952296, 0x554d6abaa58407700c, 0x10d569f71f6, 0x15530faea9beb1c7729d,
0x4dfd0a9f72a3, 0x85468c1e1572a5, 0x2aa6b55d5056125b70ef, 0x2aa6b55d516125b70ef, 0x2500686740016922ca, 0x4d435ff53954a81d9975909c6e3722d0, 0x10050aaaaa9f5a6aca802922ef, 0x29501a4a543680042f3,
0xaa9cabcaaea9af2b67142c2d0, 0x2aa6b55d51612f72d0, 0x15552caaca8733b26864522ef, 0x8b515407229c52f8, 0x19552aa9d5552a4aaca81424304, 0x2aa6b55d5160db70ef, 0xa850f567f4d597f7169, 0x2be3e84dd167421304,
0xaa98e55426fac775f79719b, 0x80166765542eaabf2e6aca80630e, 0x554d6abaa2c0770ef, 0x5421fab8696d19b, 0xaab64a9b579cf7f729d, 0x541905565453bb0b329d, 0x554d6aba3c0770ef, 0x9210d555564242c2d0,
0x10808ee76e1b296991aa952c161, 0x200cba09439005202ef, 0x13b530abaaca86e6a1595507655202ef, 0x4b600194002c12c2f3, 0x100f3a05cac8062da, 0x33a1409094002c212c2f3, 0xfea564795559095dd561cd, 0x2aa6b55d52c3a2c700c,
0x152403cba01cd, 0x554d6aba78740400c, 0x1772a4a77e8b3a4d1d5, 0x2a2a8015602ef, 0x1535a4b0fe8ee76e62f8, 0xaa9ad574f080200c, 0xaab64254fefa93aba6030e, 0x1556c8dfdf50aa7a0315]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x1000000000000016a0c85fea836eaa66319, 0xaa9ad574780200c, 0x1f79d5161d1893f550ef, 0x9644aa9801f7315, 0x24855eb33213e3c2d0, 0x80000000000000b6ca855fa190cb76a1550ed, 0xa920d5555655406328, 0xaab65421e954504331,
0x80000000000000b50ccaae8ffd50642170ed, 0x80000000000000b5b79955d1eb5052170c9, 0x259033361e736e60ed, 0x37732a13c202e76950ef, 0xabad574780200c, 0xdad57478020c9, 0x2a0cea82bd0efe170ef, 0x2a09beaca57a1ca171c5,
0x2aad37d52c206fe171d3, 0xa850b1deca5912e7, 0x2aad9d0e5420c3ee1591197, 0x2aad9d516077613b1319, 0x555a6faa5840ca17197, 0x555a6fa7840ca17197, 0x57542590e06fe71c5, 0xe9d2d3f71d3,
0x1000015419d0e543a384a15551319, 0xaeaccce9e1061f77bd1319, 0x55d73a7840ca17197, 0x1575ce8b61d0fee552e7, 0x1575ce8b61d0fee72e7, 0x554d73a2d840ca7202, 0x1d0a46e4852e7, 0x10000000000000002d3250e5664b9dfbf79117b,
0x554d73a7840ca70f5, 0x55d73a7840ca717b, 0x45d157a3846359111a, 0x200000000000000000000004c815e877d5f3b11c5, 0x555a6fa2d840c63711a, 0x175ce8008c201c5, 0xaaaaac802166, 0x8256aa742c811e5,
0x54ed4e556cde543595dd2956ce640207, 0x20012aaa584d5555000259, 0x4a0206854b080062e7, 0x807de9554f32a1355554d684319, 0x81fbaaaabd0c81590002e6, 0x40004fde55765c75555dd2a552a6319, 0xb433aabaf337761c9416b81333, 0x2a72be6fa1acaeeae4b7275207,
0x15d4cce86aaabba9b2812e6, 0x54e57cdf43595d950f72751e5, 0x800000000000000039baa964a49e7fde72aa751fe, 0xaaff98c3775d15f6aa35510f, 0x2aa6b9d3c207eb51be, 0x554d73a7840c951be, 0x2aad37dd3ac840c6561e5, 0xaa9ae74f0818111a,
0xabae74f081811be, 0x5419d14d3a1ca170ef, 0x2aad9d177c0ca170ef, 0x554d73a29a40ca71e1, 0x554d73a2ac0ca70ef, 0x14b800661e1, 0x104aa92aca1811e5, 0x554d73a3c0ca70ef,
0xae967453bfdb34570f5, 0xaac96745df39ad970f5, 0x5dcb3aa1dfeadad94b1fe, 0xaa9ae74781810f5, 0x5412a9bfa1ca1711a, 0x7542552a94e9d3811e5, 0x248000000000000003c5928001201, 0x55d73a3c0ca1711a,
0x55d73a3c0ca70ef, 0x2000000000000001564205606e1f717b, 0x1775999d537f438c0197, 0xabae74781810f5, 0x1d2ca52b5a893f717b, 0x2aaaa592fb52ad904197, 0x55d73a2ac077143, 0x5492acefa152617b,
0x2ba593f42029f7197, 0x5654b250e4132ba0c1cc, 0x55d73a3a9470171cc, 0xaaaa64b690545041df, 0x55d73a3a470171cc, 0x1796432cc80061df, 0xa5aaaaabb279d0adeeaa41e61e5, 0x55d73a3a40771cc,
0x55d73a3c077197, 0x117a90c3a11ed, 0x1954c941c505201fe, 0xabae7453908021e5, 0xabae745b08021be, 0x200000000000002d41903d6bdd21e5, 0xabae7455802143, 0x574b27ac8405261be,
0x2aad90e83eb50527a01e5, 0x843ab2e10e85d5000201, 0x56ddef42cacca84d95dd52c201, 0x100873040654b20294c202, 0xbabbdd98c37799509b2a94c0d8, 0x3aa537286e6a10aa4ba94c161, 0xabae74780200c, 0xdae7478020d8,
0x269d0753f7143, 0x556543f5d05161, 0x5455d157a1ca170f8, 0x1750e5900717b, 0x55d2714d3e142a171a5, 0xa8aba0e12c76150, 0xab87a2ac0ca170f8, 0x92ba072dc61a5,
0x200000000000000000000f605618217f4b1be, 0xa8aba0a832c571df, 0x95647f71d231e5, 0xab87a29a40c57201, 0xab87a2ac0c57202, 0x55c3d1d292ca1717d, 0x40fc33b06432632d206, 0x55c3d1e92c57206,
0x545086a9d0ebaa170c0, 0x2ae9386a9592baa170c0, 0xab87a3a40ca170c0, 0x3211c20042117d, 0xa923ea4126207, 0x99c12e6253, 0xab87a3a40c57259, 0x80000000000000002a48458b97f3f36278,
0xab87a3c0ca170c0, 0x55d270ee9d6484c00f8, 0xab87ad0c0d41711a, 0xab87a3c0d41711a, 0xab87a3c0c5711a, 0x2ae7a564f7d6841206, 0x8000002ae7b6567531ca7259, 0x1570f45348181201,
0x1570f4558181201, 0x2ae9753d532324fa0202, 0xab87a3c0ca7087, 0x1570f478181087, 0x2ae9b0269156553f70c0, 0x15349eaaa7bdac5570ef, 0x49503ddaa83e6730f8, 0xaba5d40ad76bbf3f3c201,
0x1000000000000016ae97502b5a8293f70c0, 0x9210d6432266c1201, 0x1b0f43548082201, 0xab87a3c0770c0, 0xb5de555007202, 0x1000000000000016ae97502b5a8327e6617b, 0x1570f4780217b, 0x2a59d5956aa8254a17201,
0x2a53dbd57a8640c5c206, 0x2a484210e5841259, 0x2000000000380acb7421bb84241617f, 0x554a6ef7a1e40c53c17f, 0x1b0f478082199, 0x1b0f4780217f, 0x5d73a2ac0c57199, 0x5deba3f4381201,
0x5d73aa2d2581206, 0x3720ace923f146d259, 0x5d73a3c0c571b8, 0xb87a3c0c5711a, 0x573a3c0c570d8, 0x9ebd740e58113b, 0x1d2403c2620d, 0x14a5b2b5932d7278,
0x2712aa5ea80629d, 0x87a3c0c5713b, 0x2ee1815ad41dff72c3, 0xbac975475dd1e69f72d0, 0x1595696542f6fae934342e6, 0x1590a9f72f3, 0x5655baab2a17b7d1e76d74280, 0x5655aaaaaa1e286442e6,
0x5d73a3a40771cc, 0x55d7ceaa0d504192d280, 0x32a037bdd0a737972e6, 0x5d73a3c077197, 0xb87a3c077280, 0x87a3c0772c3, 0xbae75458181206, 0xbae74781810f5,
0x170f478181087, 0x10f4781811c5, 0x54599162ae43a1201, 0x55d7ff5475dd5a832ba66206, 0xbae7474802201, 0x2a2ca542055d7296d206, 0x470192b215995c8575ddb423a, 0xbae74780200c,
0x170f47802197, 0x10f4780217f, 0x10b923fd23a, 0x833a29a40ca7258, 0x833a3a40ca7259, 0x17deb554cd52c25729d, 0x10fdcab554cd52cf2011, 0x3360e6958953f7143,
0x93a29a40ca7011, 0x47b7ad0f65084123f, 0x93a3a40ca7231, 0x106654534818129d, 0x80000000000000000000e0ceb656f14637199, 0x419776cade28c02c3, 0x833a29a4304572f3, 0x833ad9348181258,
0x10000000000000000521a5e5a77972f3, 0x8000000000000012095aea197bbc6372fd, 0x1000000000000002412b5d5297146372f3, 0x8000000000000001064176ad65a35f730e, 0x20ccab6d2f145729d, 0x20ceb6d29714572fd, 0x20cac8f5bec63730e, 0x20ceb6d2f14571cc,
0x100000000000d06747818c2029d, 0x1000000000000000299905d43218235f7315, 0x19956baa4304637315, 0x1052baaeca6d2b5f7319, 0x419d6d8652581319, 0x419d6da525812fd, 0x5297f732b, 0x8000000000000000000120ce8f5bec637333]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0x833adb0c818133a, 0x833adb481812fd, 0x10674748181315, 0x1000000000000000000007b24378aa3794b33e, 0x327bd6aa981550c63734c, 0x3ba0ced34f, 0x49d6c9a40c5734c, 0x93ad9348181011,
0x5d401723b1e5, 0x800000000000000000003d94aed78a17794b33e, 0x37a072dc3b350, 0x8000000a0d66f95d7f735e, 0x800000000000000000003dee8368efa37361, 0x327bd949233866c0364, 0x49d0d52951e45364, 0x196a8b6a19fd2b521365,
0x49d6da40c5733e, 0x93adb48181011, 0x1274748181011, 0x833a3c0ca7207, 0x20ceb656f1457199, 0x804000000000000001aea64a1caaa5200258, 0x833ad5cbdb3e7723b, 0x10675ab94b8be77258,
0x400000000000000000002649773a5c57b7794b259, 0x20cea8a74bb52637147, 0x20ceb5729714570ec, 0x20ceb572f14570ec, 0x1758ca51147, 0x32afb24eb7d8123b, 0x419d686f14570ec, 0x6fd7ea005199,
0x40000000000000000015aa71865235f71cc, 0x833ad0c0c570ec, 0x10675a181811b8, 0x10674781810f5, 0x93a3c0ca7150, 0x1708f38021cc, 0x93a3de281087, 0x3be1f36231,
0xbef5d6a1fe6646371df, 0x6f4373b5f2fa3723f, 0x42949c7bba4d258, 0x80000034a3b5572ba52ab258, 0x814dde4e1fc21259, 0x49d0da2e45723f, 0x6d401e3b29d, 0x93a1b40c5723f,
0x93a3c0c571be, 0x127478181011, 0x6412875a8373f74087, 0x32a54955d75656a6021df, 0x653216029f4b23f, 0xcdfc92ebab2b531262c3, 0x336708424d566e96d30e, 0x653216029f7087,
0xca642c0432630e, 0xca640ac0526315, 0xca642c0523b23f, 0x19083f26421319, 0xca642c0526087, 0xacd9e495ad43aa5535b7143, 0x159931ac81ad476a93f7143, 0x12747802087,
0x19d1ef14a7143, 0x19d686f17c223f, 0x19d1ef17c22c3, 0x2000000000000000026978a7794b30e, 0x800000000000000f69924378a135f7315, 0x19d6cade281333, 0x33ad0de281315, 0x33a3de281333,
0x10a40613e6633a, 0x4321535dbea02a6633e, 0x3a3c0d4274344, 0x33ad0c0ca734c, 0x36912b0bff7350, 0x3b3a2ac0c254b364, 0x33a2ac0c637364, 0x23565a1bc78181365,
0x3a000956401e90036a, 0x26aacaaeaaebaa4aaed73baa542bfed436c, 0x19515d4357570ebcadbb556abe74b322, 0xbdc32a8006a02345, 0x82ad950adbaa85afb6ed52f81136c, 0x1d9d68607e7736f, 0xceb6d2087e7720c, 0x15b0dea10052fd,
0x13a5543aae8140322, 0x8000000000000007536abaae86ee12e97cc2f10ca, 0x9b6d5743775d2e97cc2f10ca, 0x9b6d57437b592e866f6f10ca, 0x19d686087e770ca, 0x7e405af2b0ee30d2, 0x19d68607e770d3, 0x1d9d686072d720c,
0x19d6860872d720c, 0x33ad0c10c570ca, 0x33ad0c0c570ca, 0x5733a0bb6810d3, 0x92505a87aa6b0d8, 0x54ed754840b0ec, 0x852aa0d2d72642120c, 0x675a181810ca,
0x674781810d3, 0x10b541a7f4ad97f70ec, 0x20747fe94b2d4b1b8, 0x52097f720c, 0x81d1ed1c63723f, 0x40e8f6a872d7258, 0x40e8f68f2d7258, 0x81d1ed1c57294,
0x81d1e0736371b8, 0x81d1e072d71b8, 0x800000000000000000003d85bc55f5f71be, 0x103a3c0c5713b, 0x20000038000034259086d6abb75411b8, 0x103a3daa18c01b8, 0x81d1ed1e6c01be, 0x81d1ed50ca7150,
0x81d1ed1e45258, 0x103a3da38c01be, 0x103a3da381150, 0x47383d7cb43a323f, 0x20747818c013b, 0x207478181254, 0x74781811a5, 0xda642c05261c5,
0x1096542ff5c361d35b70ec, 0x15dbd02ad5bab2a6a4258, 0x400000000000003aececa85ad4c36aefa660ec, 0x100000002d541908001294, 0x3a3c2c50ec, 0x747802258, 0x2000000000000001e7fb2aa10f5756638c0294, 0x19535b59775087abaad35540343,
0x135b59775087abaad0fd400f2, 0x1041d0a8016102343, 0x2a6b7750872abad50fd400d7, 0xdcb5556d6cc36724eaa8581344, 0x4e0059c0aa6345, 0x800000000000f010080000134c, 0x43baa11ed50e5d400d7, 0x1000000000000000f0a855425a856638c00f2,
0x1000000000000000f3fbb55b70f575aa198400f2, 0x86ac83f7b21553f46c9210540181, 0x4000000000000000000000000000ab20fdeaaaaccc86f1e5950cd81256, 0x2000000000000000000000000000995d265657657cad71e56cd8120b, 0x2a699750872abad50fd400ca, 0x852a11ed50e5d400ca, 0x852a11ed1e5d400ca, 0x852a10dad1e6c00d2,
0x80000000000f95354dadba565d4aaa6e8200cc, 0x8a001d50403c2040d7, 0x852a11ed1e6c00ca, 0x1d54a942007410cc, 0x174a4904e60d7, 0x2000000000000000f70ed7042e60f0, 0x10a5423da38c00ca, 0x1042072112370d8,
0x9ad420691c6370d8, 0x125423da38c00d8, 0x43e9025210f0, 0xeb8006f10f2, 0x178129570f6, 0x85a11ed1fd40181, 0x9a11ed1fd40192, 0x4c2a7350aa6193,
0x134278552a18c020b, 0x1398dff0f6c0233, 0xbd4a4ab238, 0x10b423d52a18c020b, 0x10b423daa18c01b8, 0x40000000000000001618217f720b, 0xb84786084c0233, 0xafe4341284c0244,
0x13423da38c01b8, 0x114009f724b, 0x8d3c2d1fd40256, 0x8d1ed1fd40256, 0x258c16a184c0273, 0x674a51ea3d04254b294, 0x42a528f3bbab426b2a4, 0x11a3da38c01be,
0x10a5423c10fd40273, 0x125423c10fd402a4, 0x10a5423c0fd400ca, 0xa9ad421ad48c0273, 0x9ad4206b507d40273, 0x125423c0fd40273, 0x576ddba70a9d4592aaeeb2da, 0x10b423c0fd400ca,
0xbf823d76d4592ceeb11a, 0x13423c0fd4011a, 0x55a5035986d2eb139, 0xab4a07cd81139, 0x2ad281ac592ceeb035, 0x11a3c0fd40035, 0x2e5f01bcdbf5711a, 0x641f71fe166c00f5,
0x92a11ea3c63711a, 0x125423d5a18c0181, 0x77420355a932ee0b192, 0x92a11ea3e6c021f, 0xb8ef63c3057c00ca, 0x125423d478c00ca, 0x24a847818c00cc, 0x80000000000000000003c928ff0b36370d7,
0x9251fe0566c00d7, 0x124a3d5a18c0181, 0x4928f51f363711a, 0x9251ea3e6c00f5, 0x124a3d478c00ca, 0x9251e3d66c00d7, 0x124a3c7a8c00d7, 0x24947818c00ca,
0x2344b818c00d7, 0x200000000000000000006ac0af05426a60f5, 0x2347818c00d7, 0x24a847b543b5f970f5, 0x49508f6a876be30f5, 0x11dc01e59111a, 0x92a11ed50ed420f5, 0x24947b55ebe7b13b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x4d0b779f283192, 0x92a11ea950fc20f5, 0x9251ea950fc213b, 0x2194ba66192, 0x805789379721f, 0x5c17b0d274ae351233, 0x5c3508ff082be7723b, 0xb86a11ea3fc20f5,
0x2ad28693b3ad1233, 0x9251ea3fc223b, 0x17b4a847ff8f32570d2, 0x2e1a847fe98cb32570d2, 0xbbb40613e6623f, 0xb86a11ffa6328410d2, 0x9251ffa6a18410d2, 0x2e1ab84f8d953f70d8,
0x17b90a87f8d9535b7244, 0x1776a87fea8a153f70d8, 0xb86a11ffaa28410d8, 0x2e0dd8795a9873a17207, 0x125423ff5deb3257244, 0x9db40613e6624e, 0x49508ffd77a8410cc, 0x1778006e6244,
0x124a3d5a1810cc, 0x24947860810d2, 0x200000e49478181181, 0x249478181181, 0xb9b63da38111b8, 0x2a7f6e8e1fa1207, 0xbafdba38f2b73f724e, 0x213bc83aa54b3b3f7273,
0xbbade41d6fd4eb73f7273, 0x2e7c8f557c97c2294, 0xb871ea950fc21b8, 0x8d1ea950fc213b, 0x5c17709f099e46fa1120a, 0xbbade41ff5432b73f721f, 0x5c38f56f97c221f, 0xb871ead0fc21b8,
0x20000000473a9674a721f, 0x2aa14782181011, 0x4630aa8790bcc76ba424e, 0x4630aa8f0f9f97c2256, 0x8d1ead0fc213b, 0xb9b63c722a8411b8, 0xb871ed57a841150, 0x5cdb1ffaa10a8410d8,
0xb871ffaa10a8410d8, 0x170e3c17a8410d8, 0x11a3d5a1810d8, 0x23478608112f, 0x2347818112f, 0x21c78181150, 0x11ead0fc21b8, 0xab4a1a30c6f11be,
0x22bdf8decb50520021f, 0x178c2aaf595d951bbc5724e, 0x45292e174bbfd4010f, 0x4a3c10fd4010f, 0x4a3c10fc21be, 0x152ac8409481223, 0x954dc003f991233, 0x1993949124e,
0x7433a01d24991254, 0x11fe30fc2254, 0x23c10fc21b8, 0x251fe17c2233, 0x251e797d4021f, 0x4a3c0fd40035, 0x4a3c0fc2035, 0x23c0fc220e,
0x4a3fc618c021f, 0x6d4aa0770c85b2154b254, 0x251eee3095a0b254, 0x9478218c010f, 0x128f7908b3a7233, 0x4a3fc61811eb, 0x253c2ee3094a7143, 0x95a35d748b2d71e0,
0x95a35d771fb86451e0, 0x9478218110f, 0x478218104b, 0x47818c00d7, 0x47818110f, 0xa8e7d425a855a5080143, 0x5d3651eb63f0c2167, 0x21014045d1e0,
0x57251ea1df0c21eb, 0x8651eb63f0c21eb, 0x200000000000e0959006a420b, 0x57250e4a069752621f, 0x5600423ea8fd00223, 0x21767667f65423ea8fd00223, 0x8651fe3f0c2233, 0x7e64e7373bb2de557469382254,
0x80aca9572a9784e0dd6256, 0x29b296a15b1ec85c5143, 0x12fababcae542aa9144c254, 0x542375b70dcd42aa9144c180, 0xa6ca3d6c60420f5, 0x12bcddcaf42add04143, 0x100000000000000e999d0bb0987ed167, 0x10ca3d6c60420f5,
0x10ca3fc60420f5, 0x2194782042143, 0x33a0b5465b7750bba83180, 0x14bc7820421c5, 0x4eae73c2b60b4531eb, 0x4eae71eb60b4530ec, 0x17777f77769c2a753f184611180, 0x17777977d69c2a753f184611180,
0x871eadf0c20ec, 0x5d6ee1e0fc326180, 0x21c7820420ec, 0x824aa84de76503180, 0x2d9529e1f30f86d41eb, 0x277d0a8ff30f86f320a, 0x4ee7651fe3f0c21eb, 0x664aaa2e9a06e62c20a,
0x2bf29e15d0f87e3223, 0x279b28f56f87e3233, 0x155554c840d64102254, 0x65c2a680c102256, 0x3eb2aff723855bef57fc1aa, 0x4f3653c2adf0c2200, 0x566d471e115ba4273, 0x4f3651eadf0c2200,
0x66dd4eca5943542233, 0x214a8a7963d57ed278, 0x7d655fee470ab7deab531aa, 0x55556eaf65a8556421500294, 0x5f651eadf0c21aa, 0x15a677664f2000424233, 0x40f05543337aaa900002a4, 0x9dceca3d5a042233,
0x46be559aeca732a4, 0x15995b7531a9beaa13a40e8, 0x856dd4a3d5a0422c3, 0x85e6ca3d5a0422c3, 0x9e6ca3d5a042200, 0x6664251eadd0351233, 0xbeca3d5a0421aa, 0xaca9554a1c80ba0c16c,
0x665764a3d6c0c216c, 0x664aaa2ca86d04326189, 0x10a4a3d5a04216c, 0x2a354106ac80f4c189, 0x46aaa964f2a597ac80f4c233, 0x815dc2e82f51d4aaa5b04dd94c1f9, 0x1f7d9539085568fc326278, 0x2b295528ae5504dd94c2c3,
0x1294a7855a0421f9, 0xe85d9d1caabee3bb0012c3, 0x1555bb93ca85556ddf55d5c6a13262c3, 0xd8036cfe832e0bb262da, 0x1294a3d5a042278, 0x756d5523c1026c295, 0x56d5523c103e3295, 0x15f94fb75681f97223,
0x11aa9c235534a32c3, 0x57e512ead03e3223, 0x29549f33e1dca32da, 0xaca9554a0609ad42e3, 0x8006168c21d022f3, 0x45528f568bbe31a7, 0x83d2742d450430e, 0x41ee955f250000315,
0x9c6591c2a1d03e3331, 0x9c653c2a1d03e32da, 0x29548eab33f20d12e3, 0x2954a9732abf603104b, 0x9c653c2ad03e304b, 0x9c651ead03e31a7, 0x400000000000007ddaa855fbbb083ba673295, 0x2015f2acd765db32da,
0x2a3677ecaa1426a33331, 0xaadb6c15b755dd03a41ae, 0xaaaaa643e095406333, 0x1f55b6c8f6ea1d03a4189, 0x41354651aa99f29511a4, 0xfaaaa458ec573b71acd1ae, 0x54a068d528ea50000331, 0x9c6591edd5a042189,
0x9c653edd5a042189, 0x476aaad48127a7321f, 0x157f5554a946168bae6a41ae, 0x138ca7855a042189, 0x6c94a403e61ae, 0x337f2d4864a3032731f9, 0x66fe42864a303273295, 0x1957b5556a46a71be7321f,
0x32afeaad484d63032731f9, 0x138ca3d5a042189, 0x20006f36e6551875d083ab26200, 0x124b205d5a04221f, 0x209aabe5682a5db511a4, 0x124a25d5a0421a4, 0x124a3d5a042223, 0x1b70765a2827656d249,
0x3b6e6aa9c73aa0982256, 0x4902e037e6294, 0x5426aa9df52182295, 0x676ecb205dc2c2249, 0x1959d502abeafa24d2b12a4, 0x674a53eddc2c2295, 0x55555aa12d53216442a4, 0x2f752c8f6fe303e32da,
0x200000000000001f5ba1ec02ed2e3, 0x19b95b2a976ee6e30f320a, 0x5eea591edfc604220a, 0x5e450e3bb982272, 0xbdd4b23db820421aa, 0xc842a1ee9302fa11c5, 0x1952a83aaabf7b20c32e32a4, 0xaaabfab54abf7b20c32a42da,
0x566d473d0215ba418b, 0x92591edfc60420f5, 0x2d94ecafdeb8febb2e318b, 0x400000000000005ab64aa55fbd4947b261c5, 0x159b5b950992a1d25ba420a, 0x124b23db820420f5, 0x124a7db8204218b, 0x2529640b820421aa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x249640b820421c5, 0x24944b8204218b, 0xd865a55f555979bcc21cd1a4, 0x32a154954eb21b530e71df, 0xcbb942b2a0c174220a, 0x252955541820421aa, 0x25296541820421df, 0x401aa9555ac840ec8061df,
0x66ce5551e65c1d4220a, 0x642aa9f2ee0be321f, 0x66d66d664b5997750dfa4249, 0x249554708204214a, 0x2a374e79595309b11aa, 0x2496470820421aa, 0x2495543820421eb, 0xb565506d11f9,
0x249643820421f9, 0x249478204218b, 0x8d551edd5a0420f5, 0xa4cf3ccaeda985b7a1136, 0x2937d69e6576d4dfa77a11136, 0x5ee76d3cca9d4dfbba11136, 0x11b23855a0420f5, 0x11b21d5a042141,
0xaa874508c25d1aa, 0x1501eaad401200, 0x32f732936ead0432620a, 0x65ee65242ad04326136, 0x11a3d5a042136, 0x32ab781775837e613b, 0x6556e12eeb043261aa, 0x1d29ae10220a,
0x4099b59787b321143ba0c21f, 0x208210e8c21021000249, 0x2355470820420f5, 0x235543820420f5, 0x23643820420f5, 0x234782042110, 0x113e90252113b, 0x85478204214a,
0x100000000000000a94cda5463a83ba66162, 0x478204214a, 0x17185257c8e5546e1ddd31a4, 0x2e196438042143, 0x2e1e4380420ec, 0x10954aaa1d43420e8, 0x55aaa655552aa800411a, 0x2000a555f72ee5ec85504a013e,
0x41a03215555c940acaa806164, 0x806eab554d2aaf2ee5acaa85504a013e, 0x40375552aa7555f773276412555416c, 0x1154aaa1d43420e8, 0x124aaa1d43420e8, 0x249554380420e8, 0x14b46951d13e, 0xca46482491164,
0x249643804213e, 0x2364380420ec, 0x1006b554d2aa55376412590c035, 0x4fea53c2a1be3035, 0x10410403dd604b, 0x1154a7854342035, 0x1154a3d4342035, 0x124a3d4342035,
0x815d4a400c560f5, 0x5754b210f5694560f5, 0x20012e32ea8fd51ad94560f5, 0xfae9740f541082143, 0x11a3d43420ce, 0x820823d86b6691d04b, 0x95552aa0a1bd2611a, 0x2347804204b,
0x47804211a, 0x17083c046e6143, 0x290a96654a7db5378314a, 0xee8552b6a9d4dfb2a6614a, 0x5dda4e80baa6a4152, 0x4000000000000005855542a82ef2e616c, 0x100000000000000fba1548753a82ef2a6614a, 0xbbb406a346e6177,
0xacaa55423a8a09644179, 0x9c6590ead712317c, 0xccb8d421aa41a417e, 0x336a350cad54a5d1a4188, 0x4e350cbd2a1d70717e, 0x32ea397b90ead701550c0, 0x4e3f1618ad55188, 0x4e359550d52ad09a41a4,
0x4e350cbd2ad7070c0, 0x7d4bd9537f39f98beaee117e, 0x9c6590ead70717c, 0x250068c605a81a552188, 0x19f5f5302595590ab526188, 0x9c6595b55ce021a4, 0x9c6595b55a02188, 0x15533aa543ada9e37594c1a4,
0x5e5f5c6a05fcddab6fae61a7, 0x65e57d4d4f2baac855a9594c1aa, 0x271a98d5a5756ab46e61a7, 0x23553bdaccf7a9519c1aa, 0x200000000000e00a9474c821ab, 0x106a82f508f0861b8, 0x800000000005bcc96c555d7f1cae82c1ab, 0xaca9554a07a59041b8,
0x27194c39d756ace861be, 0x202752a995ac8400ad4c18f, 0x2000001ad4c1b9, 0xbb840eaace2831d3, 0x400000000000ab2f15612594c18f, 0x138d43205d5a021a7, 0x8000000000000079554aa5abfd504aa661aa, 0x14c954064105261b8,
0x54eeaaaf638655aa001be, 0x45550cb472bfea001be, 0xca98769867cedad534ec169, 0x138d4321d5a02169, 0x10a84d5580c271be, 0x3a9535b4aead046e2c1a4, 0x200000000000001c25535b56b504aa661d5, 0x321ad76549d12e2c1dc,
0x138cb21d5a021a4, 0x2719643a80013e, 0xca9cfbfd64c13a9bcaa6617d, 0x3eab249dd8cbbe01dc, 0x138ca25d5a021dd, 0x9c6a11ebfe021e3, 0xaaaaa642f2034521e6, 0x42d0a864a01ed61f5,
0x138d423d5a021e3, 0x138ca3d5a02189, 0x271947a8001dd, 0x100000000000000faee16adaa7504aa6614a, 0x3a765485554a5d504ae2c1f6, 0x4000000000000005855542a82fee61f6, 0x100000000000000f2aee16875bd504aa661aa, 0x655dcb3a98560ae61f8,
0x109d5b78dd35b7207, 0x125423d5ce02165, 0xcbd942e255521020d8, 0x125423d5a020cc, 0x1748006e60d8, 0x24947a800035, 0x15929b7b32e90aba10cc, 0x564a1dae55306a66136,
0x1298d422ac1c714a, 0x2531a847820214a, 0x6652a0c2b3e1fc21165, 0x17a55466eba57559590f8e467a60e8, 0x7e46a195aa94171c40e8, 0x85e8a000f3a2c133, 0x216340000c4c13e, 0x4e350cad53e37070c0,
0x4e350cadbe37070c0, 0x9c6a195b41707049, 0x138d432b68202049, 0x271a843682020c0, 0xaca9554a1e59040e8, 0x9c6a1902fe3486133, 0x138d43205c11a40c3, 0x271a8640b82020c3,
0x3ad0499edfa71d0e8, 0x271a86438202049, 0x155554c85e410020c3, 0x10009f55385deb7dfd04133, 0x2beaa32f9e4c216a495213e, 0x564ecceaaf0416a456152, 0xddaaa54f55b9d50e954a50c15a, 0x56752ab2a30416a456165,
0x2001d0caaaada364ad0292177, 0x80075567554eaaa595a95e50954177, 0x890c94368f7555ea50554179, 0x4052a56667554caaaa595a95e50954177, 0x109554dfd554ae6395d557a85555250aaec177, 0x271a84782020c0, 0x27196438202049, 0x2719478202049,
0x271947802049, 0x249478020c0, 0x199f7b9702ad2460d2, 0x57433abe08424160e8, 0x15592d8aabae0eacc6011, 0xaaaaa643e082416110, 0x271e43802011, 0x2f2e329d46b534aa31d0d2,
0x271c7a80003f, 0x271c7802011, 0x149521b2caeda9857ba103f, 0x3ba54adaa6846e603f, 0x3ba5dd0ea6846e603f, 0x774f5d21c046e603f, 0x777dd21c046e603f, 0x234368020c3,
0xbbad649841046e2c0ce, 0x234781020cd, 0x234780203f, 0x36b3aaa1dab504aa6604b, 0x100000000000000b7ba0ab56b504aa660cc, 0x36b276a2dab504aa6604b, 0x4780204b, 0x2eba380010cc,
0xa6765200810cd, 0x326e93180010ac, 0x37a3860000ce, 0x37a380010cd, 0x2ba380010ce, 0xa674a06810d2, 0x1b3749403c20d3, 0x44ca5565404b820e8,
0x6e533aa1680760ec, 0xde981ea6350ef, 0x3a38001045, 0x5c23800810d3, 0x19569404c8c00ca, 0x4e328008c00e8, 0x4e38008c00e8, 0x1555694705810ec,
0x11e40014ed0f5, 0x195694004a70ec, 0x4e3800810e8, 0x5c2328001110, 0xcca5574c60582114, 0x1000003caaa4a3182c755129, 0x127c501c3133, 0x800000000000721ff950382136]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0xca9de4012a339c139, 0x65552aba03cb5133, 0xcaaa55740782133, 0x7408610000c3, 0xcaaa674a0582139, 0x1000003caaa94abe068213e, 0x20000079555294c50482141, 0x400000000007caa954a3381cb5143,
0x2000004800003e54a39e9b68214a, 0x1000003caaa94a3034b5129, 0xcaaa6740782133, 0x1d6a854007141, 0xca9ad422a80d7143, 0x400000000007caa6424d868214a, 0x19535a84a0582152, 0xcab675420582153,
0xca9bb767565540a83299715a, 0x100000000002e540ab7e95958215a, 0xcab674a0582139, 0xcab6741868a015f, 0xca99e3f0057163, 0xcab674078200c, 0x40eadda9542a005133, 0x800000000000000000000fd52a94a0582133,
0x400000000000003ca99dcea195276d6bf7035, 0xcaa54ab6e0582035, 0xcaa54bee0582035, 0x8000000000000070a403aec26142, 0xcaaa854abee1418213e, 0xcaa954be2868213e, 0x19552a97c0082129, 0x19533a460868a013e,
0x4e32800100c, 0x405417842b5d91c200035, 0x11ba550e664eb2ab3257dd5904035, 0x1708e51e8037035, 0x2d15521a86435d91c200049, 0x21d2746a9f2aec8e1045b0a4, 0x11273f86642e555991c2000f3, 0xb4e35fd599d57d955373c2000f3,
0x1708e578037035, 0x2e11caf000049, 0x2e11ca0070a4, 0x204c84e15900c260f3, 0x2a35411d2f59007143, 0x402a5f2a900c615f, 0x1013d2f95d5900c2c165, 0x130021087a5003166,
0x2e11c118037035, 0x400000bd2a99c608682169, 0x2e32e6740d2d16c, 0x2374a70cccaf56647d5904177, 0x1708e3e81c2b179, 0x299d6ec9a128317a, 0x1708e3e805b179, 0x202f86642fa6aea100317b,
0x24c832241053321ff3000017c, 0x2e11c7d000035, 0x3aad0bc5dd83295117c, 0xba546ad7aa2eb17d, 0x2e11c1805b177, 0x65ce003bd4801115, 0x2e11c181c5115, 0x5c2383000035,
0x400000b14f6c08782115, 0x5c23820010f3, 0xbda40ad36165, 0x2e197800115f, 0x5c2380010cc, 0x4000000000000003d01ff563b0d3, 0x5403841aacaa8b50415f, 0x4f2f2efa81c5165,
0x9e5e5df5000165, 0x13cbcba3000165, 0x654c6a67948c36c5166, 0xfcdb41181c5166, 0x271cba3000166, 0x333b2d990f07a1177, 0x4dd4fe4a1fd2a182179, 0x13cbcaf0000fa,
0x9ba99cc27d2a18215f, 0x1000000000000016beea09b864a29ba66165, 0x271caf0000fa, 0x271ca007177, 0xcaa94ce3f18682169, 0xcaa4ce3f1868213e, 0x195499c60868215f, 0xcaa4ce3f0782115,
0x4e38001011, 0x2000000000000000e38200810d3, 0x1908bd00ba1115, 0x17979482610000bb, 0x8000000000000055773a4122830f1, 0xbca94ba300013e, 0xbe94ba3000169, 0x11aaa854a578c3185179,
0xb746968517b, 0xfa94ba3000179, 0x54193dca992152617b, 0x54193de9852152617c, 0x549d2caa9ea428217d, 0x4000002a833a5951a4282010, 0x1d55b48e54ee96d161, 0x1194ba3000010,
0x865e003e66047, 0x8de46ed55f00013e, 0x1000000000000016bef29590c945127161, 0x554332baa1d00be012a, 0x8e5957d000026, 0x11cb2a3000026, 0x11cba3000010, 0x2e1554800c0026,
0x80000000000000001c855a185e7820bb, 0x211caf000027, 0x10000000000000007794800c00f8, 0x800000000000001ef9480081115, 0xad8e43422d11a, 0x100000000000000af91da5a0a82efe612a, 0x7425f6e8ea08313e, 0xbca42af000160,
0x5e46ea99f000162, 0x57de52f73d0200047, 0xbca4af000047, 0x2000000000000000ea1800c0051, 0x7425f6e8e2830d7, 0x74255b6e85830d7, 0x1537b7d992ace92283050, 0x7d2578583050,
0x40000000000000000784160, 0x2179483000161, 0x80000000000005ab964aa03ce7162, 0x6cb291dde806713e, 0x1794830000f8, 0xfa47d0000d7, 0x1008000000000000009d3fd954aaaa81a70d3, 0x22ce848113e,
0x1f483000050, 0xa4baa90bb8050d3, 0x20000000000000000c8280810d7, 0x5496ad8e4675026611a, 0x8e57b80511a, 0x255d9599d0f3acd4161, 0x5dcae5b48482165, 0x5dd659348482169,
0x419949640aad23b16c, 0x11caf000010, 0x152823b51868211a, 0xa94ba3b386820d3, 0x400000154197da8dc6152617a, 0x23830000d7, 0x10fa4a780017a, 0x10fa4a00717a,
0x21f48001026, 0xbca4a06810ce, 0xbc8dca00717b, 0xbca4a007047, 0xfa4a0681051, 0xfa4a00716c, 0x1794800810ce, 0xbcee80010f1,
0x179480010f1, 0x1f4800810ce, 0x552b33a68026a1b0f8, 0x1f48001026, 0x11ca0681050, 0x8078be190ac806152051, 0xbadca007051, 0x1704a007047,
0x40000000000000793202a834fb051, 0x11ca007037, 0x23800102a, 0x17a418781051, 0x17a4a0681085, 0x21ca06810c1, 0x2728002660ce, 0x135adca00270f1,
0x26a704a0070a4, 0x99e525d5f0000f8, 0x173ca4af000049, 0x7caaaba5d1868204c, 0x1359db4830000f8, 0x1357a4af0000f8, 0xa9dd9ddcaf000133, 0xa9cad574af0000bc,
0x15329f4af0000c9, 0x177a4af0000c9, 0x133ac94af02000bb, 0xae841530d0666133, 0x17a4af000051, 0x1d03b2085820bb, 0x13ca4a007083, 0x17a4a007085,
0x13e94a10070c9, 0x2704ba30000c9, 0x2704af000027, 0x2704a007051, 0x1b074a007083, 0x12f4a007083, 0x21ca007085, 0x32504187810bc,
0xd8f674af00012a, 0x1b1974af0000cd, 0x16974ba3000133, 0x16974af0000ed, 0x26b04af0000a4, 0x16e94af0000f1, 0x200000000000001c6a865564de17069313e, 0x16ca4ba3000049,
0x2d0543a3000049, 0x2d04ba3000049, 0x270995db3bf85560b54753032, 0x2d04af000032, 0x2d04a0681049, 0x2d04a0070a4, 0x1000000000000003de0800810bb, 0x2a2c0782026,
0x8f674ba30000bc, 0x11974ba30000bc, 0x11974af000045, 0x3e12e823000005, 0x828574b600820bc, 0x974af000005, 0x104af000010, 0x104a0681027]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x974a007005, 0x104a007010, 0x9418781032, 0x234a0681045, 0x4a0681027, 0x13f4a007047, 0x74a004b049, 0x574a00704c,
0x74b2003050, 0x74a007005, 0x80000000000000684a007047, 0xbca007047, 0x84a007049, 0x4a007005, 0x2341878100f, 0x8428681010,
0x4680081018, 0x216521002b037, 0x12764ce100500c, 0x5c35083000037, 0x5c3283000037, 0x1504e958682045, 0x5c3823000047, 0x5c383000035,
0x24ec98100000c, 0x24ec8300000c, 0x4928300000c, 0x468300001a, 0x2042a15508001045, 0x42a15508001045, 0x5c328001037, 0x4c538001011,
0x5c38200101c, 0x5c3800101c, 0x492800100c, 0x46800100c, 0x438001011, 0x418008101a, 0x41878100f, 0x8008100f,
0x8001005, 0x80100c, 0x4000000000000100f, 0x2002010, 0x4000011, 0x8000100f, 0x80004018, 0xaba98cd01e601a,
0xad9545c802a601c, 0xaabd45c80a601c, 0x26aaf503000026, 0x9d410002027, 0x15783802a602a, 0x17578380a601c, 0x20a55401ee5032, 0x2eaf07000035,
0x2082e350001035, 0x6e4fcd01ee0b037, 0x820eeaa800703f, 0x1350d40c3c6a6026, 0x1350c1c3c6a6026, 0x17548380666045, 0x1350c1c3ce6047, 0x1b7183802a6049,
0x153b483802a602a, 0x2a6183802a602a, 0x170c1c3ce601c, 0x4f6e3001c002a, 0x1b483802e5037, 0x2183802e5045, 0x107806a5047, 0x2e1838781045,
0x2bb3ad16df0304b, 0x1997183802a604c, 0x13795283802a604f, 0x1000b4d050, 0x1042ab2b277209f2f42103f, 0xb42ab32f72054196767e103f, 0x555556740f2f42104b, 0x10a41c3c6a603f,
0x546acca8f00404b, 0x200d1b9554ab26e50e4538a14d04c, 0x10009997183802e504b, 0x21483878c004b, 0x2483878c004c, 0x21483806704f, 0x1530b014e6051, 0x3e0080e0d052,
0x2483878104c, 0x6c0030012a90004f, 0x237959004a86431416e80456055, 0x2bee6eb5085ef953dafb4c2a605e, 0x46f3aa00550ccac56ca5dd609c5605f, 0x1002aeaccad4216ca5dd6094c2a19205f, 0x19939a84365413c6a6063, 0xbdb8243c6a6063,
0x17959004a86431416e80456055, 0x9adb9e5878c0055, 0x833224124c80007065, 0x75e42001550ccaca16ca655609c156067, 0x200155d5995a843a194caaee7dfcc2156067, 0x135b704878c0055, 0x17b704878c0068, 0x6743f4d1fc006a,
0x655764ec1e802a606f, 0x21704878c004b, 0x19009955d5375a9567522804a6068, 0x1955d5375a9567529773b7e5cca92068, 0x4016b3b2f4857edee3f551bf8c2006f, 0x113200a6401e484075, 0x1d08002bb327840156cb81076, 0x5cba9001501edd00007a,
0x9ad83c3c6a6026, 0x64ab00000196b420055, 0x200b50ebcab3a914194ad8c20065, 0x4d3c071ed00108407b, 0x5542a6ef50acea45067cc2e7e6ba007b, 0x8290254b200f56c84083, 0x2aa15377a856743bbae7c6e7e6a607b, 0x33a1d9494d084,
0x1052090a96401e484085, 0xbd823c3c6a607b, 0x4d599597a42a191415552f8c2006f, 0x3600d50016a900087, 0x56000e9401f2a02096, 0x1006aaa84f0802aaa5042009c, 0x19953152150c9fc1952f8c2006f, 0x437aa000a405e8320b8109c,
0x2f7b2161f36a606f, 0x5ef4061f36a606f, 0x177555038142e3076, 0xbd83c3c6a601c, 0xf8faa08003026, 0x100502a7eac8004055, 0x64120c8001e40063, 0x1dd29f6090a438400ad4065,
0x6448200ca9401f2a02085, 0xee81d8242370e107a14c7e5d09c, 0x1dd0d02a857dc38741ae56caa72aaf109c, 0x20a4102eca940603b2a02085, 0x774340aa15f74bc3aad3656caa6eeaf109d, 0x801d4237bc216e82e7f76a6eeaa6065, 0xa85800015d00009d, 0x54237bd742dd085cd3e6eeaa6065,
0x2484a1609f2eaa609e, 0x1550c80ae05e4210a3, 0x8381c0390803810a4, 0x22c0105aa3d2bab73e5d400a5, 0x84a1609f36a60a3, 0x84a161f36a60aa, 0x1b78407a09f2eaa6065, 0xaa812570f26a609e,
0x178407a09f36a6065, 0x178407a1f36a60ab, 0x8b00742eb55ea52bab73e5d400a5, 0x3ad779d56642dd5b9f2eaa60a5, 0x43a0fa09f36a6065, 0x8407a09f36a609e, 0x10a9a51a152109e, 0x3f606413aa192a8f48190f6c00a3,
0xd801d42bee5578741d8654be6eeaa6085, 0x1f00586fd215750846e7b09e6eeaa6082, 0x7c017ab7ea529aaaaaadb8dfc61950e6c0085, 0x200b0dbe42ae538c209f2eaa6082, 0x84043429e10200009c, 0x2100d00d566490878109c, 0x10dbe42ae538c209f2eaa6082, 0x10dbc3ab3861f2eaa6082,
0x403f4230b3321515454f810a3, 0x10dbc3ab121f2eaa6082, 0x10254f0a80ea60a5, 0x3a082755990a421b72d65d40063, 0x20a43ab3861f2eaa6063, 0x403f6532a5ccc803810ac, 0x15bc3ab121f2eaa6082, 0x5aaa5d93acaaadbdec1950cca60b5,
0x75747b9d0ea5000bb, 0x100f6c9fa97333a0454f810bc, 0xbc3ab121f2eaa60ab, 0x2243ab2421f2eaa6063, 0x32001240e680609c, 0x2243ab121f2eaa6063, 0xd8068565427e81092900082, 0x363d6c854d676def60c8e6fe3b082,
0x201ebf0ebd766df6e0ac2beaa60a3, 0xbdb2157292f609f2eaa6082, 0x6c01ab2a12d74b21a9000a3, 0x5555754b5d9d90d52f810b5, 0x403d26eaa1d7aec94f2ef6bbc810bd, 0x43ab121f2eaa6063, 0x54a136b702f27e1082, 0x874061f36a6063,
0x151564381c72065, 0x841e1f36a606f, 0xbc1caa5f80a6082, 0x5740ae8513a4d0aa, 0xaa85256adad4f7cae1f2d0ab, 0x89035666401eaa90420083, 0x1082e2413c6a6082, 0x1082e243c6a607b,
0x8601fb32373e664268581082, 0x4003918555955092a16eba160ab, 0xc8c2aacaacc92a28eeba160ab, 0x100f2befa9733200f6d60b5, 0x400959eab2aa00eeb2a160b5, 0x321bd91209efaa60ab, 0xad4d684152d0b5, 0x135600026450020bd,
0x74a09321a95070c816555bba1940bf, 0x403d2a30b33332a2b6555aefa1940bf, 0x84b800155900000c0, 0x8c00ae8350050c1, 0xa54615566665576d9550df4200bf, 0x201e1930955999955d86e70810bd, 0x1002ba3ea9f2020c3, 0x108e243c6a606a,
0x4d91adc87004007b, 0xca9a015f1f410ab, 0x1083c3c6a601c, 0x2107878c001c, 0x207878c003f, 0x1f12baf132ee304b, 0x801d566565e551653a2b7cb5206a, 0x10a80d02152ca000006f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0xaaccacbd42b2d734eaee7dff43206f, 0xd806aa8b48aaa9950000bd, 0xe9c821d1672ab1bffcaaeafdd06f, 0x400eab32b2f2a8b297355d9dff43206a, 0x10a840d021508000707a, 0x1097479a18106a, 0x4f05e5d593ab174a606f, 0x81e6a85472a9a28781073,
0x109747878106a, 0x29b57592f5e0ee32074, 0xa96ed64381ca320bd, 0x210478781074, 0x5eca3f43e4504b, 0xbd80f43e45045, 0x1080f43e45045, 0x1083c3e45045,
0x2107878104b, 0x103c3ce604c, 0x207878103f, 0xbde8140be6052, 0x17b1c3014e6068, 0x3200125466800606a, 0x17b09014e606f, 0xc9462d2166073,
0x80177e195aea9f5c09f2f26074, 0x1002efc32b5d50dc09f2f26074, 0x403cafbea5ccc80381076, 0x4002f8656a10dc09f2f26074, 0x802547a806aa607a, 0xdd81968125dc0016aa6084, 0x80018656a10c39f2f26074, 0x5cf9028552d55555490781076,
0x1900717d3b206eb2db24ab1084, 0x103202e5c33b292dd45b1ccab1084, 0x64003a1d0cac82096d76a0202c, 0x2000219db555d25d45b1ccab102c, 0x433bea10c39f2f2602c, 0x1b00040e8506475126084, 0x5409265655ba5c84024a6063, 0x10e02674b480381085,
0xa8124cac82ee5c8401cca6063, 0x1500fb683accada7655e04a60bc, 0x52045265757e5cae920000bd, 0x1b022932a9f015d26e470b260bf, 0x10019e30d576dc6eea39ff260bf, 0x12814098102aa1063c93b260c9, 0x400073bea10c39f2f26074, 0x1590bb6eb2db514f1084,
0x25501a694b48004085, 0x460006a74085810a3, 0x1508240ac8e0555656d2ef2af3cca6063, 0x108342c8e05556574efeaf3cca6063, 0x1000c8e155657546e379e7b260bc, 0x201ba1f5f2a020bd, 0x647accada7655e04a60bf, 0x1001e155657546e379e7b260bc,
0x800f1cefaaee9dc09ff260bc, 0x33bea10c39f2f2602c, 0x2fb700f7740806074, 0x13d556574e5579e73a60bc, 0xb40efe95c97ca867ee60c9, 0x108e180b3e602c, 0x9401f5659d001063, 0x13ae9cb2b2afd2426063,
0x211c3014e6063, 0x400799d53f5432016b81068, 0x33bea303c8e6ef260bc, 0x41af270fe6a60bf, 0x108480b3e602c, 0x32a6eb49792f4c0068, 0x2109014e6068, 0x40ba2e81e4210c803b2606f,
0x5a2c94b480040ab, 0x100400efaaa4b236d93b2606f, 0x1017a2807e813b260b5, 0x108038e6ef2606f, 0x10003b3293e5564268581082, 0x17683c0806ab2abaa685810b5, 0x9a001501668060bb, 0x8105aacaea8561bf2607a,
0x8022a747acaaaea84ea6d90c6d0b5, 0x108038f2f260bc, 0x8017b3293e55642685810ca, 0x2d02c5d09c0aacaaeaa9228e73a606e, 0x54069d55d92858106e, 0x4081d556575575638e73a606e, 0x108038e6fe6052, 0x403c00b55d6858106e,
0x20007665c06556426858106f, 0x108038f3e6052, 0x10801b3e602c, 0x10028bb3e1032ab215d6858107a, 0x80145d950b555590ae9d4da2d8107a, 0x22e86faab427578b6e1f7082, 0x1d559f3956b570bc, 0x10850b91ce60bf,
0x210a031ce60c9, 0x152412515470ca, 0x2b203800eac80040cb, 0x6400032d555554ba03810cc, 0x1481031f9ca5caca920000cd, 0x94038538f5555550a5f4da2d81085, 0x204901b1ea41d6542928060cd, 0x6402c1a47aaaaaa852fa6d16df40085,
0x5a016300e543c82c260cd, 0x2d006806aaaa76aaaa80c260cd, 0x1b1816ab6c82c260ce, 0x81d55657cc3faf16dc260cd, 0x10df55918d7e1b15c260cd, 0x4002c12d555554ba03810d0, 0x1020e40a01aaaa9daaaabee3c260d1, 0x4005a40555657cc39f7b16dc260d1,
0x200f18a52e5654907810d2, 0x2001b252d555557dcaf2af16df400d3, 0x118072ab6c82c260ce, 0x82555657cc2bf7b16dc260ce, 0x210a024e60ca, 0x1f5590957e191dc26082, 0x3200f18072a993c82c260bc, 0x103aaacaea856f16dc2607a,
0x13403d202aab2baa1c80c26063, 0x40284035959d52cda28740085, 0xaaacaea856f16dc26063, 0x210034e604c, 0x74e1aa8a9512f6063, 0x14924e8ef4fcdca10cbadad3607a, 0x102520ca9401f2a500082, 0x9ac206742d2d0a5,
0x290654a00f952f81082, 0x852d08b91e4507a, 0x852d08b3e450bc, 0x3200124000f3a20cd, 0x100f274186407810ce, 0x17db890cee825e452d0ce, 0xe84327ccc83553f73a20ac, 0x2000397ca4dd40d1,
0x1094108b3e450ac, 0x21842cc8b3e450ce, 0xc8028633f5640033a20cd, 0x1b015555559ddb06a979b9d770d3, 0x4308508b3e4c40d4, 0x2bb255f9403b772d0d7, 0x6c30850d813e450cc, 0x6c308508b3e450d8,
0x1b2448ad070c8029000d9, 0x4308508b3e450ce, 0x2000d419185a99dd40d4, 0x80122ad7557d74d6f5076e50e4, 0x2a08461cc85fa78107a, 0x4d0850d813e450cc, 0x4d08508b3e450cc, 0x108508b3e45076,
0x4fc2c8aa55933c2507a, 0x842fba52b204250ac, 0x43a4cea54aae0c50bc, 0x842fba5e1c250bc, 0x456b80acac8265543f73a20cc, 0x98f243eaaa1bf9f2f9b9d960cc, 0x260a032aaab33aa5165572ab72d0ce, 0x260a032aaab33aa5165573655d0ce,
0x1085903731e4500d, 0x17955814507a, 0x43b20cdad4aa2450ac, 0x8023554c00cab5552b9d400cc, 0x4241015300032aa100096, 0x40570dae3becc2fe3d7ca94eee70ce, 0x320d530da0fbb2e7a5b7ca95c2e5d02e, 0x12ec940f9d7f3c81450d7,
0x10850b91e4500d, 0x10850b3e4502e, 0x54c34a83aaaacbf6c9590f81063, 0x1f9591cce84171e4250a5, 0xc8028603ab2048533a20bc, 0x801e6a86a5000bf, 0x5461bab33ba03810cc, 0x20d252a0fab3ed0abd54ae39d770bc,
0x4302642fd90030cd, 0x10294d4aef6d1d4bf36e50bc, 0x115a1eaaaab3ba3554af373a20ce, 0x2003603cc80060d3, 0x5555565d4ecd61aa97e6c00cc, 0x210a1031e45063, 0x741a52952bae20a5, 0x87c799026450bc,
0x108599026450bc, 0x4c5a800b96840cc, 0x291540d34396840cd, 0xea543d6565c5957cb65a20ce, 0x1143d555565cd7561cb5cdc50cd, 0x210a102645076, 0xec83582a6040bc, 0x20d515a0f2badd950020cd,
0x2df00d55557d653ab6a0a5d40d0, 0x211aaae5d6752370c7a20cd, 0x403aa7ea14a83eac8150020d4, 0x45a9211aa9d5552f7e370c7a20d0, 0x54c3680e548210af10d4, 0x423555aaba952370c7a20d0, 0x80754c300e5743aa150020d4, 0x15505420160a954060d6,
0x402130c0395db77750a954060d6, 0x426182be5656dddd6ed23955620d6, 0x8042618072bb33aa150020d8, 0x12a84ad07d9597f3c81450d7, 0x210a0126450cd, 0x210a031e4500d, 0x210a02645052, 0x544aa8478412484063,
0x1b7ea4c3720caad67db7a20a5, 0x40c1f7a9df3a20ac, 0x21281026450a5, 0xa82e4e10ac, 0x5747659d0ac8143210d6, 0x2a3543c23d283e400d7, 0x10046a85aaac8f42b21aa9532d20d7, 0x43eb3217db28aa1810e4,
0x81afb340d0e6, 0x87d652fa063821084, 0x1089d026521084, 0x2a3543c2f28e4840d6, 0x1089d0426450d7, 0x10867d026450e7, 0x1089d026450e8, 0x6547389910e9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0x4000965c06556429285810ec, 0x806803aaaaaaea85639c2733e1074, 0x4034487aaaaaaea86466d90d44d0d2, 0x8068950b555555d5f359b55536a3afd06f, 0x400006aaaaababe6b7a966f6f21082, 0x400027d55542bed79e6f6f21082, 0x2105026521082, 0x56ca0c9109e,
0x21050426450ac, 0x8460afbc51eca20b5, 0x210c30264506f, 0xe921faa060bb, 0x21050264506f, 0x2003955f155556c09a20a5, 0x542f47a95955caa5ba20a5, 0x402170010c842029000bb,
0xa98c7601aaacad2b686fd40d2, 0x1080f7264502e, 0x2003d18ab3e04dd40a5, 0x4900dd26da020a5, 0x2100526450a5, 0x2100364502c, 0x210321e3821045, 0x4006aaabd0aaa8720209e,
0x104001d2c86d000d2, 0x157fcb41e55674085810d5, 0x4206402821045, 0x800d55470aaa8720209e, 0xbd834b595550844ca7c292b0bb, 0x8d5525be473f999506e, 0xb64a1f2ab215d928581074, 0x32b3806aaaa772fa86810bb,
0x210a0161685810d5, 0x3f2040355559f72fa86810bb, 0x11aaa4b79e6abf21074, 0x13c03555d085a59b147630d5, 0x9e1a75555908566d57285ddc0085, 0x42040682106e, 0x2ab32b2c17af21074, 0x5417e6d1e6370d7,
0x1738072ba1a174540e4, 0x42d00e575fb3230b674540e7, 0x41212d2d555555fb3230aa9674540d9, 0x40007555555f5d3b37930557d6b2940d9, 0x41212d2d555555fb3230b994a2fd098, 0x5ce01aaae803810e4, 0x85a01aaaebf66436f810e7, 0x84b4b555555f5dd990dccbee2fd098,
0x422402821045, 0xaec9524946b04c0084, 0x42006821082, 0x108128ed43c6e205d, 0xaec940b72b01084, 0x10a4137aa02098, 0x10c16652726c361192e2098, 0x4030da173209955187a204e,
0x5618019218ce377d7b0c5, 0x46700d5575e1048c200d2, 0x21051f848105d, 0x420a30381076, 0x75e542c87084, 0xa8af7b2e0ea7b43d098, 0x84a04b2a14597b5098, 0x20e1e1072af92a860d2,
0x41490b64cb65909ce732a9d40d9, 0x8292f629bcb21aa8cca9d40c2, 0x98c0d2942d6d0d6, 0x92f629bcb2af55295220d2, 0x2105f18481098, 0x124232bcb2a5b55295220d2, 0x84142b2a1afac6e20d2, 0x2fdd79b0f84054,
0x14be84e15957c8577b50d9, 0x420a08e1810bb, 0x1595d093d5c6ffb2b0d2, 0x8460c2b2a1b8197b50d9, 0x2105045f810e7, 0x420a0848105d, 0x423f84f5e43552522098, 0x423f84f5e4353522098,
0x154eb9fc1c3c3d0ac, 0x1082fbc98046e2098, 0x6572a3030c2, 0x16e8477856435525220d9, 0x10829691ec40b5, 0x21052d23810b5, 0x420a063810d2, 0x405efaaaa42b36ab942eeee5085,
0x420a0e18109e, 0x742942b21ba46b2ee209f, 0x4c7601fb8ad6d0a3, 0x21052c78105c, 0x420a048104a, 0x4206f7e2b93aee205c, 0x210bef7e29faee205d, 0x21d0ef7e951776206f,
0x20ef687fbd4085, 0x1081856c53c6e205d, 0x844bcf70ee40045, 0x1081cf70ee40045, 0x10a41da800d046, 0x21039e48c0098, 0x10814c08f76709f, 0x21039e48105d,
0x940355559b53591acbe553773a20a3, 0x1080d970ee40045, 0x195d98cdd70a3, 0x2100526e40040, 0x13ac352c28004045, 0x8d524d6c53f155577c737abbaa0045, 0xaaa8aa6eaaabba154a0cd845710a3, 0x11aa4a9a574ef755558babbaa000a,
0x10055a0a800b5684021, 0x13c00072a004029, 0x21019aee18c000a, 0x420306e18c000a, 0x100414ca80039568402e, 0x20099507d0faf95684045, 0x4200ae18c0045, 0x4200a48c0040,
0x4200a48105c, 0x840de1aa9ae6ee2016, 0x3a382f0cbc9ef5d4104e, 0x3aa1821f0cf9ef5d410a3, 0x42030aa18c0021, 0x420702a18c000d, 0x4200ea18c000d, 0x4200e38c0016,
0x210071ec4040, 0x4218f7ea516e6e36045, 0x9fd2aa06aaab248155550f8104e, 0x24b75453d56642a50781063, 0x40074943925a1206f, 0xfa42d55567cd7eed556aaa579f0f9dd098, 0x1552893d5654a50341209f, 0x210c08550fc2045,
0x422806381046, 0x42030aa181045, 0xacb52a0eaaab21528554f81098, 0x3e90b555590a9540aa7fc12093, 0x42030a381093, 0x108148f50c4d04e, 0x2e180194aa06e46a91eb0a3, 0x10848f50c4d0a4,
0x210291ea18104e, 0x21091ea181106e, 0x835c6102c333a5500206f, 0x21091ea18104e, 0x4200ea1811068, 0x4200ea18100d, 0x2006aaaaabe6b23d7aaa7fc12045, 0x4200e381016,
0x20186d07dd0e95499684040, 0x8000359696c37307e202d, 0x1015eba7971e87c00040, 0x95c30032955c9319e2040, 0x849d3290b045, 0x42070a18102d, 0x655643b2b1abb3b2ba295532a9d4040, 0x80027dcd764a1790dcfcebba2038,
0x4a6c852a1509c054bb2006040, 0x2006aaab3255d790e5ae6bba2029, 0x21f051218c000a, 0x42101618101c, 0x199d14635908ceb736be2021, 0x42050e181021, 0x4201618100a, 0x843a86deb60100d,
0x423b5e1ba8de7a201c, 0x423b5e1bae8a7a201c, 0x420068100a, 0x40068100a, 0x8200d, 0x80000004016, 0x4000700a, 0x9ab2b53770be101b,
0xa98c1d7a51c001c, 0x2bb3196b512eaa6021, 0x10ddce96b537037e1022, 0xe9675fab5928fe101c, 0xeb75fab5928fe101c, 0x80d647350be101b, 0x97c2106407a14d01c, 0x81e47350be101c,
0x83c717a2022, 0x8fe58ea614001a, 0x2297a3a98e96ab028, 0x103c8ee140029, 0x103c8ee0202b, 0x25701e72703027, 0x103239b51a87e1027, 0x15d98cb5dc96eaa6021,
0x3a506b24a976b61021, 0x2a636a8eb13a6a602c, 0x1046eba51e2aa833fd302d, 0x74a0d64950ab6101b, 0x74a1e4950ab6101b, 0x742e4950ab6101b, 0x85643c7a1741021, 0x807bd9d51e66400ba9202c,
0x200f9084f0a45000033, 0x81e4950ab6101b, 0x19bf00eab2b75507d43033, 0x1f369e7c0acadd547feeae72033, 0x1b24f95da8d536f21015, 0x124f95da8d536f21015, 0x940e4950be102d, 0x81e4950be1015,
0x107803a201b, 0x40f231b9536a601c, 0x81e4637286a601c, 0x431945b9521554ab027, 0x8191a4a7bd54d02d, 0xa84a1c692c6a3032, 0x103c9a140015, 0x5417a751296d01c,
0x103c9a0202b, 0x1d29c377c95b6a602d, 0xbd24802a6032, 0xa8ddbb35092033bd54d033, 0x3a586ef928ea602d, 0x412ebd318ea602d, 0x4b91d9b97ab512eaa6033, 0x1d28971cf8db6a6033]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0x66c20dc671a4ec21035, 0x3a512e39f18ea6035, 0x3a1ae39f18ea6032, 0x83c950aa602d, 0x1b709b71cda8ffdd40013, 0x42e84a00df3b02a, 0x20971cf8daeae5013, 0x20971cf8db6e5013,
0x10792a140013, 0x831eb97a7509aeaa6017, 0x1051ba0ba9b6b6102a, 0x83c770aa601a, 0x418f5cbd5db9aeaa6017, 0x83d630aa6017, 0x83cd0aa6017, 0x83cd2ec0014,
0x1079a140015, 0x1079a02009, 0x20f004000b, 0x83c27c501a, 0x1078e0501a, 0x10781c501b, 0x20f000009, 0x1000b6a601c,
0x404e98daba0d01f, 0x1050352ec0021, 0xc8519e42351b554c0022, 0x100752ec0021, 0x8e03d28ae6022, 0x5f60d30e6a6027, 0x809d318a6a6027, 0x470b90576e6022,
0xe80b50aa6022, 0x4f3aa3ccc82ccfe15954fb028, 0x86035566740039684029, 0x400308f080208602a, 0xd80b56403c402b, 0x100750aa6016, 0x8019d3182b20d01a, 0x10006fb2101f,
0x4147a8d6eb25000, 0x3215d4fba5361d41006, 0x10e1786a3141022, 0x26e1517dd29b0ea4d006, 0x21907beaf51aec1027, 0x200ea140000, 0x100b2ec0006, 0x100b0aa6013,
0x2016140000, 0x1001ea6006, 0x2003c0000, 0x10073c91006, 0x10073c5006, 0x200145006, 0x20007000, 0x8006006,
0x20004009, 0x800400b, 0x200600e, 0x40001, 0x80a6002, 0x3203000003, 0x203000003, 0x1000000,
0x24002, 0xc003, 0x26000, 0xd001, 0x20005000, 0x80006001, 0x10000000, 0x200003002,
0x80007000, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet52.map decode) state52.val = true := by decide +kernel

private structure Good (s : Snap) : Prop where
  valid : ∀ a : Nat → Bool, (∀ c ∈ baseF ++ cube3, OMA.R45Rup.Sat a c) → Valid a s.store

private theorem transport (s : Snap) (p : {t : Snap // t = s}) (a : Nat → Bool)
    (h : Valid a s.store) : Valid a p.val.store :=
  p.property.symm ▸ h

private theorem nextGood (prev : Snap) (ws : List Nat)
    (p : {t : Snap // t = advance oracle ws prev}) (hprev : Good prev)
    (hcheck : checkPacket oracle ws prev = true) : Good p.val :=
  ⟨fun a h => transport (advance oracle ws prev) p a
    (packet_valid oracle a ws prev (hprev.valid a h) hcheck)⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem firstGood : Good state0.val :=
  ⟨fun a h => transport start state0 a
    (OMA.R45Chronology.loadFiltered_valid oracle a keepMask (baseF ++ cube3) 0
      ⟨OMA.R45.BTree.mkD defaultClause 12, oracle.empty⟩ h (OMA.R45Chronology.all_default a 12))⟩

private theorem good1 : Good state1.val :=
  nextGood state0.val packet0 state1 firstGood checked0

private theorem good2 : Good state2.val :=
  nextGood state1.val packet1 state2 good1 checked1

private theorem good3 : Good state3.val :=
  nextGood state2.val packet2 state3 good2 checked2

private theorem good4 : Good state4.val :=
  nextGood state3.val packet3 state4 good3 checked3

private theorem good5 : Good state5.val :=
  nextGood state4.val packet4 state5 good4 checked4

private theorem good6 : Good state6.val :=
  nextGood state5.val packet5 state6 good5 checked5

private theorem good7 : Good state7.val :=
  nextGood state6.val packet6 state7 good6 checked6

private theorem good8 : Good state8.val :=
  nextGood state7.val packet7 state8 good7 checked7

private theorem good9 : Good state9.val :=
  nextGood state8.val packet8 state9 good8 checked8

private theorem good10 : Good state10.val :=
  nextGood state9.val packet9 state10 good9 checked9

private theorem good11 : Good state11.val :=
  nextGood state10.val packet10 state11 good10 checked10

private theorem good12 : Good state12.val :=
  nextGood state11.val packet11 state12 good11 checked11

private theorem good13 : Good state13.val :=
  nextGood state12.val packet12 state13 good12 checked12

private theorem good14 : Good state14.val :=
  nextGood state13.val packet13 state14 good13 checked13

private theorem good15 : Good state15.val :=
  nextGood state14.val packet14 state15 good14 checked14

private theorem good16 : Good state16.val :=
  nextGood state15.val packet15 state16 good15 checked15

private theorem good17 : Good state17.val :=
  nextGood state16.val packet16 state17 good16 checked16

private theorem good18 : Good state18.val :=
  nextGood state17.val packet17 state18 good17 checked17

private theorem good19 : Good state19.val :=
  nextGood state18.val packet18 state19 good18 checked18

private theorem good20 : Good state20.val :=
  nextGood state19.val packet19 state20 good19 checked19

private theorem good21 : Good state21.val :=
  nextGood state20.val packet20 state21 good20 checked20

private theorem good22 : Good state22.val :=
  nextGood state21.val packet21 state22 good21 checked21

private theorem good23 : Good state23.val :=
  nextGood state22.val packet22 state23 good22 checked22

private theorem good24 : Good state24.val :=
  nextGood state23.val packet23 state24 good23 checked23

private theorem good25 : Good state25.val :=
  nextGood state24.val packet24 state25 good24 checked24

private theorem good26 : Good state26.val :=
  nextGood state25.val packet25 state26 good25 checked25

private theorem good27 : Good state27.val :=
  nextGood state26.val packet26 state27 good26 checked26

private theorem good28 : Good state28.val :=
  nextGood state27.val packet27 state28 good27 checked27

private theorem good29 : Good state29.val :=
  nextGood state28.val packet28 state29 good28 checked28

private theorem good30 : Good state30.val :=
  nextGood state29.val packet29 state30 good29 checked29

private theorem good31 : Good state31.val :=
  nextGood state30.val packet30 state31 good30 checked30

private theorem good32 : Good state32.val :=
  nextGood state31.val packet31 state32 good31 checked31

private theorem good33 : Good state33.val :=
  nextGood state32.val packet32 state33 good32 checked32

private theorem good34 : Good state34.val :=
  nextGood state33.val packet33 state34 good33 checked33

private theorem good35 : Good state35.val :=
  nextGood state34.val packet34 state35 good34 checked34

private theorem good36 : Good state36.val :=
  nextGood state35.val packet35 state36 good35 checked35

private theorem good37 : Good state37.val :=
  nextGood state36.val packet36 state37 good36 checked36

private theorem good38 : Good state38.val :=
  nextGood state37.val packet37 state38 good37 checked37

private theorem good39 : Good state39.val :=
  nextGood state38.val packet38 state39 good38 checked38

private theorem good40 : Good state40.val :=
  nextGood state39.val packet39 state40 good39 checked39

private theorem good41 : Good state41.val :=
  nextGood state40.val packet40 state41 good40 checked40

private theorem good42 : Good state42.val :=
  nextGood state41.val packet41 state42 good41 checked41

private theorem good43 : Good state43.val :=
  nextGood state42.val packet42 state43 good42 checked42

private theorem good44 : Good state44.val :=
  nextGood state43.val packet43 state44 good43 checked43

private theorem good45 : Good state45.val :=
  nextGood state44.val packet44 state45 good44 checked44

private theorem good46 : Good state46.val :=
  nextGood state45.val packet45 state46 good45 checked45

private theorem good47 : Good state47.val :=
  nextGood state46.val packet46 state47 good46 checked46

private theorem good48 : Good state48.val :=
  nextGood state47.val packet47 state48 good47 checked47

private theorem good49 : Good state49.val :=
  nextGood state48.val packet48 state49 good48 checked48

private theorem good50 : Good state50.val :=
  nextGood state49.val packet49 state50 good49 checked49

private theorem good51 : Good state51.val :=
  nextGood state50.val packet50 state51 good50 checked50

private theorem good52 : Good state52.val :=
  nextGood state51.val packet51 state52 good51 checked51

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H3 := by
  intro a hF hU
  apply finalPacket oracle a state52.val packet52
  · apply good52.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := RamseyCubeCopy.cube_closed
