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

private def keepMask : Nat := 0x318a2000018a2000018a2000218920000000018a218b218a20002b8f2000000000000000200000000000000000000000002fa005a005a02fa1bba1aba0000000002aa00000002000018aa18a2b9da000018f21ab218b21bb21800100018b2000000000000000000000002000018d200000002105a0000005a18a218a21ab200000b5202a200520002aaea0052000000001af21ae21ae21be21ae2abf202a21912000000001bfab8f202a200000000c912bbfbbbfb1bf21bfa1aea1bfa1ae219531bf20000035218a203720000000000001bd21af21af2bef21ae20ae203ea007702000000000002e2020008a200421fe5bbfbbbfb1bfa1bfa1bfa1bea1af24f8ffffc15f1800187fcfff157650005dfffff1ef56ca1cdfff00bff74189fdf0000fff9bfffffd005ffff7f7ff7dd0000fffeafdf7ffff00ffffe31fe9b0000542062d36dffffff3fffffffffffffbefffff7bffff7faeffffffffffffdffffff8ffffffffffffff000ffffffffffffffffffffff000ffffffffffb000fffffffffffffffffffffffff000d3efffffffffff000ffffffff000000fffffffffff040ffdfffeff7ffe805fffd6fdf7bff80df9ffffffffff8763e06b6dffe7f806261636fedeff806fe4ef6ffbe79b79bfff6b7fe9a0009b6fa485be9a700ffffffbbfffe77ffffcfffffb3607e4fe8fbdff9e7980f528625b79e7980ffecfffff9e79ffffecffeef9e79fffffffffffffe00fffffffffffe00f7fffffffffffffffffffffff3ffffffffffffffff390dbfbbbffe37ffffffffffffffe4ff7bc70e95ff

private def start : Snap := loadFiltered oracle keepMask (baseF ++ cube3) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x800000027ee, 0x800000000077ef, 0x1000000000017ef, 0x1000180080800037f0, 0x93dd, 0x800ee000000000000000006c7d4, 0x15000dc0000000000000000027d4, 0x115e0180827e1,
0x8a652cc005ab7f4, 0x3a0800808285b, 0x80ab415686d000088e, 0x402daa796a800489b, 0x4065aa796a80048ad, 0x820eeaa800079d2, 0x75cf595000059d3, 0xec837b00029d4,
0x2505c02ac800039d5, 0x2a480080829d6, 0x2aa0001ec3f9d7, 0x17a8d516a080069d8, 0x967477900019d9, 0x1d5aca47006829da, 0xa84adb700059db, 0x765435a80059dc,
0x10cb697f9dd, 0x1d0ba01c22c9de, 0x4002caaf92a80069df, 0x5b2f6838029e0, 0x32f6a9808029e1, 0x2a086080029e2, 0xac891c0e79e3, 0x8200eeaa800079e4,
0x8080800039e5, 0x1680f408000019e6, 0x6da2829e7, 0x6c1a49e8, 0x55c032f9e9, 0x955e4829ea, 0x55c32d829eb, 0xa5541b3879ec,
0x9541e69ed, 0x16c9ee, 0x24c9ee, 0x20e9ee, 0x22e9ee, 0x2909ee, 0x2d09ee, 0x2a29ee,
0x3229ee, 0x3249ee, 0x208029ee, 0x268029ee, 0x1d0049ee, 0x450049ee, 0x420009ee, 0x820009ee,
0x5a0029ee, 0x740009ee, 0x540069ee, 0x540006c9ee, 0x640004e9ee, 0xe8000509ee, 0x208000229ee, 0x114001a49ee,
0x124001269ee, 0x268001409ee, 0x5400006c9ee, 0x6400004e9ee, 0xe80000509ee, 0x2080000229ee, 0x1140001a49ee, 0x1240001269ee,
0x2680001409ee, 0xa8008029ee, 0x108010049ee, 0x148120009ee, 0x214340069ee, 0x448480009ee, 0x10800010049ee, 0x14800120009ee,
0x168000a0029ee, 0x24800240009ee, 0x21400340069ee, 0x44800480009ee, 0x108000010049ee, 0x148000120009ee, 0x1680000a0029ee, 0x248000240009ee,
0x214000340069ee, 0x448000480009ee, 0xc80990800019ee, 0x2482490800019ee, 0x26814d0800019ee, 0xc80992800019ee, 0x4100412800019ee, 0x2482492800019ee,
0xa80d54800019ee, 0x1481294800019ee, 0x1680ad6800019ee, 0x2a03540800019ee, 0x3a01740800019ee, 0x2a03542800019ee, 0xc800990800019ee, 0x24802490800019ee,
0x268014d0800019ee, 0xc800992800019ee, 0x41000412800019ee, 0x24802492800019ee, 0xa800d54800019ee, 0x14801294800019ee, 0x16800ad6800019ee, 0x2a003540800019ee,
0x3a001740800019ee, 0x2a003542800019ee, 0xc89908000019ee, 0x24a4908000019ee, 0x2694d08000019ee, 0xc89928000019ee, 0x4104128000019ee, 0x24a4928000019ee,
0xa8d548000019ee, 0x1492948000019ee, 0x168ad68000019ee, 0x2a35408000019ee, 0x3a17408000019ee, 0x2a35428000019ee, 0xc809908000019ee, 0x24824908000019ee,
0x26814d08000019ee, 0xc809928000019ee, 0x41004128000019ee, 0x24824928000019ee, 0xa80d548000019ee, 0x14812948000019ee, 0x1680ad68000019ee, 0x2a035408000019ee,
0x3a017408000019ee, 0x2a035428000019ee, 0xc89900000019ee, 0x24a4900000019ee, 0x2694d00000019ee, 0xc89900000039ee, 0x4104100000039ee, 0x24a4900000039ee,
0xa8d500000059ee, 0x1492900000059ee, 0x168ad00000079ee, 0x2a35400000019ee, 0x3a17400000019ee, 0x2a35400000039ee, 0x1010010800019ee, 0x1010012800019ee,
0x1010014800019ee, 0x1010016800019ee, 0x4040040800019ee, 0x4040042800019ee, 0x4040044800019ee, 0x4040046800019ee, 0x1010108000019ee, 0x1010128000019ee,
0x1010148000019ee, 0x1010168000019ee, 0x4040408000019ee, 0x4040428000019ee, 0x4040448000019ee, 0x4040468000019ee, 0x80800019ee, 0x400000005c9ee,
0x80000038019ee, 0x980000028029ee, 0x800000005e9ee, 0x200000000b09ee, 0x400000000b29ee, 0x800000000b49ee, 0x1000000000b69ee, 0x4000000001609ee,
0x8180000039ee, 0x80078080000049ee, 0x100008080000039ee, 0x100000000005c7f8, 0x20000000038017f8, 0x200000000005e7f8, 0x100000000000b27f8, 0x40000000000005c7f8,
0x8000000000580017f8, 0x80000000000005e7f8, 0x20000000000000b07f8, 0x40000000000000b27f8, 0x80000000000000b47f8, 0x100000000000000b67f8, 0x400000000000001607f8, 0x8000000000000000b07f8,
0x10000000000000000b27f8, 0x20000000000000000b47f8, 0x100000000000000001607f8, 0x200000000000000005827f8, 0x2600000000000000006827f8, 0x400000000000000005847f8, 0x800000000000000038017f8, 0x9800000000000000028027f8,
0x800000000000000005867f8, 0x200000000000000000b007f8, 0x400000000000000000b027f8, 0x800000000000000000b047f8, 0x1000000000000000000b067f8, 0x40000000000000000016007f8, 0x80000000000000000005827f8, 0x980000000000000000006827f8,
0x130000000000000000000027f8, 0x130000000000000000000047f8, 0x80000000000000000000b007f8, 0x100000000000000000000b027f8, 0x200000000000000000000b047f8, 0x20000000000000000000005827f8, 0x260000000000000000000006827f8, 0x40000000000000000000005847f8,
0x80000000000000000000580017f8, 0x80000000000000000000005867f8, 0x20000000000000000000000b007f8, 0x40000000000000000000000b027f8, 0x80000000000000000000000b047f8, 0x100000000000000000000000b067f8, 0x4000000000000000000000016007f8, 0x20000000000000000000000005867f8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x8000000000000000000000000b007f8, 0x10000000000000000000000000b027f8, 0x20000000000000000000000000b047f8, 0x40000000000000000000000000b067f8, 0x1000000000000000000000000016007f8, 0x4000000000000000000000580000047f8, 0x8000000000000000000000007800017f8, 0x8000000000000000000000580000067f8,
0x20000000000000000000000b00000007f8, 0x40000000000000000000000b00000027f8, 0x100000000000000000000000b00000067f8, 0x400000000000000000000001600000007f8, 0x1000000000000000000000000580000047f8, 0x2000000000000000000000000007800017f8, 0x8000000000000000000000000b00000007f8, 0x400000000000000000000000000580000047f8,
0x4000000000000000000000000000b00000027f8, 0x8000000000000000000000000000b00000047f8, 0x10000000000000000000000000000b00000067f8, 0x40000000000000000000000000001600000007f8, 0x100000000000000000000000000000580000047f8, 0x400000000000000000000000000000018000017f8, 0x200000000000000000000000000000580000067f8, 0x800000000000000000000000000000b00000007f8,
0x2000000000000000000000000000000b00000047f8, 0x10000000000000000000000000000001600000007f8, 0x80000000000000000000000000000005800000067f8, 0x20000000000000000000000000000000b000000007f8, 0x40000000000000000000000000000000b000000027f8, 0x80000000000000000000000000000000b000000047f8, 0x100000000000000000000000000000000b000000067f8, 0x4000000000000000000000000000000016000000007f8,
0x40000000000000000000000000000000000b000000067f8, 0x8000000000000000000000000000000000005800000067f8, 0x2000000000000000000000000000000000000b000000007f8, 0x4000000000000000000000000000000000000b000000027f8, 0x8000000000000000000000000000000000000b000000047f8, 0x10000000000000000000000000000000000000b000000067f8, 0x1000000000000000000000000000000000000005800000047f8, 0x2000000000000000000000000000000000000005800000067f8,
0x800000000000000000000000000000000000000b000000007f8, 0x2000000000000000000000000000000000000000b000000047f8, 0x100000000000000000000000000000000000000016000000007f8, 0x108ba14ac8350027f8, 0x80a84d509e100007f9, 0x546aa8400f086909, 0x25933e90c8004938, 0x5406a80003973,
0x1253e08000069a0, 0x2000000000780029ee, 0xaaa80000829ef, 0x4000000000008019f0, 0x213f400000019f1, 0x7c1f800480009f2, 0xe82007d07829f3, 0x10000280000039f4,
0x98000000000000000000000000001819f5, 0x4c000000000000000000000000000000000000005819f6, 0x40000000000000000000000000078000038193b, 0x567400d28059f7, 0x13000000000000000003819f8, 0x77c0056a800039f9, 0x2b200ea5000039fa, 0x124af6b80019fb,
0x400000000000000000000000000f0100000029fc, 0xe800b4c800079fd, 0x75274c800079fe, 0x12ac80000829ff, 0x208079280001a00, 0x97c56a800007a01, 0x3200ea5000003a02, 0x2080079280001a03,
0x40120c94d0003a04, 0x401e8194b0004a05, 0x40742e800003a06, 0x13ac7d500005a07, 0x134a4a8000003a08, 0x767640059003a09, 0x109c00294801a0a, 0x12432a8005a0b,
0x6d492aa8003a0c, 0x6c17e3ca0d, 0x2a0720000004a0e, 0x8200d52ca80003a0f, 0x53208001e4004a10, 0x320b50000005a11, 0x19280e4000000a12, 0x80aa8000003a13,
0xa9a0c956680002a14, 0x10a430f80005a15, 0x9277a14800005a16, 0x55c047ba17, 0x103c02a8382a18, 0x929066400f004a19, 0x13ca6ce8003004a1a, 0x46ad3210502d2040eaaea1b,
0x4ab13320502c04ecea1c, 0x200161e538382a19, 0x1000001000000000000000000000000000000000990b092554687a1b, 0x83ec2e1a1e53805a1c, 0x49914d252a1e59004a1d, 0x10242e1a1e53805a1c, 0x1012e1a1e53805a1c, 0x1000001000000000000002c000000000000000001f21600554242f97e,
0xa55401b3fa1b, 0x20000001a7700aa6bee1ac941281a1e, 0x1298faee01a4e805a1f, 0x20000000000000000001dc24d4dbd5546e81a1e, 0x13b806bdb64639a86a20, 0x12985570905b7aaa8481a1e, 0x29282c662a1f, 0x94a6ab802a20,
0x2ad00161529555c03fa21, 0x4000000000000002a35742f848, 0x10000000040000000000000606b61f42f848, 0xeb54161af849, 0x1000000000a69dca94aaa3742f84a, 0x8b21552546ae81a22, 0x2024061e53805848, 0xa800f52954092af84a,
0x5c99d1555674c00000ce84b, 0x2000000000000000000d4d01e635256c1842f84c, 0x2000000000000000000d4d01e552555c1842ad84c, 0x1729aae1e0cf97e, 0x4f0d30f05b6baa848184b, 0xaca00552954092af84a, 0xca6542c80ad84c, 0x2000000000000000000d653001abdd555c0c2f84a,
0x20000000000020000000c080b492aaa2fc2f97e, 0x9e1a61e0b61aa848184a, 0xda5248c0fa184b, 0x43493ae07d4d97e, 0x1d004593ae07d4d97e, 0x20000001fa018032a14a5d4da1c, 0x1d0015f2ae69cba1a1e, 0x200000002a806dbe5424ba197e,
0x200161e53805848, 0x5646558000384a, 0x323bd567a8000197e, 0x191f46a12a0ab20aa80597e, 0x150462d80003a1c, 0x9e7e85c340b004a1d, 0x4028c0395002a1e, 0x106e80601cda812197e,
0x65c03a2800003a21, 0xb8374e1a0d79004a23, 0x106e80601cf812197e, 0xa42402a8121a23, 0x200fa1740f5002a24, 0x6de1aa0d79004a25, 0xfaa8a48a17540b004a26, 0x532990000003a27,
0x540de546fada8061000a28, 0x106816a01cf8121a29, 0x14abc3380004a2a, 0x52b71a83064a001f26a2b, 0xf8781e01cf8121a2b, 0x10663770a974001f004a2c, 0x22846faaf20b2506f80b26a2c, 0x12aa8a6b00007a2d,
0xaa946b280005a2e, 0x11433b81201cf8121a2b, 0x4005c039004a2c, 0x10681e01cf812197e, 0x411dac95414039004a2b, 0x26bdac95414039004a2b, 0x200000000000000000000000000000000c1af80201cf805a2f, 0x106a81601cf805a30,
0x4035c0395002a31, 0xe94ba0a0d79004a32, 0x107381e01cf805a33, 0x106ac0a01cf805a26, 0x10681e01cf805848, 0xb400a12ca807848, 0x98e99000000197e, 0x3ee0d0ce800003a25,
0x1514016a0182a26, 0x434000995002a28, 0x8000000000000000000000000000000000a00000180080007819c1, 0x421e95001e0009c2, 0x2a280080829c3, 0x10000000000000000b51aa0b9c4, 0x52001e90241ca2f, 0x546ca30,
0x40000000000000000005800018c9, 0x4040002aaca33, 0x4056fa54be04d4ca34, 0x33a1ec000b952a35, 0x2e50153056a0c941de3a36, 0x1712395d75a5970322aaaacca37, 0x321aaa34378aad0f22aeaea38, 0xbf52ad70322aaaaaaca37,
0x4990d550aaa0003aaaaaea38, 0x12d2ad70322aaaaaaca34, 0xbda0ef0154801a39, 0x2000000000f9d912a1bf52a592ea5ceaa3a36, 0x1537b5406a982a3a, 0x433a24f5a85cf706e4aaaaaca3b, 0x108d42801a3c, 0x105f44ca997ee161cc9590a3d,
0x19d32fdc0d2982a3e, 0x409adecb206194dc7a3f, 0x98018a175e2aaaaaaca36, 0x8000000000019c2da820a5eca3a3f, 0x8018a175e2aaaaaaca36, 0x2a060002aaaaaaca40, 0x52060002aaaaaaca41, 0x2060002aaaaaaca41,
0x2175e2aaaaaaca36, 0x54a3554e2be9d7c290974a3a42, 0x2a501dfa7579af8af65aaca43, 0x5674077e9c33184af65aaca43, 0x400000001ea5025ba7517f54aeeb21aaca42, 0x12800000003d6740174e1f54aeeb21aaca42, 0x2b1c950801a43, 0x206c1a1283a44,
0x80000000001c2ebed664a0d82a45, 0xee80286af28724acaaca46, 0xacec855508de18c2670943a5a47, 0x101d6a841741a48, 0x159d902aaa2ded21bf9332aaa5a49, 0x159d902aa3ded21f5eeaab21ca47, 0x4000003a6eefec32a8a6faaa5a49, 0x12836a87a4a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0x8028275e2aaaaaaca42, 0x40003e4200eefec32a8a6faaa5a47, 0xaa86002555006a49, 0x12ca1a02094c2c3a4b, 0x20007a55555ec2c8b70c32926eaaaaa5a4c, 0x4557b0093abcc602a5a4d, 0x8275e2aaaaaaca42, 0x75e2aaaaaaca47,
0x7c33b256cad81725ae1cc9590a4c, 0xb5ea052543aaca4d, 0x9fc105e2aaaaaaca3f, 0x8000000003da12a352ad75a5ed43a4e, 0x8aad05e2aaaaaaca4f, 0xa6c0a9283a50, 0x209655dd42a176acc9cd0801a51, 0x674dcad5550d2fae3393bde826e9b54a51,
0x674dc0aaa8b7d49bc7ed3759d5754a51, 0xbd6740416ff4defbef79595b50ca52, 0x1900137c200427a53, 0x10002ca00d5ff6639286f2aa7a54, 0x2000fdd90aaa1955d3f659286f2aa354a54, 0x372169640e1b07e0421a55, 0x2000194dc0aa8f74e9bc7ef79595b50ca51, 0x100514105e2aaaaaaca51,
0xdb804a4de3f26421a52, 0xc841e4c8cde3d65a54, 0x2000000000e56ec03f9bce8225fc3a55, 0x4d6f577ed032982a56, 0x414c9402d2000a57, 0x155557b2825bfd3651e4aaeca56, 0x114105e2aaaaaaca3f, 0xaaaabd9412d2f263944bbcefaaeca4f,
0x4e7f086aab427a51, 0x10000755908534efe5578fd56ea57ca49, 0xaaaabd85037b4863f55bceadaaeca49, 0x55555eca08eaf0251e4aaeca4f, 0x566c01ed218fd564aaaaaca49, 0xa946780caa000a4f, 0x2000f59d90aaa1a5fca1b41379559b54a54, 0x2000f59d90aaa1a5ed218cb3795555b54a55,
0x2f494957ff73bc847f8ab25ca56, 0x400097a946a9277f2abc7eab759d7ca51, 0x10007acec8551ef690c7eab79595b50ca55, 0x2f528d5536a96c357801a56, 0x14ac8006d218fd564aaaaaca49, 0x14edd941029d5e07cea55, 0x10007acec8551efe50c7eab795db50ca51, 0x100074acec81551efa70c7eab795db50ca51,
0x10505e2aaaaaaca49, 0x12400000347378fdeeb25ca51, 0x20003fdc058e08fdeeaaa34ca4e, 0x105e2aaaaaac8c5, 0xa96448c0ea58c6, 0x47c84000075528c7, 0x37600003aace8c8, 0x17aceb5aaaa6b633cdaa5a075f548c9,
0x17aceb5aaaa6b637daa5a075f548c9, 0xbd6744aaa9bcbe9e7efec13a754a4e, 0xce80a9bce9a6ed520d7d9f54a53, 0x674054de75776a96bc37d95b54a53, 0x561537d4a000a54, 0x5eb3ad6aaa9f8d2f6a96bc37d555b548c9, 0x12a7c200427a4e, 0x10e74d6d5553052f6a96bc37d555b548c9,
0x7d4a02a7fa2fdad834ea5a55, 0xface895553052ff6b60d7d55f54a55, 0x8e7640cbad8dfff604d5faaeca56, 0x56f3a25554dd55dddf6a96bc1375995b54a58, 0x129b81557052f6a9694d72adaaec8c9, 0x19d132a6f2bf7776a96bc37d95b54a53, 0x270fe0bed52d29a4aaaaac8c9, 0x12c1564237876ec132b25a53,
0xa9e95f210154dc27a58, 0x97a61d64206dced0def2b321a53, 0x1387f1f6d697de4aaaaac8c9, 0x11c9f81f528b0d6a3a53, 0x439d32cae169280354a59, 0x8b502eb543aaca5a, 0x2d59d12aaa60a5fd363017d55f54a55, 0x5ab3a25554fc697f52b66f4137d555b54a55,
0x56f3b22ecb82ff4d8e74d72adaaeca56, 0x94dc0aab8297d352b674d72adaaeca55, 0x478e3de2aaaaaac8c9, 0x14c8681a37abd6a3a55, 0x820129d3926d52b2b3aa1a56, 0x2aaa2640001cea59, 0x101f3a00005aaeca5b, 0x321aa0003aaaaaca5c,
0x8e3de2aaaaaaca5d, 0x114184aed78003a5e, 0x97e74c3aaa9f8df2159552fc59555f54a5f, 0x3e382a6b50e9869501aa5a60, 0xf8e0a9dcaaa87d5e9501aa5a60, 0x1ff59d132a7e37a565540d5f590a60, 0x114d6a0818082a61, 0x7e74c3ca982fb7c8cbed3f555f590a58,
0x10ce01e95007a5f, 0x109c156437b4a39db1aa3a60, 0x12987f1e4c8cbeff53acaaca58, 0xace8995312fa595ce966bf590a3d, 0x8f015e2aaaaaaca3d, 0x190b3aa3554000355550a58, 0x32264202a0001aaaaaea58, 0x402a0001aaaaaaca58,
0x9a49655ccdeb42baa3a60, 0xcebeae4196595cdeb42baa3a62, 0x2001015e2aaaaaaca5d, 0x1015e2aaaaaaca5d, 0x47ba006946ab1aa3a60, 0xeee80692355abd6a3a63, 0x3a483b50a92b6a554104a64, 0xce98b571a4b4bef7555957ca64,
0x774c2c3d9237abdc2aa3a63, 0x33a6e56ac8f2e465f7daefecca63, 0x1000de2aaaaaaca63, 0xbbdae5002f90ca64, 0x5e2aaaaaac8c5, 0x21f1b8140c986c1ebe741a58, 0x20408e5ec6f1eca951aa3a65, 0x2fe18e42378f654a933aa3a65,
0x10000e74dc12aa86f0254a826f3aa3a66, 0x80000495f235a0982a67, 0x46f1dfba2843a68, 0x4680001eb21bc793bfc26eaaaaaa3a69, 0x54b20954a25aae7699ebd0a6a, 0xd9d5ad5550de009bcb54a6b, 0x1b72c81953f1be41738f5e76f590a6c, 0x15861a309c739554fd32aaaa3a6d,
0x1b3a895553047a009bcb54a6e, 0x20006109640ca982f96ab9def3b5555f590a6c, 0x1f0ce89f90e4b5f6dae4acaaca4c, 0x321d2d5d2b7c2aaca4d, 0x3ab20be0bddeae77824aaaaaca6d, 0xdbce89ff1bdc3738f41f5acaaca6f, 0x36e1512aaa7e3782554fc2d5b54a6b, 0x7c6f1411e2aaaaaaca37,
0x82f1411e2aaaaaaca3b, 0x2b2806e94a370ba5a69, 0xfebbc86393f036b3b28f5e6f2b2a3a58, 0x32aef218e4fdfdb6b3b28f5e6f2b2aa1a58, 0x13adefb45303c21a65, 0x655de431df95b6b3b2bc1795957ca58, 0x33a60a1b453b2bc1b553eaaca58, 0x33a60a1b4537bc1b553eaaca58,
0x1900751aa5a6b, 0x1f00215342a5a6c, 0xeace89ff2b4556bc1f53acaaca40, 0x433a27c368aad1d8633acaaca39, 0xadca0f2e066cee72d82f23aaca4c, 0xdfadd85a3680d54a4d, 0x210ce89ff2b4556bc1f53acaaca40, 0x8f1411e2aaaaaaca39,
0xbd7dc6aa854d2fabc1741a3b, 0xe957ae0001a40, 0x3a15918da0d51aa3a4c, 0x2b2ef218d542a6da431b9b2b25a4f, 0xe9546728007a58, 0x2043d2a8ced9084b56427a69, 0x5676410aaa986d0c31ba826eaaaaaa3a3b, 0x8f051e2aaaaaaca39,
0xbb81463c8235a98f3aa3a3b, 0x323dce84bbe741a46, 0x159d1aaa7e378f6305e6f2b2a3a3b, 0x19d30eaaa7e378f6305e6f2b2a3a3b, 0xa9e95f22c05c27a4b, 0x1ffff19e756d5855acaaca4f, 0x4726f23d8e35e6f2b2a3a53, 0x4727e32d8ed05e6f2b2a3a66,
0x3fe0bf56d041f53acaaca4f, 0x2f3a694bae38e7a98f3aa3a66, 0x4a61fc178ed041f53acaaca3b, 0xcec8215550de4c8d6025a4f, 0xa9492a81ae55a8dfd0a69, 0x2b79d12aaa7e33cc8e55a98f3aa3a66, 0x6564c19d818082a6a, 0x1959304b606b50d6a3a6d,
0x813fd140d6025a6e, 0xbce9875553f1be417282f379595b54a66, 0x56f3a25554fc67925cab51aa3a6f, 0xce987953f1bc97282f3f59f590a66, 0x94c3f82f03041f53acaaca3b, 0x9faaa84a59b58950b2aa1a4f, 0xace895553f7f68f6305e6eaab2aa1a4f, 0x42aaabb2c8003a66,
0x674c3aaa9fbfb47b182f37555955754a4f, 0x2a7b25818082a53, 0xce98755532fb47682f37555955754a4f, 0x33a6e085554c3693235a86755b54a65, 0x11e0062aaaaaaca39, 0x12400058c05692f4a86fab23a3b, 0x920001e74dc12a8ed074a876aaa3d0a3b, 0x4cfb2503b2ee9b2b25a3d,
0x80000000079d3704aa4ac9b2bdd6f2aaaa3a3d, 0x4000120000f9d3704aa4ac97bc17555957ca3d, 0x80002490000f3a6e09540c1de0daacfecca3b, 0x775dc05dd7e1ec6082f32aa3a3d, 0x55dcc93b82d25a082eaaaaaa3279, 0x674c7b82d05041b5555fd0279, 0x200022aaaaaac279, 0xa4240e0161a3b,
0x22aaaaaaca3d, 0x9c67ca85a4d, 0x12432a85a4f, 0x1901cd081a65, 0x3250015a12957a69, 0x25c940030090ca6d, 0x249401e1801a6f, 0x81d132a0005aacea70,
0x10250aaa0005aaaaea71, 0x33a0078c000b552a72, 0x4060004aaaaaca71, 0x2e0032a0007eaea73, 0x808d49b2a0007eaea74, 0x20004aaaaaca74, 0x10e34320003aacea75, 0x20211aaa0003aaaaea75,
0x200360003ccea76, 0x4020005aaaaaca75, 0x150900782b57ca77, 0x4000064aaaaaca78, 0x400006aaaaaca5b, 0xaaaaaca5c, 0x66d5c2aa80ef1e6acaca75, 0xdb804a4de09325ca52]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x36ae15540778f7e9acaca52, 0x19b570aaa03804acaca78, 0xc9e19325ca79, 0x324dda41505855406acea7a, 0x6d5c2d80a0d7e9acaca52, 0x850855501f4065acea7a, 0xdab85b01405e9acaca52, 0x403c9400003952a78,
0x32a10015a129b52a7a, 0x15b70015a05aeca7b, 0x8db37600005acea7c, 0x439b5712a04803acaca7c, 0xc832a10aaa0007acea7d, 0x19b570aaa04803acaca7c, 0xdab85b0007e9acaca52, 0x20ac24c80003a7b,
0x84855d536554070090ca7c, 0x19577512e038029aeca7a, 0x13bb06c2a7baa80003a7d, 0xdd85b0007e9acaca52, 0x5c1ed54800001a7a, 0x8c6d54800001a7c, 0x13ac02a2c80003a7e, 0x4075ddb3b21554000f52a7f,
0x5c39d370aaa0007acea7f, 0x83f7791baa2c80003a80, 0x3e1eddc024c80003a81, 0x7e40024aa80003a82, 0x80ec833b21554000f52a83, 0x19d370aaa03804acaca84, 0x84e0940075004a85, 0x1017f7d940075004a85,
0x32fbd912a05a800acea86, 0x83fbeca003a802cea87, 0x1d370aaa038039acaca86, 0x439d370aaa00069acac9f7, 0x6419d90aaa0007acea7f, 0x19d370aaa00069acac9f7, 0x249401e002a7f, 0x1d370aaa00069acac9f7,
0x12e5de40000b0ca83, 0x11814953ed54000f52a86, 0x4060006aaaac9f7, 0x2285c24c80003a52, 0x469c3d7750aaa03804acea71, 0x9c37d750aaa03804acea83, 0x9becca8325ddd4c1c80003a87, 0x8ede968000005a88,
0x6e427ae6bf80003a89, 0x17d1ef6c9777536554090141ca87, 0x2fa076c37777536554090141ca87, 0xaae813bb3ddc0caa80003a8a, 0x3a36c37db0aaa04803aeca87, 0x2fa5d9d98000004a8a, 0x80c37db0b60006acaca71, 0x366a2ed4b1d800001a87,
0x55c2de87aeea1554000f52a8b, 0x23ef43d7750aaa0007acea8b, 0x1502a52d4aa80003a8c, 0x5ec2fcab2eea1554000f52a8d, 0x5f4c9bd33e43252a80007a8e, 0x437db0b60006acaca71, 0x22c99d35a69baa80003a8b, 0x5c27417db0aaa0007aeca8d,
0x3a37417db0aaa0007aeca8f, 0x81417db0aaa0007acaca8d, 0x4d45dad83af600007cea8f, 0x5dcbbd3b05ddec000241ca90, 0x42417db0aaa0007acaca8f, 0x3a1eec1770800001a90, 0x12776c173800001a91, 0x17db0b60006acaca71,
0x9e8de71674000251caca8d, 0x83270aaa0000facaca8f, 0x41e59db0aaa0000facaca92, 0x776f40800001a93, 0x13f499d482eea1554000f52a94, 0x8039db0aaa0000facaca92, 0x1d2ed2ffd50aaa0007acea94, 0x11eec770800001a95,
0xed85b0007facaca71, 0x2a07db39f264000241ca8f, 0x80c353795512a001a3caca8f, 0x4997912a0007acaca92, 0x41dee82feaa1554c000d52a91, 0x46ee82feaa1554c000d52a91, 0x6740e0d8000352a94, 0x46a47f550b260006acea91,
0x20006aaaaca91, 0x292e74009700c1ca92, 0x85972a06f203802acaca96, 0x148395003d216157ca97, 0x42eb4f6aaa02aa0005aeca98, 0x85796aa0aaa03802acaca96, 0x42cf9720ef20005acea98, 0x8579720aaa03802acaca96,
0x23cc1e8000030ca98, 0x3635012aa6007d7006a99, 0x2a300832aa6007d7006a9a, 0x4e4ce955b2aa6007d7006a9b, 0x85797212a03802acaca96, 0x879f0721a0005acea9c, 0x2132032a03802acaca9d, 0x1949206be0005acea9e,
0x1909501c03facaca96, 0x12a8aa02b21fc1c100552a9b, 0x25901407541c10050ca9c, 0x173b00f4665dd80003a9d, 0x1060309501c03facaca9b, 0x85d17612a0005acaca9c, 0x85289551276a00095f0ca98, 0x100509501c03facaca98,
0xa922dd6429da80001a9b, 0x200000000000000000000000000000000084baa893b501c035d57ca9b, 0x209c06aa800003a9c, 0x49503dd55429da80001a9d, 0x109501c03facaca98, 0x23546a800003a9b, 0x101901d01c03facaca9e, 0x1dd1dc15540adb80001a9f,
0xed83fa065540aabb80001aa0, 0xed87ba0555540aae80001aa1, 0xed8b7a04dd540adb80001aa2, 0x1901d01c03facacaa0, 0xf83950bee03806157ca97, 0x76495d032aa05dcdc07006aa1, 0x106c20dd5409dc80001aa3, 0x10190d01c03facaca9e,
0xb8b7d032a120380357caa1, 0x45be81912501c039d1caca62, 0x1db3cc0d540a9aab80001aa1, 0x190d01c03facaca62, 0x3a02165400001cea96, 0x4c0fdadaa000d21bec1ca9f, 0x4c5ad87513ee038b241ca9f, 0x10767a00d6dc0700c1caa0,
0x4c5f87512b6e038b241caa0, 0x367a00fdc0700c1caa1, 0x1090d01c03facaca94, 0x17026fa7bca800003a98, 0xaaaaca06, 0x4913a1543daa80003a62, 0x2e2dec000070ea94, 0x8606d4d5c0adb800001a98,
0x10c5abb8155357f7c80007a98, 0xa94172f00003a9e, 0x490aba154d5c2aa80003a98, 0x10aba154d5c2aa980002a98, 0x6cd45db800001a9f, 0x4906fa0554d5c0aaa80003aa0, 0x7cf57d02aaee7baa980002aa1, 0x1f13a0554d5c2aa980002aa1,
0xf89d0aa6ae155c000b1caa2, 0xe89d02aa6ae5daa980002aa3, 0x837d02aa6ae6aaaa80003aa0, 0x74fbd02b6e69baa80003aa4, 0x1d13a0554d5c2aa980002aa0, 0xdb5426fa1543daa980002aa3, 0x408e128000003aa5, 0xcee92be7ac80003aa6,
0x179d822ea93e59baa80003aa7, 0x1126ae16c0000cacaa8, 0x10a4001ad80005aa9, 0xf819b0ea6ae5daa980002aaa, 0xf89b0ea6ae5daa980002aab, 0x175716aee6c80007aac, 0x3e5c940240041caad, 0x852b214e996d71e554340041caae,
0x420322403c005aaf, 0x7cf75b0ea6ae155c0006caab, 0x152854a680007aac, 0xf855b0ea6ae155c0006caaa, 0x29f6b40240041caab, 0x855b0ea6ae155c0006caaa, 0x1053570b600079cacab0, 0x17908f61254d5c2aa80003ab1,
0x17908a7661d4d5c2aa80003ab2, 0x92ab6d80007ab3, 0xce8692be7ac80003ab4, 0x179d24f7cd3b0aaa001a51caca8d, 0xbc853d166ae155400011cacab2, 0x149402c5180003ab5, 0x20bbe8a7615155dc2aa80003ab6, 0x24836b800001ab7,
0xbb873b3f254d5c2aa80003ab8, 0xb8d3d166ae155400011cacab2, 0x572324d62dab800001ab9, 0x572714ecfc59357f7ca80005aba, 0xb5565180007abb, 0x8642ba29d9fee854ec2aa980002abc, 0x10df8453b3f254d5c2aa980002aba, 0x429f6ed98000000cabc,
0x852b210ce9f92aee1554340041caae, 0x437e14ecfc9535712e00027bccaae, 0x40c24d4140000aaacaae, 0x8faa04ecc0e2aa980002ab2, 0x1590a7661edc22aa980002aba, 0x13b5027662ddc22aa980002abd, 0x3e4dff89002e806fcabe, 0x7429d9875770aae00079ecabd,
0xabbe8a765155dc2aa80003abe, 0x212ce92125462daa80003abf, 0x1577027663155dc2aa80003abe, 0x424d4140000aaacaae, 0xf8643f61254d5c2aa80003ab1, 0x1790a7ce2c842aa80003abd, 0xf8643f6254d5c2aa80003ab1, 0x65faa50a424a80aa980002abe,
0x7ffddc32f592aefe3a80005ac0, 0x2b2bb21fb3f255dc2aa980002ac1, 0x5641ad9f92aee155c0006cac1, 0x4ed7643f61255dc2aa980002ac0, 0x3a0d6cfc95770aae000b2fcac0, 0x27c834b2ba155400800fcac1, 0x23824293ac2, 0x2148007b003ac3,
0x25b80bf70005641a2bccac4, 0x835b30ea6a0a0007baacab1, 0x8525009141a957ac0, 0x230756cfcac4, 0xb8c7592a6ae006800baacac5, 0x4d4140000aaacaa8, 0x11c16a96800001aae, 0xf941b5d0a4efe3c80003ab0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x56ece155d95509e5c2aa80003ab0, 0x13bb06d7404aa80003ac6, 0x100000100000000000000000000000000000001eb3a0edd5d80002ac7, 0x6ec6a155d95509e5c2aa9800029aa, 0x8ea1a64aaa3f800001ab0, 0x1bb07f42142aa80003ac7, 0x1dbbf550945181aa980002986, 0xe96aae164c0000ce986,
0x8642add37687564fc2aa80003987, 0x56fde659724e5c2aa800039aa, 0x44df9272e15540007cab0, 0x17908f6124d6c2aa80003ac8, 0xc8453b3f24d55c2aa980002a8e, 0x1ddb551fc000241cac9, 0x2f2d4e9f926aae155400341cac8, 0x642e9f926aae155c0006ca8e,
0x2b938fbed1d800001aba, 0xad847b3f2d55c2aa80003ac8, 0x13b08a7672e5f800001aca, 0x9d8576767e5ad800001acb, 0xd8453b3f2d55c2aa80003ac8, 0x56fde79724e5c2aa800039aa, 0x209c006aa80003acb, 0x56fc19f9272e15540000bcc9aa,
0x2174fc9355712e0007bcc9aa, 0x10cb972e00006fca8e, 0xc865e7524d6c2aa80003ac8, 0x42bddb52d6c2aa80003acc, 0x2013d4140000aaac9aa, 0x19f0974ceb3a12bdc4a980002ab0, 0x1518652959d0aaebdc2aa980002acd, 0x865204fd453970aae00162fcace,
0x41fd26eca142aa80003acf, 0x21059d4843ec0bd002ad0, 0x13d4140000aaac986, 0xaaba8494afe0adda80003ace, 0xc8542aa72e15540001cea9f, 0x1903b09556dc2aa80003aa4, 0xd85fb155fc2aa80003ace, 0x214802c7003ad0,
0x40ec25553970aaa001a3ecaa4, 0xba8abe1cc05aa80003ad1, 0x54140000aaac986, 0x411853bb70aa7baa800039f7, 0xd9efa8aba0a85400051caca9f, 0xc853b9a6ea155400011cac9f7, 0x10461909ed9cb92ba155c0006ca8d, 0x52a5b70aa7baa80003aa4,
0x642dcd3750b6000f1cac9f7, 0x5a997120000d7ca8d, 0x76f419db1e54dc4aa80003ad2, 0x6fdf2a31e54dd42aa80003ad3, 0xede976402adbaa80003ad4, 0x3766c8055280005ad5, 0xd8551b92a6ea155400017cad6, 0x7765cd3b001e0b50fcad7,
0x2dbbb70aa7baa80003ad8, 0x129a5b16a7baa80003ad9, 0xd853b9a6ea1554000109caca52, 0x42dcd3750b6000f09cac9f7, 0xc86a9a6ea15540001cea52, 0x10bc10000003ad4, 0x1dbb50ca49009cda98008082ad7, 0x26d855552761254dd42aa980002ab2,
0x16a40007005cada, 0x12c734c240000aaacab2, 0x6ed490800001adb, 0x2a4d9b3a25644aa80003adc, 0x3617403d8035002add, 0x3616ceea92b2a15540000fcadc, 0x1b36775495950aae0007fcadc, 0xa9364a94013baa80003ade,
0x20134c240000aaac9f7, 0x2a50b1caa2dbaa980002a52, 0x5e90a871caa7baa980002ab2, 0x12cfad0000003adc, 0x2d0d85df02ea7baa80003ade, 0x136d2ddb52d4dd42aa980002ade, 0x976a352d4dd42aa980002ade, 0x1529af1caa7baa980002adf,
0xd85532750caa7baa980002ae0, 0x10aa352d4dd42aa980002ad3, 0x4db0a87384aa7baa980002ae1, 0x1000000000000000000000366c12c502e0dd5c002c1cae2, 0x40000000000000000000000b6155d53054f3753dd5c002c1cae2, 0xb420587644c80003ae3, 0x1fb4eaa403bab80002ae4, 0x4bf1a96a6ea155c002c1cade,
0x3a500061080002ae4, 0x21b0aa5e350eca9eeaa600169f2ae5, 0xdafc3c7ab2b2d2ea80003ae6, 0x200000000000000000000005b0a8555ebea195950aaa600169f2ae1, 0x20000000000000000000000aba08d4be5a9b8955303c0dd93ae5, 0x448d4b53750aae0016129ecae1, 0x27af2504e30742aa980002ae5, 0xa97c056a800007ae6,
0x2b2995f3cdc21baa80003ae7, 0x642bb3bb52d4dd42aa980002a52, 0x192eceed4b53750aae0016150fca52, 0x10c636be8000005ae7, 0x8c6b93bb1caa7baa80003ae8, 0x32af2504e30742aa980002ae5, 0x21be941df02ea7baa80003ae9, 0x21495327625641da980002aea,
0x3214eed4b53750aae0016150fcae5, 0x97c056a800007aeb, 0xdbf7427fb1976430baa80003aec, 0x833bbaa7fb1965644aa80003aec, 0x10ee5239fb1a865644aa980002aec, 0x321eed4b53750aae0016150fcaec, 0x6cbb328e553dd5c0006caed, 0x6c29dda96a6ea155c0006cad2,
0x42d4f3750b6000f09cacae0, 0xdd84b2ba0001229ecae1, 0x640ec2595d0aaa001a2fcae8, 0x6cf6cc5800001aec, 0x26d9b2760865644aa980002ae3, 0x1b0a77a7ea195950aae0007fcadd, 0x2034c240000aaacadd, 0x1295740249001ae0,
0x150c8d6a8ab2a1554000109caca9f, 0x1019a6ea1554000109caca9f, 0x80000000000000000000000000000001ea07b32a81753fc00341cae1, 0x10001808000004aea, 0x2a6933a256430da80003aed, 0x2a68ab3a25641da80003aed, 0x4c33b25e354aca800001aee, 0xa8a76077cb53753ed400341caed,
0x4c240000aaaca9f, 0x190ba72e49f800001aed, 0xc85d0926aea15540007caed, 0xc80849357512e000b2bccac8, 0x1705ab7acea81d000956cfcaed, 0x1f2ca94243276a7baa980002aef, 0x192ef6d4b35750aae000ea50fcaed, 0x800000000000000000000000000000006f8099d0ba0012a2fcaef,
0xaabca824a616aa0060ea2bccaf0, 0x32176d4b357512e00162bccae9, 0x32177cb357512e00162bccaed, 0x465cad9ebd520000aa50fcaf0, 0x10c6a0ab8c06aa980002af1, 0x6406d4b357512e00162bccae9, 0x3203c240000aaacac8, 0x6421ed680480d56cfcae9,
0x6c2adf927e155400009accaed, 0x3765d9d9cb97e0000d7caca, 0x365d9d9f96b6155400017caca, 0x366ce9cb927e155400009acc987, 0x26d9b3a06fc2aa80003ae9, 0x208790000003aef, 0xe814f6a5f800001af0, 0x7c95265a52e8e3550d5a81e970af1,
0x3ebf365a52e8e3550d49803abccaf1, 0x10ad3c240000aaac987, 0x215eef96b6155400812970aca, 0x2013c240000aaac9aa, 0x203c293aca, 0x115ddcd280003acc, 0x25d9d4b35750aaa001a2bccaed, 0x25dacb35750aaa001a2bccaf0,
0x6c29d4b35750aaa001a29acc75b, 0x2142c240000aaac75b, 0x24982afd7750aaa00412a50fc987, 0x20000000000000000000001c006433aa34014782a87, 0xd824293ace, 0x6c90d4b35750aaa0041a29acc987, 0x8569b164fc2aa80003ae9, 0xed81d98b0aaa0041a29ecaed,
0x226cd0801a0d0ecfcaf0, 0x203c240000aaac75b, 0x2f4933a9341da80003987, 0x17030926ae060007baac9aa, 0x2a726ec1d0bb703c60ea129accac9, 0x556702776a59aba9f6e001610a9acca8b, 0xa8ba077cb357512e001610a9acca8b, 0xa9c9bbb52cd5d4fb703c1a129accac9,
0x4240000aaac986, 0xa55a012d0079aa, 0x42a8dcd590aae0007fca8b, 0x4bb5d9355642aa80003ac9, 0x13a8496eb27baa80003ae9, 0x64bfd906dd642aa80003aed, 0x9cbfd92dd642aa80003af1, 0xda98c6800001af2,
0x4bb5d95685642aa80003af3, 0x212d40800001af4, 0x4bb5d9535642aa980002af3, 0x4d95dd255642aa980002af5, 0x1736520d8c2aa80003af6, 0x42e1ba042aa80003af7, 0x1b386eb2b5aa980002af8, 0x855d9535642aa980002af3,
0x206d6ed4d5912e0007bccaf5, 0x108d42800001af9, 0x42aa4d5912e0007bcca8b, 0x41b8dcd590aae0007fcafa, 0x4b97d95255642aa980002afb, 0x108f40800001afc, 0x4f76a0485642aa980002afd, 0x4b97d906dd642aa980002afe,
0x4b97d9535642aa980002afb, 0x837d95255642aa980002aff, 0x26bbecab6dd642aa80003b00, 0x837d9535642aa980002aff, 0x5b772012d9003b00, 0x4e934da8eeb2155400812970b01, 0x201342c0000aaacb02, 0x6c20194cc80e1000b03,
0x20000000000000000000000000000000e343ad6bcf60198406cacb03, 0x1000000000000000000000000000000071ad4a965e7b0166406cacb03, 0x5c5a9beb5ba4c80e1000b04, 0x435cd590b600079cacb03, 0x80dccc96eb27baa80003b04, 0xfce8eeb27baa80003b05, 0x5cdb5d9535642aa80003b04, 0xb875d95685642aa980002b06,
0x870ca9ab2164c0000ceb07, 0x6d6ed4d5912e0007bccaf5, 0x859575b5685642aa80003b08, 0x5cf9575b535642aa80003b08, 0x499d3b5685642aa80003b09, 0x54c3ac9dcaae95642aa980002b0a, 0x17d3ce7c4800001b0b, 0x2e1d6ed4d5912e0007bccaf5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x5cdb3b3b535642aa980002b08, 0x5cf977d5d6aac800001b0a, 0x33a4c9ab9daaafb5c2aa80003b0b, 0xca9819dcaae95642aa980002b0c, 0xcb873b3b535642aa980002b0a, 0x2d342c0000aaacb07, 0x1083ca8eeb27baa980002b08, 0x83ca9ab2164c0000ceb0b,
0x2934da8eeb2155400812970b01, 0x852500341a957b0d, 0x2e15eed4d5912e00162bccb0c, 0x5433a3cad9da9ab2254c000e970ab4, 0x1342c0000aaacab4, 0x4bb5d9265642aa80003ac9, 0x64bfd9082b25daa980002ae4, 0x25fec852aab2155c002c1cae4,
0x25fec8532b2155c002c1cafe, 0x227642955590b600167aca62, 0x9b21924dd642aa980002ae4, 0x13706fa07fa80003b03, 0x9c1bec96eb25daa80003ae9, 0x15d0007ed806acb07, 0x44ec8532a0e00165aaca62, 0xda6412800001ae4,
0x5c0abbf8576741807003acae9, 0x2e6bcbbccca4a5dc980002afe, 0xb9bfb332a5d92eec0004acb0b, 0x1bf9952ce800001b0e, 0x5c5ec84332b216c0004acb0f, 0x2242c0000aaacb10, 0x41ca168401427004b11, 0x2e1d5d6c92800001b12,
0x429d3700341a12fcb13, 0x2e3c2c0000aaacb14, 0x4142c0000aaacb14, 0x855685aba5d80427004736, 0x1374a555ef65541592ed5c1df20f5d3ec763, 0x42c0000aaac763, 0x1d90c100002a9f, 0x855dd0eaa942aa80003b15,
0xb8c190800001b16, 0x855dd0caa8642aa980002b17, 0x2ba0000f3806acb18, 0xa9462d80005b19, 0x17716efad54e932093806acb1a, 0x5c0dbbeb553a4c80003a81, 0x575cfaa190b6000e49caca81, 0x40e5daa1912a1a0057cb1a,
0x80dfa54b215540024293b1b, 0x56e5daa190aaa0012909cacb1c, 0x361ec0000342cb1d, 0x3266bad9caa190aaa00124fcb1e, 0x3260d6f5ea190aaa00124fcb1f, 0x83f7ecec800001b20, 0x7ec12152800005b21, 0xb6c90000003b22,
0x365dadcf954fd542aa980002b23, 0x2156e547aa190aae000e4fcb1f, 0x2e2ec0000340acb23, 0x205c1a12800003b24, 0x8b6ee02a946aa80003b25, 0xbb85b7caa85542aa80003b26, 0x5d4d75759553e380007b27, 0xa8cfaa190b6000e909caca81,
0x15906fa2aa8642aa980002a8f, 0x9da8133b2b7a80003b1c, 0x12dcdf45557b912e073804cca8f, 0x3ae0340000aaaca8f, 0x193f26ce553f90034124fcb1c, 0xd9fa4eb99550cf8f603c803a5330c, 0x8521b93ea8642ab81e099d50fc30c, 0x460340000aaac30c,
0x469d852aa190b6000e4daca81, 0x234eedc3aa190b6000e4dacb14, 0x4eecfaabaaa25434001cb1f, 0x27690a94e0d80005b20, 0x15376cce1550c800001b26, 0x12469da42aa1550aaa00124baacb20, 0x4e0340000aaacb14, 0x5cf0cb97e00006fca8e,
0x20340000aaaca8e, 0x855d956aa98c2aa80003b15, 0x855d956a8642aa980002b15, 0x855d9067642aa80003b1f, 0x190abb209642aa80003b20, 0x12855d94c9642aa80003b26, 0x42aecab7de42aa980002b26, 0xa81571cafba942aa980002b28,
0x3ae1a96800005b29, 0x3202efab7800001b2a, 0x4085438000003b2b, 0x855d9515de42aa980002b28, 0xe8c094c80007b2c, 0x855d95909b8642aa980002b2d, 0x842765490800001b2e, 0x1915d520202a980002b2f,
0x855d952de42aa980002b26, 0x215764f7912e000b2bccb26, 0x2a07ed5b77215540012970b2d, 0x7ec192800001b30, 0x494daa55a00006fcb31, 0x42addab4b215540000bccb2d, 0x21eec1770800001a90, 0x9d9296a9642aa80003b31,
0x855bb04b215540000bcca90, 0xa8152aa9edde42aa980002b1e, 0x532d0a435ab80002b28, 0x547755bb950a642aa980002b2d, 0xa815bb5585e42aa980002b1e, 0x494daa8500006ccfcb2d, 0x224b50542800001b31, 0x10ab76ab0bc85570007ccfcb2d,
0x540add9d8cf2155400093cb32, 0x1306b77a0842aa80003b33, 0xb8ea1254163a80005b34, 0x2d4de810050014ccfcb35, 0x9936b766ea4c85570007ccfcb34, 0x83fb24a00006fcb36, 0x10e65cfde810aaa0000ccfcb37, 0x42a94f7912e000b2bcca90,
0x54797d9524de42aa80003b2d, 0x1597fecab6d5e42aa80003b33, 0x2a3cbecab7de42aa80003b33, 0x2a7becab7de42aa80003b34, 0x55c1fd26746aa80003b37, 0x151e5f641f790aaa07804aacb38, 0x2a7bec83ef215540000baacb34, 0x4e4ddab4b2006812970b38,
0x54f7283ef215540000baacb38, 0x1f016b400005cb39, 0x9d9a504b2155400800fcb3a, 0x837283ef215540000baacb1c, 0x1f75909df65647b727da980002b3a, 0x54797d95585e42aa980002b2d, 0x2b712ef2a49bc800001b3a, 0x54f7d95585e42aa980002b3a,
0x4494295993ec3427004b3b, 0x5642537d9d54bbc9f6e0e13804ccb3c, 0x6540400c0000aaacac8, 0x36a3b9becbc2f225c0002ccb2d, 0x540400c0000aaacb26, 0xe94075d80002b2d, 0xa8a7f77a33c855703c0d2fcb34, 0x1f75d6ebadacafbc4a980002b3a,
0x54000c0000aaacb34, 0x1f4987a4c89500206ecfcb38, 0x10e7ed000aa80003b3b, 0x4001c0000aaac75b, 0x98c9559904b27baa80003a90, 0xe8f6bb209642aa80003a90, 0x17702bb209642aa80003b1c, 0x3b23bacce97de42aa80003b20,
0x1771ff674bef216c0004acb20, 0x2ee3fec83ef216c0004aca90, 0x7641772e94a6e7baa80003b0b, 0x5dc977dd929642aa80003b20, 0x54ddc377d265de42aa80003b38, 0x2ee4eece97de42aa80003b0b, 0x5dc977dd696422aa80003b3c, 0x54dc2ec83ee0e06804aacae9,
0x5dc2ec83ee0e0007baaca90, 0x1716efab7800001ae9, 0x40400c0000aaaca90, 0x5dc7b575b04b215540012970b0b, 0x5dc9d75b54a9642aa80003b1c, 0xbb81575b04b215540012970b1c, 0x4f737d5fd2a590aaa001a2bccb2a, 0x2ee3dadd82590aaa001a2bccb0b,
0x5dc0add82590aaa001a2bccb0b, 0x4087837601e1f9003b1c, 0x96e6fdd825900341a12fcb25, 0x89b24a006800fcb2a, 0x27e8aa63eee42aa80003b38, 0xbb85bb04b215540000baacb0b, 0x2e02ad0000003b38, 0x3a505f4a0000d80d55565e,
0x2e6d9d9d83ef200006baac65e, 0x2b90ba16431aa80003b3c, 0x5dc0e9d83ef215540000baacb3d, 0x5dc739d83ee0e0007baac65e, 0x20482c0000aaac65e, 0x5c5b8d42800001b0b, 0x54dd29554a9a3f4c80003b3c, 0x9eee94aa84dd57f2d4aa80003b3c,
0x10a41ad80005b3d, 0xbb8f6b772a4c897000b6cbccb3e, 0xa9b8cf2aeb49463c80003b3f, 0x2ef20cabfea4c6be3c80003b40, 0x5dc99575b952642aa80003b12, 0x2e1d6ee412800001b3f, 0x9ea6f3679dd6985c6aa80003b40, 0x3ad3b92564ed526179032e00162bccb1e,
0x49779256ed5617912e00162bccb1e, 0x4337779274ee4a617912e000ea2bccb41, 0x1779256ede17912e00162bccb1e, 0x2ee056ede17912e00162bccb12, 0x5a0feef40801a0d6cbccb3c, 0x19552ea98d41274e0baa80003b3e, 0xcaacecaa9541d1dec85550020d6cbccb3e, 0x2ef2a95d7fd19e44b81e0d6cbccb3e,
0x102fa555d94a5ed5c3a980002b42, 0xbbca95574af0bc89703c1a12bccb3e, 0x5dc2ddbc2e0e0007baacb3c, 0x20c80b70800001b3e, 0x1d99d9b74e9deae8dc6aa8680d56cbccb42, 0x5740ae817600005b43, 0x16acbbc97674ed5617912e00162bccb42, 0x21d59d1baecefdafe4c1aa980002b43,
0x41977924ecede17912e0007bccb42, 0x54de419dd785e42aa80003b40, 0x4337779274eda617912e000ea2bccb1e, 0x32ef24e9dbc2e0e0007baacb1e, 0x2ef24e9dbc2e0e0007baacb28, 0xbafc61cc05aa80003ad1, 0xaf65cb3b3b37569abc9eeaa0001d29accb40, 0x419d72cecede1790aaa0001d29accb40,
0x10cae5e9deb5de4fb5000d6cbccb41, 0x2715deb3a90a43baa980002b3d, 0x2a3095c39d3bd0de4fb7000b6cbccb3d, 0x2a30ceb873a77a1bc897000b6cbccb12, 0x940800c0000aaacb12, 0x40800c0000aaacad1, 0x4000c0000aaac65e, 0x27d872e95a0000d0fcad1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x17506a504b2155400010fcad1, 0xba87282590aaa001a150fcad1, 0x27d8352e81000092ccfcb12, 0x2ea0d4a764c8555000d2ccfc760, 0x40000aaac760, 0x279b8973ca026e0006bcc761, 0x4b50242a026e000957c986, 0x32a024800005aaaca96,
0x32a0542800005aaac761, 0x25a8d32c2a12000957cac8, 0x8000000000000000000000000000000b2429d994f6ea12000957cad1, 0x104df5fb6601dec0005cabc, 0x826fa5d99615136e0006fcb12, 0x32a044800005aaacb12, 0x5f7a4a80339b80001b1e, 0xbef495d19c2a032000950fcb25,
0xbed5c1b5d70c2a12000957cb27, 0x9aaf61c85c30aa800003b28, 0x1084395d70e574c00300a970b35, 0x74617b0e55ddf4f3aa1664000a970b3c, 0x24ab9fa7daa800003b3d, 0x74617b0e55ddf4f3aa364000a970b3c, 0xda815d70ca03200092bccb3c, 0x6d6495d242a242000950fcb40,
0x2aeae58a52a9800002b41, 0x6d5c1b5d70c2a12000957cb27, 0x3a0cbf2ae1e46db80001b42, 0x2a042e1800005aaacb27, 0xbef4957b842a026e0006fcb1e, 0xda815b2c2a032000950fcb1e, 0x1fb2de1400804aaaca92, 0x1bb364e18555c580003b28,
0x5632655f4b555573f5407006a9a, 0x2b18cf2afba7995573ddd407006a9a, 0x6d641957d0c2aa15dd407006a9a, 0xac92afa1800005aaaca9a, 0x11ead8413e9cab7e52a84bd7c029f2a2b, 0x1b5d54ccfe9c2ab7e52a84bd7c029f2a2b, 0x1502afa1800005aaaca2b, 0x1fb2de140004aaaca92,
0x49503ed542ea80001a97, 0xac92b265800005aaaca9a, 0x2a05461800005aaaca2b, 0x2f572ececd610aa9800002b28, 0x4b392601ae0006fcb35, 0x2a04e1800005aaacb14, 0x49d1dc285542c9b80001b3c, 0x1d0affd19c2a0320006fcb42,
0x2fbd7cbebe9c2a0320006fcb43, 0xbed4797d70c20b20006dacb43, 0x205cd19e50f66e0006bccb44, 0x10df417773ca026e0006bccb3c, 0x6540028c0ea53b44, 0x150bae18140003aaacb43, 0x1518eeee01420006fcb45, 0x235012aa6007d7006b46,
0x129e37900e0006dacb47, 0x20ac24c800003b48, 0x15dba9233caa634077006b49, 0x150bae1800005aaaca8f, 0x2a1461800005aaac30c, 0x2a0e1800005aaac30c, 0xda815d9042a032000950fca8e, 0x1055d40672a800003a8f,
0x87eec1b5d19c2a12000957cb25, 0x1b502190421a000d09caca8e, 0x159124800005aaaca8f, 0x55cfd9042a032000950fc986, 0x15baba9e3241a0006dacb25, 0x2a024800005aaac986, 0x3f6580c0004aaaca8e, 0x5250ae015f54075004a92,
0x5252655d2799973f54075004a96, 0x5252655d27995573c20381ea53a96, 0x1592542800005aaaca8e, 0x8dcf0fd9c20760a3802caca8f, 0x2a0542800005aaac761, 0x2a044800005aaac761, 0x290610000004a2b, 0x2a04800005aaac30c,
0x25a815d1a1200092bcca8e, 0x86ea14ec12ca800003a8f, 0x363501ae007d001cca96, 0x12d404000001aaaca8e, 0x5404000001aaac986, 0x290007a80d57ca8f, 0x12d408000001aaaca8e, 0x2ed55090342a412fca96,
0x465aba803280001a9a, 0x19502b62d540ec80001a9a, 0x540ad95daaa0320009509eca9a, 0x200000000000000000000325412d551210340d50fca96, 0x12540abaadaa06ea058031caca76, 0x12540adadaa06ea058031caca76, 0x12540adadaa1a000d09caca76, 0x209b97b6601dec0005ca92,
0x1065409d9923512102c0f57ca92, 0xbed40eb5aaaa17540b0282a9a, 0x5408000001aaac761, 0x540000001aaac30c, 0x20c0002d83c1c761, 0x150903406b50fc986, 0x40000003aaac30c, 0xbbb85d00502c39a10dac75b,
0x1701121a000d09cac75b, 0x801aaac986, 0x10f4012ac800003a19, 0x10ddc93c35015502c1e151eca76, 0x10f4902d5906be120029f2a8e, 0xc8060af80001a92, 0x10ddc995055015502c1e151eca76, 0x23b81c786eaa05806aca96,
0x8276009654a1ba80003a9a, 0x1300000000000000000000000000000005bb815755b8e64c016a003a9d, 0x20bb815b5b5554a4aa800021a9d, 0x170a0a12a0580309caca76, 0x170a0a1a0580309caca76, 0x43d03ab0d54c5a801802a9d, 0x4ddd580aaa058035acabc, 0x10dcf29ad276a1dd540b004a1a,
0x21bb92530aeaa35540b004a1a, 0x24b83d160aaa058031caca1a, 0x47703802eaa05806aca8e, 0x83a4c9db5aaa02aa12002151eca96, 0x23b824eaeaa35413a001a9d, 0x82ee4c9db415015502c1e151eca96, 0x8ff49925aaab60d5407006a92, 0xb83d160aaa058031caca8e,
0x2e002dec001c0ea92, 0x2d770016f605806aca96, 0x41bc9e8000004a9a, 0x54dc55bb586aa15dd40b004a1d, 0x24b83d1612a058031cac1fb, 0xb921d00ef605806aca1a, 0x674e0d800005a1d, 0x2b3a6dd800005a96,
0xb83d1612a058031cac1fb, 0x1352002e12007aca1a, 0x170121a0580309cac1fb, 0xaaac1fb, 0x2694fb800000675b, 0x6547b5df2f42aa980002a1a, 0x6547b5d13a25c0002cca1a, 0xda8f6ba064ec2aa980002a76,
0xda8f6ba06742aa980002a76, 0x836b24b5257712a607812970a8e, 0x2a3dae89d12e07803cca8e, 0x3203ee0068341ca92, 0x152549098ddc2aa980002a9d, 0x2a05744e89703c1a5ccac8, 0xa815d121607803aacac8, 0x113a0554ec2aa980002aa0,
0x52e00680f0caa1, 0x654f7d0eecc80aa80003ac0, 0x105407d9000003639, 0x54797d2664ec2aa980002ac9, 0x836a0485642aa980002ad1, 0x2a3cbe89d0aae0780f0caed, 0x2a3cbe8193b0b607805acafd, 0x2e5cbee92a7616c0004acb12,
0x17bd540800001b14, 0xa55a006824293b17, 0x4601dc0000c0ccb1d, 0x547fd1261207803aacafd, 0x106fa3dcac855703c0d2fcb1e, 0x151e5f40cac89703c0d5ccb25, 0x547fd121607803aaca8e, 0x2a4bbe877664ec2aa80003a8e,
0x2a4bbe8193b0b607805acac0, 0x1525df497db12e07803ccaed, 0x5c1becaa42a7616c0004acaa2, 0xa85d1261207803aacaa3, 0x24a9efa07daa80003aa6, 0x2a7be819590aae0781a1caa7, 0xa85d121607803aacaa7, 0x5cc03cdb800001ac0,
0x1b5027e4aa9450aa980002aed, 0x5409f8193b0b607805acafb, 0x320a86a50000003afd, 0xda81391a9575742aa80003afd, 0x4637568a90b9c4a980002b1e, 0x2154ad3f905dd4ec2aa980002b1e, 0x2154ad3f905ecec2aa980002b1e, 0x2a04fc97b3b12e07803ccafd,
0x2ea017a3a980002b25, 0x4b568a9d280aa980002b26, 0xa4ab97d80002b27, 0x150211261207803aacafd, 0x7d435baba5daa80003b28, 0xc85f32a6e0068012dcb2b, 0x2a04fc999590aae078012dcb34, 0x150210321607803aacafb,
0x15021121607803aacac8, 0x1140ed92800001afd, 0x24a854271a833a6caa980002b34, 0x12542b3363d1554ec2aa980002b35, 0x2a1599b1eb664ec2aa980002b34, 0x2a1599b19332761554c0f003b37, 0x2a1599b18193b0b607805acb37, 0x153d7c999590aae078012dcb3c,
0x15010321607803aacb37, 0x2ad18c033aa980002b3c, 0x1501121607803aacac8, 0x547b5d033a25c0002cca76, 0x855d90a64ec2aa980002b40, 0x1502ba0642c0002aaca76, 0x2181b3598726afe380007ab9, 0x5409acd732ee1554352001af3,
0xa813f48664ec2aa980002aed, 0x25ab45fb08546aa980002b40, 0x2a04fc999d0aae068032dcaed, 0x2ad29aced2aa6ae1554c0d004ab9, 0x2ad29aced2aaee1554c0d004ab9, 0x2a0420642c0002aacac0, 0x54f7d2664ec2aa980002a8e, 0x54f7d266742aa980002ac9,
0x12d4d37dd096742aa980002aed, 0x54f7dd164ec2aa980002aed, 0x2a7be8193b0b606806aca8e, 0x150ba0642c0002aaca62, 0x116daa08000003a8e, 0xa8482aa56a5541e1004aa0, 0xa85666c64cc9d8557035c0d2dcaa6, 0x45b68c7249400b00e30a8e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x2a1599b18193b12e06b8009ccaa6, 0x2a020642c0002aacaa6, 0x2a057754aa1d12e068039ccaed, 0x2a0574fbd12e068039cca1a, 0x2a04fc97b3b12e1690009cca98, 0x543a508f37a1554c0d004ac7, 0x54084fbd12e068039cca98, 0x5c1be92f661206804aacac7,
0x150ba24c240002aacaa2, 0x150ba242c0002aaca1a, 0x2a02242c0002aaca98, 0x2a4ad2b607bd00b0caa3, 0x9b724a8dd77664d5fedaaa04c802bacaa3, 0x8b251656380007aa7, 0x11aee4951baeecc9df8f603c802bacaa3, 0xa8154b664c240002aac9f7,
0xf937ee006807caa3, 0x8551b92a6ea155400017cac7, 0x16cdf8eebeba2a800001ac8, 0x96fe5c59df1c00097cad6, 0x178d590000001add, 0xa81575975592ccad96ae000f7cac8, 0xb7d42c9cb855b2d5400017caed, 0x332b299d9b16b65aa80003af3,
0x4f5d353cacdb8b32b6a3aa80003af4, 0x8f2b2ebd9b16b65aa80003af3, 0x1502b72ebb93750aae000f7cac8, 0x1502b7ebb93750aae000f7cac8, 0x1502a9164c240002aac9f7, 0xfad76674000241cac8, 0xa8151ab6e4dd42aa980002ad6, 0x1502b7adb93b0aae07807caed,
0x2e6cad93726ae155c0006caaa, 0x41ca16840147004af3, 0x1502a364c240002aac9f7, 0x2a07fdb32b215540001f0ca09, 0x540adf8b2b225c0002ccaa2, 0x1502a3642c0002aac9f7, 0x84cbb5eddc00005ca76, 0x96a1b332af73e5aa980002aa2,
0x4951efe5e45d0aae000f7caaa, 0x1502b72ed7b3b0aae000f7caa2, 0x1502b7ed7b3b0aae000f7cad6, 0x8554876b225c0002cca8b, 0x96a1b333773e5aa980002aed, 0x26a7e832a950b6780005af3, 0x2e7aeb9e56fd4a5db5b6aa80003af3, 0x104ba09406780005af4,
0x2a056e5c3b3b0aae000f7caa2, 0x151ed6ed774ba155c0006caaa, 0x75fd75a61aaaac9742aa980002ac7, 0x1502b76abb736ee155c0006caaa, 0x540adf877a25c0002cca8b, 0x2a054142c0002aaca1a, 0x22cf65db3760000d7ca8b, 0xbbc2b2094063ca80003aa2,
0xc9e4a9406aa80003aaa, 0x15d4ace8555b32b63aaa80003aba, 0x115d65aa52e8be780005ac7, 0x2a04f65c593b0aae000f7caba, 0x2a04f7c593b0aae000f7caba, 0x540fcb9872b2155400017ca09, 0x2a04f7c59d0aae000f7ca09, 0x5409eca8f3a16c0004aca7d,
0x5c2d94bece6c2aa80003ab9, 0x23fc9bf7005680aa4dcaba, 0x5409ed98f27615540002bacab9, 0x2a040642c0002aaca09, 0x151f765da3b0aae000f7ca7d, 0x3eadd96b756542aa80003ab9, 0x15027b2ed7bd0aae000f7ca7d, 0x1507516f42aa980002ab9,
0x1dd9750a0000d7cac0, 0x5b657502a7baa80003ad6, 0x15d8035280005ad8, 0x1683c90800001af3, 0x193592ab3dba80005af6, 0x2a4c9ecba8ab2b65aa80003a27, 0xaec0b2780005af7, 0x2ee91aa4c8c6aa54e980002afa,
0x2e4afaef65e64635bf6aa980002afb, 0x5c956eaa8b231adfeeaaa980002aff, 0xb92a95d55164635bf4aaa980002afa, 0x7641eb6700002aff, 0x2a04f649bd0aae000f7ca27, 0x814fa54ee00006bcca7d, 0xb81dab5c2e15540003ccaa2, 0x2e5eedab47615540007cafa,
0x2e1f6d5af7a15540003ccafb, 0x5ec0bd93b12, 0xa8f6d35c140002aacb1a, 0xe9475d80002b1e, 0xc9af5aabb6a80005b26, 0x1502d35c140002aaca9d, 0x87280932a7baa80003b32, 0x151ecf6d57372a155c0006cad7,
0x26dedaa932a7baa80003b32, 0x1935eb5560ba80005b34, 0x54993db5256542aa80003b34, 0x1502d342c0002aacad7, 0x2a04242c0002aaca1a, 0x1706e006800fca27, 0x15240030b8c1c293afb, 0x149a6d45370b03c124baacafb,
0x150a9165c140002aacb01, 0x56577fd2d99950aaa609f9003b17, 0x322bac8742dd146a980002b34, 0x57527f7e2cca855703c0d2fcb17, 0xc8aeb2e75d6e8be7a980002ac7, 0x29282ca080002b34, 0xc9e4a8aa142aa80003b35, 0x106b2e75774aac8ab65aa980002ac7,
0x150a91642c0002aac9f7, 0x5cbddb56cce855502640d2fca62, 0x151c7165c140002aaca62, 0x15076255c140002aaca1a, 0x150d165c140002aacab1, 0x2a3caef8b32a155c0006cabd, 0x216defa932a7baa80003afa, 0x10b6f7c555950aaa0040d2fcafb,
0x150d1642c0002aac9f7, 0x5c0f47f70aaa0040d2fcabd, 0x14c800671802afb, 0xa8ff7a3ce855703c1a12fcb01, 0x157506ec81da80003639, 0x106a63932a7baa80003b02, 0x2a2aedbc2aab2a155400800fc639, 0xbceb2957b6e8ab67b80002b17,
0xa92ef63dd550ad9ee00165ccb17, 0x153def479d12e001615cc639, 0x128f756559950b20041a12fcb01, 0x114ed02a5000003b17, 0x12575ae5a55644aa980002b32, 0x2a00642c0002aac639, 0x49246355ca8c2aa80003a09, 0x150d35c140002aaca09,
0x2a7bdf8772a155c0006ca1a, 0xaec8f77cd950aae07800fca9d, 0x25a92ebbe76775d3dd54c000e93aa2, 0x20f74b671a9d0aa80003ab1, 0x54f0f86eb2a155c0006c946, 0x150d342c0002aac946, 0x2a0242c0002aaca1a, 0x106d17dc00005ca9d,
0x10f165dc000121ca9d, 0x87a5600240750fcaa2, 0x879aee0000957caa2, 0x21682d200000ab1, 0x873d78aa1450aa80003ab9, 0x9d27aab954a93b65aa980002abd, 0x4c1b459950aae000f7caaa, 0x291825009141a57cabd,
0x2e7ebaf4167b80002abe, 0xbd8a31ec6096cf70b141a50adcac1, 0x4c3c59950aae000f2dcaaa, 0x2149b0000003ac1, 0x49b69a6ea16400017cac7, 0x4fc569b2a155400017cad5, 0x12c56b40240041cad7, 0x4f5f2a9526542aa980002ab9,
0x4f5f2a958e542aa980002aed, 0xb813d7cb55f72a155c0006cab9, 0x53a0000a0037cafa, 0xaa9400d2b80002b31, 0x204c1b55f72a25c00c01ccafa, 0x10260daafbd12e000b5ccab9, 0x216c290000003afa, 0x4c1b43bd12e000b5ccab9,
0x20f4fade01200257cac7, 0x42556ce11ab9e46b0b30c06b2a9ccad5, 0x108baa95d4abeceecf70b30c06b2a9ccad5, 0x42ebaec1a780005aed, 0x2117552a2abeceecf70b1406b2a9ccad5, 0x214e852bf53cdca8970b1407612a9ccac7, 0x4c3cdd12e000b49ccaaa, 0x106927dc000241cab9,
0x10d3ddc000121cac7, 0x6fc72a59d00341a150fcad5, 0x2a0754d727568e542aa980002b32, 0x27e2ac79d0aae0016157cad5, 0x159dd5dff38bb765aa980002b32, 0xebd40800001b35, 0x15bbd5dff38bb765aa980002b32, 0x13f5daddfb765aa980002b36,
0xe8790540800001b37, 0x37a03bbf5d6c18140801b3a, 0x1bd01ddf66eb60cc242006b3a, 0x4ed45049d12e0016149ccb3a, 0x2f4fa5655aaa53bdb2ec002c1cb40, 0x4fed90000003b41, 0x10c96456f8baf2e7a80003b42, 0x85b372bb48b72b65aa980002b42,
0x1b6a52a1bbf6ec1984d96c609597b43, 0x25587aa8774280007b44, 0x3fa0b597b45, 0x1bff9b771ada5df72a155c1cde0b72acedcb43, 0x4fc5049d12e0016149ccb36, 0xe92a72d6542aa980002ad3, 0x27ebb5ab8b2a3faa98000276a, 0x5e9b065eeaa195951a000d597ab2,
0x200ca7410800001ac1, 0x4fc509d12e0016149cc76a, 0xb4a7eb2d642a15b3d4c35c0801ab2, 0x13f58ae0ce855703c1a150fcab2, 0xe83d40800001ad5, 0x276ad776aaa8542b65aa980002b36, 0x4ed5ae1aaa8542b65aa980002b36, 0x5e73b50ddb299db2d5c00161c95a,
0x13b56bbb4dcab32a155c00161c95a, 0x276ad70e542b32a155c00161c95a, 0x27e1b5c19d0aae0016157c95a, 0x10e7ebf38bb765aa980002ab2, 0x13f498aefb9512e00165ccab2, 0xb9fad5776aa4ee542aa980002abe, 0x10bad5776aa94ee542aa980002abe, 0x2175aae1aa94ee542aa980002abe,
0x27e1b5c9d12e001615cc95a, 0x1b4ce801fe41a957997, 0x2247326da100341a12fc998, 0x13f5cb54bd0aae0016157c998, 0x258f6bb33a0068341ca89, 0x10e58f6a59d00341a2fca89, 0x74a000560b597ab2, 0x12df2eaa195951a000d57ca87]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x4fc0dd12e0016149cc76a, 0x29f6a75c9950aae001657c95a, 0x21cf5e04a9b2d5c0006c998, 0x1f0dea1000005a87, 0x4f405c9d0aae0016157c95a, 0x1326cefcb5d0aae0016157c998, 0xbd265c9db5432b2a155c002c1ca52, 0x20342c0002aac76a,
0x9756eaa916742c8000395a, 0x2fabb0eaa426ae16c0004ac998, 0x12eaedaa55993b0b2090c80191aca52, 0x7576d5484d4140002aac998, 0x7576d524d4140002aac998, 0x3a175adcdeaee59771fec037006a52, 0x2fab91eab866ae16c0004aca52, 0xeac7570cd4140002aaca52,
0x102e1775655a6ae31dc001611ca7d, 0xeac7524d4140002aac998, 0x5f42eac826ae3c0004aca52, 0xbeb67fd419770aaa001a4dca7d, 0x46a12cab65ab3b3a76d4aa80003a89, 0x54d53570e957564bb634a80005a8a, 0x54d5353e957564bb634a80005a8a, 0x2196419550aac7ae7aa80003aaa,
0x2a12cab654aab3b7676d4aa80003a8a, 0x212c92ee12542674aa80003aaa, 0x1d0965d726a75285494aa80003aaa, 0xa84b2ad96abecd5c2aa980002a89, 0xbeb67fd493570aae00164dca89, 0x150b543731ae9f6da00003a8a, 0x40bb92d0267680005ab0, 0x19501524d4140002aaca8a,
0x1d01524d4140002aaca52, 0x215edb6195579c2aa80003a89, 0x5a9f6b400005ca8a, 0xbb9edca1274280007ab0, 0x197684baa96800001ab6, 0x11c75484d4140002aacabe, 0x5edb619552742aa80003a89, 0x17b6da55641770aaa000d593ca89,
0x11c7524d4140002aac998, 0x17b7a7552f66ae15540007caa5, 0x100000000000000000000000000000001dbe7e5d521770aae000b52dca76, 0xa85fe18000006ab0, 0x2f2a69fa54b2f3800001abe, 0x17b7cb55c33570aae000b52dcabf, 0x2f6f155c33570aae000b52dcaa5, 0x32ed097542800001ab6,
0x101d524d4140002aacabf, 0xbdbcfea90bbb52ae000b52dca76, 0x7cfc337eaaf3800001aad, 0x25040692800007abe, 0x2280d42800001ac5, 0x2a79776ba1d800001acd, 0xbc9f9fc99d5674c7ad4aa80003aaa, 0x10d524d4140002aacaa5,
0xe84babbb1a92a6e3faa98000295a, 0x1682b794a8cea6e3faa80003aaa, 0x1d09756bd5254dc2aa98000295a, 0xbe85d5254dc2aa98000295a, 0x204d4fb6ecdc0002421caaa, 0x5f563a92a6e155c002c21cab8, 0x17d6caa54953712e001649ccabf, 0x2fa4a54953712e0016149ccabf,
0x17d6c9ad495370aae00164dca7d, 0x1d01525c140002aac95a, 0xf8cb6ed31ea86eb23fa80005a52, 0xbd87d5254dc2aa980002a52, 0x17b6a7d49770aaa000d57ca7d, 0x10d525c140002aaca52, 0x152c80091802a76, 0x80fcca8564ec00003aca7d,
0x5361494000241ca89, 0x27ca65abee000127acaad, 0x100b926ae2540005aca7d, 0x3e78ede5321ca00165aacaad, 0x13c61485c140002aacab6, 0x11d6125c140002aacab8, 0xbeb66de66532ee000127acabf, 0x2efa0ce8000003acd,
0x1d0a125c140002aac95a, 0x1703f732995370aaa001a4bacabf, 0x171f732995370aaa001a4bacabf, 0xba57556de66532ee000125aacad2, 0x20125c140002aac95a, 0x1d3a89d2cabb800001a7d, 0x43e946559770a0160b49cca85, 0x8253a89d6a800007a9d,
0x4085df0954a005d0051acaad, 0x8ebd164d4140002aac998, 0x8462c65ddd6fdc80003a85, 0x12b8f2fa09552ac80003a9d, 0x5c75bb9cae54dc2aa98000299b, 0x75c27b559953585642aa8000399d, 0x5c7b0ca9ae65642aa8000399d, 0x742ef96b25daa80003a9d,
0x11df437498d2b25daa980002aad, 0x3ae7bee98d2b25daa980002ab6, 0x2e3feca98e665642aa980002aad, 0x1d7d08c7a514b19800082993, 0x4c654975b33a5dc80003994, 0x6ddc2a6cab665642aa980002ab6, 0x13d72c8f5f4b333a5dc980002993, 0x5dc2b231ca96665642aa980002993,
0x5c75e9cae54dc2aa980002994, 0x5c2ebb9d82a6e5daa98000299b, 0x2e1774edd6b25daa980002ab6, 0x5c7fdd30e54dc2aa980002aad, 0x5da2bb9d82a6e5daa98000299b, 0xbdc2b231ca9ae65642aa980002abf, 0x2e159b5ca9ae65642aa98000299d, 0xcbedda2c8533a00000afaea8e,
0x8ebd165c140002aac994, 0x1d28900b52a80d2dc998, 0x10000000000000000000000000000000000001a5199ca6ae0000950adc998, 0xfebba542ee18e40000adc99b, 0x65c003a28000399d, 0x171ff74aaa15374aa5540000adc99b, 0x171d7a73e55370aae0007adca62, 0xb8ffaee767b5374aa5540002dca80,
0x2e3feca8c36b2f3aa980002a8e, 0x2e3fee9836a6e155c0001dc99b, 0x8ebd35c140002aac994, 0xb80c190800001998, 0x1716fa66d80000199b, 0x4fe48df4d733a5dc980002a62, 0x2e4eee9872ee16c0004aca62, 0x5dc9ddd306f42aa980002a80,
0x2e4eee996ee16c0004aca80, 0x2ee4dfe9ae6742aa980002993, 0x5dc94e9872ee16c0004ac993, 0x65c3a28000003a62, 0x101d35c140002aac993, 0xdf936e0000d2dc99b, 0x4d4fb6ecdc00003aca80, 0x5e4295bf359faca55ae0007bcca8e,
0x10a935c140002aac99b, 0x2e3eef9966ae3c0004ac997, 0x21b614a800be000a7d, 0x80ed852aae000a0b597a7d, 0x2000000000000000000000000000000000000a1ee57f4b2a6ae0000957ca8e, 0x8ad552800001aaa, 0x47fdbed6dc000405caa3, 0x13ef7f4aaaaee0000d5acab6,
0x21cffbaab2ba0000d2dcabf, 0x11dbf9326714ced4aa80003ad2, 0x2fadbb3b5dd9370b52aa0004cdacad3, 0x5742ff20c99d4ba6eaef7ea9550020d6fccac4, 0x9ef20c99d4ba6eaee954aa868a0d6fcc338, 0x800000000000000000000003aeca85437d800082ac4, 0x9ef20c9edaece9babb8970b0016fcc338, 0x13de4193b3b5d29babb8970b0016fcc338,
0x10d34d4140002aac338, 0x26a7db32b20000d5aca8e, 0x4d4f8b2a6e0000d5aca8e, 0x4d4fa54a6e00006daca80, 0x11c735c140002aac997, 0x4fed92800001a80, 0x8171f6bb2155d2ee4000551ea8a, 0x2e4def9872a6e155400015aca8a,
0xc995ccea5370b602805abaca27, 0x1726f7ccea15370b60007abaca27, 0x25f726f6d7764de652a6755000d0ecfca81, 0x17d6deda9dedbaaca552aa0004cdaca81, 0x47fddd680005a8e, 0x10d35c140002aac338, 0x137dfc2595d002ed806ac997, 0x5c72bc9ada64ec00003ac997,
0xb8ffb2f7bb2b2254c002d23099b, 0xb8ffb2f69953712e001649cc99b, 0x4fd68a01edc980002a09, 0xe8566d72f61955590aaa60683ca51a14, 0x1d1f7ed5615370aae000f2dca14, 0x11d625c140002aac994, 0xbf84aaaf60053806ac997, 0x5c5bc9ada64ec00003ac997,
0xbe5dc33b770b6e5dc8000399b, 0x4570ae01edc980002a14, 0x14c9463680005a27, 0x3b2d4c94674b80002a81, 0x2a6bb9ad7fc333aaa4ddaa980002a81, 0x5f2eeed52c86675541daa980002657, 0x2e4eecbd865554dc2aa980002657, 0x1727765ed2aaa6e155c002c1c657,
0x1727765ed32a6e155c002c1c657, 0x27e8537e90caae80000199b, 0xe937f2f69555370b600167ac99b, 0x20225c140002aac657, 0x11776150aaae800001993, 0x216c29000003994, 0xbbeb6ce2c842aa80003997, 0x27b0aecce80000199b,
0x2e3f54b3570aaa000d57c99b, 0x21b0a74dc0002421ca09, 0x2025c140002aac657, 0x2ae382ea5bad9ee000f7c736, 0x2a6fba599590c9ab7a1a80003763, 0x2e772eb9590aac8ab67a980002763, 0x4d5c9954aac942b67a980002763, 0x26ae4e8dd55b6eb65aa980002763,
0x36575042b62baa8000395a, 0x2efad935aab66540aaa98000299b, 0x1080d42800001a09, 0x5dc97baab66542aa980002763, 0x2e0ef6b9950aae000f7c99b, 0xbb92f75066542aa980002763, 0x5c1dd419950aae000f7c763, 0x5c1dc59950aae000b57c763,
0xb52304a0001257c95a, 0x93a3972559950b2001a157c95a, 0x206c1a1280000399b, 0x2a480d8000004a14, 0x11c0ea94800001a62, 0x172437156542aa80003a7d, 0x9e0ef56bb33a000125cca69, 0x5c2dc19950aaa001a15cc95a,
0x1072e42c0002aac763, 0x153536aa09400001aaca69, 0x2ee4e9554199512e000b5cc597, 0x11aaad2800001a7d, 0xaec1a2d80005a81, 0x6749b3aaab66542aa980002a8a, 0x5dc90554199512e000b5cc597, 0x10d50642c0002aac597]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0xbfd852aba7b802007a52, 0x10d1642c0002aac597, 0x200642c0002aac639, 0x5dc355666ee540ac980002763, 0x5dc9d4abee542aa98000295a, 0x5c9d1babee542aa980002993, 0x5dc9b2babdd6542aa80003997, 0x6d5c02b212a8000019f7,
0x116c1aa0800003a52, 0x5dc97babee542aa980002763, 0x2e0eeafb950aae000f7c736, 0xb84aabd5cdd42c980002763, 0x1ddf50957400005c95a, 0x5dc2555eeb2a155400015ac95a, 0x2e1aafb950b6000f5ac736, 0x5c02fb950b6000f5ac763,
0x21b2e76595d3c000b52dc95a, 0x23a9bbb634001001aac987, 0x105419807900007765, 0x2b2b197410c8aa9958008082766, 0x250d34e140002aac765, 0x1970fb06421bc98008082766, 0x10d342c0002aac338, 0x5c2aed432b2a3fc980002597,
0x80000000000000000000000000000001ea07d2a81753fc00341c736, 0x200000000000000000000000000000005aa8a760d36ad53753fc00341c736, 0x20242c0002aac597, 0x1016ee0000957c639, 0x2a1d2a14001003ac639, 0xa87a93a00080d5ac639, 0xb9e3123400a003c657, 0x1342c0002aac338,
0x200003d83c1c639, 0x82f4a002460b57c736, 0x22dced90800001763, 0x1501aaaaecaca8ff6078c161c763, 0x2a1ca29b8400a003c765, 0x20556a1000005766, 0x108d4000000392a, 0x42c0002aac338,
0xf812957657, 0x124047b736, 0x128036a800007763, 0xcac124a80007765, 0x260000000000000000000000000000000000000581766, 0x1550c7a1ecc00000076a, 0x2a0e2800000692b, 0x95aa6b556ed590000792e,
0xebd4000000192f, 0x171af65fe00007946, 0x21f402b80000195a, 0x12a92025534128000195a, 0x800000381987, 0xb41e9680000598c, 0x2a1c50000006993, 0x150437980002997,
0x95601a96800059f7, 0x15340e16800002a1a, 0x4f06aa644c80003a62, 0x20964c800003a69, 0x1bb006a4800007a85, 0x14b46d000006a89, 0x1277c1000006a8a, 0x108f40000001a8b,
0x65c3a280003a8d, 0x6d4092aa80003a8f, 0xa4012150a80005a90, 0x1d50581000000a92, 0x2a4ecaa80003a94, 0x1d5000eeeaecaa80003a95, 0x15154a73800007a98, 0x16bc90000001aa2,
0x9660f6a80007aa3, 0x29000c2d00001aa4, 0x7ed214c80007aa5, 0x2a548054aa80003aa6, 0x93ba14a80003aa7, 0x159dd52aa80003aa8, 0x100000000000000000000000000007800000282aad, 0x2054016a5003aaf,
0x252a493000000ab0, 0x840016a0021cab0, 0x2ea005d6a80003ab1, 0x15941d2a80005ab4, 0x1df021480005ab6, 0x23928c70000004ab8, 0x84762800006aba, 0x2793e94002c7babd,
0xdb402c9003abf, 0x408350000005ac0, 0x1696a0f800001ac4, 0x1b0ba90000005ac4, 0x32019055520a80005ac7, 0x85a2800006ac8, 0x10a524d800006ac8, 0x2a005d4aa80003acc,
0x125ed0000004ad2, 0xb403b45680005ad3, 0x1480614800005ad5, 0x740040fa1ad6, 0x10941d4000006ad9, 0x9af6a80003ade, 0x1595490000001adf, 0x12743c1000006ae0,
0x954190000001ae1, 0x20964c80003ae2, 0x410611800001ae3, 0x1496c5000004ae5, 0xa93eef000006ae8, 0x10136c5000004ae9, 0xa4524aa0c800007aeb, 0x8a00f6c9450007aec,
0x4000000000000000000000000001e020000000958, 0x3614c50000004aee, 0x15b00400782af0, 0x205adc8b79080001af2, 0x102fe5e3b79080001af2, 0x2a4955649280001af3, 0x6c296197755927dc053d000af4, 0x2b01c95080001af5,
0x117caa4800007afc, 0x3614b0c9abafb6d6dc07d000af4, 0x20265f257480001af2, 0x74003ac8490005af4, 0x1700c321f95a4d0003afe, 0x103b0ee7472b9080001afe, 0x10d0ee7472b9080001afe, 0x10d367472b9080001b01,
0x1702e64e75d500005b02, 0x8d0000000000000000000000000000000006b55b2819280001b04, 0x11a00000000000000000000000000000016a07f5cdce821553180001b04, 0x1707367415d553180001b04, 0x435abb3abf2b48000173f, 0x86b5ee7472b48000173f, 0x64035b990080001b05, 0x10d0ee7472b48000173f,
0x10d367472b480001afe, 0x43028747275480001b01, 0x4000000000000000000000605adce8548000173f, 0x20267472b48000173f, 0x3a0ba34b749280001afe, 0x77ca1f84049280001b01, 0x1081fa4800005b04, 0x20265f2b480001af2,
0x12809dc376dd5480001afe, 0x1f280b576ec6ea152800021afe, 0x4005f2b48000173e, 0x1000000000000000000000007800000282932, 0x8d4014aa800003933, 0x4205aa840095007a98, 0x4e077b1d800002af2, 0x100000000000000000000000780000004afe,
0x206b875761480001b01, 0xaca8108c1ea003b02, 0x8a10f4b4005b006b05, 0x1284001a185d5005b06, 0x6420f4b566dfefdc50aa003b05, 0x200c2db750a9400782b02, 0x85f2b480001935, 0x40d5aeb42e90800281936,
0x40d518ee55280001936, 0x857c1b5d554201a957006937, 0x2502159bcabe42180001937, 0x4280e572a800081b01, 0x3e0085477bb50a800081b05, 0xb8cd319a59080001b06, 0x8ee355f2b2a80001b07, 0x1f3c6a4aaea8012001b08,
0x11c0d5f2b2a80001b07, 0x10261e42b79407d000b09, 0x10255f2b2a80001b05, 0x55f2b2a80001937, 0x8000b80001918, 0x27049bca95255280001b05, 0x22803c590810001b07, 0x5c0931b4255280001b0a,
0x20000000000000000000000000000000003522e42796005b0c, 0x2079be8ec2555080001b0d, 0x20401aa407d000b0e, 0x152a4019dd7bb70aa407d000b0f, 0xbcd29a15480001b10, 0x1382de55b6e55280001b05, 0x2a49477bb53180001b08, 0x55f2b480001b05,
0xd8014590810001b09, 0x405f2b90800081b0d, 0x4056b2759080001b06, 0x4056b2b9080001937, 0x405f2b9080001937, 0x5f2b9080001937, 0x3e0fc05400f0806b06, 0x7cc06a4800007b0a,
0x202075a00b5bd000b0d, 0x5f2b480001936, 0x1f50d0a65403423006b08, 0x8e56c0ab1800007b0f, 0x5c000000000000000000000000000000007001480008198d, 0x2345aa8b5528000198e, 0x7d40b427aa4b954a0a5f00698f, 0x8c16a0580001b13,
0x11868f54972a9407d00098f, 0x4670ad09bc8727548061000b0d, 0x473f2003baaaca810001b16, 0x15fa807fcb7f7528061000b16, 0x230d18195a407d00098f, 0x153c3525400fd000b08, 0x10fc1ea100005b0d, 0xfa81d2adf992ea15280001b17,
0x139df6a35256ea15280001ac4, 0x116c952800005b18, 0x546fb3adf872b4803000ac4, 0xa54be040b5007b1a, 0xfa81b70ff872b4803000b1b, 0xa8552a0e9f872b480001b1c, 0x1183fc395a407d000ac4, 0x23078195a407d00098f,
0xb4601a96805ac4, 0x4008195a407d000b08, 0x12412ea0580001b08, 0x234000000000b0000000000000000000000404ca8000481b17, 0x491d699d2800007782, 0x3e6017b032b4803000782, 0x8000000000000000000000000000000184738dee43a0acc8540b0282b17, 0x1f31a5f3032b4803000b17]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x3e634a1032b4803000b17, 0x5c000000000000000000000000000000001957019680001b1c, 0x202a4eca800005b1d, 0x7cc021032b4803000782, 0x4a000000000000000000000000000000f5082c13ae41803000b17, 0x2a63eca800005b20, 0x84021032b4803000782, 0x400000000000000000000000000000007ae1a324016a003b17,
0x8021032b4803000782, 0x15fa8d2ea655aa1500003b26, 0x2041ea100005b27, 0xafd4697dcb95df80001b26, 0x46d9fded5a79552803000b2a, 0x11b8619005b2b, 0x175fa8f040caefc018682b2e, 0x15fa8f040caefc018682b2a,
0x2bf5036ef032754803000b1b, 0xfa868c0caefc018682b26, 0x7d4fd140caefc01868298f, 0x15fa8b140caefc018682b1b, 0xfa8b140caefc01868298f, 0xfa83c0caefc01868298f, 0x1f5078195df803000924, 0x6cfe05ebf64858781925,
0x10d0cc0caf4ec018781925, 0x964006da84770003925, 0x11cf8157ae5fce8000198f, 0x3ea0f032574803000925, 0x3ea06cfef6ad7aadd80300098f, 0x3257a4d2895d55280001b16, 0x2b5b26c32dfa800005b1b, 0x3ea0f032b4803000924,
0x3208003f280001925, 0x47f06985b0cce8000198f, 0x150f200b5480001b1b, 0x563078193aee803000b26, 0x10ac1d2800007b2a, 0x81867e4a92800007b2e, 0xac60f032754803000b17, 0x218fdfd65f03275480001b26,
0x8000000000000000000000000000000000ae9e92803000b32, 0xeb9426fb97275480001b34, 0x200000000000000000000152770d2119b97e1548000198f, 0x4650b032754803000b26, 0x20000000000000000000015277184919b97e1548000198f, 0x460f032754803000926, 0x460f032b4803000927, 0x3a0119b97257480300098f,
0x4694000000000000000000000000000000009503257480001b10, 0x402d2f950aa846570003b16, 0x3a02b97257480300098f, 0x1550ac00a5755280001b10, 0x152afdda1d525d6c80003b16, 0x2aa1583cdcb93aee80001b10, 0x3a019b972b4803000b10, 0x3a02b972b4803000984,
0x2000000000000000000000000000000160f507e8000198f, 0x43a240b5480001b16, 0x7cc6b8ec60fdbaee80001b17, 0x3e018193aee803000924, 0x321f07e10157b5280001b17, 0x46f97a6c20e42180001b26, 0x321f07b072175480001b17, 0x54486a1b0caa5ba00001b26,
0xaafc2196d74dcb9f55680001b26, 0x178679b972754803000b26, 0x87c52fd9b97275480001b34, 0x2f009b972754803000b10, 0x7cf40035480001b17, 0x400b972754803000924, 0x400b972b4803000924, 0x801032b4803000782,
0x801032b480001782, 0x206bb562f80001924, 0x26964252ce80001926, 0x400000000000000000000000000000000f5553f55b91ddc02807927, 0x10b81de5fc720c02807927, 0x10835e5fc720c02807927, 0x10835ffc720c02807924, 0x10b86854ab2d6c80003927,
0x8407aaa5594a8765402807927, 0x401eac19280001984, 0x1080f1caf7402807927, 0x2101e395a402807924, 0x10b8354c70aec9402800f927, 0x1b083d65d646155955280001b08, 0x3a103556469955280001b0c, 0x2100e5d646155955280001b08,
0x21000caee5c02807b08, 0xdbf8ebd25aa100005b0c, 0x43e39feb2ed55955280001b0c, 0x43e39ffb2b55955280001b0c, 0x10e1e6554b9280001b10, 0x20a745a8d5d9280001b1c, 0x87c0bfb2b55955280001b0c, 0x21000caefc02807b08,
0x43a0035d5480001b0c, 0x800000000000000000000000000000000003dd41eaa7754750f5665640006bb26, 0x200000000000000000000000000000000000f70f67553baa13adfd8666540006bb26, 0x2a15fcca77542b0d76665424002bb34, 0x2a5f852b20feabd76665424002bb26, 0x42100193aa402807b26, 0x4b7d3080b5d52a80001b36, 0x2000000000000000000000000000000002f406b27d900005b3a,
0x2103309593aa402807b3b, 0x210509593aa402807b08, 0x8000000000000000000000000000003d4483f3c613402807b3e, 0x2e0f9dff8c66f5480001b3f, 0x21050d93aa402807927, 0x4200193aa402807927, 0x84041ea19080001b08, 0x119540950ac80007b26,
0xaae82ee6b55d056d2750ac80007b3e, 0x80000000000000000000000058000191b, 0x37a0126aca8000191c, 0x6c03bc91d, 0x20000000000000000380aabb40, 0x20000000000000000782b42, 0x20000007800000000000a000000000000000000000015a574800081b43, 0x8000000000000000000012101ad2ba4028087b43,
0x4200195a402807924, 0x20f4832b954900481b43, 0x815ffad5a40187819f5, 0x8dfe0f554a48587819f5, 0x2100fc9750a940187819f5, 0x366ae0d6baa36ed5654f0002a09, 0x85c194eb64ddd854f0002a09, 0x4000000000000000000000000001cb833946adfea80001b44,
0x844d83e4badd854f00082a09, 0x84af537de150aaae80001b44, 0x1280034aa80007b47, 0x20cae380a84054cbd9003b49, 0x425781b578542aaba481d007b49, 0x21060f92ba490005b49, 0x567b0c61b257480001b4a, 0x8460a9be7adbaaaca80001b3e,
0x2753805b986b2a3dc857000b4b, 0x420c1f2572a80001b3e, 0x420c1f257480001b3e, 0x11aa605e7c952e796005b44, 0x87d4083e0c95e7960382b44, 0x84003257480001a09, 0x5567f4efa0fa562800182b3e, 0x15e80ab6ac82c7bb44,
0x8b6e033400a9500762f, 0x52505ff800359007b0a, 0xaeac6afa0fb75d754aa121500c7bb0a, 0x849ebb81465480001b3e, 0x203ad50000001b49, 0x1d241fdd005ac82c7bb4a, 0x8420032b48000162f, 0x3a60f640d59007b0a,
0x577e7f4de06d4f5d55280001b4a, 0x954553b2c9aeaa595de5400782b4b, 0x11423d6b876a4baeaa9400782927, 0x8a13521b2b480001927, 0x36b7a5a0f954ea5000182b17, 0x11420a1b2b480001927, 0xcb567c57e8a6bae480003af7, 0x11842f2a5683e4baec85400782af7,
0x2184604dfe4baeaa85400782af7, 0x3e7975dfed95750a9fa80001b36, 0x420a1b2b480001927, 0x840032b48000162f, 0x47aeaa0719a81c240382924, 0xefcfe9d941f2751b80001924, 0x15555eabea94001c7b927, 0x1df0cecb3a172b480001924,
0xbade128c1655280001927, 0x9ea4ea50000398d, 0x756c613b2cdbfc975995280001927, 0xf9495d9000039f5, 0xead8c27659b7f92ea15280001927, 0x3be19d9640f2b480001924, 0xade8c7b03e4baeaaec80001927, 0x5619d9640eaab480001927,
0x94195d900003af7, 0x36edd055d5325cc180001b08, 0x5619d9640f2b480001924, 0x12a8aa6a193e9f375d9080003927, 0x4534032b480001927, 0x5af35c02aab480001b08, 0x20280000000000000000000027718545517ca1b5d55280001b16, 0x4ee37dc02aa75480001931,
0x9dc2dc02aa75480001931, 0x1527c5000006b16, 0x2d0d4527c5575b75280001b36, 0x1242541d400782b3b, 0x2500000000000000000000000000000000000b54800081b4a, 0x5b63757ad43e4bacaaa85400782b4b, 0xb42dc02aab480001931, 0x2d6baeeb9fe2abaeaa85400782b08,
0x2d6ba94e41d81d400782b36, 0x5ad75d9b3fc55750a85400782b08, 0x2d6baed875b48000082b36, 0x2d693a01555a400782b08, 0x5ad0a01555a400782aff, 0x9b5ea501b000006b08, 0x98540759552a80001b16, 0xb40201555a400782783,
0xb8416abe1480001aff, 0x1680402aab480001783, 0x1680a3b000006931, 0x2d0d6d6950afe41280001b08, 0x203598039280001b16, 0xb40fc032b480001ae8, 0xb403deca8000082b08, 0x16804032b480001783,
0x248258c3fee5759555280001ae8, 0x41180c77f294c80007b36, 0x138ea39f55520acacce80001b4b, 0x4023c72b480001ae8, 0x320e8544a95ad4ce80001b4b, 0x2b1854356f6c6e550a80001b3a, 0x804032b480001783, 0x6561a80f3b2b480001927,
0x86eb015aaab480001ae8, 0x200000000000000000000000000000007940d284aa4900481b4c, 0x656380f3b2b480001927, 0x9fb7ba14800005b4d, 0x2142c9280001b4e, 0x576081b3aaa57480001b26, 0x200000200000000000000000000000000000007940d2d8f54800081b4f, 0x150a52d0ea956fcd555080001b4d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x436380f3b2b480001b26, 0x56380f3b2b480001927, 0x36b00d9d93aa400782b17, 0x6d601b3b275480001b17, 0x10c00001400000000000000000000000000000990800081b1b, 0xdfe8c0747995fbaaae80001990, 0x2d19e0a9dcd6a19080001b1b, 0x6d601b3b2b480001990,
0x10c1e072574800081b17, 0x5601b3b257480001b1b, 0x3200b5480001b26, 0x5601b3b2b480001927, 0x201b3b2b480001990, 0x6c032d8f552800081b08, 0x55a01aa193b400782b1b, 0x2e30824aa757b93b400782b43,
0x2bb204aec837275480001b4c, 0x321caaab52a280003b4d, 0x2000000000000000000000000000000000000707c872aaadb93b400782b50, 0x1483da65741b935c0005cb51, 0xb4034b275480001b1b, 0xa8647de83fb6375285400782b51, 0xa864a5de83fb7720c00782b52, 0x1498c041fdbb939dc00782b50,
0x2601a593aa400782b50, 0x2b7be424b2b2a80001924, 0x20a12593a95400782924, 0x2b1a8363d4b5649280001b51, 0x563525fc15bdb9b70aa9400782b51, 0x811ceb219e4215480001b52, 0x20a12593aa400782924, 0x401dd1372751b80001b3f,
0x2a1753946396159595400782927, 0x201a593aa400782924, 0x4034b275480001924, 0x4034b2b4800081927, 0x16a407005cb1b, 0x4e0dfd57b92bc00782b4f, 0x1f1557537e08b250caca80001b50, 0x4e01cb2b480001927,
0x8630d4b749280001b4f, 0x8cc1eb7aeb36e555080001b3a, 0x8cc782b7aea37f75280001b3a, 0x2297c00d200000b50, 0x4034b2b480001924, 0x43198f07fc2150aaae80001927, 0x1198f07fc2150aaae80001927, 0x8a3300efd265b280001b3a,
0x32bf5016fd20ce80001b50, 0x4fd4c1ffe9375b75280001b3a, 0x2797a864234004c7bb51, 0x27ae02b4a4c80003b52, 0x98cc783feb75b75280001b3a, 0x8000000000000000000000000000000000000000fff339badb954007829bd, 0x8c60d55bf5f73295c0550079be, 0x4a01b257480001927,
0x2aa02954a2ac800039be, 0x11a83554aa515641aa70009bf, 0x46a1a155f75f73fa80aaa30009bf, 0x230095f5d4ec9280001b3a, 0x8d4683febf25780001780, 0x52a484590800019bf, 0x22806a4800007b3a, 0x8d46857546e65b575755080001943,
0x8601eaaa8b32a55080001b02, 0x155283eaaa9b2a5280001b50, 0x8350f51aa00005b52, 0x2a5b3825950b2a00005b53, 0xcdd870acaaa9532a5280001b50, 0x5b22c09e5472a155080001b54, 0x5b270a09e5472a155080001b54, 0x19b010aea8dcd472a155080001b50,
0x43817257480001b54, 0x983950b2a00005b55, 0x250692800007b56, 0x8003257480001780, 0x1d001c1280001927, 0x150d96b2a95299280001943, 0x1f047ada8b552803000a09, 0x10cb6353f5555d6d2955280001943,
0x808d4e2e95299280001a09, 0x29384b76a15295276280003b17, 0x4000000000000000000000000000000000000149def6b6152ddfd9baeaa854018682b50, 0x4c1e99280001b57, 0x47a357832fe67375d550a80001943, 0x75e40063d280003a09, 0x2784aa8b55280001b08, 0x23fe8d7435294e359280003b17,
0x4779d18596359280003b50, 0x47a357832fe6975d550a80001943, 0x2f3839c32b480001943, 0x14e86a4800007aff, 0x42839c32b480001943, 0x2b3565554ab75d5480001b17, 0x4026432b480001b2e, 0x2f482c32b480001ae8,
0x4382c32b480001ae8, 0xa4f526495480001aff, 0x4051ad5a0acaaace80001b17, 0x800432b480001943, 0x404350372b480001ae8, 0x450d65554ab75d5480001aff, 0x40435172b480001ae8, 0x2174f2708552a7b27680001b17,
0x6c138575aa6b5d5480001b2e, 0x201a9fb2b480001927, 0x4035172b480001927, 0xa92a649c26d5b554aeaace80001601, 0x8c0427ffeaa375d55280001601, 0x75c6d000006990, 0x4031f2b480001601, 0x80032b48000162f,
0x6d4161a848000177b, 0x2000000000000000000000000000000007a86932bf27680001783, 0x19792a500003924, 0x9c375b2bf27680001927, 0x95432ab72580005931, 0x8dabf275480001931, 0x9400000000000000000000000000000000953ca8480001ae8, 0x175a640c940b004b08,
0x43029ebf275480001766, 0x53a63c2195d956aacaa8541418482ae8, 0x3a01cf5f93aa400782b08, 0x74039ebf275480001b0f, 0x1014000000000000000000000000000001e4a837e87654d928000815f7, 0x4049ebf2754800015f7, 0x4f5f93aa400782927, 0x9ebf2754800015f7,
0x32bf2754800081766, 0x3eb02aceeca800005927, 0x12439b7b2bf275480001783, 0x248077b2bf275480001783, 0x8077b2bf2754800015fb, 0x81bb2bf2754800015fb, 0x101cb2393aa400782783, 0xa47f9542bb2be70055007927,
0x846042192a819280001931, 0x3b2bf2754800015fb, 0x32bf2754800015fb, 0x5e08af5d6a8155280001766, 0x210af5d92a8155280001766, 0x2b39b55f906ff0003783, 0x108c124c800003927, 0x2304caa95646e680001931,
0x10aa9656d54500000ae8, 0x3675f93aa5e0002766, 0x4012d8f552800081783, 0x4ebf275480001766, 0x8e5b55aeca8554d9280001763, 0x13d0d674d59952800007990, 0x4ad529ab3aeb6ad5d552800019cb, 0x10000000000000000000001b54a3bee9aadab57554a1dc80079cc,
0x104b2f27dd355b53baeaa94350006923, 0x96d6ca5531a8000055e5, 0x210d4a6a87ee4992800019cc, 0x961182bf2754800019cd, 0x545aa94500079ce, 0x4c601554a3b7b5480001ae8, 0x3a0a1a4aab67bb806000b08, 0xe828692aadb93ba758e000b08,
0x86bf275480001b08, 0x420a1964234fce8061000b0f, 0x400615f93aee80001b17, 0x5c30bb432c9fa80161000b1d, 0x932e286950154806000b20, 0x800c2bf275480001b17, 0x372792c34a94a954806000b1d, 0x4c600ecaa854ee1552806000b1d,
0x2118332ba48007b20, 0x42bf275480001b17, 0x2bf2754800015f7, 0x403cc6355f954800015fb, 0xc95a3bd6654a7b5d55280001763, 0x100298c6aa754800015fb, 0x2702c94ca641fb0003763, 0x100298c72754800015fb,
0x98c72754800015fb, 0x2286a4800007766, 0x11826554f6d6e680001923, 0x40047275480001923, 0x4203ac8007e802931, 0x85a1a75565ec5d005802990, 0x472754800015fb, 0x275badd9400782990,
0x4201ad8c72b4800019cb, 0x46ee02f9b4ea1000059cc, 0x84008c72b4800019cb, 0x40000000000000000000000000000000603fc2cae8000819cc, 0x4202d9472b48000173f, 0x10000000000bb7002a0dc95cb0f1a023782, 0x42079472b48000173f, 0x8400c72b48000173f,
0x2059c72b480001782, 0x16bbc80afe2dbeca800019cb, 0x95dc004150ace800019cd, 0x800c72b48000173f, 0x13a406d54ebb550800019cb, 0x32090472b480001a01, 0x3202472b480001a01, 0x16bbd834aba71aae80001a8b,
0x5aee69b6afe2ddaae80001a89, 0x400472b480001782, 0x11874005f280001923, 0x9f618775f49badba4007829cd, 0xa954e686ff5badba94007829cd, 0x537a686ff5bababa9400782923, 0x218c0e7f5badba9400782a01, 0x1483a87d2000001a89,
0x5461f27975bababa94007829bb, 0x130402b0472b4800019bc, 0x8b242904c32b4800019bd, 0x13040b0472b4800019bc, 0x892490472b4800019bd, 0x10c0b0472b4800019bc, 0xaa64580db280001a8b, 0x100d0472b4800019bc,
0x8b4890472b480001aff, 0x101890472b480001aff, 0x4090472b4800019bb, 0xa83143d91b82080007b05, 0x10090472b480001923, 0x10472b480001923, 0x56aea00baab9ea152800019bb, 0x4ceaea03a8295b752800019bc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x2a5970a1dbc8f257800019bd, 0x554014a95aa1000059cb, 0x13472b4800019bd, 0x472b48000173f, 0x2286f4a969b508000176a, 0x4a286f4aa4bb5080001782, 0x128c016a800079bb, 0xd865c030a5aa1000059bc,
0x150cb81fed42adbaaae80001782, 0x55e02f8f257480001782, 0xabc050b257480001782, 0x10c050b257480001782, 0x5d4ce05bad83d552800019bc, 0x2ed53015d6cf5d552800019cb, 0x16a981fdd6cf5d552800019cc, 0x1505841ea1000059cc,
0x2aa077a5bf2b000059cd, 0x10c050b2b480001782, 0x5a3d4b4d54800019cb, 0x10fc01ea100005a01, 0x269e3d4b4d57180001a1a, 0x2f250544f82d759555280001a8b, 0x5da05975aea1531800019bc, 0x10070b2b4800019bc,
0xa81a03f2b4800019cb, 0x800fc9d64fc300682a1a, 0x941fff2759080001782, 0x43204800e44cb937, 0x168400e685e00029cd, 0xae80254e14a85c00063dc, 0x5c040df95fd8000162d, 0x81a03f2b480001a1a,
0x2ed0c5aacbd7c2a1480001a8a, 0xb8f0343257480001a8b, 0x2e3cf0f95fd80001ada, 0x200bf54f555080001af4, 0x80000000000000000000000000000002b890c655e8c95080001aff, 0x96c0a350afdbc00782b05, 0x5c0d0f95fd80001ada, 0xa86246591ac8c295080001b08,
0xa81a1f2574800019cb, 0x40d0f95fd80001ada, 0x81a1ee675480001b08, 0x9cfa18f675419b1eec80001b0f, 0x65a1d4b7643e34acaaace80001b17, 0x4dd0a1f275480001b0f, 0x8032a1f275480001b17, 0x9a021f275480001b0f,
0x81a1f2574800019cb, 0x27fd90c66b1eafdba76400782aff, 0xf98e5555a95952a80003b17, 0x81a1f2b4800019cb, 0x1701040370cce80001ada, 0x1768218723d52dacaaacca8000160c, 0x10010eb275480001ab8, 0x800000000000000000000000003c00dd393aee800015f7,
0x41e18b91aaee8000160c, 0x41e18b93aee8000160c, 0x20421f5c8ebe91400782a8a, 0x83c31727548000160c, 0x8000000000000000000000000003b9cb041dae19280001a8a, 0x4f7791ac94b00682ab8, 0x100172754800015f7, 0x80f1b2b48000160c,
0x801bf2b4800013dc, 0x407c8b9080008160c, 0x100172b48000162d, 0x3e725748000173e, 0xcbd80b6ab6d50ace8000176a, 0x155081f2aed50aaae80001782, 0x17b80befaed50ace8000115e, 0x27257480001782,
0x2f7014bae5950acca8000115e, 0x1d01c1280001943, 0x8ede968000059ab, 0xa53aa915ad4c8000777f, 0x2f01fae5950aaaca8000115e, 0x325748000115e, 0x84007ab32fa000382600, 0x2e6b480001600,
0x102b72b2a8000176a, 0xeb986d7557640078277f, 0x103f2b480001601, 0x3f2b4800013dc, 0x32b480001601, 0xea82df38000362f, 0x100152a94fc2aa280001637, 0x250069280000776a,
0x3e6b61559928000177f, 0x1007bf9fccaec9400782780, 0x87edd74df55400782763, 0x200032992800081780, 0x8072992800081783, 0x32992800081947, 0x80ac1928000819ac, 0x57d65d3728000819ad,
0x208060c94d00039ae, 0x215b0aacc940078277f, 0x47b161f0ae9bec800019af, 0x82964b9132000039cb, 0x20997a9bcbc8e5ee66764007829cc, 0x40d465aa929992800059cd, 0x20997accbc8e5ee66764007829cc, 0x6c2a47591bc26800019cd,
0x47050fbdae9bec800019cc, 0x81c143f32a4800019cd, 0x1000000000000000000000000002c8002b94c94007829da, 0x8e0a1f0ae9bec800019af, 0x80000000000000000000000000352012b94c94007829cd, 0x1000000000000000000000000000a012b94c9400782a1a, 0x42193b4d00039cc, 0x36049154e5790cccec80001a89,
0x84327680001763, 0xd8124550acff855667640078277f, 0x44921dff0ae9bec8000177f, 0x23001590ab2000019af, 0xe832e8000039cc, 0xf9a4b96aab33a9d52800059cc, 0x2244eff8574df642400577f, 0x540c200000009cc,
0x1040641a9cef8565d612f0482a89, 0x1901c95080001a8a, 0x24cb820000000a8b, 0x400eff8574df642400577f, 0x402c32768000177f, 0x23879ff0aaccacc98420000a89, 0x808179ff0ae9bec80001a89, 0x14920d7e15599280001ab8,
0x439c327680001a89, 0x9dd208b53f855667640078292e, 0xbbd81cb00282ab8, 0x44a9ee653b7665b1b80b4802abe, 0xb81859ff0ae9bec8000192e, 0xc860cc82757ae9b94070482779, 0x9c327680001779, 0x4327680001779,
0xac8000fe80277f, 0xe8194b0038192e, 0x29fb75b5728000192f, 0x2b20165554d95007a89, 0x1014eaaab9f6af2a0caaa9b20081a89, 0x2192420a9a152aaaaa80001abe, 0x2a19060e8486821a89, 0x100000680000003e7ce47531f64083412cbabe,
0x2a1935c1d002821a89, 0x1558c2beeaaaaa6b80781abe, 0x80000000000000000000000000000000000078000005819a3, 0x54320c1d002821a89, 0x57c2beeaaaaaff00281acb, 0x4000000254e5552a8fa599d6825412aabada, 0x54320cd0028213a1, 0x46bef572bfdad00aa0b96f,
0x64a97076400554cb782, 0x150c9ae6801aa0b73e, 0x54320cd002813a1, 0x400000000000000000000000000000000000000001001280008173e, 0xa86418000813a1, 0x33f32b0641280001782, 0xa8641800013a1, 0x423cbcf85542aaaaa6c8007782,
0x1082ff3ef6beeaaaaa69aa003782, 0x56395552bd855433a6b8b003968, 0x211fdcfded7dd55554d0003782, 0xa65461c8007968, 0x423fb9f857dd55554d0003782, 0x2995b90cdd9003969, 0x12dc7d900396a, 0x94a7e15f72ee95ad9003637,
0x1027ced5655a12ab9ce4ba000096b, 0x43eb2b2508555ed64dcc2a08c00596b, 0x8900ac84b290acc8000196c, 0x4234320cd0003637, 0x6dd5566ec290acc80001782, 0x2031ecaac9421550aaac80001969, 0x230aaac9421550aaac80001969, 0x41d764a9d2e4000496b,
0x434320cd0003637, 0x25802094cb000396f, 0x3aa9255543b3290acc80001970, 0x20add5566ec2190acc80001971, 0x1483aaaac9421550acc80001972, 0x4320cd0003637, 0x8000000000000000000000000000000000000f010000004926, 0x806aab33a10aa855564b0004971,
0x2020e1928a000059ff, 0x202246aaaab27612adbacc80001a89, 0x155599d08556dd5564b0004a89, 0x106aeaa9421550aaac80001abe, 0x2a129f8556dd5564b0004abe, 0x80d0864180001763, 0x52f907555674332a5508000196b, 0xafb9c12aaa8b332a9000019bd,
0x806864180001763, 0x32b7921aaacdd8a00005936, 0x3eaaa26daf2aab760affe8000196b, 0x864180001763, 0x21e1f5caaca5aa00005779, 0x100655c7b75f75080001787, 0x41a5557fd274dc2400592f, 0x106acaa976e4308000196b,
0x1592c500000971, 0x1002aaffa0cec800019bd, 0xa495280a80e0009c6, 0x10beb5953e43080001779, 0x10e40014ca8000592f, 0x43031d41db752acc8000196b, 0x16df8ec5d3f96800059c7, 0x2905d53e43080001779,
0x22ca5448564b74e80005abe, 0x217e476e6dbafbec80001abe, 0x4293fb1fc2b80001acb, 0x520a13e43080001779, 0x742949b83a5f1c80001abe, 0x872001b74acc80001ada, 0x5207ae0edbafbacc800015ed, 0xdada2ac9280001abe,
0x521413e43080001ae8, 0x52053e430800015ed, 0x102541d0aacc9dc80001779, 0x81a0edbafb9dc80001779, 0xd81701bd164950800019bd, 0x1040773e41800019bc, 0x40773e41800019bc, 0x2eaaa5bb01d55bf6afbaae800015ee]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0xf976ec06541db75f750800015ee, 0x2aa01db8a74aa80007936, 0x219c06a0edbafbec800015ee, 0x10fc07d5000005936, 0x3a015cdaa921550aae8000196b, 0x299380cdaa921550aaac80001640, 0x104e136aaddb7550acc80001640, 0x4e136a0edbafbec80001640,
0x4e172a6ea5d0aadbaaac80001969, 0x361c553d554ba1550aaac8000115f, 0x5ec086a697d555502a0000596b, 0x209c355dcaaaa82152aaac8000196b, 0x104e172b2a5d0afbaaac8000115f, 0x1b0e17aae7d2adbacc80001969, 0x104e172b29d0afbaaac8000115f, 0x40d3e418000115f,
0x20860c94d00035ed, 0x200000000000000000000000000000000000000fd579fd2ac9bec800015ee, 0x400000000000000000000000000000000000001f2b67d0aac9bbbc80001640, 0x41266419280001779, 0x1319e95bd54a8200003787, 0x26925ebb25992ac94d70004969, 0x807b67d0aac9bbbc80001640, 0x807a0edbafbbbc80001640,
0x800000000000000000000000000000001c02a76f6ba10ccac80001787, 0x2035d0ae85766564d0003969, 0x8072ba15d0aacccac80001787, 0x40000000000000000000000000000000000000a035d0aeccaeccac80001969, 0x8072ba15d0ae9bcac80001787, 0x1584eac97677676400782969, 0xa4916eb94c940078296b, 0x807ab25d2e9bec80001969,
0x807ba5d0ae9bcac80001787, 0xa42f4ecba1550aaac80001782, 0x320755000005970, 0x5217a765d0afbaaac80001782, 0x807a765d0afbaaac80001972, 0x1023d09d5000005993, 0x3a1ece80058029bc, 0x6da1f5a54a5faa80520019c2,
0xdb43ef9555550ffadabaa8058029c2, 0x84ecaabe4180001935, 0x259e755ba5f180005972, 0x109d950e4180001935, 0x109dd0e4180001969, 0x74000045ab993, 0xebbf9641800019c2, 0x5c5dbcaca9742beeb320b68069c6,
0x400000000000000000000f1b82beaaa9742beeb320b685819f1, 0x777cb26b800019c6, 0x113e950000079f1, 0x8574a85954ac80003a05, 0xeef9641800013a1, 0x15d950e41800019c2, 0x1d950e4180001782, 0x1dd0e41800013a1,
0x6554ab3720c007825ee, 0x203655533720c007825ee, 0x100df7320c9450007787, 0x20375533720c007825ee, 0x75533720c007825ee, 0xeaa66e41800015ee, 0xeb66e41800015ee, 0xb6406b33255d2976407d000787,
0x20559055a0a80005933, 0x3a9904aaa7436f280001784, 0x416ab2a6e55db752cac80001784, 0x17c80d565554abb32a0c80001787, 0x1701611742280005935, 0x1d68e41800015ee, 0x3f3603aaca5aa080005784, 0x106404a96941280001787,
0xc89507d0ba00005933, 0x104172b2ad3b0afbec80001784, 0x10c114eaab2aa9d0afbca8000578a, 0x4172b2ad3b0afbcac8000178a, 0x80add3e4180001933, 0x1001d3e4180001640, 0x327d0ba0000578a, 0x812fd3e4180001143,
0x2fd3e4180001143, 0x82f24b2b2af3ea1375f728000178a, 0x1d3e41800015ec, 0x20b4bdff054e6400002640, 0x3201c2a5280001784, 0x2083c928000178a, 0x8d2c93e4180001640, 0x2d5792b3f4280005784,
0x1056c0952800005933, 0xbcfc48e7c1db7ec80001952, 0x400000000000000000000000000000001a94495d65db71bec80001954, 0xbcfc4afc1db71bec80001952, 0x101c93e4180001640, 0x1d2befe9cd80005784, 0x800000000000000000000000000000000000000a6414bd2edbafbec80001780, 0x82027e8326f3180001952,
0x400000000000000000000000000b2003e6ccaec9400782954, 0x56fa155bfa5d93752ec80001954, 0x7fc6ee1550e80005969, 0x56300f55b6ed080001936, 0xac605fd2ebabafbec80001936, 0x41d12dfd2edbafbec80001780, 0x83a25be0edbafbec80001780, 0x9e1dbf67db752ec80001783,
0x10414bd2eddfb9dc80001935, 0x128e168400782936, 0x56fe04a974d080001952, 0x100f3e4180001143, 0x1000000000028000000000000000000005d81bc3c2a550800081640, 0x2ff04b61ca9742aa15080001780, 0x5fe1dbfa5d0afbacc80001640, 0x12c4c97c1d0afbec80001778,
0x96faa3fc1d0afbec80001783, 0xbc15bfa5d0afbacc80001640, 0x2000000000000000000000000000000013af2a8d65db74acc8000170c, 0xc9661caac2ea5500001778, 0x5fa05fd2edbafbacc8000170c, 0x320ea500003783, 0x103950e43080001778, 0x2a0cf7e4eac2ea900001924,
0x2bf5752c90742a5280001935, 0x1950e43080001606, 0x1d0e430800013a1, 0x194c94d0003606, 0x1d0e41800013a1, 0x10000000000000000000000000000000000007803d729928000160a, 0x13e418000115f, 0x80955b5d4ccec800013a1,
0x76741e80680260a, 0x40dd9fd4c9bbbc800013a1, 0x1d9fd4c9bbbc800013a1, 0x8020c8419280001640, 0x36f18931ac99c2d596800015fa, 0x100000000000000000000000000000012041eec2fab215555928000170c, 0x4492f50a98d564aaaa595195f3a003778, 0x554118000160a,
0x4000000000000000000000000000000f90405eb32a55590aac964007825e5, 0x10000000000000000000000000000000e083d6f4eb215599d951df20782148, 0xae41180001148, 0x40572992800015e5, 0x641180001148, 0x572992800015e5, 0x965fd4ccec800015f5, 0x4bfa109bacc800013a1,
0x87a109bacc800013a1, 0x5a02a5544ac800015f5, 0x405d52aecca96564ca00065fa, 0x4d0f6dd7dd664007825fa, 0x83de3e41830000640, 0x107832e418000162d, 0x832e4180001143, 0x8100c156a656cb0028162d,
0x8364180001143, 0xf80c156a656cb00035fa, 0x12d5fa14aaac800015fa, 0x940000000000000000000000000000005843429542aaa800481640, 0x2780164180001640, 0x4000e41800015e6, 0x10624b76edbadabec80001634, 0x12800000000000000000000000000000001800ca80048163e,
0x80064180001640, 0x6c171de857dd664e0006655, 0x102ede61edbafbacc800015fa, 0x641800015e6, 0x8a001d5d2800035f5, 0x42c680180005fa, 0x208164c8000362d, 0x8400d5d52800035d5,
0x100000000000002476634, 0x229dc000640, 0x1000000000000002d40680ab655, 0xac8b758270c, 0x1000000000000001a5405480d710, 0x641c0004c8010e730, 0x24cb820734, 0x1549400a3bb763,
0xec801ae14778, 0x2000000000000005a8009c0779, 0xa8277b, 0x1300000000181780, 0xbe801ea0b782, 0x1155c53ab784, 0x9fcc991a482924, 0x10c940a6f82925,
0x12c8016171927, 0x9404b492e, 0x21d543ac80292f, 0x2680140935, 0x54056919feee34936, 0x55320ca94603eee34946, 0x12cb546c8094094b, 0x414cca49fb03952,
0x15000e597954, 0x9bcee9195a, 0x54085c96ad6ab969, 0x2704ee596b, 0xc96ae596f, 0x32000237970, 0x2fe280873e2b971, 0xd9aa0ba0522b972,
0x55c0a82864aba37d797e, 0x33a1284a4a9b7d7983, 0x80000030e05aba959b2984, 0x10000058dc38f767d9b7d7985, 0x4000026552f6a1ea10c6e5988, 0x1b301250c6e5989, 0xe98ea1e50c6e598f, 0x4a2a864dd8772e5990,
0x94550b28772e9199c, 0xf9c75979ae, 0x251542eecfb72e59b1, 0xe9961e50c6e598f, 0x980000000000000000049bb, 0x1d301250c6e59bd, 0xbd9216e32846e59c0, 0x6cb0377197546e59c2,
0x5e4cb0375d92846e729c6, 0x2a48df70c943f55919c7, 0x549f1a0b555559cb, 0x200000000004800003c59280019cd, 0x100161d50aa81ead2abce6409d5, 0x74000aeaccaa8002819da, 0x150064014ca8000592b, 0x32000757566555da19355643dc549f1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x80090eaccaab875ee4d5596c96fa949f1, 0x2a05d6ac800039f3, 0x102ee8555430c80069f4, 0x4c0db3bb0c6e59c6, 0x2a6801c209c7, 0x32001555401c8069f1, 0x2e65801c09f5, 0x2a480abb852a3997d79fa,
0x2a4c895770a542617d79ff, 0x2ea046bb8642b3237d7a05, 0x4d7b50ec01a2ba0e, 0x204a9540035484296, 0x15242104fc29501a16, 0x36ba37b429d7a19, 0x6c7b69a670ee5a1a, 0x2ea482ad3f0a5429d7a21,
0x8cc059dbb0c6e5a69, 0xa8cb55d02a3a85, 0x23aba932b26abb9fc854237d7a89, 0xaba8152fddcfe7554237d7a8a, 0x8cc0ddbb0c6e5a69, 0x1755354d95770ceaa846e5a89, 0x1752674d5770aa854237d7a8a, 0x2a6eaa6a9c9735b90a846e5a89,
0x546d5b9586a3a85, 0x26eaa6aa465735b90a846e5a8a, 0x4c0ddbb0c6e59c6, 0x19b0e37a1a, 0x1301250c6e59c6, 0x5a508c0a69, 0x8415419081a89, 0x81057197546e5a8b,
0x1524169425901a98, 0x4000000000e00000ef273a82aeceaa846e59fa, 0xa4a12a5286f1abe, 0x5e556305531855ec6e59fa, 0x149401d740ac7, 0x800003bca4aa0aa63d909840acb, 0x200000ef2a682a98f556646e5acb, 0x100000000000000035e546b05531856646e15ad3,
0xbcaac60aa630a846e59fa, 0x3e042903acb, 0x55425507f3522bad3, 0xbca95c60ae30a846e5ad5, 0x2a4cac970a542617d79ff, 0xbcbc6a0e50c6e5a16, 0xbcbc61650c6e59fa, 0x8fc00ee5a16,
0xcbc60ea50c6e5988, 0x192552054c611c09bd, 0xcbc61650c6e5983, 0x64f361650c6e5988, 0x276aa7f5050c854237d799c, 0xc9c61650c6e5988, 0xbc61650c6e5985, 0xe9ca3d640ba2989,
0x124000000001400002c0ac800399c, 0x54d61054856dc6e59b1, 0x86754008522b9bd, 0x1021650c6e59fa, 0x2ab2f6b212e32846e5a8a, 0x55642b212e32846e5a8a, 0x15997794ca8a90ee5a8b, 0xaa8a60ee32846e5a8a,
0xaaacbbf97fae9146e5ad3, 0x554f520ee32846e5ad3, 0x195552a42ee630d6d590efad5, 0x2a173365f5b541ad5, 0x80056552aa1e6806ad9, 0x940000000000000000000000000000000000e554f080381ada, 0x3200155541c8006ae5, 0x400000000180001ae6,
0x402ca2a8e9d02d25df420ae8, 0x5407019640355d92806ae9, 0xa80265aa3cacaeaaec95a4a420ae9, 0x5555555655764b2525df420aea, 0x22c5aaa80802aea, 0x1700215a65e484aeb, 0x202aa7acadae95555e484af0, 0x941551d555556d7542aaaf56ca420af0,
0x1f482a3aec86d6dc395929740af2, 0x8e1e816ab348cf217420af3, 0x44a98aaaaaab6a76b6eb279592740af0, 0x33f2779250c6e5ae9, 0x1002ba3caa9f202af0, 0x1d28ab2fd95b3f2ca9ffafddf420af2, 0x126448654039550000af3, 0xa67e4e0ca50c6e5af2,
0x10bb0abfe7522adaf4, 0x67e4e0e50c6e5ae9, 0x533f20d9d0c6e5af4, 0x2303f476a83c20af5, 0x2a005d6a80f40aff, 0x10e816b23d0caa80f40b02, 0x1b1816b230ecac206b04, 0xa67d5424a50c6f60b02,
0x9e000a6407a94b05, 0x8015419bd293a94b05, 0x533f21252b5c6e5af2, 0xa942e640b08, 0x20bdb5d09e43c9fa5b0f, 0x176a5411e420d9684b10, 0x360c940b08004b16, 0x86282b6aab2aa97b9ce5ae77a0db17,
0x1700f36c1684b1a, 0xcc98b4872ad7b802b1c, 0xc81332352755595b1d95c143db1c, 0x434375904130b1b94fb202b1d, 0x817f5d64104c013202b20, 0x533f20d2b5c6e5af2, 0x404c8d49d5565552f7dd915740b17, 0x80b4ce86a858ba53d41b1c,
0x10549d5565552f1eca6cd740af9, 0x82a67d541a50c6e5983, 0x2dd2adcbd6655416bae72af9, 0x6557d6ab3252f9af32a32b17, 0x2d4aaaabb9ac7639bd31c8c2e532af9, 0x2d4aaaabb9ac76b75d31c84c2e72af9, 0x20e4203cc8006b17, 0x3ed6b8e65d55664db74c8be6e72b1c,
0xa67e41a50c6e5983, 0x332a165edaf2, 0x2024a8400b5002af4, 0xaa77450aead8646765509ecbdc2d2af9, 0x41f36b20d2bd46e72af9, 0x9fcd83dc611c0b02, 0x42ae0af4db1c, 0x23a821db5d956ba855f2d9bd2edb1d,
0x419099500e554322b9ca198420b21, 0x203f2b2ab212d8f65ae617bb3b21, 0x4a00536c2740b29, 0x33f20d28637bd2b21, 0x33f20d2bd46e72af9, 0x4906f6a8200b915a2b2e, 0x67e41a50c6e72af9, 0x9400a6ab802b21,
0x4048aa0a543906ae996c840b32, 0x1b02f700fd9684b34, 0x20d96b65a00b9684b36, 0x2f000e8a01fb202b3a, 0x67e41a50c6e5983, 0x757f473bb2a1d930c6ee12ae9, 0x4322532ba190eb3af9, 0x65461632bd46e5ae9,
0x532a30ca6edaf9, 0xace8d6993eb86da94b02, 0x400ca8c2c650c6e5b34, 0x400c9c2c650c6e5b34, 0x864016bbe1b3b, 0x235d9d7f0ee90ee5b3d, 0xccaac8fd7675290ef21b3e, 0x1d281ae12b3f,
0xc9c24a50c6e5b3e, 0xc9cd0250c6e5ae9, 0xc9c1a50c6e5983, 0x2aa9f792e32846e5988, 0x1900650c6e5988, 0x101650c6e5a8a, 0x1304ae5ad3, 0x3ab51aa3af9,
0x647e9424adb8c0b02, 0x1f70ae5b05, 0x430b9d0ae5b34, 0x1bd6c89b70a54267d0cba21, 0x27d0a10c8542376fb3e, 0x6cfa14e50ae5b3e, 0x170400ae5b41, 0x4e0697497d7b43,
0x6cf21a650ae5990, 0x6cf21e50ae5990, 0xd9c0e50ae5990, 0x1094066846e5b34, 0x81a50ae5b34, 0x490b2e92e5b3e, 0x9ca5034a37bb3b43, 0x76e74a0770a846e53b43,
0x3b726f03b94237d7b44, 0x4a50b2857d7b43, 0x94a1650ae5b3e, 0x921650ae5b3e, 0x1180250ae5b43, 0x4b3eeaa85802b44, 0xa6c0250ae5b47, 0x775c377142903b48,
0x19559795e96573a40b4b, 0xabc0250ae5b4b, 0xeaccbf95457d7084ee5b4c, 0x85d4dd641a52846e5b4c, 0x10c0250ae5b47, 0x100650ae5b47, 0x13eeaa858140b4c, 0x101250ae59c0,
0x250ae59c2, 0xb9dd815e0239c6, 0xca98e420a92846e59b1, 0x32a7732a16e92846e59b1, 0x2776ea16f30ae59b1, 0x2b30ae5b02, 0x17000e8bfa08006b3e, 0x5400a2aa800c500b4d,
0x55674dd57f4104a82b6fd4b50, 0xb802554215a8741a286b51, 0x4aa1dc0000b0c86659, 0x3a1555120000fd0ca84659, 0xed9ddb9a8485742b2e61d5554659, 0x4eedccb4dbcbd9b5c2619465d, 0x10808de421496543b50, 0x2776e1ef30ae5659,
0x54ed20e575146e565d, 0x2a769072dbdc6e5b50, 0x1ddb57507b50c8747a2b51, 0x2776a01b575705426d2b52, 0x17680f4081b53, 0x4eec0a5b30ae5b50, 0x200000000000000017219772aa86b3eba28c0b52, 0x2000000000000000072bb2eea0ef212846e5b52,
0xeedaba83f9cbcb47a2b51, 0x2777616f30ae5b51, 0x656057d7b52, 0xdaebcb57e1146e5b54, 0x4eec0af30ae5659, 0x17bb528d79857d7b50, 0x12d9292807b51, 0x17bb48d79857d7b50]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x155b0de001b54, 0x4c2000420b58, 0x37691af30ae5b50, 0x6cc000420b59, 0x981af146f60b5a, 0x6ec0af30af60b5a, 0x66ec0af30ae59b1, 0x1557bb3a8b7908a37d7b5b,
0x6ec0af30ae5659, 0xce82c68c09b1, 0x1280330ae5659, 0x22d49281b50, 0x3f6296359f1946e53b5a, 0x4c00000000000000000781b5b, 0x7ec20159f1946e53b5c, 0x6edc02ab0ae5b5c,
0x40000000000000000000000f181b5d, 0x36bf121537f1946e91b5e, 0x15b12159f1946e5b5e, 0x32f7e02359f1946e53b5a, 0x6ec0eab0ae5b5a, 0x2fe6b404637b5c, 0x4a07dd2946e5b5c, 0x940ef0ae5b5a,
0x4f0d5033637b5e, 0x2f210a9d879f50433637b5f, 0xa6dd4ec7bcab565546e5b60, 0xf8ab21f43452b61, 0x4000000000000002ef36aefab2aaf0fad8d664c2393b62, 0x7cbb63de56c6b3237d7b5f, 0x1f2ed8f79b51a846e5b62, 0x200000000000000000000fc1c64c84c0b63,
0x8ba0b597b64, 0x1f2fc8f795758426e5b65, 0x65ed323de55cb9b7d7b66, 0x1f2fc8f79575846e5b65, 0x3e538f79b51a846e59ac, 0x4a134aa2a812db62, 0x1d0aa85743baacb55ee5b67, 0x8000000000125000000a852aa0f5d76fd5746e5b68,
0x94e0a390ae5b69, 0x6429313ae718ef21b6a, 0x9416390ae5b69, 0xaa94a686e34d63b6b, 0x2553f5517ae5350ae5b6c, 0x4aa15517ae5350ae5b6c, 0xa6dd4ec7bca9ad6646e5b6d, 0x956dd4ec7bca9af646e5b6d,
0x12aabba9d83d795372946e5b6e, 0xfbcbba98dd795931946e5b5f, 0x20000000000000049cb8a17ae9eaaef6e6b3b6e, 0xab427ac553979d4bb6f, 0xbcfbe8dd79d31946e5b6e, 0x1485643ebce99f546e72b70, 0xeca9fae83d79d33846e5b70, 0xbc94246b0ae5b6c,
0x4aa7ea3f5d6118c0b70, 0x3eef363c6b08ae5b70, 0x2e591c779d3198c6e5b71, 0x10000007de5ec7ebce98cc637d7b72, 0xfbcbde83d79d3198c6e5b73, 0x7dfc246b08ae5b70, 0x32eea5b0bae718ee5b73, 0x80000000000000000000b2507fd246e5b74,
0xcbbcbd8fd79d31a846e5b5f, 0x19779709d79d31a846e5b75, 0x800002fc6f07ab31946e5b76, 0x1977f383d79d31a846e5b77, 0x7dfc246b0ae5b70, 0x32eaef0bae718ee5b6a, 0x1000000642083d7298ca37957b73, 0x8000003219483d79d31946f21b73,
0x100000065ee7741ebce98cbaee5b77, 0x40000000000a000000c5548001b78, 0x219545ac8022b79, 0x2000000cbabce8fd79d31946e5b77, 0xf94246b0ae5b6a, 0x3212e85b79d31946e5b6c, 0x8000012e5903b79d31946ee2b70, 0x32e5385b79d31946e5b6c,
0x3e5385b79d31946e5b6c, 0xf9416b0ae5b6a, 0xbda54c040ae5b6c, 0x400001ba190aa83d79952946e5b73, 0x9416b0ae5b7a, 0x8000012190aa85b5b375318546e5b7b, 0x8000012190aa85b5b95318546e5b7b, 0x7cc6a487b7c,
0x425385b5bd318546e5b7d, 0x1b4fc8ff533c637b63, 0x9d9da64ba5fb533d7c0b7e, 0xfddfc85b5b7730d46e5b63, 0x100000000000000000000fbaa46dfca94b72e5b7e, 0x4000001953b90c85395b95318546e5b7f, 0x4000001953b90c85b5b95318546e5b7f, 0xddfc85b5bd318546e5b63,
0x2000000add825ddfe94c69d7b7b, 0x4000001b5b99085b5b95318546e5b7e, 0xa520694f81b7f, 0x4000001fb99085b5b95318546e5b7e, 0x2000000adba84249ddfca854aaf2e5b7b, 0x1bb385b5b95318546e5b7b, 0x2b760974a9790d4637b7e, 0x10b4e0fdf832f7d7b80,
0x1bb385b5bd318546e5b63, 0x36bd51ea73f55d57d7957b7b, 0x400000000000000000939d42a54cadddb7e, 0x25385b5bd318546e5b63, 0x94a4a8d286ae5b5c, 0x3b2194c0b7b, 0x1929d4aa1cbe9fa8546e5b7d, 0x4000005572c1efe9fa8546e5b7e,
0x1772a8c1eade9f9546e5b74, 0x10000018000004852386cfd4a9d7b81, 0x2538f557d318546e5b7d, 0x56e10ca8590a946e5b82, 0x12b8576543b5590a8546e5b83, 0x192b8432aedb55928546e5b6f, 0x2fee4a8d286ae5b83, 0x2000000000000000000000e1bb70f1c942b6aae5b6c,
0x257083db559318546e5b6c, 0x257083db5d318546e5b6f, 0x94e1e10ae5b82, 0x94e0f0ae5b74, 0x128050ae5659, 0x9c603e094637b5a, 0x8000003dd555907a7947e1b7a, 0x4000000000d000007a8aaa11d2a715522bb82,
0x2b2717aad0af21b7a, 0x56403aad0af21b7a, 0x10b53bafe5524d52db84, 0x5641aad0af21b7a, 0x40063aabd23653a502b85, 0x4d000a92be68006b86, 0x2351a82dade9fa8546ee2b87, 0x20000000000000000a351a87ade9fa8546ee2b87,
0x2e1d955906b32a29ba2b88, 0x1000000000028000007aa772aa15d5ecab65ffa2b89, 0x5640b2ad0ae5b89, 0x2286a487b8a, 0x5641aad0ae5b7a, 0x4a0000000000000000c5548001b89, 0x1d0000000000000000e1d5552a8b514d7777b8b, 0x4000000000000000276d554a3d6d7fb72e5b8b,
0x2000000e76aab3a3dbeb3a37d7b8c, 0xa80aad0ae5b7a, 0xbeb8a04a57c0b8d, 0x1d70947a9cfd42b72e5b8c, 0x25380d6d6f3b72e5b8e, 0x46f3203b5d28546e5b8f, 0x11b94212257c0b90, 0x15da93f32e15b91,
0x100000000005370abd86543598e6546f21b92, 0x20000000007bba5d74c90acab67f4e640b93, 0x2000001ba5d74dc30acab67f4e640b94, 0x100000000000000000000060559902c08f4, 0x107c99f6e86a102c0b95, 0xc8e52aadab9f5cc0d086b96, 0x657c76e0e140a81644208, 0x84fedc875a5b56940a8165540208,
0x8067ceceaadae875cd6a1352b666765540208, 0x4000000006ceceaadaeeaeb9bedcd6655b3fa732f1208, 0x812ad0ae5b14, 0x81ad0ae5b7a, 0x40000000000000001f75555574b0240b8e, 0x1dd55555d034a37d7b8e, 0x2729a9904b72e5b94, 0x4e505904b72e5b94,
0x106c249081b95, 0x15bc2545081b96, 0x4b078772e5b97, 0xcaaa43ffbabcb95aee5b98, 0x1d783f4e37d7b98, 0xd941641281b99, 0x75e0f0c6e5b98, 0x4b07e9c6e5b9a,
0x80000000000000000003532a05dfb8c0b9b, 0xa520b4f81b9c, 0x960f0c6e5b66, 0x104ae5b97, 0x10090ae5b9a, 0x75e7d285802b9b, 0xa81f416a3b9d, 0xab450c0ae5b9e,
0x6674d5c29d5550abcabc82a0ebb9f, 0x2d3b7484f8ef60b9f, 0x5a76e00f8ef60b9f, 0x1242aab2766a9f35dddac9de42194718, 0x2006ba76aeab802ba0, 0x8063c1f7577522acb53aa0ba1, 0x10002cce9caab569b9791c20718, 0xb4c200f8ef60718,
0x2a32d664ddb004b9f, 0x2ba11bc0fc77d7ba1, 0x327735d71942f8ee5ba2, 0x205ce84c29f779fe5ee5b32, 0x360c9400b004ba3, 0x46009741e15002ba4, 0x1010da1f8c1e15002ba5, 0x219064a18e47d50000ba6,
0x205cb4d753ee17e5ee5612, 0x327735d4942f8ee5612, 0x12aeaabd9546f17215bdfa74bafb32, 0x15daabd9546f9073aa3955acf8546971b32, 0x4ee2d4194812b1e62ba2, 0x10928aa9141ca006ba7, 0x32773559484f8ee5b32, 0x32d3559484f8ee5b32,
0xaa89551b606b4b, 0x4104c83a3fedba8, 0xb85590006aa02ba9, 0x4a00536e7400baa, 0x4256f2548c4eaeb4361aa96e954582, 0x81969aeacf4f8ee5bab, 0xace9a6f21d0adaac37d7bac, 0x200842ad041e1004bad,
0x65a6ab200f8ee5ad1, 0x32d35d342f8ee5612, 0x65a6ba00f8ee5612, 0x8001b9baaaaa9db9239bf1f8e37ad1, 0x20b432abe3505467d7b03, 0x5a6ba00f8ee5612, 0xb4c200f8ee5612, 0xac984b602c2e5718]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x56c25b28b90ae5718, 0x6c2a134d90ae5988, 0x27bcadc846006e5b03, 0x806703e57574215748fe7c3aa0b11, 0x10cb2098aaaaaaa1f375752554fae9d1bb32, 0x199040986d041e421004ab7, 0x419e61b411e57664215002ab7, 0x806d704a7aaaaaaaacf9dba832aa02ba1,
0xaeadaeaacc369b9f28c20b11, 0x1909321007e1b32, 0x100ba1c1fa2ba1, 0x32a4c871e806b2b2ad0d87202ba4, 0x8f2c3a01caac8004bab, 0x43c8007950002bae, 0x45e80426aaab2ba10d872181baf, 0x325ac999d00f43a10d8681bb0,
0x320a4cce8072abba10d8681bb0, 0x403c9403950002bb1, 0xe80426aaab2ba10d872181baf, 0x5e158c2f8ee5988, 0x9c0b3aa14eeed470c7e1b11, 0x2900f4afd2001bac, 0x5ae1b2ee2bb0, 0x23438c1af08f7c2f8ee5bb2,
0xae82d55e11d86cb0ae5ad5, 0x193643fae84a861686cb0af60bb3, 0x640c91835e11ac2f8ee5bb3, 0x43491e8246a1b341ee5bb4, 0x102ce8c1929410aee2bb5, 0x491835e1342f8ee5ad5, 0x45835e1342f8ee5ad5, 0x155d95dc923bcee5bb2,
0x14c940056805bb3, 0x116b908764075500181bb6, 0x102ade4c605acc9be3bceee2bb7, 0x835e1342f8ee5ad5, 0x7540687c35d3394043b11, 0x2103cbc292850ae5b11, 0x12e4a00d87d2001bb2, 0x554abb914b0ae5bb5,
0x12805574d2a55c10aee2bb8, 0x2016f5c0b5991dfc70aee2bb9, 0xc8401290b80540bba, 0x100aafae0bab508d27e38feee2bb7, 0xdaf8056a11aed470ae5bb7, 0x4c0b3ad5742bbf9410aee2bb9, 0x97a00ad42372850ae5bb9, 0x107ad42372850ae5bb5,
0x9400555286a02bb9, 0x40a402a8ad00431b, 0xdaf8056a10b6d470ae5bb8, 0x2abb2bb70d5066e5bba, 0x1591ad54fa9eb25bbb, 0x5e1342f8ee5b11, 0x2e01d643ca805b37, 0x33b2689bd0ae5bbc,
0x1181674732fb6f5acf8ee5ae9, 0x46059d1cccdc83f8ee5ae9, 0x8c0b3a30cdc83f8ee5ae9, 0x2102ce8c2fa4efef8ee5af5, 0x40b3a30cdc83f8ee5ae9, 0x155d9355325f8ee5af5, 0x83905500e85dd0cabb57df2e5bbd, 0x10720aa0195d2ef43ae0f8ee5bbd,
0x1b0c075f904ed83aa31802bbe, 0x460dd7d0cdb84f8ee5bbe, 0x3b604caea8002bbf, 0x40b3a30cd87f8ee5ae9, 0x8097654a094c3dbbd, 0x32000a6556286bbe, 0x403b24d9d9b084b0dacf8ee5983, 0x81674619063f8ee5983,
0x5ba992805820b69, 0xb756766c2e0390ae5bc0, 0x401b81eaaaaaab23c9806bc1, 0xaca8951d555557408581bc2, 0x81eaaaaaab23c98581bc3, 0x5c0f95595997c9858c07f0, 0xac820eaaab2b23c98581aa9, 0x8167461904f8ee5ae9,
0x66ca1904f8ee5bc4, 0x6dfc014901c20bc5, 0x14b800c2a5003bc6, 0xb9601b94bab96a84bc7, 0xf9800c2d00c20bc8, 0x64b6191823f8ee5bc9, 0x64b619063f8ee5af5, 0x55403aaaa15b58c21fbca,
0x92e0030a9756286bcb, 0x65e191823f8ee5bc9, 0x2d5528000081a7a, 0x6d7c68f2b2b64e8481bcc, 0x65e19063f8ee5bc9, 0xaabfb5a1286e528e78c0bcd, 0x65e1904f8ee5bc4, 0x40b3b2eabdfb95d5f8ee5bce,
0x40b3b361163f8ee5bce, 0x402aa1f50ba84ba3f8ee5bcf, 0x85c1bafa14863f8ee5bd0, 0x1d7509d909caedafdeca94128c0bd1, 0x3beae075d76bbbbec170aee2bd2, 0x816746170a3f8ee5bcf, 0x4e01654bd9003bd1, 0x807aea49b2ba72baaae687202a62,
0x81674615823f8ee5af3, 0x403d7509d95d395d97d3b2a41c0b20, 0x8167461163f8ee5983, 0x33b361124f8ee5af3, 0xb81f2ab2b631c9858c0bb4, 0x2a051aa7609b4040bcf, 0x2a015528abbbb27f208ee5bd0, 0x103dd496864272baaae6872140988,
0x3604caea8002a62, 0x102ce8c200f8ee5988, 0x21cbcb8000081ad5, 0x1180230b93a0bf82ee5ae9, 0x41f3b361163f8ee5ae9, 0x8403d570b2ee93a0dbba, 0x33b361163f8ee5ae9, 0x4280acea8000081af5,
0xe8b210d9d32d2a9fd2a10005bba, 0x33e524ef564e5567d20081a27, 0x1064d7c6b64e576c3bba51f9520dacf, 0x67461163f8ee5983, 0x32e59aa157b9327f36728c0acf, 0xce8c200f8ee5988, 0xcbc200f8ee5ae9, 0xffca5520b7976af3,
0xbc200f8ee5612, 0x80099572eee86b00, 0x1738d1e57740581b11, 0x4619063e92e5b00, 0x10684e57564f33ba975d4fcc0bba, 0xce8c32090ae5bbd, 0xcbc32090ae5bc0, 0x10ac80a5152a3bc4,
0x205909caead9856ab59d38c0bc8, 0x677d42e1470ae5bb7, 0x677d422c70ae5b0f, 0xce8c22c70ae5b00, 0x40f95595b18d54c2df40bb5, 0x19d184010ae5bb7, 0x19784010ae5ae9, 0x10a57e007bb8,
0x6d742bbdf805bbd, 0x13b5dd25dcaa165edbc0, 0xdca8c20e90ee53b03, 0x1784010ae5a8b, 0x100132ae5149d4ae9, 0xef8d47a357d72ca8ddae34b03, 0x127749dd0001f40bc8, 0x4a30b93a3f8ee5b03,
0x53a03d92a1cb7740bc8, 0x25185d3fef90ae5bc9, 0x9640fb30ae5bce, 0x946170a3f8ee5bc9, 0x14abde001bd2, 0x128c200f8ee5988, 0x25184010ae5bd3, 0x8d4237f812e5bd4,
0xd8ef6a35bbd5, 0x1d2aaa9dc343b572acb65a2b2e, 0x46170a3f8ee5b2e, 0x461163f8ee5b2e, 0x8d6646241ae5bc9, 0x1184010ae5bd6, 0x84010ae5bd7, 0x1d24fd26bf82a6e5bd8,
0x134c6aaef6b32f955ca8dd521fb6a, 0x19d972c8fa3f8ee5b0f, 0x43f2eb74ed5555ddd756f747736d98420bbc, 0x25972c8fa0bf8ee5bbc, 0x1068cf969e106cb45d4bd8, 0x10fcab2ddd955537bdfdd1d5552ae61d594bd9, 0x19702c36638e4b8c20bda, 0x22e8a92a842d1b5a08029d4bdb,
0x17f0c2d001820bdc, 0x29dd152552a8a76eeaaaa6ae65041aa9594b2d, 0xbfcb964e1d5aca5ae5b2d, 0xf8a5f005240e1d594bc5, 0x87ccab98f2ab954ab98420bc5, 0x25972c8fa3f8ee5b0f, 0x492aace3bcef60b2d, 0x75555753bbaaa55f57903b6a,
0x259729fa3f8ee5b6a, 0x2595bffc70ae5bbc, 0x4b2e5163f8ee5bc5, 0x2ed91c1f842a6e5bd9, 0x40e47f639b2e5bdb, 0x176c8fa3f84a6e5bd9, 0x926ea504a6edbdb, 0xbc9647d5caa54e6e34bdd,
0x25f2c8fa3f8a6e5bd9, 0x25f2c8fa3f8ee5b0f, 0x428526e0df8a6e5bdd, 0x774a07ecaa694c0bde, 0x2b3a181b5ebca6e5bde, 0x55daea29dae5ab2b66e34bdf, 0x2576ba8ba3f8a6e5bdd, 0x2576ba8ba3f8ee5b03,
0x4a19fa396ca6e5bdf, 0x159d0edb3a3f84a6e5983, 0x20052555c10a740bde, 0x86490c96403c86bdf, 0xc8a159280005be0, 0x12bb6c5d6df8a6e5bde, 0x5da345b0fa47b45d4be1, 0x12bc955c5d5bba54e6e5be2,
0x25f29fa3f8a6e5bd9, 0x25f29fa3f8ee5b03, 0x1b19fa2bb0f, 0x5674371fc7066e5b6a, 0x292815280e40bd9, 0x5d742bbdf805bdd, 0x3ba1a93edb0ae5bde, 0x19555508bb7e5770ab2a3be1,
0x5674337c7066e5b00, 0x255d009d6a8f400b6a, 0x15285a076d566555c1951eac87ba5bde, 0x8355de01aa85566124200be1, 0x152c829180002be2, 0x5c024c9d5d601613456be3, 0x17b03b7af3ee5550642d58a90aaa843a992be3, 0x212b1ae9742faabbaaacf98552eeaaaa0d9dedfbbe1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x1092a98c201c8554aa15002be3, 0x4be5163f8ee5b43, 0x5ad5593b31855fe13b60bde, 0x25959f64f8ee5be1, 0xf9a529e41002be4, 0xaa82e640be5, 0x4a1c8f64f8ee5be6, 0xb5dd665542953b3bb52bb596adbe7,
0xace876e0c936bf376fbe7, 0x4a1b9364f8ee5be8, 0x49487654355386e5be9, 0x159d0ec7926c9376fbb7, 0x4a19f64f8ee5bb7, 0x5a1d55553b30d64fe1ee5bde, 0x943124f8ee5bde, 0x12ef556654c648c79501be1,
0x965600f8ee5b2d, 0x129401ea94b48, 0x96e55557546e2acbf8ffdea3bbc, 0x9433c1f8ee5983, 0x128600f8ee5988, 0x250c010ae5b00, 0x56644c80952a3b03, 0xa8cb59958f495d31e34b2d,
0xad85c2aaa9071435f50ca84b43, 0x84ebe257755c9550afa865642194b43, 0x219eb21af8a6e5b2d, 0x12a940a9316a3b43, 0x219fa3f8a6e5b2d, 0x5a793ed7bb7, 0x219fa3f8ee5983, 0x43163f8ee5ad1,
0x32aab332a00755550ad81b2d, 0x4a0e9540292807b2e, 0x8600f8ee5988, 0x10c010ae5b2d, 0x15ffba4a6b835d21bbc, 0x2635246a68006bbd, 0x80061680c21d2bc5, 0x22a86423534755286a500bce,
0x64292666433f2013204bd3, 0x405e52ca10004bd6, 0x8b1a12c350ae5bde, 0x8500ddd0e805bdf, 0x202ab2aa19f550877f55543ab554a86bd3, 0x4207c0035d000be1, 0x9c35bfd0640e95d000be1, 0x23ac800f08aa90060b,
0x22c69fa1af8ee55f4, 0x17a5201e9d00060b, 0xc8524ccc867e40004bd3, 0x10d5756667d5421d974b5ed0420be6, 0x4a01841cce805be7, 0x22c69fa3f8ee55f4, 0x8005752abe6a45000be6, 0x2001d51baada9bebb2a377aa85f3d2be8,
0x469fa3f8ee55f4, 0x11b60470af60983, 0x8005555432abe6802086bbc, 0x107eab2aa19f5508740154a86bd3, 0x1060c9c21002900bde, 0x4055655433eaa10efa5af54a86bd3, 0x8d163f8ee537e, 0x190a8a91803e15f4,
0x20350a0ea680063b6, 0x15000666555e1121000983, 0x2199955f0874d08781bd3, 0x32aa13755f085dc6ea7e543eae5bbc, 0x2593212168061d2bd3, 0x11a00f8ee5718, 0x290a85a9df5a86521bbc, 0x92a152542a00003722,
0x2ab2ab332350877c32ab3ab5552ae8420be1, 0x4355d50c8d421d974875e0e8420b2c, 0x402656564dd6a10ecbdbddd6a0e8420b2c, 0x1163f8ee5ad1, 0x200f8ee5bbc, 0x433a0175522bbe1, 0x4010ae5ad3, 0x205c2f60b3b,
0x13a80077d7b3d, 0x404b4be1, 0x101e970ae5be8, 0x8080860bea, 0x8b91af0ae5beb, 0x3211c554801bec, 0x100cb2f0ae5bed, 0x1160af0ae5bed,
0x101ef0ae5bee, 0x20af0ae5bef, 0x26d0ae5bf0, 0x2970ae5bf1, 0x2f0ae5bf0, 0x200770af60bf2, 0x2731c165dcbee9597bf3, 0x9e80fa503bf4,
0x1160d70ae5bf3, 0x219495dca3face81bf5, 0xeb85d2807bf6, 0x200770ae5be8, 0x9c55015bba2bbf7, 0x200d0af60bf2, 0x2192c857cad8ee5ad1, 0x5f2590a3ad8ee537e,
0xa800f8ee5ad1, 0x40000000001a000002c2aafeaad32cbcd8d57546baf3, 0x20000000000d0000013aeaafea09e7c1281af3, 0x2a630a954065032dbf8, 0x86a5905f8ee5af3, 0xaca16a5c1fc0bf9, 0x800000aa0545b833b2be37bfa, 0x8e5905bc8ee5b68,
0x8e5905f8ee537e, 0x8b905f8ee537e, 0x276a55019caa9d93a19, 0x8000029cfcaaa2de6d7aa9d90ba19, 0x11720b0ae5a19, 0xfccc954de5bfb58522baf3, 0x11601f8ee537e, 0x40000167e55936efd7aa9d90baf3,
0x22c030ae5af3, 0x133aaa417bc9c9d7546336989, 0xcbc03f8ee5b62, 0x11c03f8ee537e, 0x1006f8ee5718, 0x200d0ae595a, 0x20f0115400e2ab81b62, 0x2d05f8ef60b68,
0x4a01f8ef60beb, 0x403f8ef60bed, 0x1d92815fe5ee91bf2, 0xcaaa846ea113a63281bfb, 0x3bad02bf8ee5bfc, 0x3ad02bf8ee91bf2, 0x3ad02bf8ee5bf2, 0x3ad05f8ee5bfc,
0x37e5902b857d7bf3, 0x2194a874aa18cb7256bfd, 0xb52ff509ce797d7b84, 0x2d02bf8ee5b84, 0x5250d39fc2e5bf3, 0x2d05f8ee5989, 0x7400bf8ee5b68, 0x7403f8ee5988,
0x2f3320ebba94108d2336bf2, 0x5a28764dd36bfb, 0x250d0bf8ee5bfb, 0x43292bb947f5281bfc, 0x2506bf8ee5beb, 0x400bf8ee5b68, 0x403f8ee537e, 0x9290664f08004988,
0x527385647847a481c50989, 0x19083b50470cdaaa8abf253450989, 0xc92d5569b96ab2b72ab575f91ad6beb, 0x2932f95541d0c9aaaacd9ded6c27c50bed, 0x10990a74aaa08eaaaaab72ab575f9292a9d0293, 0x546aca4748004989, 0x6dd2632a45c945002beb, 0x3214aed5323ecadbbbefe4a00beb,
0x5db2a6b5569b9e102a991ad6bf2, 0x208dc039080381bfb, 0x4293b0aaaa4dc755595082a99076d6bfc, 0x20309f5a991e556410a8253540bfd, 0x42815fc77f6293, 0x65546b5089fd7281beb, 0x8502bf8ee5293, 0x2e69b92ca4a13555555919abdda428c0b84,
0x10074a803d52a002b3, 0x261fdaab76664e556646776afeae61578c0beb, 0x19099cec32a99284d55656466af6ae373077256bed, 0x19098d565a0ec84d5576466af6aff6778c031a, 0x64267d0caa64a13555555919abdabfab995f725631a, 0x4261a554b25993555555919abdabfab9855f725631a, 0x212931aec96433b21395d919abdaba41c0beb, 0x10987f6a992cc9aaaaaac8cd5ed5c6e6578c0b84,
0x4252635d4a83b21395d919abdaba41c0af4, 0x19099f432a99284d555556466af6ae373077256af4, 0x5a2d4194812b1e62b20, 0x1316a999d955355559919abdab8dcc2b65579d97331a, 0x804bf8ee5293, 0xbf8ee531a, 0xf8ee537e, 0x93f652a87718,
0xe980035993af4, 0x138090ae5b84, 0x100f0ae5ba6, 0x10ae5b02, 0x3ab2a6f2e8b706c63bd9, 0xeaadaaca5fe98cb72e5beb, 0x20f494a9d7bed, 0x1d9b4b944e94a37d7beb,
0x3aab6aa72e8751c6e5bf1, 0x10afb94a5fdde952a3bf2, 0x1d9b52b94bfb3946e5bf1, 0x2f4b94ddb39452dbf3, 0x3a041c2581bfc, 0x1d9b90b944f8ca37d7bfd, 0x1d9b4b944f8ca37d7bf2, 0x3b369728904a37d7bf1,
0x746f182ca9d7bfe, 0x746aa172e8b706c63bd9, 0x1d1a95c7fe94a37d7bd9, 0x3aa650b94b97d2946e5bff, 0x3aa631b94b97d2946e5bff, 0x8f5cc2e52ed74b3a37d7c00, 0xae815d16e01c01, 0x806e4a53e5548004c02,
0x2000001becababb9b86aab32bb7f2e766ab2e5c03, 0x20006e6bb2aeaee64caccaa5dfcf55640909, 0x1d1a5c7fe94a37d7b92, 0x46aa172e92b6ae081beb, 0x100000000000000000b27da55a73237bff, 0x1d1a95c7ff8ca37d7bd9, 0x1d1c85c7ff8ca37d7bfd, 0x2fb2aeaf2f323950abadab974637909,
0x1d1a5c7ff8ca37d7909, 0x3a34b8ff04a37d7b88, 0x746970d04a37d7b98, 0xbd2e1a146f60bd9, 0x10d5ec7012c63bf1, 0x43bb70477d2946e5bf2, 0xdb5ec7012c63c00, 0x20000000000000000a14aabb94b97d2946e5b68]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x1550aa974bb098cb72e5bf2, 0xbabc85574a5d84a15b97d7b8c, 0x80000000000000002dbb55dca5fe94a37d7b68, 0x1b73babacbf04277d7b8c, 0xfbbe4bdb5751d46e5b91, 0x205d4aa800281bf2, 0x10054d6caaaba1aaaaac964eb2b72f1c03, 0x4d6d665557435555d50aa86b72e5c03,
0x5ed665557656aaa15b7550d46e5c04, 0x5e97297e0946e5b68, 0xbd2e5120946e5b68, 0xbd2e1a0946e5b68, 0x1d58d47cbe942a37d7b8c, 0x4000000000090000000bd3a94a9597b91, 0x100000000000000005d58d47cbe94a37d7bf3, 0x3ae5385bfd28546e5b70,
0x1d1c9c7fe942a37d7b6f, 0x3a042d9ddd6e9d7b70, 0x3aa77d03376ab3b32f7d7b8c, 0x1d1c9c2dfe98ca37d7b8c, 0x1d1c9c7fe98ca37d7b8c, 0x1d1c9c7fe94a37d7b6f, 0x2d3801c0bf3, 0xbb9ab26dade98e37d7c04,
0x17735643ade98e37d7c04, 0x1d1bc7fe94a37d7b92, 0x1b6bea8ffd2946e5c04, 0x3b3aa063c6e5c05, 0x17bc7fe94a37d7b87, 0x1d1bc2dadf8ca37d7c06, 0x1d1bc2dff8ca37d7c07, 0x2e391a84f548e37d7c08,
0x74aa063c6e5c09, 0x11c8d41eabada8e37d7c08, 0x1d1c9c7ff8ca37d7b8c, 0x1558d5491dabd8a37d7bfd, 0x3a39385b5b04a37d7c06, 0x3a39385bf04a37d7c06, 0x3a3938ff04a37d7b6f, 0x3a378ff04a37d7b6f,
0xd9646a1b658c0b8c, 0x2f78ff04a37d7b92, 0x746f2e956657df6744dc06, 0xe8de5056657df55744dc06, 0x1d1bca2cca9755747a2c06, 0x746f0d04a37d7b98, 0x5ef0d04a37d7bef, 0xe8de1a0946e5b98,
0x6ddbaa50aff764baee531a, 0xbde1a0946e531a, 0xe810dd18d46e5b68, 0x9aa1be138c0bef, 0x3a047fe8ce37d7c04, 0x1d1a5c7ff8e37d7909, 0x1d02076f81beb, 0x2000000000028000058108001c06,
0xb83aabafd0805504c07, 0x101a5dd55955390ca8640d504c07, 0x8000079b7ede647abb7f77b672e6355c07, 0x3a34b8ff0a37d7909, 0x40000000000000000292c93af65146393b88, 0x100000000000000000ac6a6cdda853a37d93b88, 0x80700000000000000005d58d47da853a37d93b88, 0x1d68542dda853a37d7bfd,
0x3a378ff0a37d7b6f, 0x1b74aa80d8e42df7d7b88, 0x13a5543aae8140bfd, 0xdbb55dc7fe8ce37d7c07, 0x17c9c7fe85237d7c08, 0x20000000000000000b6e95501b1c85237d7b88, 0x17bc7fe98e37d7c08, 0x17bc7fe9237d7b87,
0x2f938ff0a37d7c0a, 0x1704aa14dfdaae4ee5c0b, 0x400000000000000016dd2aba16fd5d7caa37d7c0b, 0x11eb6ed5d1f765d5fc32a37d7c0c, 0x2000000000004376a83b550aa9546393c0d, 0x4ab6e955d6baa6d55d6d4aa37d93c03, 0x401e48401c5502c0d, 0x80000000000000002dba55747fda846a37d78c3,
0x4d59503b7c6b8c4, 0x2000000000000002d40aca9eba1f46bc03, 0x17bc1eff8e37d7c0c, 0x17bc7ff8e37d7c08, 0x8000000000000000132ebb554fb52ab46393c0b, 0x10000d1ea651a86554fb52ae846393c0e, 0x2f783df0a37d7c0b, 0x13f92e5c0c,
0x2f78ff0a37d7b87, 0x3655a97549bbb38c20b8c, 0x6caf1fe146e5b8c, 0x5ef1fe146e5b87, 0xbde1a146e531a, 0x10400ae5b87, 0x1d955d503ea94977f3b8c, 0x4ed555774e040ae53b92,
0xe8baaaaba03bf292e53bc0, 0x5f630494e37d7b8c, 0x1b7570f9074eba2bc0, 0x1d5555d50f97b38ee5bc0, 0x276aaabab2702e338ee5bd9, 0xeaaaaea87fd9c77d7bc0, 0xa95aef9b3f67c31bd9, 0xaaaceb4db97bbd28c0ba8,
0x13755555dd07f50376fbd9, 0x5f600d9637d7b5a, 0x3eb5b9777309c6ee2ba8, 0x3aaaaba03fd19c6e5b92, 0xbec010a37d7b92, 0x549fb30ec15386e5ba8, 0x1527ecd4255f336e53ba8, 0x656afe11f6af99b7d93b00,
0x1040bd93bc0, 0x1002c32aa784014f81bd9, 0x15002eb5407a004be9, 0x3a02016541c8006c08, 0x10105032a3caca80043bc, 0x4e524ceb272ab3e90a8c5381610, 0x2004ad2ca8a72b2be916104c0a, 0x17ca86c784b3e37d7c0c,
0xa800219551c2dd9121042c3, 0x8655453999f35d7328a13812c3, 0x2f1c7bd94e37d72c3, 0x2d07555555591b4da78c0610, 0x5e02bd94e37d7bcf, 0x2d07555555593cda78c0c0a, 0x100502aaa3caaaa80043bc, 0x5c039595593d562d81ad5,
0x3202500c21a6556286c0c, 0x1683aaaaaaac9ef16c6b3c0e, 0x8010efab5e484aeb, 0x2eb3baa3caeefab5ea0ab81c0f, 0x2d390a8c52addd9c637bba, 0x1683aaaaaaac9eff046b3c0f, 0x92d395d50e55f7b38c0c10, 0x45974701fedc11,
0x5fb3a5caea8002c12, 0xa521395b35094d92e86c13, 0x20090a965562e810bbe, 0x5e05d94e37d7b8c, 0x2039caacaba8c727f36728c0acf, 0x201aa4f546bbbb27f208ee5bb4, 0x2f1c7bd9637d93ba8, 0x17ca9d463bf9b3946e5acf,
0x5c0395955b0ecac206b04, 0x4e52ceb272bbe6dce9efd4bb4, 0x412f9559e17b3946e5612, 0x2f1c7bd9637d72c3, 0x5e02bd9637d72c3, 0x6565420ae93f601612, 0x17cbf85ad9c77d7acf, 0x83b842e5756552336ab95dba2b00,
0x4b68d1e57740581b04, 0xbe5432a6a65c535d7d7a8b, 0x2f3c6d9637d7b00, 0x20eaaaaaab27bff6747a2b98, 0xb4e57564ab4dde957c0b98, 0x5e05d9637d72c3, 0xbc0b0a37d7a8b, 0x740420acf,
0x75a30b69ee5b00, 0x4bb26e09d2edb8c, 0x16c81427866170b3633f1c54b92, 0xbc0b572c6e584c, 0xbc0bb2c6e53aeb, 0xbc0bb2c6e5668, 0x17816146e5668, 0x32023784c,
0x2000000000000000010ecaa81cfa9237d7aeb, 0x100000000000000005d0ecce87950e37d7b82, 0x1086becfac89597b8c, 0x20000000000000000ba1d9903950e37d7b82, 0x9fecc81d9ba37d7b92, 0x20000000000000000ba1d9903d0e37d7b70, 0x200000000000100000ba19507d950e37d7b82, 0x3a94974a70e37d7b98,
0x4ab20940e404ba8, 0x20000900000007000559535519abac846ae3959512d2bb4, 0x76df5dd40ecf7da37d7bb4, 0x76df5ec0ecf7da37d7bb4, 0x400001eb20940e404bba, 0x20000000000000000bb6fa103d0e37d7b70, 0x3baad03d0e37d7b82, 0x100000000002400001ba041eccb9a9597bb4,
0x1d3f93b928c3b67b608c0bbc, 0x1d496744964f7d7bc5, 0x9d216e149564b6afe191a7d40bc7, 0x200000000000000184d57c2b2a5b52aecafa46d25ec, 0x15b79b759d0f6f4d7f746e55ec, 0x195b7b19461db3b351c6e55ec, 0xb4c1a0637d75ec, 0x874c780237d7b70,
0x421741b3974637b82, 0xe8c0f820829d4bb91, 0xb4c780237d7b82, 0xb4c01e37d7bb4, 0x10a67417cf99637d7bbc, 0x6defd547ed9e9637d7bc7, 0x6defd54d7ee9637d7bc7, 0xdbd8d4d7ee9637d7bc7,
0x10a557411eef9237d7bca, 0x80000000000000002dba554d2dacf9237d7bcb, 0x80000000000000002dba557417ef9237d7b88, 0x36fe3de0637d7b88, 0x10fdaa9af49637d7bc7, 0xeb4b327dc8555372393bca, 0x10fdc9af49637d7bc7, 0x20f4c940b5002bcb,
0x14ca840395002bcf, 0x1b959d555558746c8581bd0, 0x103f45fd968004bd7, 0x372b2155558742aac8581bda, 0x103f4155cb402686bfe, 0x102a4ab32aa1a86402686c0e, 0x116dc0395002c0f, 0x2baee7eb3211ca856754730edefc10,
0x170846aa2415c0c13, 0x195157654ab61402686c14, 0xeafaba985dd49637d726d, 0xeafda985dd49637d726d, 0x3a174492a79d3fbfe, 0x3a1744a554bf57bff, 0x21fb0af49637d726d, 0x21f1ef49637d726d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0xac2dacde829d7b5a, 0x740825bd0e37d7b98, 0x43e3de0637d7b88, 0x7463c139637d7a8a, 0x85abaa134a6581bc7, 0x852aba5d1fdd9fb46e5c0e, 0x11a3f1fdefb46e5c10, 0x10d8d4d1fdd9fb46e5990,
0x42d5d2e974a76081c0e, 0x43e3c39637d726d, 0x87c780237d726d, 0x25d507b6246e52c3, 0x7533aaba2f7da37d7990, 0x32a6f5955d0f52b08c0b70, 0x74f47a2bf77da37d7b70, 0x80000000005db4daae9fbbedb97d7990,
0xe9b9665417d9ad5237d7b88, 0x1599a37bca, 0x74f5e2bf77da37d7990, 0x100000000016df4e5372b2f0aee95d666c0b70, 0x100000000000000005d3d78afd0e37d798f, 0xbc780237d798f, 0xbc01e37d798f, 0x1d5b0cbaa0fdbaa6e5990,
0x85252ea83b5684c0a8a, 0x86d5e072c6e5990, 0x87de072c6e59c6, 0x1d54a845fddf246f60a8b, 0x1022ad557f7fc6e5b70, 0x3aa9508abdf246f60a8b, 0xfe9c0046f60b70, 0xeadabc0046e5a8b,
0x852aba50feedaeb46e5b70, 0x168455aaafafc6f60b81, 0x214aae8abdf246f60b70, 0x10dabc0046e5990, 0x10fbc0046e565d, 0x8f75d953fb046da4ddf420612, 0x1689d395555593cda78c20ae8, 0x10f803c6e5612,
0x17803c6e5668, 0xb5416e606ae8, 0xaaa9556547eb855b7237b70, 0xaff847ee9637d7b70, 0x9aa0f5f2db97d7b81, 0xa6416e6a04b82, 0x20000000009000007eca67402e40b88, 0x57de0f777da37d7b88,
0x57de3f77da37d7b88, 0xafbc7ee9637d7985, 0xafd947daa43a37d7b70, 0xafe8c7daa43a37d7b6f, 0x15f78f49637d797e, 0x56540f6ab7f7237985, 0x7de3f77da37d7b6f, 0x329559551e77e4ed43b7237b70,
0xfd941e9cfda37d7b70, 0x22aca83bbadab9c637b88, 0xfd941ea7da37d7b70, 0xfbc1ea7da37d7b6d, 0xfbc79cfda37d7b70, 0xfbc7a7da37d7b6d, 0x27d3987e37b6f, 0x6f4550d5a9d22bb70,
0x1f78f49637d797e, 0x119a3f7f5a37d7b88, 0x1f7974d95246e5b70, 0x1b395aca826ecd9d22bb91, 0x1fb28f1da37d7bb4, 0x1f78f1da37d7b60, 0x3ef1e0637d7b60, 0x2024a476b6d,
0x3af5b9064003a2bb70, 0x1f785e9637d7b7d, 0x3ef039637d797e, 0x7de00237d797e, 0x106c00ae5b60, 0xf803c6e5b7d, 0x64250b39d945597b88, 0x1d06eefb46e5b91,
0x6433aa071a522bbb4, 0xbc821085c33db948c0bba, 0x1f15640f45050bc7, 0x8ab2a1caaee8afb73a2bff, 0x8000000002400003e93201f3a50c0a, 0x13e94001fa50c0e, 0x250776554e28006c10, 0x1036754079004c14,
0xda87eef8746e5bba, 0x3baaaaa76c80581c15, 0x800000000000000000000000000008595d9553ca866c39508181c16, 0x13000000000000000000000000000000000000038197c, 0x80b63d4eaa84c500581b4f, 0x203e740b55002c17, 0x1000436ea03aac806c18, 0x9da9caf9bc946ab2b3661fddb9d3fc19,
0x9da9caf9bc946ab2b3bab61db9d70f9b6, 0xcfdaa95f2e5aaa87819b7, 0xa83777c3a3773f9b6, 0xa83777c3a376f9b6, 0x800007d592cca8ea548e4373a509b8, 0x800007bae82eeeafa46ee509b8, 0x1506eef8746e59b6, 0x124000000000800003f5e57ce4d55599d08f73a293f,
0x1500eeefb46e593f, 0x15241f98069b8, 0x1506eefb46e593f, 0x1305dd49772e59b6, 0x106eefb46e593f, 0x20d4fb46e59b6, 0x8323ef8079b9, 0x2a7d39932379ba,
0x20ddd2c6e5b34, 0x41a92c6e5b47, 0x20dd5b46e593f, 0x41ba1c6e5aeb, 0x41ad1c6e5b05, 0x8340c6e5b05, 0x2000000000000032026546b844, 0x32a0fc046b844,
0x2e24600237b34, 0x4092f46e5b76, 0x8121c6e5985, 0x803c6e5b76, 0x2b68f3ecc84637b81, 0x4000000000069f7c7973aa37d7b91, 0x800000ea9517b659081bba, 0x7c7e972a37d7bfa,
0x3259c0bff, 0xcb8fd2f46e5c16, 0x10fc7e93e37d7b98, 0x7c7e93e37d7c19, 0x97fc79f556ed522bc1a, 0x2d39c0c1b, 0x1971fa1c6e5c19, 0x4000000000069f7c797eea37d7b91,
0x10e5c79cbba37d7b91, 0x12dc7daa47637d7c1c, 0x9dc27da94ba3f50fc1d, 0x21cb8f383a37d7c1d, 0x9fc007597c1e, 0x4bfe031aa4637c1f, 0x25ff0d73a4637c20, 0x12dc7fb8c7637d7c21,
0xcb8f28da37d7c21, 0x159e800237c22, 0x4a0000000000000007bb95426e3d6d4fe6d7d7c23, 0x2132c2dabae966546e5b63, 0x400000000f00000002ea46e3d6d4fe7637d7909, 0xcb8f0fa37d77fe, 0x1971e1f46e5909, 0xcb8f385a37d7b63,
0xcb8f39a37d7b68, 0x1971e0637d7b6c, 0x32e3c0c6e5b8b, 0x7c1eeada37d793f, 0x87e0ba9481c19, 0x3b6a0a6846e5c1a, 0x1014a00000000000001e1bb53f550d565ba381c21, 0x1954bfa8e97b7ff5771beeafbf8,
0x3e3f5fba37d793f, 0x7c7e97a37d7bfa, 0xf83d3855237d7b63, 0x1df07a4ac6e5c1a, 0xea4aabba1da94ba33efc21, 0xf8f3843a37d7b63, 0x4a7b6a031b4637c23, 0xf8f1c3a37d7b80,
0x800000000000f7c1ef9dd237d72c3, 0xea5fe742492a7976fb75, 0x54d0d5252e1fbfe, 0x8fe3eed83ba37d7a0e, 0x7c79cbba37d72c3, 0xf8f383a37d7a0e, 0x740000000000000003eaeaa867cb75142dd776b6, 0xf8f0fa37d76b6,
0x254a8008c20b71, 0x116c00ee5b73, 0x1f1e70aa46e5b75, 0x1f1e72a46e5b75, 0xda86af7c6e5b80, 0x3e3c0c6e5b80, 0xbccae02b452db98, 0x1395c79cfc3a37d79b6,
0x9cae3f6cbba37d79b6, 0x96e3f6cbba37d7bf8, 0x159801a37bfe, 0xba4cae1a1452dc04, 0x4000000000069cae3fdbba37d7c0b, 0xba6dddc3674ba9d7c1a, 0x12dc79cbba37d7b7e, 0x272b8f383a37d7b91,
0x1715c7daa5a37d7bf8, 0x2e2ba8b384d637d7c0b, 0x5fda109aa104637c1c, 0x85600e95e37c1f, 0xbddc2565aba37d7c1a, 0x25b8f383a37d7b77, 0x27f7701872a37d7c0b, 0x12aa4067481c1a,
0x12dc7d9ba37d7bf8, 0x25b8f0fa37d7c0b, 0x26b096b452dc1d, 0x10ecc81de83a37d7b92, 0x75ae1ae6e5c20, 0x6642aa59d39971d5555b2581c23, 0x1d003655541c81d000c24, 0x80055d550726aaaaa8581c25,
0x9d63ececbba37d7b92, 0x172c211c36081c23, 0x2000000000000000070a9fac8573a063d77c26, 0x2aba5d6a8d28eee2c27, 0x1553754005c0c28, 0xb8563f6cbba37d7c26, 0x855743b2ab23ca80e5c31c29, 0xcc8554c66fa732e3aaaa8781c2a,
0x9d63f6cbba37d79b6, 0xba4d61a1452db92, 0x13ac79cbba37d7c26, 0x801ea152c26cac8581c29, 0x8cff269f6c7fa37d7c2b, 0x2758f383a37d7b5f, 0x100000000000000003bfaeca84fbae2c846bb72, 0x149541eed95237d7c2b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x2047ed83a37d79fa, 0x20479cbba37d72c3, 0x408f51843a37d7b72, 0x408f3843a37d79ac, 0x76540ee7c7a37d7b67, 0x408f383a37d79ac, 0x27f2a030f46379fa, 0x171d47946df57d7b72,
0x408f0fa37d7b72, 0x23bd841f9d964e37bc5, 0x95c7ed83a37d7aeb, 0x158f3acc95522bc05, 0x12b8f383a37d7b91, 0x9bc21021d287c09, 0xcbe64204ed7542abd77c0a, 0x1bff90483a37d7c16,
0xac79c2bba37d7b63, 0x2000000000a500000ff238003c0a, 0x563f6cbba37d793f, 0xac7ed83a37d793f, 0x158f383a37d793f, 0xff85dc25557676546379b6, 0xebddc0bb3babe379c2, 0x98476e0f7f495f7d7aeb,
0x115c79cbba37d79b6, 0x9aeed35675ff46379c2, 0x22b8f383a37d79c2, 0x1bd08fd383a9597aeb, 0x191ecaa8404bba37d7b5f, 0x8f383a37d793f, 0x200003f52aaeea90dcf4e9b9db59ac, 0x80000d9095c1ece9e37d78c3,
0x212b8f0fa37d78c3, 0x1685dd526aa8676546379ac, 0x4680000000001400003ce875741f400a0e, 0x115c1e97ba37d79ac, 0x545285bb52974637aeb, 0x115c797ba37d79ac, 0x115da1d9ba37d7b5f, 0x175cabb83e94ea37d797e,
0x22b8f0fa37d77fe, 0x3648ff0a37d78c3, 0x4797ba37d797e, 0x8f0fa37d76b6, 0xf85dc79f55774322b7fe, 0x4571e70746e5aeb, 0x2766b015bba5b5f, 0x171e70746e5909,
0x6d65479f67654322bb63, 0x258f397746e5b63, 0x4b1e70746e5aeb, 0x11e70746e5aeb, 0x171e1f46e5a8a, 0x11e1f46e5b5f, 0x2948137e9597b63, 0x2e2b8f395237d7b67,
0x3ffaaee3ef766fc637b6e, 0x1735c7cf99637d7b47, 0x8476e3de7495f7dd1b72, 0x22b8f395237d79b6, 0x22b8f39a37d79c2, 0x12dc7de95237d7b47, 0xd9d9dc79f47e9d7b67, 0xb8f395237d7b47,
0xb8f39a37d79c2, 0xb479f556ed4322bb67, 0x171e7346e5909, 0x179b8a0337f6b52bb67, 0x74b040bd7b68, 0x10bdaa98fc32e3aaaaa8581b6e, 0x408f395237d72c3, 0xf865479f66fc637b67,
0xe85d0c86e95b77, 0x100000000002fcdc6f26e51aaa85dddecdd37294b77, 0x4013a5550cdf9bc96ab250c92a954b7e, 0x2009d4a9fcabbaa9bc96ab250c852a954b7e, 0x8f395237d72c3, 0x5f206e1d04630fb52, 0x8f39a37d793f, 0x11e7346e5909,
0x1f3fd041f8ed46379ba, 0x22b8f2d237d79ac, 0xb8f2d237d79b6, 0x22b8f755575846e729ff, 0x171e0637d79c2, 0x1f0ca820fe6fc6379ba, 0x8f2d237d72c3, 0x1db0ee597e,
0x5e6ea12242cb9b6, 0x11e0637d72c3, 0x106c2a6e56b6, 0x23c0c6e58c3, 0x1500628ea3909, 0x320011567c5000293f, 0x3e001537d4100023c0, 0x106a11c13eab65e10b42026a,
0x3204b75f73e2b5200097e, 0x41812d0a4b6aa928520009ba, 0x151412242c500029ff, 0x6409686e63b554ce85200097e, 0x40202772830a09277409ba, 0x10036949b0a0925df420223, 0x40c6e5223, 0x1ff0f9f1ee8c026a,
0x87ce005ced64f, 0x3e1707949744d6b6, 0x1f06cfdcee8c026a, 0xa814ba5d2a856b6, 0x11a00f184b50297e, 0x450597746e59ba, 0x10413f9977051a2ceda05, 0x4503f746e59ba,
0x800f746e526a, 0xe8005595539ba, 0x119faa342f9fa, 0xa46e526a, 0xbcc7ceda21, 0x46e596f, 0x2005425d6c95c2015004a8a, 0x2b254bf95ddd7754a4aaaaa806ad3,
0x42abbcaa95c355550ce92baba2aeb, 0x8d558edcb5002b00, 0x26aac76e5a8143a50b47, 0x2954a8361d4810210427c, 0x15dd54cd874324ca9a1481027c, 0x170101aa05cc806b5f, 0xfb5a0ed48004b65, 0x1061950cb86a9dd29543a227c,
0x543b3aa0cbbbaee80aaaaa4502738, 0x21d0cb86dbf196e5327c, 0x21ebabbcaa5daeaaaa19d19cba31738, 0x8395f1c9beaad4b213a29c6, 0x27bdbea5c7ee8cb7d74738, 0x55d466b51b263059c6, 0x546ad8cea1dd4aeb, 0x2ad2abf95ddd76554a4aaaaa80454ad3,
0x56012643d2021000b66, 0x2aa92dbca85ddd76554a4aaaaa80454ad3, 0x155496de543aebb2abb24aaaaa80454ad3, 0xaaa7dedf43aebb2abb24aaaaa80454607, 0x2a39f5baa3bf7d7867a480ad3, 0x4f70e865c7df8cb7d7738, 0x26aead8cdcdf556a528ce5dd4b67, 0x170e865c7df8cb7d7166,
0x2e7e8be568004738, 0x1003f45fd968004b67, 0x3b2dfd968004b6f, 0x5cfd504368004b72, 0x200000000000000000000000000000125d3b95552aad874326ccc8082b75, 0x8a1d50403c204b77, 0x2000000000000000000000000000003cb3b95552aad8654326ccc8082b7e, 0x4000000000000000000000000000000931aaa9556c32a1936665642282b81,
0xc865432eb2a74df8ce5dd4aeb, 0x96d076a4083454b81, 0x45d950a556d52bb26aac80454b8b, 0x4d72bba2db524aaaa8145415b, 0x8000000000000000000000000000009935ecaeaa556da9255555640645415b, 0x102bba1b96aecb86aab321d1645415b, 0x2a95c875765c35550f9c933a95215b, 0x10f4a869548004b8b,
0x10e865c7df8cb7d715b, 0x42eab4a01ed4166, 0x5657ee6df746a538757795427c, 0x200000000000000000000000000000049dcaaa9556c2aaa19366640429d0aeb, 0x19d59d2aada5524eb4502b65, 0x2559d2aada5524eb4502b65, 0x25aa6774a5aa4dd000b75, 0x1f9d952aa86a1936554129d0b75,
0x190ce9554003ca2b7e, 0x40000000000000000000000000000009d9952aad8555432fb5d5959c21b79d0aeb, 0x81752aa05cc806b65, 0x21d0cb8fb04b7d715b, 0xacafdcdb96a1539c157d35427c, 0x10f21d0cb846a959c57796aeb, 0x21d0cb8f2cb7d715b, 0x5654cea555506519cba227c,
0xaaca9c965d555657d4a396ee2aeb, 0x124aa0c8000c54b7e, 0x16b7dd7766547b2abb26cc80454b8e, 0x40056c94001c54b8f, 0x5b3f2a19799d755555dbb196f2131a, 0x27d0cb8f2cb7d731a, 0x6437280e59024a00605, 0x802bab332abfb2abb205d91454605,
0xad6523a41aa282608, 0x12803baaa05ccc802b8e, 0x37fa190548cb7d727c, 0x4a5dd2a80005605, 0x131ca9554350c9b2abaa0aa19d09c6, 0x210214a8b5002b75, 0xadaa60a864d955d50555d9d09c6, 0x1d0cb8f2cb7d715b,
0x13ca8dde646aaaaba52543a227c, 0x1d4b8f48cb7d727c, 0x11ea6f672ea83f0b65d31a, 0x6de30a4f200069c6, 0x138499002f412d6b91, 0x14e94b2ab2aabb3f3a93564a282d698e, 0x1d4b8f2cb7d715b, 0x4b255d929f65524c8345431a,
0x1548a4baecaa5e4af2aa7507dd9031a, 0x1548a14b865432f33af2aa7507dd9031a, 0x1554955df5775d765432e1aaaaa80454607, 0xaa4abbabbaebb2a1970d5555403a94607, 0x155494e5f5775d765432e1aaaaa8045498e, 0x2e1d4b8f48d7d7206, 0x20294abb2aab2b37b2a192422f7c1d31a, 0xaa94abb32efb7b2a19f9d795538bbeee7531a,
0x4042e3bd954b85555c271473ba231a, 0x8000aa9407500498e, 0x27d4b8f48d7d7206, 0x14aeffa9faee81f3a5027c, 0x2e9f754aeebaeca80aa8bb20031a, 0x6fd54b690155504a009ac, 0x2a95dd75d954b86aaaaa92d8e74031a, 0x14a556740355550820810607,
0x952550cea800079ac, 0x4fa971e057d7206, 0xa5536954800431a, 0x116b2a55caa401d06607, 0x9764d32a9f57aad7f52a777b9ac, 0x23acaa97a10000a8a, 0x53a925a49aee29ac, 0x1142b2155b6a4d5594eea6454ad3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x5da155390caa49555554ee8de41dad3, 0x3a971e057d715b, 0x132afee9407b77d79ac, 0x206a75fdd5060a17777ad3, 0x25f7376545d53e7459c0af6, 0x12f83d5553feaaaaabe41e7c0af6, 0x52b235b5d55dd020cba2b0e, 0x23d472af2d42057777ad3,
0xbac210461eee5af6, 0x23d472af3c2057777ad3, 0x8f595b3eaae8b13aaee2af6, 0x23d472af1e057777b0e, 0x23d5d3faaa58404a355b3b, 0x23e54eb50d265c5bb47, 0x23d47af3c20a17957b3b, 0x23d472af3c2057d7ad3,
0x10b577e00b3b, 0x23d472af1e057d7ad3, 0x11eaaaa3fd5595902c2ee2b0e, 0x21655408001b7e, 0x321d65421d5548302ffa2b91, 0x23d47af1e057d75ec, 0x2355d3faaa2c04a355ad3, 0x2509635555354035c10af6,
0x11aaaa7fd5d55d00c2ee2af6, 0x46aaaaf8f575400c0b0e, 0x547afd060a17d7ad3, 0x547af1e0a17d7ad3, 0x1080a057d7af6, 0x46adecf840a087b0e, 0x547af1e057d75ec, 0x2001d295e813a04b47,
0x4faf1e057d7b91, 0x80056552abfa08006b92, 0xebbb8213b4142e59f5, 0x4d3fa060577779ac, 0x7775606057d79ac, 0x1b5507420c142ee2936, 0x554d09721eee59f5, 0xaa8955060ada12bb5c,
0xbca556655dc10aaca980817995b83, 0x401aa55557a46c806b94, 0x4000099004ba1, 0x235f5f561060a17d7bbc, 0x7fcfa07a14a75bc9, 0x235f5f56060a17d7bbc, 0x652ab32aee0855654c04997995b83, 0x4025255557a46c86810bd4,
0x45bcab8e1060a17d7b83, 0x5f5f56060a17d7bbc, 0x1f15640c3c870bc9, 0x4d0aa4a01ed6bd4, 0x154940a69c0bf8, 0x2aa15b39da555ca13b3a2bfa, 0x155d55b39d84b9507b7d79f5, 0x3af1e057d79ac,
0x1501775d7edcab260bd367d2d9f5, 0x4495de55d2ae065355250bbc, 0x2086bbacbabfab8ea929aa9d90bbc, 0x1dd355dd790abca4042ee2a8b, 0x25d1b5c00e44bbc, 0x86971e0a17d79f5, 0x4a5d9529402e40a8b, 0x2e150a5574b2df9fee5c04,
0x1ddbfb708da0fee5c04, 0x12ecabb5c0ca1640c07, 0x9255266c28004c0a, 0x19014aa515641c8006c0b, 0x2007b8774e6cd65f555469292eeaba2c11, 0x1ddb4bea8da0fee5c04, 0x86971e057d7c04, 0x2a2a54e6db21b7f9b32e5c0b,
0x801e5f979b0556b32a51ae5c11, 0x20006f32b769953c0ae5c0b, 0xa8cb509aa3004c11, 0x2971e057d7c13, 0x55ef2ca0a17d79f5, 0x1599539b5d50e54a524af1ad3, 0x2559952940ca1640b0e, 0x1599539b0a8556e540fee9165d,
0x7c25f591237c0ad3, 0x159d39b0a85555e417eee265d, 0x193af43d8df7957b0e, 0x55ef2ca057d765d, 0x23d59e1b2e59f5, 0x148a046057d7b0e, 0x4393210b15ad6c16, 0x3bb6ea151d55ae06e91985,
0xa42accaabf9dcadd947500640c16, 0xb801b3a05cc806c1c, 0x3aa160bca821280003c21, 0x2300076740f5002c26, 0x1d506adfa842b2b3a3e824504c27, 0x20c39dcadabdd86aaaaa50baaba296b, 0x2772b76150d5555411aee296b, 0x800ca8595072a0002985,
0x6c602d83450800662c, 0x86f1e057777653, 0x10c97654b3a3ac9425064096b, 0x74051b94d62d764d094504a2d, 0x1d95bb99504d55545d02f2196b, 0x8039483327cce85d500062e, 0x86f1e057d75f8, 0x8001bcedddfaaa9e0fee562e,
0x654aaa15549bca74e55451ae5653, 0xa8008257c0002ba5071b, 0x100f0f54cb20592ea43b3a271b, 0x2009555995553ca8640caa80696b, 0x431a8654326aaecee93b3a2a2d, 0x576b3ca057777a2d, 0x3f2b7611e764502e5a8b, 0x2f3b6b28e5664502e562e,
0x2f3b6b28e764502e562e, 0x5259015aaaa03acaa806ad3, 0x40b6aa95570e864d5555592e77c1bae0, 0x576b3ca057d762e, 0x2f1e057d762e, 0x6f4572ca057d7a2d, 0x8f591faccebcaa01777727c, 0x4a6d972ca05777765d,
0x94c572ca05777727c, 0x15512aa035c065d, 0x9beaaaa4caaaa80cfa7bda8b, 0x4e19bebca057777a8b, 0x92a0b9787ae0, 0x2b6b4aa80d77d7aeb, 0x21aaaae36cceb84133a50b05, 0x3e5dd2ecedb6c,
0x1d535aa9ab96a10d97777625, 0x4e7f72d42057777625, 0x8ffa09bd5f5fa72aaa1185526b2e59bf, 0x407c8475015002c09, 0xaa8475015002c0b, 0x11d4e09856d5f5fa72aaa119526b2e59bf, 0x195535bbdb2d42057777be8, 0x8007a0400f4a002c8,
0x17b40b50c8c2d3d7d7c16, 0xe96c6bb2bb7b2150004c21, 0x9ed74c94b08004c27, 0x4774b4f64baae5accc8f3d7d7c16, 0x1049c75246a908004c21, 0x429c572d420577772c8, 0x9c572d420577772c8, 0x2f29b3a129403d779bf,
0x9c3372ca0577779bf, 0x22bd41550aeb450542772da8b, 0x16cafdca85575a1e5d77be8, 0x9c572ca0577779bf, 0x11eef27f2a1d5060b4a37c09, 0x8f5993f950aaaaa87b4a37c09, 0x545aaaa81559080973e1c16, 0xa8b55573d5675404b9f57c16,
0x9c572d42057d72c8, 0xb657ee4a1a487c27, 0x9c572ca057d7a2d, 0x29fb0ee93a01c2b, 0xa8f52c82900197c2c, 0x2d55552c95756424bac997c2d, 0x2d55571c9565555424bac55377c2e, 0xb75d7e7dd65555424bb9455377c2e,
0xf875d65ceea900197c2f, 0x6ed64cf2abba4bba4d2dc30, 0x1f0aaab8f42a900197c31, 0x3212897d3e945597b8c, 0x4e7f73c2057777625, 0x16aaabafc9575642a2bac997c2e, 0xb4e7f703e057d7c2f, 0xaa6410461eee5946,
0x4e7f71e057777625, 0x16caabdab4d7d3e945597c2f, 0xc9420c6057d7c30, 0x9ca171e057d7c30, 0x2d1acbcfb8565ec3b4a37c2e, 0x9c571e057d7206, 0x6cfd206057d7625, 0x2d55593f950acaacf814a3727c,
0x1694cb2ca057d727c, 0x94cb2ca057d7c09, 0x16a8ce52ca057777be8, 0x363e8714b77d7c2e, 0x16a8ce52ca057d7be8, 0x169ce52ca057d7c30, 0x4f3a72ca057777c32, 0xa8ca72ca057777ab2,
0x9ca72ca0577779bf, 0x169cb2ca057d727c, 0xbd555c7a16b80b979bf, 0x9cb2ca057d7ab2, 0x77d206057d7625, 0x4594cb1e057d7ab2, 0x16a8ce51e057d7b05, 0x16cabaadb9cd7d3e945597b74,
0x16a8cb1e057d75ec, 0x169cb1e057d727c, 0x15be545080015ec, 0x9cb1e057d79bf, 0x1991f7ce0a057d7ab2, 0x15c87ce0a057d7b05, 0x40019d5557a40eaa806b74, 0x20e40003cc806b91,
0xadd6433c8e542a132ee2be8, 0x159cfce0a057d7ab2, 0xadc7f2b60542057777c09, 0x12cdaaad87f1cf7777c16, 0x15559098ca12bd77c2f, 0xddcdaaadf98fe057777c16, 0x1b579b9557051cf7d7c2f, 0xadc7f2b604a057777c09,
0x190aaca96741d53955535a5f572a7, 0xadd6c72b605420579572a7, 0x5555ab215505a702e34c30, 0xadc7f2b604a057d72a7, 0x897f4bdde9f20b2e5c09, 0xadc7fb604a057d7659, 0x2b4fd8043480dc31, 0x36ae399350590597777b6c,
0xad3f3e04a057d72a7, 0xb8000000000000000000000000000000000016a0f00daca9554ea0a828082b6c, 0x20c572d42057d72c8, 0x20c572ca057d72a7, 0x6d5f5ce30460577772c8, 0x5554b2b230c6057777659, 0x36afafb60c60577772c8, 0x545b9750a57d3bb945597659]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0x2ab6f3b60c6057777a2d, 0x15a7ce0c6057777a2d, 0x2aa1995165ec3b4a37c09, 0x1956eecaaa4979385952, 0x22c9459001306bf, 0x20c571e057d72a7, 0x7db21f3d8e53ea4d2da2d, 0x252a9674a900197ab2,
0x82000965401c806b05, 0x16b8e5ce0542057777c32, 0x16b8e5ce04a057777a8b, 0xb5c7fb60542057777c16, 0xb5c7fb604a057777c16, 0x16b8fce04a057777a8b, 0x5aead95b26566404a37c16, 0x16b8fce04a057d76bf,
0x16a7ce0542057d7a2d, 0x16a7ce04a057d76bf, 0x2116c29003a2d, 0x6d46fb60c6057777a8b, 0xb5d5bb60cc2057777a8b, 0xb5d5bb60c60577772c8, 0xb5d5bb60c6057d72c8, 0x128a0c6057d7952,
0x4571e057d715b, 0x15a5e5206057d72c8, 0x15baaa83a51ca840aee26bf, 0x57eae39e53c777776bf, 0x400190aacaaada6f57aaa758a2adba8b, 0xafd5d433ca057d76bf, 0x15a7d206057d72c8, 0xb6d541dd5e840aee26bf,
0xb5d5541dd5b40aee2936, 0x8002e3550a763ec806a8b, 0xb7d5c73ca057d7936, 0x170d4b3a6b80b97aeb, 0x4b1e057d72c8, 0x5a69b3b84f39d945597625, 0x5ae33b3ba473836bd7936, 0x2d55559d6aac83bc5597b83,
0x168b790e057d7b83, 0x16aaaac9db5756424bac997b8c, 0x168b71e057d7625, 0xbdd2e6572caa34a37936, 0xb8571e057d7936, 0x84b790e057d7b8c, 0x8b790e057d7be8, 0x1b316a5003bfa,
0x8b71e057d7206, 0x5a2aa9400754be8, 0xac2aaa150a54668ff256c04, 0xb8b1e057d7c04, 0x475006c1146e19d0802540c07, 0x2d011e057d727c, 0x10811e057d7c09, 0x1011e057d75f8,
0x8571e057d7936, 0x3a1755400dd79bf, 0xaea642ba064940b0e, 0x8325294724a971c16, 0x12c8e5c140ae352c28, 0x3e4b8fd0197777c2c, 0x83adf790e057d7b83, 0x19093210f601c16,
0x134b790e057d7b83, 0x555429dae8170eee5c2c, 0x8320b924a791c2d, 0x9adf71e057d7c2c, 0x134b71e057d7625, 0x20771e057d72a7, 0x1590ab202e4940625, 0x200797c1969d4a371ae34659,
0x20d2ca057d7b83, 0x20d1e057d727c, 0x2df790e057d72a7, 0x1f790e057d7625, 0x1790e057d7936, 0x54f196dea3004b8c, 0x812ca057d7653, 0x12ca057d7653,
0x15f71e057d7659, 0x1f71e057d7206, 0x171e057d715b, 0x11e057d715b, 0x2057d7206, 0x107eba0974b6bd727c, 0x75c0f59552c3, 0xeacbdea5668d7d75f8,
0x11d67213801625, 0x1d5377b15668d7d7659, 0x415b9ed8f38016bf, 0x290ed9278b7d771b, 0x426ef62ac097d7659, 0x1d5377b4a7dc71ae5936, 0x21377b1e68d7d7936, 0x8dc94a84916e59c2,
0x2ef7e04097d7659, 0x5c3e04097d7936, 0x19181e379c2, 0x755c62ac097d79f5, 0x84d6434a84037d726d, 0x3b7e04097d726d, 0x2eb67b590037d7659, 0x656c500b7d76bf,
0x27f3ac097d7af6, 0x1d7f94db4097d7b83, 0x12f9cad3801bb0, 0x4fe04097d726d, 0x415bfd81208764f, 0x2aa115668d7d75f8, 0x55422ac097d75f8, 0x43e04097d75f8,
0x1bf3ac097d771b, 0x3adf3ac097d72a7, 0x2df3ac097d72a7, 0x1f3ac097d72a7, 0x11983d2875f8, 0x3e04097d726d, 0x8210cbdacdf83abdfb82936, 0x10cbdacdf838d7d7936,
0x21377b15a58d7d7b3d, 0x1b04df4940b48, 0x426ef62b4077d7b3d, 0x21557b51f838d7d7936, 0x432f62b4077d7936, 0x37e70037d7b3d, 0x9556404077d7b83, 0x12ad9ef552a38d7d7952,
0x10ea5dd7754e316e595a, 0x13b87096e5bc5, 0x4fe70037d795a, 0x2efa4a4f7782af6, 0x3326ea0bb84213d94559790c09, 0x12941ea94c13, 0x426ea294a38d7d74c20, 0x4a0eecbd2000c20,
0xbe6dd401c97d7c28, 0x2195915a58d7d7c09, 0x3e70037d7c09, 0xeb85d287c2c, 0x37e0097d7c2d, 0x8bb1af6aad4fbd9406e5c2e, 0x3e0097d726d, 0x66c057d7b83,
0x293ac097d7c13, 0x66c0057d7c28, 0x13ac097d72a7, 0x5270037d7c2e, 0x15152b7801c2f, 0x3fe3d0209597c30, 0x5e718017d7c31, 0x432dd0037d36c32,
0x2718017d7659, 0x5e70037d7952, 0x270037d7952, 0x1509a70c24a3c28, 0x2701d47c84b502c31, 0x5774e452bc06e5c31, 0x5204097d7c33, 0x10000000dede4c057d7c34,
0x174dae80f7d7c35, 0x2e9b500b7d7c35, 0x2e9f00b7d7c35, 0x8000002e4f24836b597c36, 0x9fc07597c37, 0x520097d7c33, 0x200497d7c35, 0x941eec87c38,
0x20097d737e, 0x2356dc9539c06e5c35, 0x7dd423d947940c39, 0xb4f18017d7c35, 0x3f69d08037d7c39, 0x4278e4097d7c3a, 0x278e4097d7c3a, 0x4d3b84c1cb777726a,
0x6c518017d7c3b, 0x1595eb4077d7c3c, 0x4f098017d7c3d, 0x108f40801c3e, 0x4f18017d7c35, 0x12e5f36e006bd4bc3d, 0x85228e4097d76bf, 0x5228e4097d76bf,
0x228e4097d7a19, 0x418e4097d7653, 0x8e4097d7653, 0xa4518017d7653, 0x32d098017d726a, 0x15b4cbdfa41abd4b6bf, 0x4518017d726a, 0x10b18017d7af6,
0x8318017d7b0e, 0x2f18017d7c3f, 0x954a1591de0955492dc40, 0x118017d7b0e, 0x3f69d0037d7c39, 0x3f62ac097d771b, 0x7ec50037d7936, 0x100cdb92d1ebd4b9f5,
0x15981a37b48, 0x4508037d7c41, 0x450037d726a, 0x4f6500b7d7c09, 0x3e7ac097d771b, 0x7c3d0037d7c13, 0x6463d90941ee5c3a, 0x7cf0037d771b,
0x400001d4553ac0f7d7936, 0x4f0037d7936, 0x23d0037d7c13, 0x81d0037d7c2e, 0x1f0037d7c32, 0x10037d7952, 0x1fb4d95e5d287c3c, 0x929040f7d7c42,
0x3f6900f7d7c39, 0x20017d7c32, 0x6c38017d7c3b, 0x6c0077d7b34, 0xf808017d7c2d, 0x8e1d40f7d7c31, 0x7ce2e4077d7c39, 0x8000024f0edc0f7d7c34]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0xf840017d798f, 0xf80017d771b, 0x808017d798f, 0x80017d7779, 0x40077d726d, 0x179b02a4ba15979c2, 0x8017d76eb, 0x824077d798f,
0x800f7d771b, 0x17d737e, 0x847a017416eb, 0x4200042098f, 0x1f0dea10059c2, 0x200000000000e095906a2829f5, 0x1f0400c017420a16, 0x3b7e73c0ae5607,
0x37e73c0ae5607, 0x200000000001ff77a3fdf7655dd23608, 0x4105557665720002612, 0x4484d3229d74783aee227e, 0x2001d5dd55fd6a800695a, 0x4000249004a16, 0xd8a006e5607, 0x1017423ea80fd0b34,
0x4baaabb2aab9d002420b3d, 0x2100f0c2007820420b7d, 0x8090556de55572b32ba0420a83a156b3d, 0x2b32124a057f6b3d, 0x42f3c0ae5b3d, 0x85e006e5b3d, 0xa4036bc9dd23b7d, 0x9e006e5936,
0x4f1ee813ba3b76, 0x1694017a2bb83, 0xeadbcb9e555654150532a4dc09, 0xa453c0ae5c09, 0x12860f09cd0801c1f, 0x3b2a52cda43b66841f40c2d, 0x7d29d5f002e5af6, 0x4a5dd28000f40c31,
0x7654a590c3b66841f40c1f, 0x46e9d5f002e5c2d, 0x529d5f002e5653, 0x529d501ee5af6, 0x9e35552b9c06e5c33, 0xa53a006e5af6, 0x130b4007a4dc33, 0x13f0c9c002e5c34,
0x148a006e5c35, 0x823d3c0ae5b80, 0x4f96b401f4201a8, 0x2e2c94390041b5, 0x200066565532a11d564a13416c39, 0x400fd027b20006c3b, 0x8009953753979928eab215097796c39, 0x2000327e01ea805d0c3c,
0x1375355f90eaaaaa15097796a19, 0x29d3c0ae5a19, 0x74000420c39, 0x8000001c98ffd747b052ef2b22bc3d, 0x4000000ec7251c366eb82c40, 0x5c7a3002e5c1f, 0x16c9456801c41, 0x53a006e5bc5,
0x8a006e526a, 0x8d3c0ae5607, 0x1f03a006e56cc, 0x947a0406e5c09, 0xbc6b23002e5c1f, 0x102b23002e5c1f, 0x103a3002e5c3f, 0xbc7a006e5b3d,
0x103a006e5af6, 0x11a006e5b3d, 0x756900ee5c13, 0x250773779f35386aab3aa03a156c2e, 0x1132a9d08001c35, 0x81e990e813d52a8dd000c3a, 0x276721bb38d55554203aee21a8, 0x1b591b40ae51a8,
0x1591b40ae51a8, 0x1d1b40ae51a8, 0x1d3c0ae52a7, 0x13c0ae526a, 0x8fa006e55ef, 0x2a155565b2ec9dd23659, 0x3a3002e5b0e, 0x3a006e5b6c,
0x2006e5936, 0x11e2c0ae5b3d, 0x1022c0ae5b80, 0xacab5320c0ae5946, 0x8ea1c0ae5946, 0x8e2c0ae594b, 0x22c0ae52a7, 0x1f02c0ae5a19,
0x76fdaf61bdbd4aa8aa3c09, 0x102c0ae5607, 0x155552e84e4004b73, 0x202aa475901e10c09, 0x40ae527e, 0x14e8012e5c1f, 0x148e01ee5c2e, 0xe8b4c87c31,
0x8e01ee55ef, 0x131d201ee5c13, 0x11d201ee5bee, 0x11e01ee56cc, 0x5201ee5bc5, 0x4300d1860fd4bee, 0x99ea1016e51e8, 0x25d2e954668d42801c13,
0x815d01ee5c3a, 0x102a016e51e8, 0x210201eee2b0a, 0x210201ee5b0a, 0x10201ee51e8, 0x201ee51e8, 0x1fb000ae5608, 0x20016e56cc,
0x2f0002e5668, 0x2001ee5779, 0x2e5936, 0x2000000000000000000001a0427cfeddbc0af6, 0x9e3dd02f40b0a, 0x2000004000000d08f593cfd821b6c, 0x1d5b5b286d55fd2bc0af6, 0x14ef802c0b87,
0x967521c538c0b97, 0x27f651bda7d2bc0af6, 0x200000000000000fd02a90c2740bf0, 0x234000000000000075348ede42aaaea5550b74ba0c0e, 0x27f6a1f550e7d2bc0c0e, 0x10000000000000079fea90c2740c2e, 0x27f65f550e7d2bc0af6, 0x4feca350e7d2bc0af6,
0x4feca3167d2bc0ac7, 0xba8014c0af6, 0x7eca3167d2bc0b97, 0xfde816a12c0c0e, 0x4fde3486753f40c2b, 0xd9940c32, 0x9fd9462cfa0c0c2b, 0x150bc0c802c34,
0x55eda624fa3040c3a, 0x215c1fc0c3d, 0xebd94c04126c3f, 0x40000000000000015417a7781fc42, 0xfd9462cfa0c0b97, 0x7ece0a96be09d8c0608, 0x4fec7167d2bc0608, 0x4fec7167d26c0ac7,
0x9fd8e2cfa0c0c43, 0x200000000000000054d167d2bc0c44, 0x19196dea30240c45, 0xfabdecac873e8cf637c46, 0xfd8e2cfa0c0b97, 0x1000000000000000b57d96b872a568b3a6c46, 0x2ef673fe0542ad16640c47, 0x17b39fd90e542ad3bc0c47,
0x4fce4a316ad396c0c48, 0x124126c49, 0xa55401b387c4a, 0x9fd8e2ce0bc0608, 0xea9cfe8beb32ad29ec0b14, 0x9fd8e2ce3c0c0e, 0xfdd98c12d08c0c1f, 0x209416a181c4b,
0xafd80427b396c0b71, 0xfd8e2ce3c0b71, 0x1f296c0c4c, 0x4fce4a1a5f26c0c4d, 0x4fd4ae3165f26c0c4e, 0x1240000079080081c4f, 0xe940c50, 0x1000a8aabe6a45000c51,
0x102001596c80003c52, 0x490063ccaec83d000473c, 0x9fd9462c326c0c2b, 0x8000000000000000398cb3a595c68c0c4e, 0x4fefd22c326c0c4e, 0x9fd8e2c326c0c53, 0x130801fa4dc54, 0x57e9165f28f40c2e,
0x13dc0374c0c55, 0x8000000000000000000033fbf718b5eabf40c56, 0x2bf9591e53d7c0c57, 0x98dfe764f92bcaaa57c08c3, 0x9fdfa45860c08c3, 0x13fb1c5860c0c56, 0x5e542a151e5f26c0bf8, 0x5e55eca065f26c0bf8,
0xa8014c0c58, 0x800000000000000016281dc59, 0x1fb1c5860c0bf8, 0x9f9c9462c396c0c48, 0x9f9c9462c2ec0c4d, 0x4273f2a0d425d396c0c47, 0x9f9c8e2c2ec0b14, 0x10144aa865436802a102c47,
0x490000000000078002abdabffb86aab3a195096554022d, 0x40000000000000070abffb86aaaab2a19508ce554022d, 0x2000000000000001ab955765c373555950ca866ce640653, 0x1006aa865436802a102716, 0x2000000000000003855d55de5c39555950ca866ce640653, 0x27f7eef2a2d4196c022d, 0x943eed96c0653, 0x27f7efea2c396c022d,
0x4fecbea2c396c0990, 0x4fd41b617e6c47, 0x4fecbea2c2ec0c48, 0x9fd9462c2ec0c2b, 0x11815d3c21f42fc4d, 0x27f7e55161f66c022d, 0x4fec35161f66c0608, 0x13fbfd37516a3e6c013f,
0x13fbf5b7516a3e6c013f, 0x13fbff7516a3e6c013f, 0x27f7feea2c0e6c013f, 0x10941da5002a9, 0x4fefcaa2c0e6c013f, 0x9fd86a2c0e6c013f, 0x94022d, 0x9fd8e2c2ec013f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x57fb23ca0f4c0608, 0x9fdf95458140653, 0x23181e294c08c3, 0x13fb1c581408c3, 0x654a51d25d2ec0990, 0x2f2aef51d25d2ec0990, 0x9af7c0bfd, 0x1fb1c58140990,
0x100000000000ab2fb61ea3d906c0834, 0x437e55167d26c0834, 0x86fcaa2c326c0ac7, 0x3337e55173f6140bf8, 0x86fcaa2c2ec0ac7, 0x10d86a2c2ec013f, 0x100800000000000000795fb379950d55a15948640c2b, 0x2000000000000003d65f5e6543955d9f3572e40c2b,
0x201000000000000000e6ea93737950d55432136640c32, 0x804000000000000004bac84dcde54355555995dd086640c32, 0x10000000000000012eb2faf32aaf955d9f3b2e40b52, 0x13a85647e8140c2b, 0x5d654a155167d26c0b52, 0x402000000000000001cdd526e6f2a1b9a8416640c2d, 0x4000000000000004bedcbce87abb2192865540205, 0xbebacb943d5d9fb16640205,
0x4ea150181409d5, 0x6fcaa2ce16c0205, 0x6fcaa2c2ec0af3, 0x129a1c2ec0b38, 0x54f133e34c0b52, 0xd86a2c2ec013f, 0x84aa3d0e6b7b, 0x5542aa943bdd1f40bf0,
0x86fcaa2cfa0c0834, 0x86fcaa2ce3c0834, 0x200000000000000054d167d1f40b6c, 0x6fcaa2ce3c0205, 0x54fe5550e5f1f40946, 0x10df95458140608, 0x17502a03f4a4c0653, 0xdf95458140205,
0xa94c0608, 0x1b0d458140653, 0xea807b842aaa1864a99004834, 0x1182f6400bd684946, 0xdfa458140834, 0x6c7167d26c0b6c, 0xd8e2ce16c0b6c, 0x2d1f808140b7b,
0x80b5294e52645000b97, 0x15372ccaeaa98f41184be1840bf8, 0x9404aecfbcf95459040b49d2c2b, 0x15372ccaeaa98f41184a06dc0bf8, 0x1b0216800e452c2e, 0x1b1c58140b7b, 0xaa557540063d126d, 0x4000000000000002926390e1936f1bf8,
0x104a0bd581c32, 0x800000000000000000005a9291557c9340c3a, 0x2fa6e5d517249a37c42, 0x3a6e5d59167d0637bf8, 0x159d9d5551671e37c3a, 0x4000000000000000165642a590e09763d1c42, 0x10b577602c43, 0x26e5d591671e37bf8,
0x291c58140bef, 0x767d22ce16c0c3a, 0x15b97928f3eb4ed2c42, 0xac842c19c0c44, 0x2aeb3fe0a7d26c0c44, 0x55d67c2067d06d2c42, 0x55d67c067d26c026d, 0x15b9f28f3dbced2b9a,
0x2b73e51e7b79c0b9a, 0x67d22ce16c026d, 0x97d22ce16c0ac7, 0x17df5b059fd06d2b9a, 0x2aefee1039fd9064c0c3a, 0xabbfb8645cfe936d2c42, 0x1f528b3e936d2b9a, 0x55c185a9dd26c0c44,
0xabbfba4df3e936d2c42, 0x1f48b3e936d2c42, 0x158f9fbd1cc0c48, 0x32ea51670b6d2c4c, 0x3ea51670b6d2c4c, 0x3e91670b6d2c4e, 0x15772a942b24ee936f1c53, 0x14a41c5381c56,
0x6d5420e0b8ef1c57, 0x3ea5167d26c0b9a, 0xca6420fd381c53, 0x7d4a2ce16c0c4c, 0x2aee5485649dd26c0bc5, 0x128267f6df6f1c44, 0x10367f6df6f1c57, 0x1000000000000000079552c9b9d86aaaba7db40c5a,
0x80000000000000007aa9bbb9b9bc8eaaaba2ddb40c2a, 0xa8254fb5995d97e80d484266, 0x80142ab2aaa18640caa806a90, 0x4000000000000003cabcacb98555555977de985540266, 0x19748b3ecca6c0266, 0x32e9167d0a6c02b7, 0xac1e7d3140a90, 0x2000000000000000000000137bb48b3ec8723762e,
0x20000000000000000e2aa9475004b6e, 0x1f48b3ec83637266, 0x2eb0011c2065d, 0xfe84a07ad026b9a, 0x3e9167d26c0266, 0x9e92f1a90, 0x419d551dce4d555002bc5, 0x20955477373b0d55574f1c0c29,
0x800000000000007caa995ce4d5555d07ef6640b84, 0x2753f557a82aac8781c2a, 0x20fd9d553942074d6b81c3a, 0x6f542aa795999355554d6b81c42, 0x155373597393655767eed6d66640b84, 0x100000000000000007375529b9cd86aaaba79e6402b7, 0x554dcd65ce4d5555d07f4e66402b7, 0x800000000000000039baa4dcfd437355d3f6e6401a8,
0x554dcd65ce4d955d07f4e66401a8, 0x155373597393655767effe66401a8, 0x1bd71a9e54326aaaa8781296, 0x4a59094007262b7, 0x100000000000000f9553735b7971d555525355401b4, 0x1000000000000003aa9b9adbcb8eaaabba5355401b4, 0x7d22ce16c01a8, 0xfa9fe9031b4,
0x8e2ce16c026d, 0x677c0124ed9c0, 0x400002c7e9177ba0c062e, 0x400001be9167db24062e, 0x17f4869bddb24062e, 0x1f48bbddb70c062e, 0x3e9167db70c062e, 0x3e9167db24062e,
0x19d001fc0ad1, 0xa52637af3, 0x7d22cfa0c0266, 0xeac03f4062e, 0x7d22ce3c01a8, 0x8e2ce3c01a8, 0x4e4004040266, 0x3601ec040266,
0x11c5814026d, 0x251c03c0834, 0x40b2926c094b, 0x2341f409fa, 0x20815e140a69, 0x40aebb240ad1, 0x2081426c094b, 0x11c03c05ef,
0x4360004c0779, 0x3bab1217e694b, 0x80000000000000000000758423da730409fa, 0xdeea847deb53637a69, 0x13f800a37ad1, 0x4002400000000000000370d9addb86aaaaba9516640630, 0x80000000000000000015b3b3575086aaaab2a926640630, 0x400240000000000000035d0cccc86aaaabad165540b0e,
0xad9d9da84355555954fb96640b32, 0x10009000000000000000d76de64de4ab6aaaabbaeea102b5e, 0xade9da843d55951bfbb640b32, 0x200000000000000000056cecd5d421caaacaa75b32f1208, 0x200000000000000000056ceced421caaacaa75b32f1208, 0x10120000000000000000c99080018f3, 0x3692a8bbd0b637208, 0x6d255177a16c08f4,
0x193c242c0a69, 0x467650f3eeb14c0b0e, 0x27d284ff5358e3b2b6c, 0x200000000000000000001d6108fb19d36f1b7a, 0x80048000000000000006ea735b990dcd575426405ee, 0x7742aaa00e490cd81b84, 0x493b9f7555e840cac858175b, 0x20012000000000000004ad9d9abacc87abad2b6405ee,
0x20012000000000000001ab4fe4dc39555d0ca8676640630, 0x4000000000000000000ade9abacc87aba592b6405ee, 0x4000000000000000000ade9dacc87aba592b6405ee, 0x20015dbb59f340cc806630, 0x801e55901e54d4f81580, 0x4000000000000000000adfda855faba592b6405ee, 0x8655176036375ee, 0x10caa2ec06c0630,
0x138fc210063b2952, 0x3692a8b3b9d36376f0, 0x3692a8b3b9f6376f0, 0x6cad083f19a3771b, 0x400240000000000000035d0cccc86aaaabaa90ca540952, 0x6d2551670b6376f0, 0xda4aa2ce16c0990, 0xda4aa2c2ec0580,
0x10caa2c2ec09fa, 0xada542a2ce3c0ac7, 0x13b803f4c0b32, 0x3692a8bbd1e37208, 0x6d2551671e376f0, 0x6d2a15177a3c071b, 0x6d255177a3c08f4, 0xda4aa107e13581ac7,
0xda542a2ce3c0b6c, 0xda4aa2ce3c06f0, 0x6d2a15176486378f4, 0x6d2a15176163715b, 0x8ed5ffc2a2c9b0c0208, 0xda542a2ec90c0208, 0xda542a2ec2c015b, 0x3a3cc0208,
0x1b49545814015b, 0x2195458140580, 0x774076536c05ee, 0xa4aa2c27406f0, 0x1495458054071b, 0x1495458140205, 0x209424e05406f0, 0x2a28424e1818f4,
0x3a003cc0990, 0x8000068951767721c09fa, 0x4aa2ec2c06f0, 0x954580540a1a, 0x211f29d1cc0ac7, 0x4aa2cf1c0b02, 0x95458140b02, 0x10a9a151b602b0e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x10d22ec1d40b6c, 0x10d4a2ec2c0b71, 0x10d22ec2c0b7a, 0x21a4580540b4c, 0x1f2a458140b93, 0x1b780140b60, 0x522ec1d40b6c, 0xfcacac820ec06c05ee,
0x54a2ec2c0b71, 0x12e98406c064c05ee, 0xc8e5dc7941f4c0b93, 0x4ef5959d1b8fb2ae71f41bda, 0x522ec2c05ee, 0xa458054094b, 0xa458140b4c, 0x7cd6151760363d1b14,
0x4d6151760363d12c8, 0x7d46e12a8139763d1b14, 0xd9aa2ec1d40b7a, 0xd996a2ec06c0b48, 0x56d4671f672e4c0b93, 0x7566dc23ec064c0bda, 0x27b5000cc0bf0, 0xd9aa2ec06c0630,
0x56150d36374c0b48, 0x200000000000000000001fa84dc23c11f4c0b93, 0xd9aa2ec2c0b48, 0xf9ac2a2e425408c3, 0x9ac2a2e425408c3, 0x7d46e12a9e90af1bda, 0x1b354580540bf8, 0x2000000000000000000068640e7aecc0bfe,
0xe96aa1ce914c0580, 0x1b3545814015b, 0xad4e1272ec0580, 0x996a2ec1d402c8, 0x6546e12a8139763d1b14, 0x292a84fc976f1abe, 0xa8109b0f63d1ba6, 0x9aa2ec1d40b14,
0xb42a2ec2c0b7a, 0x10000009eea2ec2c0b93, 0x9aa2ec06c013f, 0x9aa2ec2c013f, 0x16854580540630, 0x2a041f40408c3, 0xe92f1a90, 0x200000000000000000001fcd27167686f12c8,
0x13545805402c8, 0x15502a1c2e4c071b, 0xa9aa2cf1c015b, 0x100000068b3a7774c0b48, 0x9aa2cf1c015b, 0x13545814015b, 0x42a2ec1d40205, 0x2a2ec1d40580,
0x2a2ec2c013f, 0x854580540205, 0x100040000000000400000000000000000000000000000a8d52940478181266, 0x12800000000000007bea94e5acc80540630, 0x2a95578640caaa8581653, 0xeeeaaaa9d567546c85816f0, 0x4000000000000009d5d955f0d55556642540630, 0x2500000000000000f0c84fd54752805401b3,
0x545805401b3, 0x811f29d1cc0205, 0x2054581402c8, 0x5458140630, 0x85177a2d401a8, 0x74c00af1653, 0x1b0d9406d40d408c3, 0x3a15ee0cbaa960caf926,
0x11aaa8555475959d02d950f9c0952, 0x1305d547555595953434a6970, 0x32919d20caf983, 0x52aa509aaaabbca9ba1950b640952, 0x858eaaab2ae7ea04819ac, 0x26eaaaa8f2bab2a9026409fa, 0x11acabe9a93a592b640a1a, 0xa920eaaab2b2798581a69,
0x10a35957d350a592b64038f, 0x9c7a2ec1d4038f, 0xca8951d55555740858157f, 0x9cb60e6c1d407f0, 0x417b3a0f401d684926, 0x9de0e6c1d40946, 0x119f46a75952, 0x809950aaa3aaaaaa8004970,
0x101202a5aaaaaaa8082102983, 0x80990ab23aaaaaa80045f1, 0x402a809b8eaaaaaaae968059fa, 0x9de2ec1d4038f, 0x80d595aacee8e10540293, 0x11c00a1680e6401e7, 0x10a2ec1d401a8, 0xdbf8005401e7,
0x54f75559b2ac791da957206, 0x2b774b42da02580, 0x5c592aa94272b661481ad48c3, 0x1164aaa509aaaab9aea41fed45f9, 0x41545355973559415f2b9d405f9, 0x40d3559959033ea1b9d405f9, 0x101202a5aaaaaaabee875d5a027f0, 0xbc5805401bf,
0x801c5805401e6, 0x4ed015493c296e8781293, 0x45805401a8, 0x5f66bea7c81401b3, 0x12952e950041e6, 0x3a5061021e7, 0x1904c6a7c8140206, 0xbecc6a7c8140293,
0x9b9da9f3616d22c8, 0x4eab2a6e6e7eb55d9b1a92ea6f131d, 0x1373b53e6c2c031d, 0x252824ca0238f, 0x14832abe0ea80045f9, 0x116001265e4900007f0, 0x11dc6b36baa6e6ab7a70cdafa8c2ba7684c, 0x9cda87b3616d22c8,
0x9cda9f3616d28c3, 0x8ee359b5d537355bd9f0cdafa86ba7638e, 0x139b50f66c2c02c8, 0x139b53e6c2c01b3, 0x2736a7c81402c8, 0xbba85546e50c3ea0fcc031d, 0x4e6c1c814031d, 0x149e51d2338e,
0x1900092abe6800684c, 0x1084dd545b775f49c6a29bcc08c3, 0x3760e6c2c08c3, 0x6ec1c814092b, 0x151aa1ca16946, 0x2990dd9da9812eb4e65694b, 0x25941c814094b, 0x26353e6c2c0206,
0x4c60e6c2c0206, 0x4a0e6c2c0206, 0x941c8140206, 0xc809074b2007d684293, 0x4008475906a9008c3, 0x2598d438140952, 0x2199348f2edcab1c096f, 0x2595438140952,
0xa9b36be39595aaa95f250401db, 0x2594581401db, 0x520ccfa66554355286a02653, 0x8336e6f3e999550d54ab952cb8194b, 0x82ab72f3e999550d54ab5552cb8194b, 0x82bf2f3e999550d54ab5552cb81653, 0x9458140155, 0x36a1f42401db,
0x2bb36a4bc814015b, 0x19b53e6c2c015b, 0x3360e6c06c01b3, 0x2e750b55d9285811bf, 0x3360e6c2c01b3, 0xeac83e42cc01bf, 0x36a7c814015b, 0x6c1c81401db,
0x7c05766e2c1d232c8, 0x2a7c814015b, 0x41c8140206, 0x458140155, 0x44ac01a8, 0x403c01e8, 0x100000000000000003c7b840268, 0x54001f,
0x12c8281402a7, 0x40833814031d, 0x94342ec037e, 0x4000000000000000a83e6d20c057f, 0x2000000000000000543c3360efc015b, 0x10361e41fc05f4, 0x29282c8140610, 0x64b6a1237c05ef,
0x6cbe1e6c2c057f, 0xd97c3c81405ef, 0x22bacaa942076371f40653, 0x2a62d433a0f9f0171b, 0xd94166d20c0653, 0x5d6554a103b51faf405ee, 0xd94166c2c057f, 0x1b282c814057f,
0x294ac05ee, 0x150a12077c05ee, 0x1282c814057f, 0x9436c2c05ef, 0x213fc0610, 0xc96c0265c0653, 0x12868140653, 0x1006c06c065d,
0x5ec29c08c3, 0xb416c2c0926, 0x2fb0f3637c015b, 0x1951f637c013f, 0x450030001b4aab774092b, 0x4650206c2c0788, 0x2a000413b53d50ace80164022e, 0x1705a640392484668,
0x465006c2c022e, 0x2e00d094b080208626a, 0x8266c2c022e, 0x1006c2c026a, 0x1682814062e, 0x10042ec037e, 0x10c3c814065d, 0x20808140788,
0x200814026d, 0x800000000000000000001dc78140268, 0x4242ec037e, 0x21e6c2c013f, 0x4042ec015b, 0xa4c02fc05ee, 0x1265406c2c05f4, 0x42a8081405ee,
0x191b37e340630, 0x542aa9deacbaaaaa80240653, 0x23ed6554eaa256562c0653, 0x19d1fc065d, 0x2a0d5654b381140607, 0x200356c0a740607, 0x10072a0d6ec26240223, 0xeaaceb00788]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x32366c2c01b3, 0x5542e32563f91fc0223, 0x11b37e340223, 0xa95c594a78fc02a7, 0x2366c2c01db, 0x6c166c2c0223, 0x7414b23aadb7412a7, 0x4166c2c01b3,
0x66c2c013f, 0x8132b2aaab686a02223, 0x436c2c021f, 0x3b332aba9b08024022e, 0x15242c1fb2d4d84012d2297, 0x6c2c0008, 0x5c3c814018e, 0x46c8140025,
0x202562c015b, 0x1682c814018e, 0x82c814015b, 0xc8140001, 0x8140001, 0x40001, 0x2000000000500000bba2ca843bb535a2003, 0x2000000000000000000000ee10615900e4008,
0x20000020000000000002c002d76542e7e53aca974155f95701f, 0x5ba992858200020, 0x3b672e53b072a5d0644025, 0x800000000000000000000007ad9c95cee42b9bf570ce5301f, 0x100154b6d2000013f, 0x5d76554a4aaacece9aad2e155, 0x4e56c96436a400bb2015b, 0xad9cceb9d8619b3db0f4215b,
0x20000001a000000000000000000d04155518e, 0x40aeeb5d76554a4aaac8040e1a8, 0x5d76554a4aaaccaddd86ab50f1a8, 0x2ebb2aa5f7aaccababad8697571a8, 0x11c0354955b0b40126e1b3, 0x400000024000000000000000dc2a955b0b40c97eecbe97552b1bf, 0x15d955d73f7aaccababad869b71a8, 0x40000000000000000781b1bf,
0xad9cceb9d8619bfb0f4201f, 0x524a4f9f0155515b, 0x85d0c85641a8b2041db, 0x100000eea7376e66aaccadda92f92b1e8, 0x5d4e6edccd5599575b3472b1e8, 0x15b392b9d8619bfb0f4201f, 0x3a040ed00205, 0x15b392b9d839bfb0f4201f,
0x7f40177206, 0x15b392b98d9bfb0f42208, 0x214a8016c221f, 0x15bb2b98d9bfb3c222d, 0x2000000000000000808703fe222e, 0x201a4caac8557d202aab259020ece268, 0x2e6baee17326566566549552b9ece268, 0x15d92b9da5e5667655d55eabf2268,
0x2b6725731b37f61801a8, 0x2b6725731b37f6011e8, 0x2b765731b37f6011e8, 0x2b765731b37e0622d, 0x20000000000000000772da2268, 0x14b407250626a, 0x2b6725730b336370cb326d, 0x8e01aa14aadaee840ec8142427e,
0x40355baaa72b672af724acc81424297, 0x2b672573b0736904cb329d, 0x2a7bbaa546aaac8040e29e, 0x5d52a5575d9552800431d, 0x10141aa284000d554237e, 0xbaecaa9495559d15aaaa4e57f, 0x2bb2abae64ecca8ad555d73e57f, 0x2e973bb25554a0ab555425ee,
0x15d99d73276655763b555d73e5ee, 0xbaecaaec9aaaa1055aaaa4e5ef, 0x5765575cc2cca82ad555d73e57f, 0x2e973bb3554a0ac95554237e, 0x2b672573b073690f4201f, 0x2b6725731b3690f42208, 0x2000002000000000000001e90ab423c8420c95208, 0x806aeae955c212800457f,
0x4035246ad01d0005ee, 0x5d6ce5524aaaaacaea5aaa5f29e, 0xad9ca85cc995995d4b5542e127e, 0x56ce4ae760e6d218001f, 0x454daef9da2b1a8, 0x56ecae6366d218027e, 0x56ecae6366d2011e8, 0x4ae000000000000000000006f9aece7acd4dfd5529d,
0x20016b672a1732566654ef2b39f3f535ef, 0x6d2a37754a8d55550005f1, 0x175d955292aaaa16aab64431d, 0x56ce542e761866ded73f3f50b31d, 0x175d973292aaaa16aab6445ef, 0x56ce4ae761866ded73f3f50b31d, 0x4002d6ce542e64acccab6567217955f4, 0x6da37754a8d55550005f1,
0x175d955292aaaa16cb6445f1, 0x56ce542e76f50cab65b21792b5f4, 0x2b672573b0c33615dc212b31d, 0x100d8ec0a8a682607, 0x80d4a8b2594ba83c1c608, 0x1055b3959d861956a82e61f1c608, 0x32175d95492aaaa16cb6445f1, 0x2b672573b0c33615dc215297,
0x40000040000000000078431d, 0x2b7659b0c3362dc215297, 0x175392b9d839b192fe65f1, 0x175d954932a568b3a6608, 0x1dd9598d9568b3aa4610, 0xad9c966d2b9b16fe65f1, 0x92000000000000001ddabc94955596ca84b2b2662e, 0x10c9554e52a92764550c86630,
0x402dcaabaaa7a555d93665a286653, 0x2b76a173b0c3362dc1562e, 0x2b76573b0c3362dc155f1, 0x10000003caad4a4d62e, 0x2b7659b0c3362dc15297, 0x2b7659b0c3362dc5297, 0x2b7659b07362dc55f1, 0x2b76591b362da2630,
0x25914e400653, 0x2b76591b362dc565d, 0xbaecb99495550a86ce5b2f55ef, 0xbaecb9c95550a86ce5b2f55ef, 0x56ecb24966c58001f, 0x2ea5549aaa56aab555425ef, 0xa954e66aaccab555aaaba45ef, 0x56ecb2366c58027e,
0x291dde19bbd1d54337e, 0x100000069abc3a55ef, 0x56ecb2366c0455f4, 0x56ecb2366c051e8, 0x8d5077605ce222d, 0x20000000000000126f361c9f362dce2630, 0x209416a026cc, 0x870a964217252412716,
0xeaa9554216aa551412779, 0x800255557a46c80677d, 0xa7552aa7e7c8cd5774b6fa4781, 0x117d466e64aaaccd9aae96fae17f9, 0x197519b99aab3366a15dc617f9, 0x270a523a8ad04834, 0x3aaaaf633541554a4a68c3, 0x19752b99aab3366a15dc617f9,
0x2247b7a8c551b26926, 0x102b2a94800192b, 0x3f659b0c3362dd437f9, 0x3abf6335456a644926, 0x5e4d54b24aaaccbd85f66e42e1935, 0x2000195352b99aab32eea1642e18c3, 0x4104ab2f48195002936, 0xbbca9a95556b6aab2550bde42462a,
0x179b2cdbd433a51642e162a, 0x1000577b92c9aaa5b35d1644600, 0x47000ce955572500008c3, 0x259d55390b9964955596dcaf424935, 0x20002aa03cac858194b, 0x24dcbcc99649555995b1c8a1b55952, 0x8a001d504003c2496f, 0x2f32659b7a86411642e1600,
0x3abf631efa86611644952, 0x2a000a555e90000983, 0x29557a40aaac80698f, 0x3f659b0c3362dc5297, 0x326db0aaac6532d437f9, 0x3f659b07362dc55f1, 0x3f6591b362dc5630, 0x3bad5951dfb9699d25a465d,
0x22c06590aa81732019d92e952, 0x179932cdbcb3a70d64265d, 0x757ee6cd5500412990, 0x641c0000cc8069ac, 0xee9556fcd54b24aaaaaecca817afe9b1, 0x2b3aaaab7e6aa592555554b2140e9c7, 0x3ab3b2ab7e6aa592555554b2140e9c7, 0x19f752cd839b3386d779b1,
0x3f659b073690ec365d, 0x3f659b07362ec39b1, 0x21698d27cf9675559c7, 0x7ecb360e6cc48062a, 0xaad9640accda9439f5d2b926, 0x19902008ab203e816449c7, 0x5dee4b24aaaa8055449d5, 0x2add55390b9964955596dc86f421b935,
0xbcc9966de59f5b55424935, 0x7ecb360e6d2180926, 0x19013202935, 0x7ecb360e6c580600, 0x325a545392daa0b62a, 0x7ecb2366c5801a8, 0x14b7c3a7f76720d4349b1, 0x9f9cf8025c49d5,
0x1fb68f7d3635459b1, 0x296f874d3672160b9fa, 0x2f36d343363479b1, 0x10aadc109c1c749fa, 0x7ecb2366c059b1, 0xb5205556641a4a01, 0x1d539f772d4336625c5297, 0xaa5767205c5a19,
0x4fce4a14336625c5297, 0xa8d50a92a3004a1a, 0x4feca14336625c5a2a, 0x8000000000000000000000b43d7b25fbd55a57, 0x1240000000000a0001ebab215953d67432a102a69, 0x177539f7752c336325cc63714, 0x248000000000000006bab215951e54592642475b, 0x177539f7752c336325cc4714,
0xbdaa2e41a4a90, 0x177539f7752c3362dcc4714, 0xc842b2aaa902fa02a9d, 0x1d539f7752c336a1dc5714, 0x10000000000000000000000aceccaa84f332b350750daa9, 0x2000000000000000000000d683ddd9a592dabe, 0x4fce4a143362dc5297, 0x11aaa87545c802714,
0x15d590a9baa86159b1a8ae63aad75b, 0x9daabfbace59b5f515cc475b, 0x40000000000000000399d552f640c52da69, 0x11acc854355d92c8ca7f7ac7, 0x27f7ee14336325c575b, 0x25524aa02602ac7, 0x25728e56543b509966facf, 0x4feca143362dc5a2a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x2010000000d000000035dd0bbaa872b2166d4ead1, 0x100800000000000000f54dedd4dd5435d594a92d7badc, 0x1d590a9baa86a19b1b877a150badc, 0x965403c60bae3, 0x2000000000000000000000216acc84f212f836175572af0, 0x3ab21537550d4336370ce150badc, 0x1d5bf7751d433632546aa9, 0x13f90aea8a61957551bdc62badc,
0x4fefdc2866c648075b, 0x420ea8e92fac7552baa9, 0x400000000000000000000064b2a06f05a12badc, 0x1590acaa86abb2f51212baf0, 0x1000003d575f7751d4336514ce15af3, 0x1d5bf7751d4336550ce12b779, 0x20000000000000000000004325959486f31612baf0, 0x1d5bf7751d433651ce12baf0,
0x200000000000000000000356c72a06f70e12baf3, 0x4fefdc2866c58075b, 0x80000000000002800005d59d99551c33630f50baf0, 0x9fd942866c580a2a, 0x4000000000000006caca9554a3ddd997e6adc, 0x2000000000048000024e7ed755d9b28abf5af0, 0x1555d5553b50d43362c75af3, 0x2aabaaaa76a1a866c580af3,
0xaa577605d21af6, 0xaceaa8543552ec8d9f55af8, 0x159d550aeedaa96ef4b79f55af8, 0x2b3aaa7eb2b552d9a9cdb3a2caff, 0x2b3aaa7eb2bbea5bb025f55af8, 0xaceaa9ada8ebb37604a3522d, 0x2aabaaaf6a3866c58022d, 0x32baaaf6a3866c580af3,
0xfd942866c580af3, 0x1d56867543e319ea4faf8, 0xeab4327cd95495d6faff, 0x56554aaa7e5ac8cd5774aa9d6b02, 0x108f055576555720002aba, 0xa9cfbba8e59b28e7f6aba, 0xaa577605d43acd, 0xa5a0ea872e05b08,
0x200000692c83aa0dba9aa4fb0a, 0xa9cfbba9bf362ce5aba, 0x1539f7751cb3651ca16acd, 0x1539f77537e6c580aba, 0x29484dc9ea4facd, 0x25d03785adfaf8, 0x7564b33a5cd94d5d2cfaff, 0x52d0a949bb354a1b02,
0x20000000000000002a83bdf86e92adb0e, 0xf9c94166c580aba, 0x4aad08554e3bb354a1b0e, 0xfd94166c5801a8, 0x800001a2877204714, 0xead8e55470cd8d955eeb0e, 0x128000000fd502481b11, 0x7ce7dc166c05b14,
0xa471433760d54337e, 0xa526287720437e, 0x1d593b99551c336347b0e, 0xf9c94166c05b0e, 0x2a0407204b29, 0x2aabaaaa76a3866c054322d, 0x2aabaaaa76a3866c04522d, 0x567555ed475d9bb0eb66b2c,
0x4000000000d0000000924326fb2d, 0x3ab76aaf6a1aaaa8c7fd77b7db32, 0x800000567555ed475d9b3906be6b38, 0x2aaa57b51c336354522d, 0xa89509cf62d41b38, 0x2b3aaaf6b21f52d9cf8aeee6b3d, 0x2aaab2aa151c329b2dc1b41, 0x1000000709554a3a8ad04b48,
0x5575542a1a86536041b41, 0x2aaa57b51c3369147b3d, 0x2b2b2aa150d5566757cddfc7aa0cb41, 0x567555ed475d9b39d1cc26b41, 0x400000000000000018675542a1c8b206b4c, 0x2aaa57b51c33634722d, 0x8000000000000009d5990ac847bb0e92fb3d, 0x2094210721c21b4c,
0x10cc8574f3b255b02e6b52, 0x250000000000000007ea64a1caa804cb58, 0x32a57b51c336347b3d, 0x577677554fbb5750e6b59, 0xfd942866c05adc, 0xfd94166c059fa, 0x954192818200b5e, 0x1d92c5c8082b60,
0xacaa55423a82a951412b6c, 0x1d50003b3aa03aaac806b71, 0x2b200b0caa584052414eb7a, 0x953aaaaa00164ceb7a, 0xc94073603b7b, 0x1571df804081b80, 0xcf826c181b87, 0x400540ea92faa0006b8b,
0x1537751a406a482b8d, 0x56552a50f6a644b90, 0x20000b5b00e30cb93, 0x4e4c84755002b98, 0xacaa64207a9902b9e, 0xb81b49752a3b9f, 0x127403c16ba6, 0x14940be482ba9,
0x15196a1000234bab, 0x1d2800e4bb5, 0x756764364025bbd, 0x95401e6bc1, 0x9541e1b82bc2, 0xfaceca848c00bc3, 0x56765426405bc3, 0x41b3accac800a5bc8,
0x4b3accac800a5bca, 0x56764364025bc3, 0x5676436405bca, 0xda4aaf0605cd0cbcd, 0x2970d42a58343fbce, 0x219d95099b35634bcd, 0x937fb2a1225da4bd3, 0x433b2a13205d6633bda,
0x6d4a550094c7fa34bcbde, 0x6de5fd4266f74bbea13be5, 0x13b93f2a806fde7fcbe6, 0x219d95099b3565bcd, 0x19d95099b3565bde, 0x209ea1801be5, 0x4bb20b8e0bf5be6, 0x1f382eef552b5c6195bef,
0x19d90d9b356614bf0, 0x2ab082eef54b5c395bf3, 0xa95de4c1d7c94d6fbe633bf8, 0x197790d9bd05664bf8, 0x11b9292c85bf9, 0xa921eef06bfd, 0x15d9d902d9b7505a633bfe, 0x19d90d9bd05664bf8,
0x19d90d9b35664bf8, 0x3a54a5a10a9ac253ccbfe, 0x576764366dd5aad5f0cbbd, 0x56f6f71c0195bfe, 0x5e5dec597a54d6ad55d3bff, 0x5e5decd7a54d6ad50fcbff, 0x1504971c0195c04, 0x2aa953e5e167d3c07,
0x6764cd7c854d6ad50fcbff, 0x6764cd7c855aad50fcbff, 0x19d90d9b3565bbd, 0x1fd93075f250d6614bde, 0x19d9335f250d664bde, 0x4bb2708e0bf5bef, 0x33b2617250d664c0a, 0x2aef3a0d5d50742aa1c0e,
0x15779d06eaa82d5f0cc12, 0xabbcec84217556c2ed57cc1b, 0x19d9335f250d65bde, 0x1497ca006bff, 0xaec51c0195c1f, 0x7f64c12e4ed57cf5d1cc22, 0x4935bdcc60a1c29, 0x33b2617250d65c22,
0x33b261721d65c2d, 0x2bb3b21b21d6614bf0, 0x2bb3b21b21d664bda, 0x2bb3b209b250d615bf0, 0x15d9d93df250d65bcd, 0x2bb3b21b250d615bde, 0x2bb3b21b250d65bcd, 0x433b21b250d65bda,
0x433b21b21d65bde, 0x1bb992aaacbbf1c32fbf0, 0x5d664aaa0a950d65bf8, 0x9541e482c1b, 0x75e4aa12d0d65c39, 0x33b21b21d65bbd, 0x3325901d9f1d522bbde, 0xec8080e33c2d,
0x11554161a83c3a, 0x6764364025bc3, 0x400000000000001230bbb21de3e454bde, 0x32b321b250c7bbde, 0x2a03d1801c3d, 0x150d77d8e4bae74dc42, 0x33b21b250c7bc44, 0x6765c1e4a182c45,
0x1081840b615cc46, 0x1550ec944c98c3957b749cc48, 0x84a780b612bcc4c, 0x98e45294d92dc4e, 0x6764364a182c45, 0x6764364382bbd, 0x676436405bca, 0xc9febaf8d928f7b4c48,
0x326f2b3617251a6e1c50, 0x1b79db0b90a86b96bc55, 0x1b7959b0b9286b375cc50, 0x10c80037b4c57, 0xaa96412a02d953c58, 0x36f3b6172150d66e1c0a, 0x15779d48d90a86b55b0cc0e, 0x2aef2b20590a86b555cbcd,
0x2aef3a0590a86b55b0cc12, 0x1584632d5401cc50, 0x36f3b6172150d721bcd, 0x36f3b617250d721bcd, 0x757600d55bbc0a, 0x36f3b617250d65bcd, 0x1bf59750b92c877b4c12, 0xdbced85c854eea2dfabc22,
0x2103014273c48, 0x2aa15970f92b5e73c55, 0x54ab2e1f250d270bc5a, 0x15550c941540c2a30bc5b, 0x36f3b6172150c7bc22, 0x36f3b6172150cd4c12, 0xa5405014efcc5a, 0x800755c6aa0e4a14a806c5c,
0x4d90125364002c2cc5d, 0x2d03807a57e901c2cc5e, 0x200bd54cea57e61901422cc5f, 0x2a0e85554fe61901422c585, 0x2bb2b20590a82b3fcc5f, 0x6de76c2e42a182c12, 0x6de76c2e4a182bcd, 0x8a77b080ea083c22]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0x12526c60, 0x6de740b250d22cc5f, 0x6de740b250d26c44, 0x36f2b20592867fcc07, 0x6de5640b2150c6cc0e, 0x6de740b2150c6cc50, 0x6de740b250c6cc50, 0x36fb2e1f250d653c55,
0x171801214c5f, 0x52b2e1f250da14c61, 0xdbcac8164a182c55, 0xdbce8164a182bda, 0x1d2866c44, 0x52b2e1f2901574c61, 0xdbcac8164382c61, 0x49061801c62,
0xdbce8164382c63, 0x10cac8164a1861c64, 0x10cac8164a182c65, 0x2b2bbae7925166c66, 0x32ba33c9286b9b4c67, 0x10ce8164a182c66, 0x10ce8164382c67, 0x12badd4010d26c68,
0x1501bc14d1c69, 0x26fb2eea0b215064a53c6a, 0x2f2b20592861efcc07, 0x852498e63015b0cc6a, 0xa8775faf5531b455b0cc6b, 0x137959d50590a82d9b0cc0e, 0x5e5640b250c35cc07, 0xbcac8164a1861bde,
0xbc8dd4010d6e2c0e, 0xbce8164a182c6b, 0x20000000000000003c2fb2f60d315e3c6c, 0x5d7600d55bbc6d, 0x1d28e4c6e, 0x5e46ea02bd6a0bc6f, 0xbce8164382c70, 0x5465acc8009b4c71,
0xcbd80e195c72, 0x8ba0201177c50002754, 0x32b3e0f250d22cc73, 0x2b3ae19a3d26c71, 0x2b2bf64b52a1861c74, 0x655540b250d26c75, 0x65640b250d26c73, 0x2aa39f2534a3c75,
0x32b36172150ed21c76, 0x32b20590a86d75c2ca, 0x65640b2150c35c2ca, 0x2b3ae1e725721754, 0xcac8164a18612ca, 0x11abaaa059286b55ebde, 0xcac8164a182bde, 0xf806f5cc07,
0x2bb2097f253434c73, 0x13b5dd70f928bb5cc73, 0x40000007576540b250d2ae1c75, 0x2000000276bbae1f250d361c73, 0x7574ec0b250c3b0cc75, 0xce8164a18612ca, 0xce8164a1822ca, 0x2b2aa092ebd65c45,
0x97eb2b2e1e5d2d82c73, 0xce81643822ca, 0xbcac816405bbd, 0x11f2d681c73, 0xbce816405c76, 0x100000012b20ecadc77, 0xce816405bca, 0x2380929b20b681422cc5d,
0x10ea401a2ea57e900e2cc78, 0x8089285b20b681422c204, 0x9575b3a95876ce5a29a2c204, 0x47028675294a95f9ed9bc0ea0c311, 0x405ee57d273939aedf952a0c204, 0x2abb2b2e1ed0d22c311, 0x2bb2b2e7482d0d2a0c204, 0x2bb2b2e7482d0d22c204,
0x7554163d07a92, 0x2f2b2ea16d0d22c204, 0x2f2b2e1ed0d22c204, 0x11526311, 0x765c0a35907c5d, 0xa5640a1b523bc65, 0x2f2b2e1e3d26c78, 0x2f2b321a950562c585,
0x5e5640a3d26585, 0x2f3ae1e3d26c65, 0x10000000000000000555094e750d7d437d0eedc79, 0x200000000000000012aa1286bafa86fa12a9cc79, 0x5e740a3d26c42, 0x8656400dd3cc79, 0x36f2b2e1ed0c6cc7a, 0x1501bed200c7b,
0x2f2b2e1e950c6c204, 0x2f2b2e1ed0c6c204, 0x4000000baaa9083f2c54cc6b, 0x2f2b2e1e3c6c204, 0x6de565c3d2a182c6b, 0x1d2b9aaf54b5d65c7c, 0x6de565c3da1861c7d, 0x1dd9702f0c76b77bc7e,
0xaee9bb9e0aeeaaad6e2c7f, 0x2ba50ef34dbb3c80, 0x8215d599b14275d24bf1c81, 0x201613c2480043b0, 0x410babeaabaa83aee875d6e2c82, 0x2b3aaa1c7a09777c83, 0x6de565d42da182bcd, 0x6de565c3da182bcd,
0xeb81e1da2bc40, 0x86555400d957c7d, 0x2195970f2e96d721c82, 0xeecb8c26bfacaad6a62c83, 0xcaf812ea197bd594bc84, 0x2bb2b2e1eb1562bc67, 0x5e565c3c782204, 0x36f2b321a95904b260c67,
0x6de5640ad0c6cc50, 0xdbcac8152a18a0c67, 0x6de566c2d2a182c12, 0xdbcac8152a182c12, 0x15d959930b54a955d721c67, 0xc92bb2b321ba4a43c7a, 0x84a699e1287c7e, 0xabbcacc86aeea9541777c82,
0x821b7959932c15dd52a82e2bbd, 0xdbcac815a182bbd, 0x57656642169fd5b2d957bcd, 0x6ca4a80c50152c50, 0x10c957566646bba000c55, 0xabbcac81523861bcd, 0xdbcac81523861c55, 0x177d90ef48ad5377c80,
0x574a05de0a553f3c81, 0x8000000000000002d74a05de3dcaa62c81, 0xa9201ed556c82, 0xabbcac8152382bcd, 0xdbcac8152382c80, 0x4a10813fd29a1c81, 0x52fb4a84f0187c83, 0x230bbb21ecaa7e07c84,
0xdbcac814782bbd, 0xbcac814782c7a, 0x6de75c3c7861c80, 0x6de75c3c782c84, 0x1064007d6c85, 0x15599d90d52a9545375cc86, 0x15599d90cb549545552bcc87, 0x1070813394a93ccc88,
0x2a0a4265a9afa949551ccc89, 0xaaccec86dfa99c595cc86, 0x15d9d90d52a949375cbc3, 0x15d2a46abfa94e357cc87, 0xdbce8152e0861bc3, 0xaecec9c65afaa89375cc86, 0x3a54a42ab196357cc87, 0xc8457d715d7d55ee5551ccc89,
0xdbce8152a1861bda, 0xdbce81523861bc3, 0x2a25c650ab8daebdf0bda, 0xdbce8147861bc3, 0x425354d0945597c12, 0xdbce814782bc3, 0x5e75c3c782c55, 0xbce814782bf0,
0x2bb3ae1e950d361c42, 0x432b2e1e950d721c63, 0x57675c3d2a1861c64, 0x1d0162861c66, 0x27f3ae1e3d361c6b, 0x8675c3d23861c63, 0x675c3ce4861754, 0x1908017b4c64,
0x174cceae420ddad731adc80, 0x26e99706476bb4331adc84, 0xca940dbb03c86, 0x2a3cda82a9685c89, 0x3b2b2e1e3d361c89, 0x2a0723801c8a, 0x20000007eb23554be31c34dc8b, 0x124000000000000001332a51fc4db5361c8c,
0x3b3ae1e3d361c42, 0x4000012f2bb2e1efaea182c8d, 0x1000000000000000099528fe3dcdb43b4c8e, 0x7675c3c7861c8d, 0x26f9706476bb4331adc80, 0x40655544b523861c84, 0x2a534004a1a90241cc8e, 0xc800efb36aa995a5f40e694cc8f,
0x972005496d5521a5f5406694cc90, 0xa8a0161aa2e8000c9ff, 0x362afaabbffad976d36d6b9cdad9ff, 0x32b2e1e3d361c89, 0x20000007eb25cf8e31c34dc8f, 0x43a76a60c84ee31d361c8f, 0xbbaee802c361c90, 0x80000009fac84d55ff71eac34dc8b,
0x33ae1e3d361c42, 0x1df064274a8d9b4c6b, 0x92b62fdc71, 0x32b2e7823c32ad9ff, 0x32b2e7823c34d9ff, 0x2ee7eaaab206abde825c84, 0x1d076f801c8b, 0x6565cf0478619ff,
0x6565c3c78619ff, 0x276ba03dc82b639b4c6b, 0x675c3c7861754, 0x2a0023822c42, 0x6565c3ca582c63, 0x6565c3c782bde, 0x9baaa5754b9aa2d6a51c63, 0x1d9fd56da827256a3c6b,
0x675c3c782c7f, 0x1d280066c84, 0x367592816082c89, 0xcac81478619ff, 0xcac814782c67, 0xce8147861754, 0xce8147822ca, 0x800000000000000000006e81404e6bc8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0xbceb87801c7f, 0x7643404e6c8d, 0x179d02801c76, 0x19d02801c8f, 0xcebac03526c91, 0x5542aa154c272b5e73c92, 0x2ab32aaa0d2b5e73c92, 0x52a34094efcc93,
0x26f2aaa0b739dd273c94, 0x5e565c0e05d273b2c, 0x642a3490f3fcc92, 0x5e565c0e1d273b2c, 0x326f2aaa0b69dd273c70, 0x326f2aaa0b6b5273c70, 0x5e565c035273b2c, 0xcccaaa9ab2daa0adfdc70,
0xaaccaaa9ab2c37adfdc70, 0x5e565c03526c70, 0x6432154c234b5e73c78, 0x74ab1a9292c85c92, 0x2aaab332a50b3dd273c94, 0x5e75c035273c94, 0x5e75c03526c65, 0x26f2aaa5805f9d70c95,
0x12bd845256a083c96, 0x5e75c071cf3c95, 0x55e565c034f3c97, 0x326f2b23cdb48253c98, 0x75e4607bd6a0bc99, 0x5e565c034f3b2c, 0x5e75c034f3c94, 0xcccaaa9600c3230c98,
0x5e565c07505a30cc98, 0xbceb80e382c95, 0x1f7512ad3f4b4175f1c98, 0x10b540ff1c9a, 0x8015419b9d125d4c9b, 0xf956a69c9b0a941e5d4c9c, 0x10d5955f5b59b2dd9cc952a1d50acee275, 0x55e565c03744275,
0xabcacb80682275, 0x86564dd007c97, 0x5e565c1e782c9b, 0xbcacb80682204, 0x3a55faa81292cdb2c, 0xbceb80682c55, 0x159078082c94, 0xce800d26c9b,
0xce9a0382c9c, 0x19d00182c79, 0x5e5640d31a6c9d, 0x6665554a091e6c9e, 0x5e565c071e6c9d, 0x95492a877166c9e, 0x6dd55640b7166c9f, 0x5dd5565c6071a6ca0,
0xbabcacb800a6275, 0x6de56404b71667f0, 0xdbcacb800a6275, 0x67dd45ca5e7433eb17f0, 0x1b970d1f433eb1ca0, 0xbcacb800a6c70, 0xce94a097f281ca0, 0x2ab3276f60d5166ca1,
0x1d281a6a02ca2, 0x5e75c071e6ca1, 0xa9546a877166ca3, 0x80000001aab332a095319555e73c78, 0x55664edc057166c78, 0xa5a2a8a3716521ca4, 0x5e75c0b166c78, 0xbceb800a6c65,
0x86565c0751b21ca1, 0xbcacb80ea0a1ca1, 0xbcacb80ea03ca5, 0xbaaacb80e05ca6, 0xbcacb80e05c95, 0xabbaaacb80960a1c95, 0xabbaaacb8160a1c95, 0x964a0f7907c9d,
0xdbaaacb8160a1c95, 0x65556400d957ca7, 0xbaaacb8160a1ca8, 0xcccaaa9401321ca9, 0x1599555775503b8d957c6a, 0xbcacb8160a1b58, 0xbaaacb81603c6a, 0x2b3aaa503b8a9777ca1,
0xbcacb81603ca1, 0x2eeb32e316d5165ca5, 0x21959770d24d957c7d, 0xdbaaacb801e1275, 0xbaaacb801e1275, 0xbcacb801e1c7d, 0x17555970000c6a, 0x1795970000c95,
0x19d5085412a6181ca5, 0x14806e93c2e1ca6, 0x5556542151ef30d321ca7, 0x1b04c05e03caa, 0xca9baae84011b21ca5, 0xca9baae84011a5ca7, 0x1b7b757f1eb530d25cab, 0x54332a10907f37d3cac,
0x4000035248775295655aa1cad, 0xdbceb8160a1cab, 0x656665764120321cac, 0x200000000068000049425037529437e6e1cae, 0x93a1a9295c613caf, 0xbceb8160a1b58, 0xce94a0976b81cab, 0xc8652080d9d47cac,
0x4000000005555999528255f655bb1cac, 0x800000000b2a6f32a1504a92552cabcab, 0xbceb81603b58, 0x65de7420f1f21c78, 0x179d70000c55, 0x1955559002602c78, 0xa85724348a3ca7, 0x195555900203c78,
0xecacb81603c78, 0x3eaaa0c92d98f3d4cab, 0x1b5555900203cab, 0xcacb81603ca1, 0x401aa0a7d5cd53aa2a65b2db34a24, 0x32aaf6e292f30da62a24, 0x1d03292876081cab, 0x15555d00a300cac,
0xeaaeb81603a24, 0xeceb81603cb0, 0xceb81603b58, 0xcc80f8d2035f1cb0, 0xa8d50a801a5cb1, 0x19d95970000cb0, 0x54148632d9eee4a62cb2, 0x1d95970000c78,
0x42174f46950f594cb2, 0x13f4af37d2d7aa8add4cb3, 0x255559700003b6, 0x15559700002cb, 0x1959700002cf, 0x401a16555d5df4d75574aa9faa6233e, 0xcaababb8abf6a86d37733e, 0xdd832a500033b6,
0xade4a9b912b2ab2db0afeaaa87e9543c0, 0x7555ddc0d07733e, 0x19500b2a03e23c0, 0xeaabbb81a0233e, 0xaaeb81e013b6, 0xea8109bc3a07b13da, 0x1d55d7000033e, 0x155d700002cb,
0x19d700003da, 0xbbaaac80166582, 0x25590aa0260263d, 0x955564d051b21a24, 0xdaeac8640e42142e60b58, 0x55dd6664f92b985ca1bf37d3bb7, 0x1b0c05e03c70, 0x5dd554dcd5960a1c9f,
0xbbaaa9b9a0a0a1c9f, 0xbbaaaaa8011ee1ca1, 0xbbaaac9a0a0a1c9f, 0x1b4d808061ca1, 0x1775559000a1cac, 0x17755590003582, 0xbaaaaa800557cb0, 0xbaaac9a0a0a1a24,
0xbaaac9a0121275, 0x955e4802a24, 0x1755590003582, 0x5d574d01f61c6a, 0x6d75574216ba0ae1c9f, 0x201740540395002ca8, 0x2ab2aba154ac399f21cb0, 0x55655742a95943032133e,
0x6d6555dc2a9580f2133e, 0xceacecaaa9434b8a0ecbcc9f, 0x5d574d581e133e, 0xbaae9a0121c9f, 0x1755d000a1ca5, 0x1755d0003cb0, 0x3a54ddaaa983530c14dcb3, 0xe94beeaaafa686ad4dcb3,
0x7454aaca815d05cb4, 0x5e74d01f61c65, 0x6d76564216ba504e60c6a, 0x6de564d5812e1c6a, 0x5e564d5812e1c9b, 0x6de564d581e1ca9, 0x3bb20949495b73cb5, 0x1759d9296491b94295b6cb6,
0xeec801ce53cb7, 0x5e564d581e1275, 0x6d54ffdcdc7555559d93d6e1cb6, 0x8000000000000000eaa7e5952e76ed5f4ab61795cb8, 0x40000000000020000755165475555990ac3612eccb9, 0xdaa9f94dc755555995952d6e11cba, 0x10000000000000001d54fcb2a1aaaaaccea8eb6175ccba, 0x20000000000000003aa9fecca8733a551956c2e1cba,
0x1b57f29bb7e66656527fb375ccbb, 0x20000000000000003dcbbf9bb564d566656527bf375c621, 0x2fb0cacaa84c50810858160c, 0x20000000000000000000000d1aa2c2c7818191e, 0x41242aabaaf66286c70c818191e, 0x1d34012656407500491f, 0x17deaaaaeaaac982a1b4ac9aec818160c, 0x400000000000000000000000356f21555d555930854369595818178a,
0x20000000000000003dcb9abc8a39d494eafe6e1920, 0x1275555755564c2150da564d7640cd4660c, 0x20000000000000003dcb9abc8a39d494f7e6e178a, 0x36f3a6ac4817d3920, 0x10000000000000003eccaa9faee3095493921, 0x80000000000000097553f35fd4faaaacee8d4a7217d3260c, 0x554fcd5e752395949cb617d360c, 0x36f3a6ac097d3920,
0xebce85a006e1921, 0x5e74d5812e1921, 0x5543b32aa7eeecb966c60b922, 0x36f3a6ac0f953920, 0x8ca15055b5d215922, 0x8000000000028f7531dec95930, 0x200000000016ea6e59951e990d21596c, 0x36f3a92ad80c9b4976]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x2f3a6ac0f95920, 0xeba4abf5b6976, 0x525254b1e5576977, 0x5e74d581e1275, 0x175372ce85b4c9f521533e, 0x4b2296407525978, 0xbe976643b8dcabaa55b7399b, 0xbce9a012199e,
0x179d000a199f, 0xa8150c92355239ad, 0x5e7525500d539f6, 0x5e74d00af4b4f, 0x5e74d580759f6, 0x55a507ae31a6ca2c6a, 0x5e74d580b3c97, 0xbce9ab000c9b,
0xbceb420015c9f, 0xbce9a0015978, 0xbce9a0053c9f, 0xa8105790696dca5, 0xa9f974ba50be9caa552cabca9, 0xbce9a005978, 0xe95214803f399e, 0x1f175c303b4f,
0x179d0003c9f, 0x19d0003ca9, 0x1991daae943abb65215caf, 0x1014000039550a9642ca02cb6, 0x2aa6f25d54f95df4b57f37953caf, 0x554de4baa9f2b8cb57f37953caf, 0x2b66f2500cb4ccefcb6, 0x153792ea954371aa537953caf,
0xac9d5646b550bcb8, 0x80000000000000000000055d1dcac8ebba30accdfeaaccbcbb, 0x80000000000000003caacace841c21424cbc, 0x8d250aaa8406bb2a00cbd, 0x2aa6f25d2e75df439bf375550bcb8, 0x2aa6f25d2e75df4bbf375550bcb8, 0x155021b6581cbc, 0x554de4ba5ceb8cb39f37953cb8,
0xaa9bc9752bd71a937953caf, 0xa9bc9752bd71a937953921, 0x15537994aa855451a6755953caf, 0xa9bc9752bd71a99953921, 0xaa841948a33941773cb8, 0x1596aa82cf3a93d73cbd, 0x540c949532f81b73cbe, 0xa9bc9752bd71a99d3921,
0x200000000000000000000142b25074877d215cbd, 0x80000000000000000000050aceae8359719d42afe53cbf, 0x1008000000001a00e000b2bab3a10e55213554252cc0, 0x80000000000000000000000000000000c00295557437570b216f3a4cc1, 0x57565dd5dc3995948e426aa17d3cc2, 0xbbc9752bd71a99d3921, 0x6541f8081cc2, 0x17792ea5631a99d3921,
0x17792ea561e99d3921, 0x2aa1b3b43496e1bd3cc3, 0x15779052bd496e1bd3cc3, 0x2b320955546329ba195920, 0xc8c6a0e37d381cc4, 0x646350531b86a4edcc4, 0x55665aa55555f19495d0eedcc4, 0x2aa6f20a57a06e1bd3cc4,
0x2aef20a57a06e1bd3c65, 0x2ef25d4ac3c1d3921, 0x554de412ca8a9285562c65, 0x2aa6f20ceaaa8ab0de2c65, 0x326f329948c5b0522bcc5, 0x15537994ceaaa8c3de2c65, 0x2ef25d4af40cd3cc5, 0x2ef25d4ac3cd3921,
0x5de4a2af405653cc6, 0x17929da497595419d3cc7, 0x8b20516475bcc8, 0x4600253cc9, 0x27e5318647e10965aa0bcca, 0x2eef2fb86097f3ccb, 0x5de4ba9580e53cc7, 0x2ef25d4af40f3cc6,
0x54de4a1a9505673ccb, 0x5de4ba9580b3921, 0x1792d85000ccc, 0x193fb78afae9085b4ccd, 0x1553fbbd07a90bb4cce, 0x56425507ae6852a0bccf, 0x2a6f251fa9039b499f, 0x5de4a2af4172199f,
0x1d3fd54f2f9ae2cd0, 0x326acc890525cd1, 0x55de4a2af40d25cd2, 0x5de4a2af40d25cc5, 0x5de4a2af4165cc5, 0xa8593a6c24a51cd2, 0x2a6f25d492099b4cd3, 0xbbc945580f21cd4,
0x1379298723f076555aa0bcd5, 0x542c85d36095f71cd6, 0xaeb752e1b8e6afbebcd7, 0xbbc945580e5cd5, 0xa9bc9455e802920, 0x255156565439fae6c9e, 0xbbc9455e802cc6, 0xba80d59483cd7,
0x177928ab000921, 0x1d95154aa2e7ca6cfcd8, 0xceaaaeac8f49c31ecfcd9, 0x5cde4ba1950c1a4cb6, 0xbc9455e802cb6, 0x17928ab000cbd, 0x6423f92aa8379681cda, 0xbdbd8c040c615cdb,
0x800016aa6e6e37957aaaccbb8d5f3795cdc, 0x1000000000000000aaa6f23f52a860b37d38ae, 0x2aa6f20a57a0b9d38ae, 0x1000000000000000bb212a8f71b9437e6e18af, 0x12542c23838b0, 0x159379b75590afa84a0e6e18af, 0x92a17aa068b1, 0xacccdbaaa57a0b37d38af,
0x10000032a064a6fcf810fcc55, 0x150aaa45fd71a957ccae, 0x2a6f20a57a0b9d38af, 0x554de414af417218ae, 0x80000954a4d7d751afa8642a3c55, 0x54de414af417218ae, 0xb8e1741658af, 0x5de44af417218ae,
0x55de490af416599f, 0x8000000034000001acac84aa1f206c55, 0x1d91baaa57a06950aebc55, 0x5de44af41653c55, 0x8000055537994bfaaa80297d4c65, 0x46106aaaaaa4bbbc1954c97, 0x2aef2d6af4165c97, 0x10c8037b04cae,
0x10aa899b000caf, 0x2196a43bad485cc7, 0x1bdd2ada5234b4074eccd, 0xa5540b3fcd0, 0x15281a53cd0, 0x2a100215cd0, 0x152801a53cd0, 0x151aa0025cd0,
0x2020207cd0, 0x1d0ba021cd0, 0x1680ad011cda, 0x20802080fcda, 0x148129013cda, 0x151aa025cda, 0x2082080fcda, 0x1501aa025cda,
0xe94d2fcda, 0x1d00ba021cda, 0xb546afcda, 0x168ad011cda, 0xe940d2fcda, 0xb5406afcda, 0xa6404cfcda, 0x21482493cda,
0x1529a53cda, 0x14929013cda, 0xa644cfcda, 0x149290013cda, 0xec80995cda, 0x12c80991cdc, 0xec8995cdc, 0xec800995cdc,
0x2a1000215cdc, 0x2a10215cdc, 0x12c8991cdd, 0x129a5015cdd, 0x129a50015cdd, 0xe9400d2fcdd, 0x20820800fcdd, 0xa64004cfcdd,
0xb54006afcdd, 0x168ad0011cdd, 0xd82c2ccdd, 0x12c800991cde, 0x2168014d1cde, 0x216814d1cde, 0x420420047cde, 0x214802493cde,
0x420042047cde, 0x1d0ba0021cde, 0x42042047cde, 0x21694d1cdf, 0x214a493cdf, 0x203c93cdf, 0x84129060800fcdf, 0xe8008061ce0,
0x2fa12aabc20e674074ece0, 0x404c8561529ca06ce1, 0xac006acbcba00ce2, 0x6c3a09564aaa715424506ce3, 0x800000000000005eab52d2932d56abce4, 0x4059559956a956eea32d6e31ce5, 0x23553274caaedcefbbaeceb412ae89b, 0x291aaa953a7576f5f6c066eac1,
0x55de40caf4192589b, 0x55de44af4192589b, 0x55de44af416589b, 0x22c00006a52072e491ac1, 0x5de44af4165adb, 0x554fdf4b0d202a4afa, 0x2000000000050cdf937a92e521c55, 0x554de414af520a4afa,
0x554de44af520a4afa, 0x554dcdc4af40dc6c65, 0x554dcdc4af5206c55, 0x554de44af5206afa, 0x49505ad4a4afc97, 0x54de44af5206cc3, 0x555ed574d530a026ca3, 0x9545595950e026c9e,
0xab642a625321821cc5, 0x5de44af5206ca3, 0x108109d64821ce5, 0x555674170c14dce6, 0x154a552d12bb24afce7, 0xaa9b9b895e8181c55, 0x554de44af40dc6c65, 0xaa9bc895e8181c55]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0xaa9bc9215e80299f, 0xac80090a8c9504c65, 0xaa9bc890de802cc4, 0x742594b4157583ce7, 0x865ba90c53dce8, 0x432f3b43466ce9, 0x855554a2982af2adcea, 0xabbccb432dd2a87694dceb,
0xaa9bc895e80299f, 0xac86dd5ab595b87290afafa, 0x152f80afcc4, 0xe943754dedefc32555d4d6a393fccec, 0x540befaa1550c86aab255528d4cced, 0xea9bccdbaeac3a571d26ced, 0x1bb0ab6675c5004a02cee, 0x764eb99d00d565259504cef,
0x2aa7732d2cbbad20555552595045e7, 0x2ea6f2156d65435705265e7, 0xa9bc895e8025e7, 0xbbc895e8025e9, 0x64de44af40d321920, 0x1d0a76a04e303921, 0xc9bc895e8182199f, 0x1503e80229bc,
0x4de44af40d25920, 0x4ee56dd45ca65db3eb17f0, 0x2395d0a8b96e9326afa, 0x9bc895e81815e7, 0x100000000034000001c55480017f0, 0x5e44af40d25920, 0x3f659d072990c33d99f, 0x16bcf973a3c942adc55,
0xfbc895e818199f, 0x6ed5564bbab94fb4f61c9e, 0xbc895e81815e7, 0xbc895e8025e9, 0x40476920, 0x170824052599f, 0xbc8c7240525c9e, 0xbc89587815e7,
0xbc9a83580f21ca3, 0xac976b000cb6, 0xba85674a55180565cc3, 0x12800002a95427184f25721ced, 0xbcb83580f21cee, 0x29578000cef, 0x16b461002e2cf0, 0xbcb83580e5cf1,
0x4321667495285cf2, 0x2a0b0d801cf3, 0x2aa1242fb3d895576cd6, 0xdbc987580eaa1cf4, 0xdbc987580f21cf4, 0x432156a8b2566e1cf5, 0xb664e5992cffac33accf6, 0xbc987580f218ae,
0x219f4af087590648250ca3, 0x3e01841aa407d0cd4, 0x11e941784b04a165594cf7, 0x448f0857abaa5393a555590ca3, 0x450e84a01ed6cf7, 0x42dcccc8caa29c9df791dca3, 0x42dcb9cc8ea29c9df791dca3, 0xbc987580e5adb,
0x16852941253ca3, 0x86401ebb4cf8, 0xc9bc895380f21cf9, 0xdbc895380f21cf4, 0xbc895380f21275, 0x291435422ecacd8cf66008ae, 0x20000000016191415ada5431ac83dd02cee, 0x2000000000b956aa4b790aa8deb26b32d98e431a9ecf9,
0x10557f1d800001b35, 0x17b51dea8407901a54eaae, 0x655ed477aa101e4002b35, 0x1343046a481c5002cfa, 0x432a08b5b5d950e6d64e540772ae5eb, 0x4000000001722a4b75d955b97acff9bcc72d74e3bb, 0x52078ca54ceb3bb, 0x5e4e1acf80e1b05eb,
0x361d04ab29532cb542450660b, 0x80000000006a7754cbee4e5d57d746b2f2d98e42a9bb60b, 0x1501aa0b0e89b, 0x5290a940933858ae, 0x5e44acf80e55eb, 0x15599550ae799496d6a0b60b, 0xbc895380e5275, 0x15f5791edd27256e260b,
0xbc89580e560b, 0x326f2aa0565a3d269a0, 0x1002400000000000005a544b45056e39f6, 0x13795502a70009a0, 0x13795502b0009a0, 0x1795502b000a93, 0x29282c6e00aae, 0x4000000955756f276ae3d3b526b35,
0x400000d5b75553675523d26585, 0x17950ab000585, 0x5a002aa947504b35, 0x25d2bc215a554b65555900c78, 0xe937e615fbb5954db537e3bc99, 0x290c01d21c9b, 0x3a4df9bda86a7fb6a523bc99, 0x17912b0005e7,
0x65aa796a80045e9, 0x4000016aa9f7579757955bdd92c99746aceec99, 0xef810cbc1006c9e, 0x800003d47755397553955bdd9699746accae28d, 0x4f342007494a06c99, 0x100000b55d554ad84155bd7f93b93d9505d42ad, 0x100000f5d556d84155bd7f93b93d9505d902ad, 0x800005acacaa9554e9d5d559c8c782651,
0x2aa6f2ab65cf8a06e228d, 0x2aa6f2ab65cf8a065998, 0x1d27c2185c99, 0x554de556cb38a065ce3, 0x26e6f2a26d672565cf1, 0xc9bcaa8538a065cf1, 0x207af5654aaa354ea8004c21, 0x4000039400592801cf9,
0x400003f5555b7aa9955b3b7fbb93d9505d902ad, 0x400002d656554b21354eaed94e47a0c4ecfa, 0x9abea9c8cedde5a65d0ee22ad, 0x9abea9c8cedde5a7d0ee2cfb, 0x1d555d9555708aa00e84cecfb, 0x400002c2928da1bd2c94c506cfc, 0x36f2ab65cf84a06aa1988, 0x2aef2ab65cf84a0652ad,
0x2aef2ab65cf8a0652ad, 0x55de556cb38a0652ad, 0x964af796801988, 0x6de556cb38a0652ad, 0xdbcaa8538a065c7d, 0x800002e53ef72eaf2ab7aef2d30492aceeccd, 0x14fbc9cbaa9ccdbbbbcb4f4add2aceeccd, 0x100000b5559554f8415f3b7fb1fe812eee157,
0x2195400072aeb55, 0x2aa385d65e556cd5dfce467bb2dd2acee157, 0x6477b7555f550ace543bb2dd2acee157, 0x2aa6f2ab65cf810ee2157, 0x2aa6f2ab65cf80ee2157, 0xeeab52519ed6d55e204, 0xaccaab432159d2c9b56528d, 0xaccaab426f33a0c9b56aa1651,
0x5454aabc1006ccd, 0x80000000000800005ea9af084399d90b56ee8a7, 0x96b32aa69bccbbd9edab553e8a6, 0xa5401ef5c8a7, 0xaaccaa9ef3e3db56aa18a6, 0x754160adce61bce0, 0x1599556985c92c9b572128d, 0xaaccaa9ef3e3db572128d,
0x642aa16674953068a6, 0x2aa6f2ab65cf80e5157, 0x326f2ab65cf80e5157, 0x80000000000000f59d56a5de915ae2998, 0xaceab52e794db565ce0, 0x15599556a5d5691d65998, 0x10aaaa84001d7ce0, 0x64de556cb380e5ce3,
0x800001a6ab8e57f54de6767764c6aad752e35e, 0x20000069aae395f3b7796a6dab752e35e, 0x36f2ab65cf810ee235e, 0x13b555f184dc6db56aa1c95, 0xbbda4cf1, 0x3aaa1284dc6c9b566e60cfb, 0x100000b536b95f5521bd2c94c506cf9, 0x803000163bab84c3677b26394ab93e720cf9,
0x5d5e5542cf810e6e60cf4, 0x36f2ab65cf810e535e, 0x36f2ab65cf80e5157, 0x2eaf2ab605e09d7c7f, 0x6de556cb380e52ad, 0xaaccaae86f3e3db56528d, 0x139183796801c95, 0x100000000000001fbaad0cb7de55b2d575bce3,
0x200000000000002d775742196ffa9c8e5aa6a0ce3, 0x15d5555d084de4a0db56a3204, 0x6de5542cf810e5204, 0x575a1082f86576028d, 0x6de5542cf80e5157, 0xaaccaab775de91d65204, 0x55de55429c07d735e, 0x6de55429c07d7ce3,
0xabbcaa85380e5204, 0xdbcaa85380e5157, 0x9bca95438a4822ad, 0x15916776d69f38335e, 0xbcaa85380e52ad, 0x2aef2aad0cb41d4a6c7d, 0x55de555e7386829f6, 0xabbcaa8538682204,
0xdbcaa8538682157, 0x1550480821204, 0x179550a7000157, 0x80000000000000ae35d2e852f25659f6, 0x26af2aa2de09d7c7d, 0xbbcaa8580e5c7d, 0xbcaa8580e5857, 0x179550b000157,
0x2a6ad0b9c525659f6, 0xe9a196ffadae4aa0bc7f, 0xaeb42196ffa9c8e5aa6a0ce3, 0x2bb25084dda09cb5760c7f, 0x80000000000000000000000d0cb75218a08fd, 0x100000000000000000000005d97f0985c6db57608fe, 0x115a4c7f, 0x200000000000000485dd99d15c3b2f7ce3,
0x14a86002b5cce4, 0x8000000020000000000200002acca9f84edde42db565ce3, 0x575a13394930daa6a0ceb, 0x80000ab32a605e7c3565ce3, 0x8000352a29deaa43968a0cf4, 0xb869280c1d02cf9, 0xc8a1590c2006cfc, 0x2000016b2b2aad09a957576ca72bfa0c4ecfa,
0x2f2a267c0b57608fe, 0xbc00000000000000000c82cf4, 0x2f2a267c0b5658fe, 0x2f2a267c35655eb, 0x2a6a6b9c5256647b2, 0x2e1a7cd77096e00988, 0x2bad0f3dada61bce3, 0x20003ba7eb325acc8297e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x1b021d6c80003cfa, 0x2397b779707e4e3db64661bccc, 0x5e54339c0b565988, 0x216149c2908004ccc, 0x175537950b92f351db5664bcd, 0x5de5449c0b5658fe, 0x5e5449c0b5658fe, 0x54db6133b4053556bcd,
0xf83f7d06cd5, 0x2e1a7cd770816e0cfb, 0x15d1d84cee794986d53556bcd, 0xb9b3a584004ceceb, 0x2121486c29003cfd, 0x2a5d4aa80003cfe, 0x5ecbd2c212c207ceceb, 0x16815414aa84ee876d4a28a10cff,
0x5de54339c91565988, 0x5e54339c91565988, 0x2aa1755a17f3265a09f6, 0xa9ae5d4760a47, 0x157ad675dee51647609f6, 0x5e5449c915659f6, 0x5e5449c3565275, 0x52b6d08ec3772c82e02ad,
0x1d27c24827b2, 0x1d342d6eb65b608fe, 0x32a607d6c91565a83, 0x800354a96c2282a0a, 0x405d6e12abbf9dab66415e0bcd, 0x5e54334915652ad, 0x8000006fa9abe6e5e7b7827b2, 0x15d35472e92a9b965b60988,
0x5e543c91565988, 0x2ea6b5dee1829f6, 0x400000000000000d75a10940be6476028d, 0x5764a1d531aee96dab931cb28d, 0x200000000000000fa684b24d966465a0a, 0x9e54de76eb6a94db566428d, 0x2f2a1bfc356528d, 0x20025d65eb,
0x9fd572aa555994db64661ba0a, 0x5e54334356528d, 0x5e543c356a32ad, 0x1757fb4570c32f7b2, 0x2ba378e5d29b0e64a0a, 0x5e543c3565275, 0x17535a794d2f28d, 0x8dd0279f2812ad,
0xbca8780e57b2, 0x1d243c26988, 0x2ea6b5c1ee3a0a, 0x2a6a6b40b52e3a83, 0x8f535685a5bad6a4bcd, 0xbca878682a83, 0x17950f000585, 0xa4a1d25e482bcd,
0x564259dd15205ce3, 0x17990b000ceb, 0x2baa0caec986a2d6a3cfb, 0x2ab2aa599d72ce482cfb, 0x2f203000cfb, 0x642a05aa1d929b4d00, 0x295532caaaba7b0754d01, 0x36f2aaf192725e3d01,
0x400000000000000000000006b42b564e482d02, 0x10c8e50aa282d03, 0x8000002dbaa4a90d6e12d04, 0xaeccb55eec676725e3cd6, 0x20000000000000000000000029cbcaa81e482ce0, 0x6de554092725e3cd6, 0xdbcaa8124e482ca3, 0x32aad3f5929806e2cd6,
0x1d5685aa07f74ed01, 0x21965aa364a682d04, 0xcaa9564216d06d05, 0x5454aa83c106d06, 0x1b9397551854b3b32b2a482d07, 0x216a803b1d08, 0x6554aa9b492d06d09, 0x64de5547b1e482d0a,
0x6de5547b1e482d0a, 0xd84d7aaa65e8bf534ed0b, 0xbac92b2d69da53b60d0c, 0xaf860126f2abbaaae148426806d0d, 0x10003b75f55308432599d52541592d0d, 0xdbcaa811e482978, 0xea82ceb00cd6, 0x1000000000000000000193f5505edba91d268bd,
0x64de5547b247828bd, 0x6de5547b247828bd, 0x169e78018c1, 0x3332aa4cb7523829a0, 0xdbcaa81247829a0, 0x1b7955020382a93, 0x212ca80d1ca3, 0x57655479b2864822d0b,
0xaceab43f6aba097d4d0c, 0xdbcaa8e124822ce0, 0xea802ceb0d0a, 0x755a139380ae2d0b, 0xdbcaa81e4822ce0, 0x642aa6b543b01b4d0c, 0x432aa092ba7b13219ff, 0xdbcaa81e482978,
0x755a1378a3822d0c, 0x84005e95f290000d0d, 0x5320200a65e90000d0e, 0x1779480817532794cddbfbca803cd0f, 0xaaacab4eee5ceb6eae766fa0356eccd0f, 0x4005a65f2190000d10, 0x1b0a965e908004d11, 0x40265554b33b7f61f339812d6d12,
0x2132aa99553a42134020eccd13, 0x816ac812a2c80003d14, 0x3a6b3bb9793d5b7573b37d3d04556ecc139, 0xdbcaa8e304782139, 0xdbcaa890478213e, 0x1047143f8fe, 0x3332aa6a6451d4f21d0f, 0x6de5547063d65139,
0x14c8e31828bd, 0x1000006dbeab75aaba91d6a70d0f, 0x6de554120bd6a3651, 0x216ad2008a6, 0x6de554120bd65998, 0x6de554123d6a3651, 0x6de554123d65139, 0xdbcaa8224782651,
0xdbcaa824782651, 0x66655490a401551cc998, 0x1b7955003829a0, 0xbcaa81e482a93, 0x3aa0d496415ccbbd, 0x5e5544823d6513e, 0x332aa1d0a54095ccc95, 0x2f2aa69a3d65d0c,
0x11432fd0f, 0x5e554123d65139, 0xbcaa82478213e, 0x19550a89bdf505a5651, 0x179550038213e, 0x64e4176955e81651, 0x15d1eda906455d5d0c, 0x64df55a04351d2e50d12,
0x6df55a04351d2e50d01, 0x642ad08b7a72e81d13, 0xc85552196deeba754ae2d14, 0x10cab7dd67c97154aa62d15, 0xcccaaa52dbdd7152e50d14, 0x190aaa422deeba75562d13, 0xc9b9baa81e06e50d15, 0xc9bcaa81e06e50d12,
0xdbcaa81e06e50d01, 0x64de5540f51eb0d12, 0x85555643e3dfd9e75321d0c, 0x6de5540f51eb0d0c, 0xccaa800199b0d13, 0x13405e03d14, 0x665552033d3230d15, 0xdbcaa81e06b0d01,
0x26e2a74a1aaf54aa62d16, 0x139b53409fe5754aa3d17, 0x5e5540f51eb0d16, 0x26faa5121ba754ae2d17, 0xbcaa81e06b0d13, 0x64e7c36d2a381651, 0x64de5540f51e5d12, 0x6de5540f51e5d0c,
0x5e5540f51e5d17, 0x4000000000b08216c612a85d18, 0xaaccaaa42da5d3a96fd18, 0x40000b3f5040dbeeaa946fd19, 0xaa9bcaa81e065c7d, 0x9cbe8037152a3d12, 0xdbcaa81e065c7d, 0xbcaa81e065d01,
0x5543434e6d13, 0x10000000db3a9af525d18, 0x9bcaaa540e090d19, 0x9bcaab40e090d16, 0x4de55520b05fd19, 0x9bcaab40e04d16, 0x2eba7492dd06d19, 0x1b795500604d1a,
0x1795500604d16, 0x33aa9516b5154aa0bd1b, 0x2ab32aa91eb5152a70998, 0x5566555216d6a281998, 0x332aa191eb5152a70c95, 0x179550005998, 0x5409d2eeca85c95, 0xaaccc9448e282d13,
0x6de640f51e5651, 0x552670b6b31d25d15, 0xdbcc8031e5d13, 0x5e640f51565651, 0xbcc8031565c6f, 0x5e4cee02d1d25d19, 0xbcc8031e5d1a, 0xe84a00b55aa0bd1c,
0x8000000000000003532d0a42d942ccd1d, 0x1550b4613a6ef665a1cd1e, 0x1000000000000007b43550c95367d392b5ccd1d, 0x2ab326e5483a770d6a3d1d, 0x2ab326e5483a770d65d1d, 0x2ab326e513a770d65d1d, 0x1d9689b7a9555a5d1e, 0x1b0242cd1f,
0x12a854a553acd20, 0x19d9928929542aaad553ed21, 0x5e640f2565651, 0x1309fa485c0e, 0x14986a928403cc39, 0x2a537594b54b457cd1d, 0x2aa1374a8ecbaae3681cd1e, 0x5540af9ea9685d21,
0xaa84dd277eabfab4157cd1d, 0x15509ba4f65d571b42cbcc58, 0x15509ba4efd57f56821cc58, 0x205d2a8e0850d1d, 0xdbcc801d65a6e, 0x5e64123d65bf8, 0xbcc801d6513e, 0xa4b3a93cca6e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x2aa137485b4bb6521cc22, 0x55426e90b6971521cc22, 0x252fb95429bb1c58, 0x2ab326e550b6971525c22, 0x56421550b6971522bc6f, 0x119d547ba94b32953ccc96, 0x2a137289397550956477230d13, 0xbcc81e065c22,
0x7f4255921ad6c6f, 0x80000000000000af07002aee9154d1c96, 0x400000000000000eccb2a94de155d6af7bf796c96, 0x2ab326e550b6b51522bc96, 0x2ab326e550b6b51525c96, 0x6564255f02b51aa0bd13, 0x179900025c96, 0x1509b98c14e026d13,
0x6c126d1e, 0x17990002bc5b, 0x17990005ccb, 0x80000000000000000000357564103a5351565c61, 0x12800000000000000000003556564103a751e5d13, 0x1000004a95540a64c170dd6a0d22, 0x1000000557554c5974ee0982a0d22, 0x2a6f2a0d38e6b77bd22,
0x100000000000000000000001aab2b22cfa7704d6a0bd23, 0x54de541a71cd62ba93, 0xac810740525d13, 0x54de541a71da5a93, 0xbbca9c704e06a3d00, 0x80000000000000000000357564103a751e5c61, 0x1536ac367d0aaeb7594d24, 0xbbca9c1ce06e2d00,
0x5742c876097ed22, 0x20000000000000000000000352a76749d64e482d02, 0x5de5458671daa3c61, 0xbbca9c1ce065c7d, 0x4000000000000356410820e96d65d02, 0x4761ca5f2565d24, 0x33ea6a17a352565d24, 0x3b2d14a4a9555a5d25,
0xbca834e065a93, 0x5de5a2820955d65bf8, 0x475a820f1565c61, 0xbc8027256a3bf8, 0xbc80272565bf0, 0x179004e065bf8, 0x2b6ea09394ba95417d4c76, 0x5cab3a1e92541d2cd3,
0xbc8072565c98, 0x642eb50e946151d25cd3, 0x2ef036e772c8e0d24, 0x54c77610e98c610373fd25, 0x5de54e0d5712e2bf1, 0x5de54e0d51ee2bf1, 0x5de54e0d51e5bf1, 0x5e54e0d51e5bf1,
0xbca80351e5bf1, 0x10bad7c25860c7d, 0x1795006065c7d, 0xbc80751e5d00, 0x12927fa28dcb32953ccd01, 0x25530c3a53eb8a953ccc39, 0x17900e065c39, 0x8206ecfd0c,
0x17900e06d17, 0x80000000000006ac8210471565d02, 0x2f2a0d1ffa5d19, 0x5e541a3d65139, 0x54136b1d65c7a, 0x8000000000000090a64715c7d19, 0xbc803d65d1a, 0x10ac80740525d24,
0x200000054550372331d2ea10d25, 0xadac2dacdd32973fd26, 0x15a9c2dacd7aa54afd27, 0x12ba9c2dfe986aa54acbd27, 0x80001fdd4ea37dacd5ea9751fd27, 0xbca8071ee2d25, 0x1b1b86c6fb59a9e543360d26, 0xbca8070da5bf1,
0x1795000a57b2, 0x640e92525bf1, 0x17900125d16, 0x10000000000000000f0416abd24, 0x200000000000002caaa67824bd84152add25, 0x100000000000000002acae3bd27, 0x17900782d25, 0x2f20001d28,
0xca8071565d29, 0xec98ea634801d2a, 0x865542c52565d2b, 0x86543c52565d2c, 0x85540bf905d2d, 0x6543c52565d2e, 0x214a816c2d2f, 0x52a04e8ae7976d30,
0x865542c3565857, 0x86543c3565d31, 0x6543c3565275, 0x84dd540f2565d32, 0x865540f256e2ce0, 0x865540f25659ff, 0x3baeab09ab974e482a0d32, 0x10ca803256e2ce0,
0x14a816ab601d32, 0x8eca16a807d33, 0x10ca8032565d23, 0xca8032565c45, 0x190803f26421d0b, 0x400014000000c3aad5f93ea55aeeaa17cc88, 0x10caa801dca5c88, 0x10caa801d65857,
0x10ca802d65857, 0xea8271aad5d4b3aa151ec9a0, 0x66555fe575aa2a96564aaa19a0, 0x57dca6ddc85c88, 0x3aa0a921ee1f6d31, 0xca802d65857, 0x43326bc525659a0, 0x774ddbeebf3a8ab796d29,
0x20426565b2bba00005748, 0x4001802acaaaab4690aa8ddc2a5709a77594358, 0x1786d6dfd466af3e370852a7752e9e6, 0x365e8be948004d31, 0x3ad0584f5992801d34, 0x1252a0f866423d5992801d35, 0x52a0f866423775095c206d36, 0x1b6ad41f4c847aa10182d37,
0x13fcde7d466aeabe90852a7752e9e6, 0x200001ca0a8d2153b9d4a0fd4c13, 0x200001af1da9cbda9ddd754ae10a41d4d38, 0xbc48fcde7ce6ae57284295db7d475e, 0x448fcde7ce6ae57284295db7d475e, 0x267252585a2834a0d39, 0x199996967d45256e29e6, 0x21996967d45256e29e6,
0x2bd3f9ea9685d3a, 0x448fcde6d5466aea172ae852a77d4d3b, 0x326775aaa47f26f7233b50b86a820d3c, 0x9bcdc8cd5d42e5092a774eadb, 0x4332d2ac5256e29e6, 0x6666409d4570d6e2adb, 0x866409d4570d6e2adb, 0x293d17c7e7256a3d29,
0x86640ac5256e29e6, 0x774c0ab7ce482adb, 0x5f554ba184f593d495d2ceed29, 0x2ef3325b9d45256aa1d38, 0xa845d281a64d3b, 0x86641d452565d3c, 0x86642c525659a0, 0x8644ac5256a39e6,
0x10c80c5256e2d3c, 0x8644ac525659e6, 0x10c80c525659f6, 0x5261ff94324196d2c, 0x82bb96405796d3d, 0x4000000000000000000000005dd92dcb2192b796d3e, 0xa4c0a6f4e482d3f, 0x20000003a1915dda1b86b5576d40,
0x1000000549ba75dda1b86b5576d41, 0x8000000000000000002000000a93748dda1b86b5576d41, 0x866408f2565d41, 0xa4d4d91ce482d42, 0x86448f25659e6, 0xee9bb7d5fa724196d2c, 0x1dd372d5fa724196d2c, 0x3ba6e69d974e482d43,
0x10a5540b96d44, 0x1dd373dfa724196d2c, 0x52605e13baa4976c29, 0x40000000001d63fc9f4ee182d45, 0x86640f25659a0, 0x8641f87256e29ff, 0x405d3a96764315540ec6b, 0x4200aa4840d46d2c,
0x10c8305256e29ff, 0x5a03a8b552801c6b, 0x11a05a9c950801d2c, 0x80f4aa014943da50d3f, 0x5526aa59d9746a4822d41, 0x10c807256e29ff, 0x4aa6aff784ee182ce0, 0x542e3e9c9f4ee182d41,
0x10c8072565ce0, 0x64529d4570d6e2d23, 0x74ddbfe3f3a8ab5b6d41, 0x6452c8c5256e2d41, 0x2169de4a192b796d42, 0x644c87256e275e, 0x400003838af54aa942d20d41, 0x6449d45256e2bd1,
0x290cd0801d23, 0x336b9f78412e2d3c, 0x10000000000000075b72ea924b55ae31d41, 0x6448f256e275e, 0x13c807256e2bd1, 0x3b36b919609796d41, 0xc807256e2bd1, 0x40000027425950ac8370d6a3d41,
0x76448f2565d41, 0x6448f256575e, 0xc80c525659f6, 0x2d2d25d2c8f2a383d2e, 0x168ea929deba357c83d38, 0x421410eca54fbfd40, 0xc807256a3d38, 0xc8072565c98,
0x6642c3565275, 0x1930c6900861c89, 0x155937cf4ab415b6d46, 0xe84d7e78dd5aad5b2cd46, 0x3a685a4a8e75b2cd47, 0x665a02d6a3d46, 0x665a02d65d48, 0x14a9409536d49,
0xa4aa04bffd4a, 0xcc8380565d4b, 0x400000784dd24852382d4c, 0x2a526ed416b45576d4d, 0xcc801d6a3d46, 0xcc801d6513e, 0x3326a052e4b5c32f275, 0x5e01e9cd098200d46]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0xbdaa000f6acd4d, 0x645f03565d3a, 0x201aaa9c1555098200d4e, 0x3eaaa75d995555d356b5a14d4e, 0x1095c86d576a13568320aeca80, 0xc8a02d65a80, 0xc803d65275, 0xfc8a58ce06a3a96,
0x1d27c206c79, 0x329930c12f8d3273fc89, 0x7e4dec6104be06e2d3a, 0x1379996eae955e06e2c89, 0xa54154b8c205b1dd2d, 0x4fe65a59206e2c89, 0x7e65a59206e2c89, 0xfc8a59206e2d3a,
0x1d078061d4e, 0xfc8a59206528d, 0x764c30a1f03796a96, 0xaacead8f4e30d9e9796d13, 0x576555a5ac02e2bdb, 0x665a59206e2bdb, 0x1077e0a581c89, 0xaa4c3d033e581d13,
0x15552dc1f757bb52da0bd2d, 0x21a53555595bf4bda5cceb2ee3d4d4f, 0x20186956aea4e577fd24c9dc60cfd50, 0x1007d3caeceab85400d51, 0x253555595bd34bd8556572ee33f288, 0x10855514d5555556d20081d4f, 0x4a6aaab2b7a697b0aacae4d522288, 0x116126aaab2ba5ab955cd36fd42b5,
0xc986a39206e2288, 0x6d56565cc297b4bb652a0b2b5, 0x1db5595f30a4255714cee22b5, 0xc98659206e2288, 0x4240b2d3c3677ad5aca545d42b5, 0x8f7e9969e106cb5cd52a02b5, 0xc8a59206e226b, 0xc8a592065288,
0xa921ed9628d, 0x2b2aa1930f9c7ab1854ae22b5, 0x10cc839206e22b5, 0xcc839206e22b5, 0x150de38ce58135d, 0x2aaa5b83eeae552da0b825, 0x8061a54105e57554a0320212b10, 0x400075595555286e9735a862b1d,
0x117e553005557355552a5c0a74e5d9, 0x3200f5b435240eac9, 0x4e33f64d3b1f, 0x64a016aae6aaab3a90b5573e14e5d9, 0x954c0b2bcbdaa95213f664e2b30, 0x7cfafa572bba4, 0x2009f55735592a52190cda2baf, 0x3aea192a5212cda2baf,
0x2a60595e5ed54a90baff664e2b30, 0x20d57f0a45315333a9002bd8, 0x1702f65e5ed56752173aae5562b30, 0x15316a08eaab2aa0eb0de2bd8, 0x3aea192a5212de2baf, 0x400075595555286e557358e2c0c, 0x400075595555286f76ae6022b20, 0x32501beaae6aaab3a90b5572f7935d9,
0x406ebabdaacea42d5184d522267, 0x406ebabdaacea42e75185d22267, 0xc879206e2267, 0xc87920652b5, 0xcca540606e2347, 0xa5a1e7b65d9, 0xccb40606e2a96, 0x7caea684052a0bb16,
0x1d03290a86581b30, 0x40000000000928000000000606ca805ba2, 0x40056543ca805ba5, 0x190540606e2347, 0x4d5555555d5ddaaa2b555e23bc, 0x19571816b23b424d46817, 0xfa4124d5555556cad7aa7cd46828, 0x740275aaaf3b20a12829,
0x40355555f5d92aabceca7cda2828, 0x100bb66a80e2a7a, 0x203a5203a8ad004aea, 0x1012aebe03aaca7ffc24d4631b, 0xf806aaaabf6f3ef2b91cd645031b, 0x40355555f577372fcecbe4f42231b, 0x4d555655d5e567d52cda231b, 0x7c0355551a94b21a7cd463bc,
0x9aaaacababcac352cda231b, 0xac8455908555e063bc, 0xc8aa1e06e231b, 0x403555555593d562d813bc, 0x2015643a80e234b, 0x202742a96aaaaaaa7ca80534c, 0x1f00e555555cc18481817, 0x19140606e226b,
0x11aa484e581347, 0x19140606534c, 0x800000b2c84ad00813bc, 0x10000016539f9dd0a865813bc, 0xacacacca7c37e91a547817, 0xc8641487b905828, 0xcc81e0653bc, 0x15ab4f0808166d,
0x1f5573992ac72de228a, 0x21255309d2baaae55b05a62271, 0x2eab2b2572b6d55ea7be6231b, 0x8099512e2aaaaaaf92aaf3b20a23b6, 0xbaaec95ca7d52da6231b, 0x275f3f65e23b6, 0xbaaec9567d52da62271, 0x40005750aa94a5bb5731e6231b,
0x1900e065271, 0x2506a1ca3287, 0x756c0170a52a328a, 0xccb54002531b, 0xaccaa642a955f3412a2ab8134b, 0x1000a0000000000000040001d665aaa114ddedae0956aaab8134b, 0x1504964bba1d57840556945666d, 0x82ca866ed6655ef55e16824ab655cc562b6,
0x11e801400154817, 0x1955959bb5095ddda16824ab5555cc562b6, 0x199142a955f0a5412a2ab8166d, 0xcaacacdda84baeef6e17350824ab5555cc562b6, 0x83970b407c8666d, 0x400480000000000001a0000bf5187d2ef6e17350824ab5555cc55426c, 0xcca5400a52b6, 0xccb400a52b6,
0x1d52a65527eae570a54aa6231b, 0xeaf977e60ba9b94aa5539634b, 0x1990002528a, 0x8c0e9252a331b, 0xcc9bc012a334b, 0x1d9930c00aa32b6, 0xcc85200baa3829, 0x1d990a4002a3829,
0x64a925413bab8d6, 0x26aaab2aaef24cdc9bd552a6318d7, 0x860aa579595557f38c7ffaaad35d267, 0x1008c348ba5795955573d71d86abdbf6d3b6, 0x21095a08eaab2ab637570381908, 0x230c03555955573d2a85aab95bf6d3b6, 0x64c271e0356d267, 0x942254535555555b48bd5813b6,
0xc984e3c06a3267, 0x1186914535555555573bd0a9448113b6, 0x10a3004e577d20018d6, 0x1001548ba9395df3dbb50028d6, 0x2114013555955573d2a85aa181223, 0x428026aaab2aae7a4dcd8eae3bb13b6, 0x19309c002a31df, 0x1919c002a31df,
0x1924002a31df, 0x19240025223, 0x190012a3267, 0x1900125286, 0xed81a0262b6, 0x2a080ffc9b815900731b, 0x21bf26e2eacc807c31b, 0x101ff26e0aeacc82c2c34b,
0x64ddaa19181633b6, 0x8dd5e96d829, 0xc9b8219181633b6, 0xcc80690d235e7, 0xc9b821901a33b6, 0xc9b836e00a38d6, 0xbea816a4f8d7, 0x193704200a33b6,
0x16c9b836a0806908, 0xc9b8360163921, 0x19370400a3921, 0x1937000a3970, 0xca9e0682a10, 0x1990200a3a27, 0x2bb26fd3680ae3a62, 0x19904a0023a7a,
0x1990400a35e7, 0x199000a3921, 0x4900000000000000000000a02240412ad970, 0x25bd3d9e3d2e3a62, 0x1000000000000000000006ecab8601ee3a62, 0xc8901de3a96, 0x191200a3ab7, 0x19001a3a0a,
0x86645357502c68d6, 0x3f3229abae83c634b, 0x33229abae83c634b, 0xcc96eaa001a62, 0xcc96f2001a7a, 0x216815d200ac9, 0x10a012a095c504ad5, 0xaeeb46199d1aeacc95c504ae4,
0x7e64b73c03bae4, 0xfcc96e0042bae4, 0x10a0e2bd412801aea, 0x838a1b9d4b69506aea, 0x6499992800c2af5, 0xcc96e0042baea, 0x21682d200af5, 0x85a4754c95c504ad5,
0xfcc96e0045ae4, 0xcc96e0045ae4, 0xcc96e00534b, 0x19915c0008d6, 0x1992c000908, 0xc9b82ba00531b, 0x19550401052cf, 0x19904200531b,
0x108caa17794a867ed3b6, 0x199020055e7, 0x19900052cf, 0x1906e005921, 0x1924200531b, 0x2701d47c840b52a27, 0x407553cca855437204a552a27, 0x1930e0382a27,
0x1930e005a7a, 0x19120059e3, 0xc84d435b2c0e6ae4, 0x5201e87590801aea, 0x2b5040016a0cb04, 0x8072a756ca84d406b10, 0x4040012a0cb16, 0x5d64152c0ea4ae4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x320001ae4, 0x800000145ba84a3d6e2921, 0x36e5b94a3d6e2921, 0x8000001425baa823d6a0ba62, 0x36e5b923d6e2a62, 0x1584c975080d65b17, 0xfdb81501a34a7a, 0x200000132a157cba8a3d634b1d,
0x200000000000000005094fe9252eb9b4b20, 0x1d0a9b9bca5a365a2bb37, 0x36e5ba84a3d65b17, 0x4264b98ca3d65b1d, 0x36e5b94a3d65921, 0x1b733d7ce3d65b20, 0x4eb6ea0bbaa83d721a7a, 0x80000000000002d76ea0bbaa83d721a7a,
0x36e5ba8a3d65a62, 0x1000000000000000f7bd75dd700ec96a7a, 0x36e5b923d65b17, 0x3a15032594abac552db20, 0x24800000000000000032b763f81b526b62, 0x6dcb7514782b20, 0x1181ea083b6a, 0x3aaabb237902595254ba0,
0x8ee155d950157ca35daabba2, 0x36e5b94a3cd4ba5, 0x6dcb7294782921, 0x6dcb724782921, 0x1082405259db, 0x5d20e9b3381ba5, 0xdb96e4801bad, 0x4264b923d65b1d,
0x11aa7ea3954e16d6e2baf, 0x20276aa3a4e155d6e2bb1, 0x12800000cea76aad487257260bb2, 0x109402c634bb6, 0x425b923d65b1d, 0x2aaa105757ce957904bb9, 0xa84b724782bb9, 0x84b72478234b,
0x11ea981c9481bbb, 0x1096e4801bad, 0x11801ee2bbf, 0x27518011565bca, 0xdcbfdc5686bf6b83, 0x36ae61a99d216c96bcc, 0x2b6e649e3d65a7a, 0x101b737fb8a3d65bcc,
0x36e649e3d65bcc, 0x6dcc93c782bd8, 0x1000003caaa4752ca6482bdb, 0x80000a2d556ec752ce482be3, 0x8f55bb1d5c5392f794bfb, 0x5c2e94759415285c0c, 0x2b6e5d8a72565bfb, 0x2fadddd54dc0c,
0x2b6e5d8a3d65a62, 0x80000a2e56ec1752ce482be3, 0x7542cbd825324954c5b, 0x2b6e59e72565be3, 0x2b6e59e3d658d6, 0x200000000000000012a69ec5eb6c5c5b, 0xaa542759452a83c74, 0x54cea139e7b52a83c7d,
0x85db7509d650b363d7c89, 0x54cb0bad827b2c83c9c, 0x36e59e72565b17, 0x36e5aca3d65c89, 0x9542a14b7541ccb2, 0x54dc2a10bf82915a5d00, 0x36e59e3d65c89, 0x36a51ecafb5907d2d,
0x5d56dcb3c782ba0, 0xa42d8fc0214dd33, 0x6d6dcb3c782ba0, 0x56427b9fd205ba2, 0x8000012a5058c79b5fdce3, 0x195bb1ed4ba3d26d3a, 0xe8547b30d2a083d3b, 0x56dcbb14782b20,
0x56dcb3c782b20, 0x6dcb3c782921, 0xcfa84c079d65b62, 0x2a7e59e72565baf, 0x54259e72565baf, 0x54259e3d65bb2, 0xad5aa0b2565d3b, 0x158fd400d65d48,
0x4259e72565b1d, 0xad5aa0d1d65bb1, 0x4259e3d65c7d, 0x6d45aba942d26d00, 0x36ba7ab8a3d26d2d, 0x20000090a8bb00e426ce3, 0xcaec81a503d4b, 0x10a84b3c782ce3,
0xa84b3c782bb9, 0x84b3c78234b, 0x7dcb3c0414d908, 0x150967801908, 0x85cb3c044dba5, 0x10967801ba5, 0x2b7249e3d65a7a, 0x2e37bd5d8a770d634bb9,
0x7490fd827b2a85bbb, 0x6d6c0d8a72565ce3, 0x2d0a8d50b4f54d2d, 0x17b97f95cb82770d634d2d, 0x20000077b97b5934c8e75b582d4c, 0x100000016826f3292992bd74d4f, 0xbdcbdac9a6757b6a28264f, 0x6d6c09e7256564f,
0x800003d6e3da82779582d2d, 0x11fc9aad04c76db74d4c, 0x17af9b56c1392b597d4f, 0x200000793abcbd6c1392b597d4f, 0x1dbb97da82770d634d50, 0x56b291d20d25a4d51, 0x56c0da82770d65b81, 0x800003e46e3f8253f582d2d,
0x400000f33eae3ad8253256a3bdb, 0x56c0da8272565b81, 0x14c9463685b82, 0x56c0d8a72565bdb, 0x56c09e72565be3, 0x14815b3d99c56cc9dfbfb, 0xfdd8e78dd5aad9b4bfb, 0x100000000002c00000f32a57cda82956b82ce3,
0x2000000000000002fdd420caaa4155b4d2d, 0x856c0da823d65a62, 0x6f45d8a3756a83b81, 0x56c0d8a3d65b81, 0x56c09e3d65b81, 0x13675429f750b4bdb, 0x25592aed495b25634bfb, 0x32100214ce3,
0x170ae9beafecd38d65bfb, 0x5459e3d65bb2, 0x3eb2a5d154af2565bfb, 0x37249e3d65a7a, 0x4e73d8a7792a83bcc, 0x15340e1583ce3, 0x42a6f82770d65bcc, 0x6c0f8272565c5b,
0x6c09e72565c9c, 0x3607c16c95d65d46, 0x3607c16b5d65d46, 0x22f6554b08001d0d4f, 0xa754e15993d642f049d0d50, 0xec9baaa8619dd5480dd01fc, 0x400421e540f590d51, 0x40000000000000000003c1b19b7c128567d7601fc,
0xe870dcfb2dd2a1bc3, 0x6c0f82d0d651fc, 0x6c09ed0d65bcc, 0x57e3506b55d65d50, 0x6c0f8225d65d52, 0xabafc6a0d1d65d53, 0x6c0f823d65d54, 0x6c09e3d65bcc,
0x8e7c6a0b2565d3c, 0x239d37d5d2c815d65d55, 0x459e3d65d56, 0x7ec0da9ec782a62, 0x24eae5c39b08d2fd00, 0x1d2403c26d57, 0x40000000000d7dbba4fc13b90b9526d58, 0x21f219d5f4b4d0a450029f,
0x10d4aa53e0015a0, 0x1054aba673f953914296c945429f, 0xfd81f04a12b8229f, 0x80000000001a197b53749f82611ad26d58, 0xfd81f0452b8229f, 0xfd81f044b8229f, 0x1000000000000001e7c6b5c34da62, 0x33b675da974782c68,
0x17856ad801d3a, 0xd81b5044b82c68, 0xd81f044b82c68, 0xd813c4b82c8c, 0xfd81f0478229f, 0x6c99f04782d33, 0xd81f04782d33, 0xd813c782d58,
0x800000000000058ee15599595a41b9c92add59, 0x20000000000000068ee6bfa55a4f50c32ada10, 0x1000000000000000374c600acac3add59, 0xceb82059dd26c91, 0x8b3c4b82c8c, 0x8b3c78234b, 0x150007f3a10, 0x26841c32181d5a,
0x1fb03e0801d5b, 0xac27b452c81d5c, 0x8000000000000036ce1e109f3d5d, 0x109c25c206d5e, 0x65459e7f0a5908, 0xd81f04e06908, 0x1b03e0801908, 0x1b027801d5d,
0x1167801d5e, 0x10fcb8a76ad0bda94976d5f, 0x290b21801d60, 0x2e9067af3d94d76d61, 0x21b021485d62, 0xfdb824e482d61, 0x557540d51a5d63, 0x55614923d000d64,
0xfdb824782ba0, 0xfb9b8a6aead0bda94976d5f, 0x13ac0e11c83d63, 0xadb98704e482b83, 0x55643204f6af20f21d5f, 0xdb98704e482b83, 0x150a814e482bd8, 0x15590a8455694d5d42ab292cdb17,
0x6dc4ab4e482227c, 0x450e84a1ed06b17, 0x7425005aadf3bd5f, 0x8baab2128aa3b3daa7543d65, 0x42bbdba85569dd542aadf6d65, 0x6dc4ab4e48227c, 0xac8a3bc12e2d65, 0x5450b01d4a1e00d4cd66]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x8016a5507215340d4cd66, 0x4001550aabd43215340d0ccd67, 0x2dd009086555547d97a800daeccc08, 0x168ea9240801d68, 0x6dc48272496d69, 0xdb8904e48227c, 0x1950981ce482baf, 0xdb981ce482651,
0xe8b292812a62d6a, 0x8080000015d0d6b, 0x1007755554e28006d6c, 0x7755554ed97a800daacccd6d, 0xa9b8767c66ed3b86fb6d6d, 0x2b21592dda72496d6d, 0x5642b25bb4e482d6e, 0x40aac8564b579dd4aaadf6d6e,
0x5642b258672496b37, 0xdb824e482d6d, 0x1d0981e283d6f, 0x6c035676764350cfa40934aecc1ff, 0x4000240090c9f2, 0x43202026400070ccd70, 0x10f4aa847548004d71, 0x2005c940390cd72,
0x19b7196a9712bf61ff, 0x19b7196a91ebf61ff, 0x19b7196d1ebf61ff, 0x1b7196d1ebf61ff, 0x36e3071ebf61ff, 0x6dc60e3c96cb2, 0xdb8c1c782b20, 0x55201aeaacd73,
0x263fdcf1df801d74, 0x2b6e2411ebf68d6, 0x36e2411ebf68d6, 0x6dc4823c96d74, 0x6dc123c96d75, 0x56427877d205d76, 0x41584b54964995d77, 0x825dab55fd5a0eadccd77,
0xa95c3615da9ad5fd5aeb0dccd78, 0x6dc4823d65c89, 0xdb8904782d78, 0xdb824782921, 0x400000ee55576fd82776b82d6f, 0x6d25182726c2a51c63, 0x3691c138cf6152ebd79, 0x43e3e9d87b07552d7a,
0x3691c1392bf6c63, 0x854a91a91d6a3d79, 0x1b48f291ebf6d7a, 0x3691c11ebf6d7a, 0x7ed23823c9629f, 0x3691c11edd6ba0, 0x17ae9c3337e339d2e3d7b, 0x1995bb3665249d2e3d7b,
0x332b766c8249d2e3d7b, 0x6d23823c96ba0, 0x56e43823c96cb2, 0x3eb2a5d152f2565bfb, 0x3721c1392bf6bf0, 0x3721c11ebf6bfb, 0x6e43823c96d7c, 0x8000036ed55c93b04e482d7d,
0xe8a0086b5b3bd7e, 0x367cba954257cd7f, 0x9dc921550830cd80, 0x275021df5dd685d81, 0x2b63c1392bf6a5a, 0xe8a0086b796cb2, 0xe8a0086bf3bd7d, 0x17b5ff93caaec856d6c2a01daaaaccd81,
0x10015556554b990aa42a06aeccd82, 0x804bda854659d990aa42a06aaaaccd82, 0x36a39755664b6b2614acbaa854155750cd82, 0x5406f6c9463b6d83, 0x6d45eaa85fed666fceeb3aaad55750cd84, 0x10097b5d3f93caaec856d5e01daaaaccc08, 0x2a50346a9400074c73d, 0x41e54f08001590d67,
0xd81a354a0003aeccd85, 0x6403d61907215340d4cd66, 0x1b0f3293b86b5b6d84, 0x361e413b86b5b6d84, 0x114ff7dc200fd6d86, 0xac94bb949dd5575415b2cd87, 0x363c13b86bf6d84, 0x363c1392bf6a5a,
0x657de4d94a6556e5f2cd69, 0xcafbc9a0dfa9836157cd87, 0x657de4d1fa6556e5f2cd88, 0xcafbc9a0dfa86bf2cd69, 0x567de43b94b55543a5f2ca3f, 0x567de4d94dfaca841f2ca51, 0x20000000000000000000012b3ef26ca6fd5aebf2cd80, 0x54ed5432a168352cd87,
0x4000000000000000000002567de4d94dfa86bf2cd80, 0x153f8276eb0522abffd87, 0xcf9c575a654aee55aed88, 0x67fe4575a654aeb5756d87, 0xcf9c575a564aeb5b6d87, 0x874692c85d89, 0xcf9c575a55aeb5b6d87, 0x41f3bbdd691d65d8a,
0x363c1686bf61fc, 0x363c11ebf68d6, 0x2a5905649480bffbfb, 0x361e6523c96d80, 0x1dbb365d6485d2e3c68, 0x6c3c823c96c68, 0x14c8277218f422abfa9cc91, 0xaab6413b94d8d6424bfadd7b,
0x9d5e413b94d8f424bfa9cc91, 0x13abc827729b1861bfadc91, 0x13a810ead801d7b, 0x6c7823c96c68, 0xfd8d0c125d74, 0x57461433b876155b4d7c, 0x54900c9b4bffd80, 0x1017a3aeac846a482d87,
0x12d665ebaaaa11a922aaccc9e6, 0x1738619555990ada8555ecebf5dacacc9e6, 0x361c93b86bf6d84, 0x361c9392bf69e6, 0x2bad0e433b86bf6d84, 0x360f392bf69e6, 0x15d6961a574ebf6a49, 0x46087b721e5c83d87,
0x360f1ebf6bcc, 0x6c1e3c96d75, 0x7ec7827256564f, 0x6e438272565a7a, 0xdf861485b83, 0x333ea1e9d827241b34bf0, 0x400000f27576fdb86ce482d6f, 0x6d238272565be3,
0x800000001ab22b555320a5d6e2bf0, 0x3a282fe92a85455532ed6f, 0x6c3c8272565804, 0x8fa0ecebbf0, 0xef9d7609ecaaad7b5d8a, 0x3b76f60a770d6aa1c9c, 0x6c7827256a3a7a, 0x6c7827256527c,
0x2ff6a2dd6951b2164f, 0x2000000b32bee15d691d6a3804, 0x6d23823d6564f, 0x37614f60a5d6ae0804, 0x541907eca0aa7acb81, 0x2000001b2bfe69bd2aa9772aefacbb1, 0x363c16aa5d6a3804, 0x363c16b5d6a3804,
0xcafbc85ef91a57aca7a, 0x363c16b5d651fc, 0x1d162861804, 0x6c7823d651fc, 0x6d2f90478227c, 0xda470478227c, 0x9d5e64570dd9ee1cead8d6, 0x4eaf3329575d8dae1cead8d6,
0xd8f047828d6, 0x168a1801a27, 0x1d070c12e2a7a, 0xa9ff53769084aaad995ba0, 0x80000000000000000000000084d7cee429d90eb5d65bb1, 0x400000d5706befa9779582bf3, 0xdc81cee182651, 0x1000000000071aa5284ee182ba0,
0x2ba592ed2770cb5bb1, 0x2a0c836a7992a54b4cbf3, 0xd83cee182651, 0xd83ce482bf3, 0x8d5d37d90b554af6995c5b, 0x150642137d550d8d52f6991cc5b, 0x2a0c8426e150d8d52f6991cc5b, 0x292ac6602c68,
0xfbe5615c88, 0x2bad0e434ab5c391cc8c, 0x6c1e3d65bcc, 0x54994d81e4fc8c, 0x21682d20c9c, 0xd83c782d33, 0x1b48e080127c, 0xdac1412e2d46,
0xdac14125d50, 0x1b1e0801908, 0x1b07801d52, 0x65c31c1392b5b6a93, 0x7c31c1392b79629f, 0xbd8e1905d02, 0x419012801d54, 0x7423073b86b7961ff,
0x431c13b86b7961ff, 0x431c1392b796c63, 0x8000002f8467a4ee182d58, 0x11f860e770d6a3d58, 0x846382770d6e2b20, 0x21f2da453b86b7b59ff, 0x1d2801ae12d5b, 0x1f2da453b86b7b59ff,
0xec921482191d5c, 0x86382770d6e21ff, 0x65d5e382b75282a39ff, 0x863827256e21ff, 0x863823d6e2139, 0x12814052564f, 0x7c31fc67035b69ff, 0x7c31fc6703f629f,
0xf876d04e06529f, 0x1f0c704e0659ff, 0x235764a13b86fb6a93, 0x2ba60d8d3b8d5b6b20, 0x3a60d8d3b8d5b6b20, 0x855e0b827035b69ff, 0x43b6827035b69ff, 0x43b682703f6b20,
0x5532952abacee182bb2, 0x876d04e0651ff, 0x10c704e065bdb, 0x2000000000000000030c1c1253be3, 0xf876d0412529f, 0xe860e37b0e5be3, 0x843b682095b6a51, 0xe9400d3d6c45]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x43b68209f6857, 0xaec940d2dcb20, 0x10876d0412a3139, 0x40000000000000657640d1d65c63, 0x10876d04125be3, 0x876d04125cc3, 0x10c704125d58, 0x80000120000000004c814042add5d,
0x1531c821009931dd61, 0x1354fca91a3c731d2ca, 0x2fe6876d4b51635d61, 0x20000000000000003354fca91a3c91d2ca, 0x1f0eda080129f, 0x521e0869908012ca, 0xac3c13ee942069d64e8, 0x1087695040c564e8,
0x101dd61aecc85e082d69, 0x11a1e09f410801363, 0xea876d040764eb, 0x404a30434c840e2cd74, 0x21f18c13ea64262a9a2c281, 0x203821aecc847a082d74, 0x17af674b3aa6a4dac8de6d1292cac, 0x843b6820db6281,
0x6c2a519d67566421c952a4a51, 0x8a046ba1d3aecc840ea42ca, 0x20ebb1f57ee7547864b7876611f, 0x197abea56c3a6e670e4a95d611f, 0x10876d0407611f, 0x1d18000cf1d7, 0x210eda080111f, 0xa9a1531b80f801281,
0x876d041a32ca, 0x54dc3ef519d5dd21333, 0x2a36bca9a1db52eceaee374d4e8, 0x1592c50004eb, 0x267905aae7d0b9d5dd21857, 0x10eda0801281, 0x4000000000000254f5c01d1c3f29f, 0x218e080127c,
0x9462dcf8c129129f, 0x946b6823d6529f, 0xae8c70823d652ca, 0xae8c3823d651fc, 0x46b6823d651fc, 0x8d6d0412529f, 0x1187041252ca, 0x1294323412e24b4,
0xa920192af7544e8, 0xaea996d04125857, 0x2a994aeca82725ea1a51, 0x150996d04125aab, 0x12e9c04aa83b62, 0x12996d04e065bad, 0x12996d04125bad, 0xaea9ad04125c5c,
0x1509ad04125cac, 0x129ad041254b4, 0xe9839bc12e2d46, 0x754d548fce06aa1d4b, 0x150666427b653b86d7b4d69, 0xe8b297f9098d575541553ed74, 0x755a16e94e0721d4b, 0xeab42d04e06aa1c5c,
0xea996d04e065857, 0x84cb54e94e06a3c5c, 0x84cb54e94e065d4b, 0x4265a574a7035b61fc, 0x84cb4ae94e06a31fc, 0x84cb6e94e06a31fc, 0x84cb6e94e0651fc, 0x664d6d9ce06aa19ff,
0x10996d04e065857, 0x84d54e95202aa1139, 0x17098d61bd2a4dd0fec1df, 0x84cb6e94125139, 0x10996d041251df, 0x800000000000002badd40682e21fc, 0xe84a00b55a2b754, 0xbe9f8904e0651fc,
0x53aaa15bd084fa084034c363, 0x1d2ada957c321d3b2aa7fc574c363, 0x4cb6e94125363, 0x996d0412535e, 0x150401ae2363, 0x23fea83e031aa38d6, 0xa8d5948e0009ff, 0xaea8420ad1a5a37,
0x9ad0412529f, 0x130704e0651fc, 0x8a7ae1d6b520254b4, 0x1307041254b4, 0x10904125a37, 0x109fb5a0801a3f, 0x2a0cb574105bdfda51, 0x1594c843a7656ca4c32ada51,
0x200000000000002d419990b4363052aaba5a, 0x10996dd2801139, 0x10e85761a1a51, 0x2132da080111f, 0x10000000000000b1e5f42a13cf146d139, 0x996d568011df, 0x9fb5a0801139, 0x132da080111f,
0x260e080111f, 0x1524a34e026139, 0x1504004d261df, 0x212080127c, 0x108c0e725e3281, 0x21181ce48235e, 0x1181ce482a3f, 0x1181c782a71,
0x1181c1252ca, 0x250692fa43, 0x2303801aab, 0x427e093b86b6fba2, 0x84c073b86b6fbad, 0x84fc12770d65ba2, 0x42d0d3b86b5dba7a, 0x84c073b86bf69e6,
0x10980e770d65651, 0x84123d62b6bf, 0x10841253256a70281, 0x10980e72565281, 0x980e7256535e, 0x812725656bf, 0x842796953458d6, 0x10980ed0d65651,
0x10980e3d654b4, 0x118123d65651, 0x8123d654b4, 0xac3c782651, 0x210247826a7, 0x102478234b, 0x2048018d6, 0x8540df70d6a3921,
0xa80f15659a0, 0xf860d25659e6, 0x1f0c01565a42, 0x3baa3dad434ea3a49, 0x1dd550ede1a754fa5a, 0x85774b5c7ba71, 0x6423b011b86b54cba5a, 0x1d28b2f05d64ae7537ba7a,
0x567554d53ae95d64ae754cba49, 0x400035a000a7a, 0x10003f773ff50a54992433ea93, 0x9f8ed2715e54ea754cba49, 0x200d1daab7547aaaa824a0b1d, 0x10003fdd55172aa093aa52eb1d, 0xc847693aeceb86e552bbbb37, 0x1908ed2752eb86e554cbb37,
0x9f8ed274eb86b54cba49, 0x218b2f92b6fb37, 0x13f1d83eb86b54cba49, 0x2bad15e07d1dfa5a, 0x32d7b011b86b54cbba2, 0x2001d6aaeae9641aaaa94502ba5, 0x8001daeecc839552ea43a92eba5, 0x65af67aeceb872355bbbaf,
0x8001fbb995cd4295d14995dace281, 0x260d83eb86b54cbba2, 0xc84761ea975e56bb2ebaf, 0x13f1d83eb86b6cba49, 0x3b3a09563d17e5a93, 0x196bd832eb86b35cbbb1, 0x260d83eb86b6cb281, 0x2a0b08d403a49,
0x10ec31d5c9dfb1fba2, 0x4c1b01b86b6cbba2, 0x1908ecf52eb86f3aa0bbb1, 0x1908ecf4eb86f3aa0bbb1, 0xcaa9554b6900554bb2, 0x1908ec1f5c3fd5dbbb1, 0x3211d83eb86b5dbbb1, 0x3a15fd6b3a712390bb2,
0xcac95255a75d52a1d5dbbca, 0x250068674016902bcc, 0x10003fdd97a42a421baaaaebd8, 0x8038aaab6924d90bda, 0xd8025426eb2184002acaaebdb, 0xcb5ec1f5c3fd5dbbca, 0xec81e5dde52d0ddbbd8, 0x4c1b07d70d62b281,
0x15550a7efab8e1d1cdbbb1, 0x5574ee527aedd4aaa1d5abbbca, 0x4c1b01b87fa2bbca, 0xaae9dca43d5abd9547e930bdb, 0x98360370d62bbde, 0x155d3b9480dd4aa5d6bcbe3, 0x767412aca10be5be8, 0x2aaaa59286aab3b2026acbf3,
0x4a0eec803d20bf8, 0x5556764a1aaaaaece93a92acac6, 0x10003f7732ca9aaaa293a92ac1ff, 0x5dcffd4955550ce93a92ac157, 0x2ee60d8619eb87a91bc157, 0x4c1b01b86b6f157, 0xe857f5eeebaa411ccc1ff, 0x360059094000bd0a83,
0x260d83eb87fa51ff, 0x4c1b01b87fa51ff, 0x7429427d3a947f230281, 0x190ecab5199d23f5ccac6, 0x1d306cf51a4aa3f5ccac6, 0x3a152771cdaa499b0b68, 0x1d306cf15d4aa3f5ccac6, 0x5574ec10fcc1b28ab0ba2,
0x98360370d651ff, 0x1d012aefeeaa1d6fac6, 0x400255567554a3caaece93aa52eb1d, 0x13042cebfa8ab6f2b5, 0x4c1b0192b6f157, 0x17b578069302b5, 0x405cf7d3a74d15f7, 0x101725df76d2ad529db5f7,
0x155d3b949e19d95543aa5305f7, 0x4dc3b1d5634ab0a93, 0x98360325651ff, 0x2ba77273805d6f1fc, 0x1243ad5f7, 0x20007eee7fea6aacb5521d52cee978, 0x155552aa402d20a93, 0x200017736a9aaae60a43aa52e978]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x4c10692b6f978, 0x1d00e13f41ac6, 0x9820d25656cf, 0xa856413c5751234978, 0xa856410192b1df978, 0x43b0192b6f157, 0x876032565157, 0x860d2565978,
0xa87602d65a80, 0x674ee520546335821cb1d, 0x8760055d4e5333, 0x32b2684eb664b610b37, 0xa83eebd401b5c, 0x7c27d2800b54ba2, 0xc800565b21d2803c152ba5, 0x1005e83d68004bad,
0x4012aab3b21773b556b95e55277953fedec1ff, 0xc806ee856430827400baf, 0x21d8af3d5d651ff, 0x43b14355d651ff, 0x15cc8002993ca4e9061090cbca, 0x96ee6955b9bd2d47eb6eed54ba2, 0x43b002aebf69bf, 0x9e8fa50003ba2,
0x75a55d2c80c504bca, 0x40a04bbaaaaa714012d90bda, 0x1796432cc8006bdb, 0x8760055d651ff, 0x1959d9480554cf2df2c333, 0x876006d65333, 0x87602dca59f4, 0x87602d659f4,
0x8cd7a93ccb1d, 0xa8602ed656ec, 0xe820205d0407a004a80, 0xaaaaaa964f2a592ca8014aecc345, 0x4037742b218413a015d0a80, 0x43016aebf6345, 0x8602d5d651ff, 0x24edd9c3a5c9bf,
0x3a56b40ab9c5f2cb37, 0x8602ed65333, 0x4301debf66ec, 0xa8d53180c80a5b37, 0x4301eebf6345, 0xaaacecb40fd4caf9f2ca80, 0x8600abf6a80, 0x100000000000001f2a63684caaa41995bde,
0x8603bd65333, 0x74c1f5095532b8211c6ec, 0xcba9ac153ccbbd, 0x151aa636b4fd4529b821cb37, 0x8603dd651ff, 0x10c01565345, 0xf80f25656a4, 0x10003fd14b9552ea43ad66af,
0x4007c8407550026ec, 0x20090ee68790049e6, 0x401abb3afd002902a42, 0x4052adf64aa000f29d0a80, 0x8d401579e564ae9d08006b37, 0x80aa508656675437a1b0d55540b29d0a80, 0x1559318543d6ea9432ad3b6af, 0x15977552c26aaac801d0bde,
0x1f7732cb8eaaa4a8badd0bde, 0x8a37343aaaaa806be3, 0x12853ae3186c3aaaaa806a09, 0x12856425058cbed6be8, 0x83654a10caccea86f4361aaaa80cc1d0c3c, 0x40155285fd566754372b3361aaaa80cc1d0c5b, 0x202a942137599d51ceccba86aaaa2a87260edba80, 0xaa42e1c72aaae72ea1aaaaa97543b52cedba09,
0x401e92bf3b6af, 0x40792bf3b9f5, 0x2baa52567a941f6a09, 0x23037d6bf6a09, 0x74a1d0efa9655daadf2c1fc, 0x74a16efa975d52adf2ca5d, 0x1d2b665565867f2ca80, 0x15abbaa961365402aeccaf4,
0x15b7736b8f3bb3abfd4aeccaf4, 0x24ccbacee6dfb750e5645ac83b47, 0x1b7731db8ee7bb3abfd4aecc1d8, 0x7f4250593ad6857, 0x17731eaa8722c92eee71db47, 0x204b52e92bf61d8, 0x1773187dc6e1e92ae9754a5a, 0x2156c8742b6f63b0a839d6dacaccaf4,
0x2b78d52e92bf6628, 0x102a854752495473d, 0x20b52e92bf61d8, 0x20b4e92bf6a5a, 0x3a56b4260baa8541f2ca5d, 0x3a512132eba9541f2ca5d, 0x3a695e01feaaca5e, 0x10ab643a7eb6f63b2839d6dacaccaf4,
0x1b006eaeaa96104b44aacccb06, 0x10ab5543a63b7b1d8cd2b9596dacecaf4, 0x401e92bf66af, 0x1d18daab1daadf6af4, 0x21bea092bf6b06, 0x133e75ca092bf6a80, 0x416a092bf6a80, 0x4612292bf6b06,
0x416292bf6a5a, 0x460692bf6a09, 0x540592bf6921, 0x40792bf6857, 0x80800015d000a09, 0x3eee63b71d6554ba90822a3f, 0x20f05e56b537ba5a, 0x4000fc992f56521908630a5e,
0x1146e62b94355004b06, 0x80d0332aa03cc806b47, 0x412a35433ae9d08108290262c, 0x4155d55343aae806bb2, 0x8006064070841040ebd1, 0x8012559080001bd8, 0x1d164dd54c51aab2a56b555450a99, 0x1fb027ec0bd0002bde,
0x41e0bcad6a0ba5a, 0x5c709a1d555540a52aea99, 0x942e77b08d766aaaaa855022a1, 0x150054571acc9da86f4361eaa82450be8, 0x4001d955551856640cc806c08, 0x41e0fad6a0b2a1, 0x83c1256a0b2a1, 0x83c12562ba3f,
0xa546e3d70f460ba5a, 0x80f256a0ba5a, 0x80f2562b9f5, 0xcaee4f4be82d5d1ca99, 0xfe84a1fa1482be8, 0x156feecab8d57cc3c, 0x1f2647555559dd4874e60c5b, 0xac877343aaac806c5c,
0x555b32a1aaaaaceea43a374cc61, 0x10003b524dcbd59dd0c86d211a5e, 0x2aad9950d565677521d1ecdca5e, 0x1928c632c61, 0x416a5d4856a3a5e, 0x567eaa03aaaaa824a0c63, 0x10aeaacaa9c50ed5555654a061cc67, 0x3ee597371d5555656749d5bb4cc67,
0x2a6b3792d65675dc9df574cc67, 0x17b50bbaa9c50ed555564161cc6c, 0x2b3b99b2aaa5d0a54e5157, 0x416a577256a3157, 0x7f4d363acc824861c67, 0xbe82fe1ca6404c76, 0x81e75d04a1aae81520c7c, 0x564d36a1accecac93a94cc7d,
0xdae9faa85dcda6aaaaa806c86, 0x15995cfd55d9d2565288, 0x3eb3be8fce5d435559d9d5f861628, 0x416a5d256a3157, 0x23df417790d555543c931d8, 0x2550c84aa1f206288, 0x82d41256a32d4, 0x3a2874a05aad52dc628,
0x1755934dac9647950a75209f6, 0x155934dac96427d2740ca5e, 0x41e5d256a3157, 0x83c1256a32a1, 0xe8b2aba52dd52ad33dc2d4, 0x17734dca9647d2740c628, 0x17734dcbe417727420c9f6, 0x2faee157f57c8234615a5e,
0x4d20a5d2565628, 0x15a820b25a46ca, 0x540995d5959d50d5553aa14249f6, 0x560a5d25655f3, 0x4782d5666554e2bd7e6403b4c131, 0x2ab332aa708cc3f55990b0dfabca5e, 0x4012ab332aa715ebf32019b392ac952, 0x2ab332aa1d2c987eba09b392ac952,
0x4068ed5765554ee6593ce5540d4c96b, 0xacf7c08c1243760952, 0x4c2c65d2565952, 0xcecaaa9cb326aaaaa8142496b, 0xacc1a5d25760131, 0xcecaaa9cbe6e3aaaaa8142496b, 0x677554e5f371d55664342496b, 0xacc1a5d2565131,
0x4c1a5d2565131, 0x8a0a6eaeea2a74d470a8e173e224, 0x20020965428001143, 0x491efae2d8720c895d6e35e, 0x81595d1541c2063ca, 0x41e5d2565224, 0x17730cb5d3dba967c20c11f, 0x83c1256511f,
0x1fd34d8eaa6932a732e2d4, 0x5609d256a335e, 0x238585764095b04a061c5c2, 0x5ed4b2aa76cbd6c212815fb2ac131, 0x15803d256a3294, 0x2b2eb29bbfce6c39500229f, 0x803d256a3157, 0x80f256a3294,
0x1fd5d8eaa6932a1732e2a1, 0x10baee69b50d5532b2062a1, 0x6c10352bb544bc35e, 0xbbaec7554cac93a192ac2a1, 0x7dc391d7756564a5df392ac131, 0x803d2565131, 0x80f2565157, 0xfe84ab0ad06224,
0x5601bfa529f, 0x257d3bc6c2a1, 0x832042afa335841c2d4, 0x1f06657ebdf1d630c5c2, 0x10643d6efcbec21c5da, 0x832102afa33581c5e4, 0x20c87addf1ec21c5da, 0x800ffa5275,
0x10801d6513e, 0x832042afa33581c224, 0x20c810abef8fbe1c5c2, 0xa9fcba7a33cba86efea705ea, 0x1001d654b4, 0xae4b1c2825c2, 0x151aa1003825ea, 0x47211de8e5bda45f3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x764dd0ad78260b, 0x2b91a53bc3a45f3, 0x57234a77825f3, 0x11ae46a40260b, 0x56aff26a8a50644624, 0xae46942825f3, 0x2e1bc34d60b, 0x15c8042824af,
0x6497b08093cdbc4b2, 0x8000000000000079f1cbd8397aa5437a05f3, 0x155552c940d5410520624, 0x10c027782333, 0x54190a7df570a65f3, 0x10cb1c282624, 0x100083b0b41aa8074152628, 0x250068674001692669,
0x2b0c036582628, 0x10c0365826af, 0x40000000000000003e4aaeb6d6bf, 0x5c2a16b32d35a45ea, 0x94a5500726826ca, 0xa6c0217c36ca, 0x10c0217c36ca, 0xbc14daa6f56a7d3346ea46cf,
0xa8274a0965655ebb26aea4a0275e, 0x2a18042825ea, 0x21804282333, 0x85a08f6582624, 0x20486f96ac054a66cf, 0xac18f65825c2, 0x5609b2fc3624, 0x12ac13658275e,
0x6677ce0616c5777, 0xac1365821d1, 0x126401c11f22f, 0x9a0d81054375c2, 0x32ad95555d0f74665d5d6baa9c623, 0x4d07b2d6c3777, 0x80fbaaa03aaacc80277a, 0xbf554e5f371d555564342483d,
0x4efeaa714d555552db561f34841, 0x56ff07b0ceba80841, 0x56ff07574eba80908, 0xaae75537b26ec8555cbd7bf2b952, 0x155ceb4f3e06aae12ba80841, 0x1509a0f62ba80841, 0x129a0f62ba80841, 0x7dc391d5542083ba92908,
0x2be1d49286aab25376452978, 0x129a0f65a8075e, 0x45803d550d49acaa80c1c978, 0x159a0f62ba80628, 0x21754d732a587a839be, 0xb87ee687555552db56f59d4, 0x42ed7d554bcdd6d97af59f4, 0x85c3d94bcdd92d97af59f4,
0x1242a058244c9f6, 0x269a0f62ba809d4, 0xa80a5b7aa954f2a0a1000632, 0x7c3af95b559f4, 0x150054a71acc9da986552e38405e92ba37, 0x2f9d533bcdd90ad857ab52b952, 0x2f9d533bcdd90ad97ab52b632, 0x5fe0f62ba803d1,
0x9a0f62ba803d1, 0x9a0f65a803d1, 0x100765a803d1, 0x100765825c2, 0x1500102d81482628, 0x158154282632, 0xac12156c31a8, 0x158242a8029f,
0x64600c2a80624, 0x42e9ad66543555500075e, 0xbc0a156c3777, 0x10d006156c3841, 0x11b9a1d55554344c908, 0x1006156c31a8, 0x2b006154b3841, 0x5600c2a80624,
0x3a0b75afc9eaaaaa59d164246a7, 0xcbc0a157c1841, 0x20f2a7aca806952, 0x802a6caa8eaaaaa06eb27d9d4, 0x3200c2a80841, 0xaf6533a3aca6400985, 0x42bb299d0d55554b206424a04, 0x200c2a806a7,
0x158242842841, 0x1582428229f, 0x2b02bc2824aa, 0x10eaa062de64af, 0x1506640024f628, 0xdaeaaeab876426cac806596, 0xe802ea655ec3b369d033802841, 0x1d000a655ec2ef2ae19d03385400841,
0x200b5e9b36d080c806375, 0x2b00bb4282375, 0x1055529932cd5555405abc73a, 0x575574d32cd55554064abc841, 0x11c81e4a15e3735, 0x1fb55126e3aaaaac802841, 0x201f7f72aa6514d59553cafa74da37, 0x86b03c94282a37,
0x2b03c94282624, 0x52d7d1b5c34d735, 0x5600c28273a, 0x102bc282a3e, 0x422ac842a373095eec39004a3f, 0x100bb4282a3f, 0x2631b95327aaaaa806a4b, 0x5e25a17c3777,
0x3268dc03559000a4b, 0x81da17c36ca, 0x46016540f59000a56, 0x4035c0395002a61, 0x5a57343aaaaa8069e6, 0x17d04a1aaaaa806a61, 0x20292ce0aa9c5356554245d713, 0x41bc4b4282a80,
0x10355c703b42826ca, 0x55c703b42826ca, 0xa43da6654629aaaaaa387a7d713, 0x26bc4b42826ca, 0x401aa4035d000713, 0x4001aa4035d000a96, 0x200e4203cc806a99, 0x1d0ba06aa4035d000a9c,
0xbc4b42826ca, 0x103b4282775, 0x200c282777, 0x10d9018277e, 0x2b009a8a682a80, 0x5601350082375, 0xf830f50282a80, 0x46b0db0082a9a,
0x2b0db0082375, 0xfea84d51bc5761, 0x10d570082761, 0x10db0082a3f, 0x42bb3e755f0e1a9a, 0xaa8a0951b66abc, 0x150d50382ac0, 0x2b0d50382375,
0x10d50382539, 0x10d058264c, 0x404a5497fde6761, 0x204150182af1, 0x4004216af3, 0x100a80fc3b15, 0x20150182af1, 0x150081fc3ac0,
0x10081fc3761, 0x9cbd5681466abc, 0x2010382539, 0xe820205d040007a4761, 0x55555554b2d58b0182ac0, 0x100d595550acbd42aa6ae9740065b, 0x29581407eb6b23, 0x1581407eb6b23,
0x32ab7725b496487b33, 0x10d0280fc3b23, 0x10280fc3b15, 0x10d58b0182ac0, 0x158b0182ac0, 0xb421ee02d0fb23, 0x560501824aa, 0x20501825fb,
0x4ea100382a3e, 0x15580682a3e, 0x158068233f, 0x56003824aa, 0x20038234b, 0xa985c81a5539, 0x129da82c8290353e, 0x84efc049e553e,
0x4d325c81a553e, 0xaaae404651, 0x1094d0021565b, 0x4d23eaa81a5a80, 0x159a41aa81a5375, 0x9a41aac85503a92, 0x9a41aa81a5375, 0x4d23ec81a565b,
0x4d36b068e5a80, 0x98d380c87a92, 0x4efc1c81a5af1, 0x65d651df42a4e81b15, 0x9a41c920a5b37, 0x9a41c81a5375, 0x327e502e19cf9a53bc, 0x27e0765c349a53bc,
0x27bf24813383a34af1, 0x8084dd125b2c, 0x83fd970f75fe5b8e, 0x263f65c349a53bc, 0x263f64949a53bc, 0x4c36efafbcd949f61fc, 0x4c7ec809a51fc, 0x17304b901033bc,
0x41939d42a3b695c65165b, 0x985c809a51fc, 0x9825c81a53bc, 0x985c920a52d4, 0x10643f5ecdfd9c4224, 0x985c81a5224, 0x13060809a53bc, 0xe8b292812e2539,
0x135de542a54aee82553e, 0x980dc59a5539, 0x556c03f53e, 0x1301809a53bc, 0x1301920a565b, 0x9f8281a528a, 0x130181a599e, 0x248ce670a1a92,
0x12af9d4ab26683cddfaf1, 0x13b2ac85eab8a15dfb37, 0xc98673603b8e, 0x57cea5593c7ccc9df34c, 0x4365c59a534c, 0x7c364949a5af1, 0xcba800d53ccb37, 0xf8c5c809a5ba5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x7649937ca06baf, 0x12a9420370153d49a0, 0xf922c809a5af1, 0x54ecbaa0351d64a3be8, 0xe8ce928e0ea70bfb, 0x746736449a5c08, 0x6c2e4149a5c20, 0x922c809a5a5d,
0xf86c809a5af1, 0x150d6002a3b03, 0x86c809a5c08, 0x97403d183c42, 0x3ebe6f839eb0c5b, 0xf86c81a5af1, 0x2be6f83d8a5c5b, 0x7543e1691aa13c5c,
0x86c920a5c5c, 0x5d5e09483ea70c65, 0xba8248541f82b0c67, 0x86c81a5c5b, 0x5aa073854a92bc67, 0x2000000000000000000000ab2ff2031d3212bc67, 0x254865566ecb1612bcc6c, 0x1f19c32a11c7cccefc67,
0x155d284206a2c1c7a, 0x1d39292bc7c, 0x20000000000000000000027467081a8b9992bc7d, 0x8c0dd5a0e511f, 0x8c0dc59a511f, 0x65ca55d69671421582, 0x815c59a534c, 0x8cf2809a5539,
0x5664a069aa3bfb, 0x1012809a5c67, 0x7d4a5340953ccc6c, 0x1181809a511f, 0x1502809a5539, 0x814949a5c20, 0xba87c019aa3c6c, 0x102809a534c,
0x118181a5539, 0x102920a5c20, 0x2b2a128fef18a1d7c67, 0x10281a56c5, 0xb8fdf54004ee0bc67, 0x1b51a400ae3c7d, 0x1b519c5901023c86, 0x273337605d21c87,
0x56002aaaaeeccff8db2282484395, 0x332b3b33f6a3d3c1f9dae32186, 0x1b518b901020b186, 0x1b518b901023186, 0x36a30301023293, 0x3e30301023541, 0x2197f0aa49f3c2f71b, 0x86c98ae50373c,
0x2b1801aa4768, 0x1b51ac190103a3f, 0x1b518b90103186, 0x150208ee503b97, 0x36a3030103ba5, 0x2528ce90a1c2b, 0x946750f507e6c51, 0x3e3030103541,
0xadc9d4901023c86, 0x21519d406026c87, 0x400000000000000000000275b24c809d24c89, 0x138cea0c809e4c8e, 0x1519d4190103c8f, 0x36055665fca112a0ee3c2e, 0x151ac190103a3f, 0xa845928752cee3c2e,
0x1519c59010373c, 0x654d15495307a1f28fc, 0x365bccffe9361f50bae68fc, 0x1518b90103186, 0x118192903672, 0x119d41901038fc, 0x119c5901038fc, 0x118b90103186,
0x1519cd01023293, 0x21519cd0103a3f, 0xbdd6543b1df6e1b5fc86, 0x3ba3bd5d0351d692c89, 0xa8ef4d0103ba5, 0x12aea99c200e92c8e, 0x1519cd0103293, 0xbb8ceba060ae373c,
0x2519cd0103a3f, 0x9d95640eaf2d9ffd1b97, 0x20000000000000000000012a6e3bd5d0302fe6b97, 0x6e4e680b45b97, 0xdc9cd0103ba5, 0x10ceac84061e1c2e, 0x210e90c21c8e, 0x14b866c8f,
0x4ef75e7c302a0265e7, 0x3ab3af7a103507e6b1b, 0x46734b3b45b97, 0xe8ce0371e6c92, 0x119cd0103293, 0x2a1bb06df5707ee373c, 0x118180ac6a3f, 0x2303010311f,
0x97403d04672, 0xf8ce2c960673c, 0x10f9da1fecf3ee3b97, 0x200000000000000000000f4dbc590a01ba5, 0x8ce2c960673c, 0x9ed6a18f0ca6c87, 0x8ce69606b1b, 0x119c5900373c,
0x7dc2014a64a51b97, 0x119cd0038ec, 0x5462c1efee518ed, 0xa84d6482876395, 0xf8c5c8345395, 0x8c5c8345395, 0xfdca400ae3541, 0x118b9003541,
0x230300373c, 0x4916494b4a38ed, 0x3a283b5fbe6af1, 0x4992560ae7ae3b1b, 0xa422c9214a3ba5, 0x4916475b4a3c34, 0x4ce60e47bc5375, 0x99c2c834a3ac0,
0x134afa749ee1ba5, 0x4ce1647bc5375, 0x99c2c8345375, 0x134afa74ad61c86, 0xea426920ce3c89, 0x749347b0ace3a3f, 0x14c840e3481c94, 0x1338590023c89,
0x4e7c69204e4c98, 0x49164759e48fc, 0x1338590036fa, 0x400000b26901a7dd3ee3a5d, 0x985c9214a3c89, 0x400000b26901867dfe6c98, 0x985c921452d4, 0x4000002b269b007dfee3a5d,
0x985c834a3a5d, 0x20000015934d927a5fe6ac0, 0x985c8345375, 0x200000d02920c6ac0, 0x130b90103186, 0x294c964fbd33811fc, 0x130b9003186, 0x436494b456fa,
0x1286c921458ed, 0x86c921456fa, 0xdb4f1c008ed, 0x3b2a28a7d9be664c, 0x86c8345395, 0x86c920764c, 0x10d9003186, 0x1301921451fc,
0x102921452d4, 0x130180b4511f, 0x130418e163541, 0x130c0832c564c, 0x326903edfe66fa, 0x1301834a377e, 0x2a14062d818fc, 0x130418345375,
0x13018345375, 0x92680b45293, 0x25028134534c, 0xf9268345541, 0x92681345293, 0x9268345541, 0x1028345395, 0x205003186,
0x4c7a89934e2582, 0x4c78d90b4e25fb, 0x2e608030364c, 0x22ce93fe05626f4, 0x22adcfb9254e316f4, 0x4eb36076fa, 0x980b90b4e284b, 0xc9a6c38a0ce28ed,
0x9960133b4e226b, 0x980b33b4e226b, 0x980b4b4e24ab, 0x4c78d934e25fb, 0x9b86e07f078ed, 0x98f1a14e296a, 0x98189934e2582, 0x5217db3acd16f4,
0x980b934e2582, 0x1301614e2582, 0xc98609fa0ce25fb, 0x98f02b4e26f4, 0x130300b4e284b, 0x98272450e8e2a3f, 0x10000004897075528e2a5d, 0x13001b4e2a3f,
0x1303160ce25fb, 0xadfbca51a5d, 0x131e004e26f4, 0x1303034e25fb, 0x13003ce25fb, 0x261b46b4674eb6f4, 0x263cff4b42a5184b, 0xc986d52775b6751fb96a,
0x4c7a8949dc2a384b, 0x4c7a894b42a384b, 0x4c78d4b42a39ba, 0x23dcb5b91dc321a5a, 0x981894b42a384b, 0x980b4b42a39ba, 0x980b4b4291ab7, 0x7e4c32839cee10bfbac0,
0x400000000000000000000126003db3ecedac1, 0xc99f4a30d21595739ddddac1, 0x980b4b425ac0, 0xfc9830506ef6ac1, 0x980b339dca5126b, 0x1bd6c8434b77ff1a8, 0x980b49dca511a8, 0x153401fc6026b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x1000000cceb23acaa8145231b, 0x980b49dca3ac1, 0x980b4b4a3b1b, 0x980b49dc911a8, 0x980b49dc51a8, 0x980b4b452b7, 0x9801b3dc2a33d1, 0x130036142a33d1,
0x13016142a34ab, 0x1301614a3a5a, 0x1301614291ab7, 0x130161425bb4, 0x130161491bfa, 0x981610af6c03, 0x981613dc51a8, 0x1302461451fc,
0x130161451a8, 0x9800cee15b61fc, 0x24c803820275, 0x981649dc2a3582, 0x130019dc2a31fc, 0x130019dca3582, 0x4c0c93d5a4aa3ac1, 0x130300b42a384b,
0x130585333ba55bd0ac1, 0x13001b42a39ba, 0x13001b4a311f, 0x130025c2a3ac1, 0x130025ca3582, 0x1925a4eec956523b1b, 0x13030342a384b, 0x130023c2a33d1,
0x13003c2a3bf7, 0xfacec9cb8eb325913ba03be, 0x13003ca3582, 0x4000000000d914a1f57e743b7624, 0x130019dc251fc, 0x2573d97371d4259d342477e, 0x981aa25c29183d, 0x981aa25c25bfa,
0x1300225c256a7, 0x130025c25ac1, 0x8000000001b22849ea9f74e4acf, 0x130021b4251fc, 0x159c80aa3c3603bc, 0x9c8186a3c360224, 0x1f59d937372c25907394c3bc, 0x20000000000000005acec9b9ba8e12c96d394c3bc,
0x981aa3c360224, 0x981aa3c29183d, 0x981aa3c2583d, 0x130023c256a7, 0x13003c25a5e, 0xc9821aa3c5333, 0x2000000730021a545311f, 0x81b3aa078094c1fc,
0x7d66f65cb992c89d594c9e2, 0x566f65d453992c89d594c9e2, 0xfacec9cb97325913ab203be, 0x10000000000000002d4df64dcdd47992c97fab203be, 0xc981aa724511f, 0x7ec6fe0ef6814d5, 0xc981aa3d60224, 0xc981aa3c5224,
0x981aa3c531b, 0xc9a4123c5333, 0xaaa856654359552aa836b7f4d6, 0x15530023c54d6, 0x1930023c5a37, 0x130023c5a3f, 0x13003c5375, 0x1370dc1c0c2a35fb,
0xc920eb6142a35fb, 0x657e0ea3c2a3ab7, 0x807a1ae3ac0, 0x150c34063bdb, 0x10027614a3bfa, 0x76490a5f734ae034c, 0xcac123ca3333, 0x42b273deb612334c,
0xac0ab614a36af, 0x5646ae0e71aa3ab7, 0xac0aa3ca3c03, 0xac123ca3333, 0xc81ea3ca35fb, 0x81eb614a334c, 0x55ee0e7682a31ff, 0x81ea3ca3293,
0x11aa5c02368ae05ea, 0x10063ca35ea, 0xca9c0be0a646af, 0xa9c0ab60a648c6, 0x200000000000100000000036450b0f983d553b43, 0x80000000000000000640f5b0a1d7c08, 0x9db21216a42720c0a, 0xc81eb614256af,
0x81eb61425c08, 0xbabc48d203c0a, 0x5ba99285c34, 0x54e0551ca5a64c5b, 0x466ea3737165912194cc5c, 0x8000000000000001f2a304ac89f394c35e, 0x81ea724253bc, 0x19502d65ebf39b51223,
0x4aea37371d4259d1a4859, 0xc81ea3c2585a, 0x81ea3c25c5c, 0xca9fc19422c14eb, 0x54e0255b03b2fbba, 0xda8ba010323d6c5d, 0xc81eb61456af, 0x1dd4a86b295681f559f4,
0x81eb61459f4, 0x32a7f07b70c37d4eb, 0x11c012a4bba, 0x2a702dec9556a44eb, 0xc81ea724511f, 0x40000000009596c85eaf98c31edc86, 0x640f51ed7c87, 0xc81ea3c511f,
0x552ee0a91e4224, 0x129cc005af3be, 0x1b549b85dbda95ea46af, 0x81ea3c5224, 0xac123c2531b, 0x800000000035742aa0aa63292156af, 0x10063c25859, 0xac1361451d1,
0x1007614585a, 0x3add05524bd69e2, 0x2b3b2b20094271efc86, 0x1550063c511f, 0x150063c54d6, 0x10063c5c87, 0x861be142a3ab7, 0x81fe142a334c,
0x5721a0615f4c89, 0xae4340c2a3c89, 0x2a05deb41551ccc98, 0x1f241c3202c9f, 0xb8150d5b5783ca0, 0x8c550595b5783cac, 0x261ddc8a05b7a83cb2, 0x965c124e85cb5,
0x1f55d84cadaad5a5cb1, 0xaacb2c0c2a3cb1, 0x11d2a004cbb, 0x57e127752bbaa1555c9ba, 0x1558140c2a39ba, 0x158140c2a3b97, 0x175da832deaa4292fc98, 0xac0a73425c0a,
0xae4340c25c98, 0xc920ef606ca7, 0x40664ff407e06742633cb1, 0xaaaeaca42c06633cbd, 0x6575656742c06649db, 0xac0ab2425cb1, 0x158140c2531b, 0x4000242a59d0a37791e5c0a,
0x10c340c2a3ab7, 0x103c0c2a3ab7, 0xa40e1f425c0a, 0x81eb2425c98, 0x81fe142534c, 0x103c0c25c08, 0x8d7224a07adcb1, 0x19594d2adcc3,
0x45502d9cbee3cc6, 0xafc1c0ca3c03, 0x2a7cda9ec016e3c11, 0x13ecdc53069e56dcd0, 0x158140ca3cd6, 0x8dae1ae166cd7, 0x8aa050bee3a5a, 0x54efa1a04fcc6,
0x2ad950092bbee3ce0, 0x1241c0ca3293, 0x103c0ca3a1a, 0x153cba56548d5ad704, 0x65d415079d435ad9e3, 0x85605f15745ca2, 0x85605f2745a44, 0x2483bcd9dc5fca2,
0xac0be1451d1, 0x13b553da832d92af72ad2d4, 0xeebc81140c5a44, 0x1d558140c52d4, 0x1b558140c5a69, 0x1558140c52d4, 0x158140c531b, 0x5320830ef5aab4eb,
0x2ea9770c268d5ad585, 0xd85664dcc04250c8aa4543, 0x10c340c5543, 0x2b504016a49e3, 0x1503c0c5a44, 0x10a40e1f45a69, 0x8c1a1f45af1, 0x118340c51d1,
0x1081e1f452b7, 0x81e1f4599c, 0x103c0c599c, 0xa6c5814aa119f4, 0xae5c0242a3a1a, 0xae5c024a35f4, 0xae5c0245a69, 0x55576754012a313e,
0xa8e7c024a3a10, 0x1718d40242a3af1, 0x8e7c024a3afa, 0xa864c015c9464bca, 0x65767554aa1f7cd0acfbe8, 0x8e7c0245ac7, 0xaafc0242a39ba, 0xafc0242a39ba,
0x42a93b068bbee3333, 0xafc024a3333, 0xa4fc0e0c55f4, 0xafc0e0c55f4, 0x10aa4c05c94642d4, 0xafc02452cb, 0x119c0242a313e, 0x119c024252d4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x119c024a313e, 0x56765654004e631b, 0x1b7375d90a540fc2ecf5f4, 0x119c024531b, 0x10dc024255f4, 0x148402425768, 0x12402425493, 0x10dc0245998,
0x8000000000000005a83201374a313e, 0x15484024513e, 0x1484024513e, 0x124024513e, 0x151803c251df, 0x11803c25293, 0x11803c51d1, 0x2a0004251df,
0x2000425293, 0x2000451d1, 0x15305c01252a9, 0x1305c01252cb, 0x150c01a62d4, 0x2ab3aa94ac4ac7333, 0x1305c021a3395, 0x1305c01a3395,
0x260b8001333, 0x2aa1b8001541, 0x15d1e92b582, 0x2a1b80012d4, 0x10dc1840e573c, 0xba64a3e4153207b2, 0x10dc180e573c, 0x86e0d1a51ff,
0x10dc012e28ed, 0x10dc0125345, 0x13dae0421454, 0x10dc1c06543, 0x21b8001585, 0x1531c01252a9, 0x98e0cab12e25f4, 0x400000000000000000001ad9034a6cacb704,
0x1f15640f4506173c, 0x1fd4ac9732055d734c8ed, 0xfacb4dcbd52c895d734c207, 0x98e0cab125385, 0x4c369e7292e28ed, 0x9cd3e0a7e0a5998, 0x6416975b16349a0, 0x3261871eac9647ea34ab,
0x8c3c95559487cc80696a, 0x8000f0049555933d82caa8063cd, 0x4931aa8574c2f6b6a763caa80639d, 0x98e0cbe0a53cd, 0x98e0ca34e54ab, 0x131c194062b39d, 0x200000000000000000000000000000000000000865dea195d9553bf8409d04598, 0xa803577554016d006f4,
0x2000000000000000000000000000000000000024593b5555995570bda8408419d9006f4, 0x40000000000000000000000000000000000000077d5d375568083e9e1c13b, 0x80000000000000000000000000000000000000364ed55566555c2e72a1033210ceca420c272, 0x376b0ace54369f990a7653e60c272, 0x2b33852790eeec8e60c272, 0x133841940691272, 0x8036567554ee600045e3, 0x800000000000000000000000000000000000009164ed5576555c2e72b3206649d04371,
0xddeecda9ce5666d3f324e8b660c13b, 0x2b328c19406513b, 0x1328c19406513b, 0x131c19406513b, 0x4000000000064d3e0531e8d1207, 0x6d752ba12603eb272, 0x100000014002800000000017ea6edd06a33b0a852eb272, 0x13775a3b3b90a5133f,
0x20d64295d06732c6eb371, 0x8000000002400000000009595596e8339d98f4e3eb371, 0x1577592aae9ea19d05eb4ab, 0x2e638f2a73b3b2c651207, 0x7c95593f41dc63272, 0x98e0c3d12a3207, 0x10000000000049fa5527cf895d533f, 0x4d3e0d2712a329f,
0x56dd53c69928c63371, 0x10000000000000795dba0d465928a3395, 0x6f656554eff326ae824844ab, 0x1598e0d2712a0b4ab, 0x1598e0d2712a3395, 0x24a4255f3e2b598, 0x26db069389537b5ea, 0x5a7e9069397ea360a,
0x4c7069389537b5ea, 0x2931c3031e05f4, 0x98e0d2712a329f, 0x1598e0cf12a0b272, 0x5eeddd4024aa10b33f, 0x6dd64bb2070ad63d1, 0x98e0cf12a0b272, 0x1342a90a800333f,
0x964d2ea03929e53d1, 0x98e0cf12a3207, 0x1598e0d21ea0b272, 0x98e0c0757c371, 0x98e0d21ea3272, 0x131c180ea3371, 0x4000000000d00000000001e573d5ae8674a8d953dc, 0x1000000000000c85200aa89954ab,
0x4ae7f637a87c0a63353b, 0x1598e0d27125395, 0xacf560d21e53dc, 0x1598e0d21e528a, 0x98e0d2712529f, 0x6f4130b9eccd86b2aa7ce8c243b1, 0x98e0d21e2b39d, 0x98e0d21e5272,
0x23937a876b4f6f39d, 0x98e0cf125207, 0x131c180e5190, 0x4d3e0ea1e5371, 0x42b2483aed963b639d, 0xb4c7075389f639d, 0x26bd05d5d482153d1, 0xa920d6c2992853dc,
0x4c7075db12153dc, 0x26bd07f5912153d1, 0x1698e0ea71254ab, 0x4c705351949f64d5, 0x74a094957ea624d7, 0x26bd05dd2c8212b53b, 0x4c7075d916553b, 0x85649083d8d2d6596,
0xacc70b389f6596, 0x74a0971d7ea625e3, 0x1598e167125395, 0xacc70b0ff628a, 0x130c003a54ab, 0x2b2483aed8db63cd, 0x4c7075389f639d, 0x4c70750ff63cd,
0x98e0ea7125371, 0x4000000000000000000000005142c60212b385, 0x98e0ea1e513b, 0x19242021076385, 0xa4c709489f6385, 0x4c70b0ff628a, 0x98e16712529f, 0x8cd7e73cc385,
0x98e161e5272, 0x98e0089f6207, 0x98e009f6395, 0x3720a892bfa97e1539d, 0x131c0125190, 0x7d40f38994d2a9, 0x7c0f5899762cb, 0x10695202133e,
0x2000000000000000000001fa802899762a9, 0x26842ca1812cb, 0x26840f218139d, 0xf92009f62a9, 0x3a28b0edaa41f63cd, 0x490b389f63cd, 0x10000000000000000000017540b0d899763d1, 0x4903d89f63d1,
0x920089f6207, 0x75410f2ac1f63dc, 0x4e30b0ff64ab, 0x490b0ff628a, 0x7541095ac1f63dc, 0x920703f64d5, 0x92009f6395, 0xfa809f20e53dc,
0x1f50401aa51267, 0xf920ef60654d7, 0xdcb92a59c60653b, 0x64ff5a1eac580596, 0x19d9d9d908faf2a82645e3, 0xf9207b0ce553b, 0x64aa07b685596, 0xbebebb84061e15ea,
0xf8ce07b1252ca, 0x4bb3b2106e92a825539, 0xf9207b1252ca, 0x1f24011253dc, 0x1f2401252a9, 0xa808bb12aa1452, 0x20000000000480000e95d3da305a51ff, 0x49075db1251ff,
0xa420e1b184e535e, 0xa420e1b120d35e, 0xa420e1b12535e, 0x920e1b125371, 0x5210bdb48253bc, 0xa4207b48253bc, 0x490bdb482529f, 0x9207b482529f,
0x9207b122b3bc, 0x9207b12529f, 0x12401125207, 0x1241c206a33bc, 0xa420eba0653ca, 0x80000000000000000000028b20216921913cd, 0x1fd57d7372c259d1660c390, 0x6de0eba065223,
0x10920eba065131, 0x10a420fe606513b, 0x214841c2062b13b, 0x214841c206513b, 0x21241c2065131, 0x1241c2065131, 0x1240e06a313b, 0x9217a0651ff,
0x14840e065223, 0x1240e065131, 0x124012513b, 0x21b0214d157, 0xda5212ad223, 0x131c0f60128a, 0x1309fa4d294, 0x3f2a593b0d65b2124345,
0x40000075555f7373b0d65b212411f, 0xbcc995cec3d6ce8df3411f, 0x2573f773b0d65b3a0234c, 0x109fa40e06288, 0x2131c0e06288, 0x200000000016331c142d011a8, 0x99c217a0635e, 0xfa942c602cf363]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x1b93f4ea8939d38e4371, 0x98e17a06272, 0x131c0e06190, 0x9a9af5580c71a8, 0x1f240f6012ca, 0x19240f601333, 0x1240f60128a, 0x21240e06288,
0x1f240e0635e, 0xc9217a0622d, 0x9217a061ff, 0x19240a606272, 0x19240e0622d, 0x1240e06131, 0x1df0214d190, 0x27e48020122d,
0x42480201272, 0x15f001e61a8, 0x1242ce012ca, 0x248020128a, 0x13f19c0a50531b, 0x9f920fe0731b, 0x13f241c062b7, 0x27e4800131b,
0x2124c240427c, 0x21241d404224, 0x21241c06224, 0x3617d8001296, 0x210fd8001288, 0x217d800111f, 0x424800127c, 0x9217607288,
0xbec2c0411f, 0x15242c04296, 0x1242c0411f, 0x24800111f, 0x200064131, 0x2000e213e, 0x80fb1251ff, 0x81eb0e6271,
0x1f03d601288, 0x27e0120122d, 0x1d0091251ff, 0x4201201207, 0x80db16522d, 0x101b602271, 0x27e00025267, 0x42000251ff,
0x1f001e622d, 0x2103c06207, 0x4207002224, 0x8ef40696d267, 0x2168007271, 0x42000513e, 0x2a00025186, 0x2000250bc,
0x200050bc, 0x100060132ab217a42aa3779952b84953bacee11f, 0x800001a1bd37b5519abcf8dd742953baaaee11f, 0x106557c3332aaf59007131, 0x6495d91d400013b, 0x1000001a1999552aff8dd742953bcaee11f, 0xd9f775a3497a50382013e, 0x100060132ab2786665546ee152b84953bacee13e,
0x200002d54f0866655466ae171b84953bacee186, 0x9841701bbd12e21a8, 0x984701779309dec0b1d1, 0x4c2380eceb5cee21d1, 0x13082e025d12e21df, 0x10b41776021ff, 0x26840f202207, 0x26105c04a0ae2224,
0x10e194bebba8c6eaef69753bacee11f, 0x870ca5c7631babeaa95d4ee211f, 0x10ca5c6d1bacfbd4ee211f, 0x2194b8da3759f0cee211f, 0x984719f272a0613e, 0x9841719f6712e211f, 0x1000000000000000e1691d657552faa06186, 0x200000000000000005d74de432b2a4bea92add422d,
0x4dd74de433a1dbeadbd4ee222d, 0x74575d166801271, 0xbae8570f805272, 0x2eba145d4cce85272, 0x1000000000000000eaab2a5d1866654f2baaa5709ad59427c, 0x10380a854b24954286, 0x4d0a9a15002c206288, 0x554dc1995503dd4d6dfaa0628a,
0x2695a12b43c0806293, 0x26ea9867deca1dbeadbd4ee222d, 0x4dd5309deca1dbeadbd4ee227c, 0x3aa611ca6bacadbd4ee227c, 0x40000040003f54c2394d7595b0cee2296, 0x277a6e9913290cee229f, 0x4aaa6fbab2b3291864abbea148012a9, 0xa9841701b3bd4ee22b7,
0x153082e03670cee2296, 0x80000000070dcef6520235b52852c8, 0x13082e036712e211f, 0x3a1385b7a9adb4d4ee21a8, 0x2611c67bbbadb5cee2296, 0x21384f1ea9adb4d4ee21a8, 0x4c2380bbbadb4d4ee21a8, 0x4c2380bbbadb5cee2296,
0x26138467acabda54dcae22c8, 0x2054c27094d5d7b14ae22ca, 0x214c27080acabda54dcae22c8, 0xf80614852ca, 0x4c2380bbbadb4d6e22c8, 0x4c2380bbbadb5ae2296, 0x54908108012c8, 0xea521032a4872cf,
0x574b21f060977552d4, 0x4c2380ebadb4d4ee21a8, 0x9847019b5b052531b, 0x577421f072914ae2329, 0x4c2380ebadb5ae2296, 0x26105c04112e2333, 0x101b2bdaa0b33e, 0x25908081081345,
0x9dec8dc046b202234b, 0x26105c0412e2224, 0x743332aa5feeb520caee34b, 0x1537b3babca982d6a54ee234b, 0xbb867dd6492ee852ad0ce131, 0x2a6f60b83aedbd4ee2131, 0x965403cf134b, 0x27d2858082234c,
0x54c20b83aedbd4ee2131, 0x4c20b83aedbd4ee2131, 0xb84e2ac8e17904ae22b7, 0x4c20b83aedbd6e211f, 0xa984e151cae6255a50131, 0x742ece83d000353, 0x134bb32ba3e81a12358, 0x4c2708f737264d4ee235e,
0x2168abef95364ae2361, 0x98417070dbd6e211f, 0x9841703dbd6e211f, 0x212c841c25980361, 0x4c238f90db54cee2363, 0x9dc12eb8212d47371, 0x1dd55dd1f2b052e31375, 0x4c238f90db552e2390,
0xca964213e581391, 0x54c238f4db54cee2363, 0x2e77a0fbfb052e2395, 0x13082e07b12e23b1, 0x277b291f361054ae313bc, 0x26105c0112e23bc, 0x1056a0b3ca, 0x2341c321813cd,
0xdee942e41223d1, 0x361bd5d1f2584da23da, 0x80000000000000016d5e574529ba87bb3ab32dbd52eb3dc, 0x13082e0e134ee23dc, 0xceeaacae82fa5d785562431, 0x14a94953006433, 0x26105c1c206e2434, 0x153bd0a004d144a,
0x3261bd5d4adca95ddca1557f52eb44b, 0x26105c1c06e2434, 0x13bd948fbf90de244c, 0x261bd5d0e4a31bdd23144f, 0x26105c012e244a, 0x360b87de4f081456452, 0x10000018ae19973919ab94c6faaf677db5b6491, 0x1dd773bd5959948c3255df50a6c5022a9,
0x41a8d51610ba004493, 0x86012643c290000494, 0x86006a85faa064aa, 0xcee99d56665c630c855765d7552dbf97bd52acb2a9, 0x153082e0e1b1252a9, 0x13082e0e1b1252a9, 0x13082e07b1252a9, 0x1308e0990cf2131b,
0xa984778b34b213b1, 0x26105c01125491, 0x1dd0102521493, 0x2a77a6ff00836bb214ab, 0x26105c00ce54ac, 0x1000000000000000000000000754b211b465b05ca534b4, 0x2608165324d5, 0x2a6105c01254d6,
0x26105c01254d7, 0x11852585b7b2e29210acee4da, 0x1000000000010000173205c3332a73570bafb8495db74e16d, 0x2a61978fc129dbd4ee21d1, 0x1530cbc7e09edea77961df, 0x2a61978fc13dbd4ee21d1, 0x54c32f0413dbd4ee21df, 0x2a61978cf3dbd4ee216d,
0x54c32f013dbd4ee216d, 0xa9865e020bd4ee216d, 0x1530cbc0410cee21a8, 0x2a611c0410cee21d1, 0x2b2bb3210132dbbcae21df, 0xa984e1013dbd6e21df, 0x15309c2020bd6e21df, 0x2a6138404112e221e,
0x2a611c04112e221e, 0x74b20a3356e222d, 0xb9dec941412e2271, 0x2611c0412e2224, 0x8eb3bb2a348400dd427c, 0x5dfba550c320ff401d4296, 0xe866654f97d956a4195427c, 0x170cad47ca9dd2a779627c,
0x1535d3ea965733ed5a2131, 0xa984e1075bd4ee12131, 0x54c32f0753bd4ee227c, 0x54c32f0b3bd4ee227c, 0xa9865e00bd4ee227c, 0xa9865e00bd6e21df, 0x15308e00b54cee2296, 0x200240000000000000080001fc3597bb84ee112105555cc554333,
0x1530cbc010cee21a8, 0x1530cbc0112e227c, 0x15308e00aad6e2363, 0x15308e00bd6e2131, 0x2a611c0112e21df, 0x1308e00bd6e221e, 0x17143aa0b296, 0x1308e00b43ae235e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0xa540ff584363, 0x2611c0112e235e, 0x1530cbc00cee21a8, 0x1530cbc012e21a8, 0x2a77b291e990de226c, 0x2a611c012e21df, 0x1308e035cee226c, 0x16b4064b81272,
0xceeaaeca82fa5d590d562273, 0x2611c1c06e226c, 0x2611c012e2273, 0x80000000000000039c50c96efa1aedbc94f21333, 0x13d46ae95e10834206390, 0x80000000000000039c50c94fba186dcee796b186, 0x2611c010ce5186, 0x130cbc0112513e,
0x2611c0112527c, 0x2611c00ce531b, 0x130cbc01251a8, 0x2611c0125204, 0x261001e5333, 0xf9c3ae2390, 0xaace9bc67bf9dba56a3395, 0x15d773748cf2ebd4ee2395,
0x2baee6e919e0bd4ee2395, 0x56764dd05464823a4, 0x556fba195b73c3afbb79b75d0c9450e3b1, 0x2baee6e90175bd4ee228a, 0xace9b9ba0cfdb4d4ea3293, 0x5a6e772ab2b2aba78743ea179bb6c9450e320, 0x169b9deacaaace9f33abbea179bb6c9450e3bc, 0x575dcde42020bd4ee2320,
0x575dcdd2020bd4ee216d, 0x6cd6e228a, 0x6d65ddc0596fc62293, 0x75dcde020bd4ee216d, 0x159d94809755bbae2320, 0x43b2907d5b4c980395, 0x2bba6e9011ada64ce5395, 0xace9ba404104cee2320,
0xebb9bc0410cee2320, 0x199775590bc231fbd6e2395, 0xaebb82020bd4ee21d1, 0xebb82020bd4ee21d1, 0x2590808081395, 0x1d77040410cee2320, 0x3aef29012ebd6e2329, 0x400000000000001559d9480beadbdcaa3363,
0x554208cf9bb54853bc, 0x800000000000002baef29011adbdcaa3363, 0x75dcdd2020bd6e216d, 0x75de52020bd6e216d, 0xebb82020bd6e2363, 0xc95202e2d5623a4, 0x1d770404112e2320, 0x1000000000000001aa5f0dbd6a33bc,
0x42590296acb43ae23da, 0x3afe9012ebd4ee23da, 0x214a8015623dc, 0x80000000000000aaa95283e370dbd6a3431, 0xac955545240cee2434, 0x3afe90175bd6e2434, 0x214ac00644a, 0x75fd2020bd6e22d4,
0x14aa9ceb63eb4d4ee23da, 0xeb8e020bd6e23da, 0x1d71c04112e244b, 0xac95203a152e23a4, 0x1d71c0412e23a4, 0x5676652eebf27a555cee244c, 0x200213eb547a01d244f, 0xc800a1590c206494,
0x15d779b38795bd4ee2131, 0x159d995d1ee6255a21e0, 0x82974b5c7b44c, 0x3aef29075bd4ee2131, 0x75de5200bd4ee21e0, 0x151a95b17caaaf6b3b4ac, 0x15552ca75656c309555cee24da, 0xaaaa9653ab3e7d09555cee24da,
0x40054a736e74004dd, 0x1d7fbf075bd4ee244f, 0x10214aa875028104df, 0x3afe9075bd4ee2131, 0x9619577d872e77b5434, 0x8a018b1436800444f, 0x20001975bb01dd772556422506, 0x6564aaa9bf70fd754ad06520,
0x5ced4dd2a55b5716aab29912b2b522, 0x1dd79dd55ec085675649995fbb522, 0x8955554c8403c12523, 0x42acbaddf86159dd2556422520, 0x875502172682539, 0xacbaddf861dbf255a2506, 0x75fd200bd4ee2131, 0x5ce61af8213caa3506,
0x17713e990baa74aa3506, 0x3aef20474dbdcaa3520, 0x75fd200bd6e2131, 0xa55400b3f520, 0x9f2a141d640053a, 0x10214aa8420781053b, 0x10b2a09401c54541, 0x65652aba55bb750a8c1b1bdfe543,
0x8005a559504a3aac8040e585, 0x209507652a9b8f4363842ba902598, 0x151a549bafe86c355555085e432ea971e5c2, 0x104a850a6ea6f296d59535465e3, 0xebb8200bd4ee21d1, 0xebb8200bd6e21d1, 0xa93eef0061e0, 0xeb8e00bd6e221e,
0x3aef37e3c3052a3293, 0x159d995d1e9b04da2363, 0x159d9dd1e9b04da2543, 0x75de6420e1b12e2363, 0x54a5d54ab876b6081371, 0x75de5207b12e2363, 0xebbca40112e2293, 0x3aeb77e3c0d25363,
0xebfa40112e2131, 0x100002407d19fa64cee50371, 0x6f461052a3543, 0x1d770840112e2506, 0x1d77040112e21d1, 0x43a93a0f656400293, 0x8005a99504a1aaaaa8040e320, 0x1d71c0112e21d1,
0xffa5d475555590aa8aef24e320, 0x800000347b295752e1235e, 0x400f1bbbd9b42265642cd40e371, 0x98dce6d0c8155592aaacb5cd40e506, 0x1f977b9751e56675665ae6a94e227, 0x7429792ea52aa85506, 0x75d3e0734ee2598, 0xeba7c00cee2598,
0xeba7c012e2131, 0x159d9dd1ee67287462358, 0x1f1c072a02363, 0x12400012481c0684e833a5cebee966cee50598, 0x1d71c1c06e2358, 0xa9201f6b6598, 0x2600000005815c2, 0x1d71c012e25e3,
0x1000000000000001325f51ab4d6e25e7, 0x2000000008000004a864ba6392ffeb4d4ee25e8, 0x800000000000012a68325f3ab4d6e25e7, 0x2000000000000008025f0dbdcaa35ea, 0x40000025525d31c9476ee5937fbeb5ed, 0x200000000000000002aaa1aaa592e955d6a35f4, 0x1000000000000000ca1605fc1b5f9, 0xaaa9fca467bfebd6e25e7,
0x15550ca4a6bf9dbd6a35e8, 0x15553f9480bfebd6e25e7, 0x2aaa7f2919f291e25e8, 0x46e3f0412cabd6e25ea, 0x54a0c9c39f754855ed, 0x46e3f012cabd6e25fb, 0x80000000000000b5533a4ab2aa937f0c14eb5fd, 0x46e3f04129dbd6e25ea,
0x80000000000000f50c9412773aaa3feb5fe, 0x1000000000000016aa7f292aeaa4df4ecaa0dfeb5fe, 0x46e3f0129dbd6e25ea, 0x46e3f012ebd6e2329, 0x2aa62b46d73abd6e25ea, 0x2ae2dcb64c635caa835fb, 0x9d4158a0d5244e5fe, 0x1380c20f55520f95460a,
0x212aa7f3f65df1ae9feca82e260a, 0x5600a4940c554614, 0x329052b08552ebab7e1f6a3624, 0x46e3f0175bd6e262c, 0x8dc7e0820bd6e25fd, 0x825d26e665cd7edd764b3776f2a0afbbbb624, 0x8dc7e020bd6e216d, 0x40000000000000039d0b1bdda2b329,
0x15554aaea80bfe96d6a0b5e8, 0x2000000000000000032a07ead9496d6a35f9, 0xaaa54a7cd8015fd, 0x2aaa955d5012e96d6a0b5f4, 0x8d3e020bd6e22d4, 0x1d02e2c1253624, 0xaaa6fc040525632, 0x11a7c0412e22d4,
0xa8d6d20252d6e25f4, 0xa8fd20252d6e25e7, 0x15553f9dd017d356e25f4, 0xa8fd202e256e2431, 0xa8fd2023d6e2431, 0x2f267d32d5a53b28aa0b5e7, 0x2a59d9155ab72aa8360a, 0x2eaa67dd055a515d6e25e7,
0x80000000000002c084a68fc3c8260a, 0x5d54cfba08252d6e25e7, 0x2f294a92bf3b485271, 0x2948aaafe928d6a3632, 0x2eaa94a83257f15d6e2632, 0x24a94a1ae06562b635, 0x5d54cfba0252d6e2271, 0x2aa7f3ba0823356e25e7,
0x8fd2023d6e2271, 0x22aaa9fece80bfe96d62b431, 0x4555535ce80bfe96d62b431, 0x2495c58015e7, 0xa925483292875e8, 0x115554d73a0216d6a0b431, 0x2aa7fb3a0ab412a82a0b5ea, 0x1000000000000016aa7fb3a0825d2a82e25f4,
0x15535cea99e6542e7a82e25fb, 0x800a48ddfcfcd470bf993fa2b632, 0x118e0252d6e25f4, 0x554ff674104212a82a0b5ea, 0x118e023d6e2431, 0x6529017fd05255ea, 0x653ba025d052a35ea, 0xaa99f74041052a0b5ea,
0xaa99f7404052a0b5ea, 0x190202e1b05255fb, 0x231c0412e2224, 0x1553f990f9f06d6a0b5ea, 0x151aa00b0e632, 0xe850acfaa90363d, 0x19500b2a2c846a03c0, 0x2aaa275656d3fafeaad752e64c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0x55544eacada7f4aaad752e64c, 0x10a64fb364f, 0x80595472a8006658, 0x82551ba92414e65b, 0x1553dbb5b07a377d82a066d, 0x15533df8f9f2d6e268b, 0xaa9fcca4aaa69f9554172bb69f, 0x8007a85faa106280,
0x8031215543a84042066a4, 0x41894c95543a84042101546a7, 0xaa9fcd83fd9db0d6ea06a4, 0x554fe653baa1359f9554352e6a7, 0x2000d42c08066ac, 0x1553f9b06b9db0d6ea06a4, 0xaa9fcca52a359a7bbbb6a7, 0x1b979b06b9db0d6e22c6,
0x470d125514c2a8056543256ccce6a4, 0x1bb9791854b3b32b2a4826af, 0x764a509bc803c126b0, 0x8a0095f1a9fbca6fd4a52c964ba19926b5, 0x25dabcbcda54a5995950a4190e6af, 0x2af2f37f2e56cea87ec1966af, 0x4002f65543a80066c5, 0x540d1b3ab3b2001ea9d901f7,
0x12a82f772f36a35ddcce9aa77b51f7, 0x1241c0000024ce21d, 0x11c014698557b54614a40e6ca, 0x2003565f772f36aa52aaeccac964324ce6d3, 0x8000f8d42a68caaba56c80ce6d6, 0x2003565f6af2f36a92aaeccac964321bcbb6d3, 0x2a0787a801faa0628e, 0x97772f367596675495bdfe1f7,
0x2379bf91e256e21f7, 0x46f37e0e256e228e, 0xaa9eddad8bfa377d8222af, 0x1035553267775d098755f2d790e2c6, 0x194b9654aaa364a6823c0, 0xcea574609b7b560e, 0x470d12596a9e5a509ab2a062b2, 0x6ee56eced0dcea92b74e2b2,
0x32aa993f2e95e68222c6, 0x47f7e286256e22b2, 0x2008a5514ed5e7ed5f7555ca1595092190e1f7, 0x47f7e0e256e21f7, 0x2aa7f2079f06d6a0b2d3, 0xaaa82a524e10d50e5ea, 0x20016555d57df9352a5653a190260e, 0x2280343aaa05ea80668b,
0x43001d2bd4a81004660, 0x6d5f7e4d4a9595995d0c8414e660, 0xaa99d6765ab9f2d6e23bb, 0x15533ace8ab9f2d6e23bb, 0x47e907f2d6e22d3, 0xaa9fce85be9da6d6a0b3bb, 0x1555140610d50e69f, 0x15533ace83d9d356ea06a4,
0x15533ace83d9d356e26a4, 0x15154a698066af, 0x8fd20e256e23bb, 0x2aa7e50b7d52d6e26a4, 0xaa9ae765ab9f2d6e25ea, 0xe804c3d5d2876b5, 0x15535ce8f9f2d6e25ea, 0x193f285be9da965aa0b6d3,
0x2aa6b9d07b2256ea0660, 0x2aa6b9d07b2256e2660, 0x118e0e256e25ea, 0x4b038656438400dd4660, 0x419b3a1ed9026d3, 0x3ea19b57b91567742aa15d0aaaee153, 0x15533df8f75952d6e2153, 0x42f65543a80061fd,
0x207ac82aa3c34a9025d0, 0x4006765543a80061fd, 0x80032564394029025c7, 0x3b3215552866d4208eca90228f, 0x64c6aa7979b55d04765dd0228f, 0x2635240006a6e5c7, 0x577754aaa726c90035d0, 0x1bb979b0d57952d6e26c5,
0x46f37e0152d6e26c5, 0x554f6d5fe5abb952d6e26d7, 0x2003bd931aa9b54a0556540df16f4, 0x33255531dabfb96ab2bb20a85f16f4, 0x8ed5fdcb5595959d2a842152e701, 0x23fbf90952d6ea0704, 0xa82d0abb9d5f752ad7f3705, 0x1000304aa0565652482270b,
0x23fbf90952d6e26d7, 0x554f6d5fddebb952d6e2704, 0x47f7e0152d6e2153, 0x200000000000002d54fe4086f55f5b2ad4eb704, 0x85ddcbcfae83babbb2d94eee5d0, 0x157979b2bcf75766df29d905d0, 0x1b979b0db772d6e25d0, 0x2492b32d0ea7c6a3704,
0x540f217b72d6ea0705, 0x155554c8403c12523, 0x5f564c6aa1940aaaaa80670b, 0x803476aa1c2aaaa80670e, 0xfbcadd815555d7192ab210ce70f, 0x1006c955432aa8004710, 0x4005e95f2a5000071f, 0x23fbf91a12d6e2705,
0x47f7e0a12d6e2720, 0x8d4bf6bf729c9323796721, 0x7fdc60dabba8cf7d6c11be11f, 0x11a97e5afd72d6e2721, 0x65c7ba7ab87566d231722, 0x23fbf90d2d6e2705, 0x47f7e052d6e211f, 0x2681433b2aa1d4009d4720,
0x1002542b3b2a164c8065cc, 0x13003c3abb23c01495aa0226, 0x21002d7757643c08065cd, 0x1b979b0d7593b0d6e212e, 0xddcbcdaae82952ee8414e15a, 0x46f37e013d6e212e, 0xaa9eddad83d7d77d82215a, 0x400b55959595953caa420412a95aa0226,
0x23fbf05d3d6e2226, 0x554f6ed6c7ddb97752ab82215a, 0x23b575b708757373b0e46e228e, 0xaa8ff4211ed54fcaaad7b528f, 0x23fbf9093d6e228e, 0x2aa7b76b66bedc99ab7d415a, 0x554f6d5fdcdd5793356e215a, 0x47f7e013d6e212e,
0xfbcadd815555d7193290ce153, 0x47f7e03d6e2153, 0x134aa2a81c50215a, 0x2aaaa55908001226, 0x8001baa82aa0f567752199fb3b28f, 0x800b09547480062af, 0x2005992aa87d4e6a6aaaa8062bc, 0x47e990d2d6e228f,
0x555451897d5095d6e22c6, 0x8fd2052d6e211f, 0x8fd3201d6e22d3, 0x15551466ebeeb5d6e25be, 0x52266c32e9055cc, 0x1554e8cddbbb0d6e25cd, 0x8fd203d6e2271, 0x2aaaa0840e45025cd,
0x8a00d92aa87d7e41aca94502660, 0x8c790d2d6e228f, 0x118e052d6e211f, 0x118f201d6e22c6, 0x66c32e190566d, 0x2aa28cddbbb0d6e25be, 0x118e03d6e25be, 0x6765543a80066b5,
0x8e00156438a90026c5, 0xac8040bbbaab27990a900239b, 0x8001fbccccdad21990552559439b, 0x234fc8ff78ee239b, 0x469f91fe0ae226c, 0xca6fe4bdb357352e26d7, 0x400e1959d5d48c0aaac806701, 0x1b5792ada86aaa1bf2de4250720,
0x8d3f21a08ae26d7, 0x8d3f21a0ae226c, 0x20000000000000800000000000000000000000000000a9246eaa021aaaaac8181705, 0x8d3f25818ae2320, 0xba95dd4cb2150aaab20c866a94e202, 0x151e8500aab32a0c1bb21812cc, 0x2eab7532c8542aaac96565ae6a94e202, 0x6d5e665540aaa8755565ae6a94e2cc,
0x17dbdadd47081d802371, 0x8d3f2068ae22cc, 0x10c837b004371, 0x11a7e4002e23c3, 0x3a94b899f352a0b506, 0x80000052946170752e26d7, 0x20000156529712170752e2720, 0x20000155552971217352e2506,
0x149402c51b720, 0x20000001495a51dbfcb52e2721, 0x11a7c012e2506, 0x2aa7e52871a9d97cea3722, 0x200000000000000003e6f2ba7aacc83732f793726, 0x80000000000000007553f995d3d56655b6baf2177726, 0x40000000000000003aa99f75543cda9bf5c6e2726, 0x2000000000000000d54fcbb25acebeb67462727,
0x2aa67dd908e35352e2726, 0x2aa67dd908e7352e2733, 0xaa9f94a5ebea9d9752a3722, 0x157f0a95c5d73f6a8ae26a4, 0x16aaca073a, 0x6d4abaa6e3aaaaaccaee8f5e4250744, 0x4000006a5d553b1d55566575d3af217f0744, 0x4000006aad55d909e664327dfb777744,
0x15535aaec8479b50752e26a4, 0x15535cec8479b50752e26a4, 0x2aa61ec879b7b052a3722, 0x115640033f726, 0x2000000000000000d54fcaef25ebbbe9665e2744, 0x15535cec8479b5352e2744, 0x1553d3e8fb37175e2746, 0x2aa6b9d908e350752e26a4,
0x2aa6b9d908e35352e26a4, 0x118f211a0ae26a4, 0x65410cb436353522b733, 0x1956a84ba5f597352a0b744, 0x118f21a0ae226c, 0x7d4ff3525748, 0x40b899575d0522b749, 0x40b899575352a0b754,
0x2aa61e8fb90975e2746, 0x7d46bfd25755, 0x554c3d71235d052e2749, 0x554c3d71235352e2754, 0x89997352a0b75e, 0x4d1fa813573525768, 0x2ae1e9c9b717de276a, 0x231c0a0ae2754,
0x2aa61ec879b33d2e2722, 0x554c39590f72105e2768, 0x118f21212e2722, 0x2ab6a7951f6e0de2727, 0x231e4002e2775, 0x540b899b31e52e2777, 0x2aa61ca8fb90a65e2746, 0x554c3d712333d2e2746]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x231c018ee2749, 0x231c012e2727, 0x84b2053eb7a01746, 0x10a417e306746, 0x19571e44bdaebd65768, 0x1548361c21492176a, 0x556d3f224214b861777, 0x1483261c214921777,
0x32ae3c897b0bd653da, 0x2b2bb321b0e5b0572177e, 0x77524a40976782, 0x400000000000000003b205664d50d65783, 0x150aa59d92aec89b6795, 0x2aba6e6a75155565ed6dd6bf6795, 0x152c94059367ec, 0x195771fc897b52d6577e,
0x32aee0c897b52d65301, 0x32ae3c897b52d65768, 0x3ba59c16b5c376795, 0x2309d54e6c2a1353b5c967ed, 0x764129412ed481d, 0x195771fc897b3d6577e, 0x32aee0c897b3d657ed, 0x1d6954b180181e,
0x14aa840957826, 0x4eaf7e3d285827, 0x32ae3c897b3d653a4, 0x193971fca417b5515a53da, 0x15539709fca417b3b6a83768, 0x19b71fca417b3d653da, 0x10c843ec201768, 0x54296a5552a012f828,
0x19b71fc897b3d6577e, 0x5250a9cd803f5767ec, 0x2ab6e5d912f6178617ec, 0x43250bb5516c721829, 0xaab6757c7957f50e46583d, 0x5543b3b37ea5957f50d72183d, 0x336e10ca417b52d6583e, 0x336e10ca417b3d65840,
0xaa9fc866523f7b5515b21829, 0x1553f4cca7c6191d721849, 0x554ff656652ad7b5b0572183d, 0x336e0ca417b52d65301, 0x336e0ca417b3d65301, 0x52e1a854b0682829, 0x336e0c897b3d65301, 0x1b4da8aaf72eae54837ec,
0x3363c897b3d653a4, 0x400004aa847918213b08ec2aa16bb, 0x5f7433ee7875eaf6f36eb2a1f97d2adbe1dc, 0x10d995773b959995503dd4d6dd3aa06288, 0xbeca86555dcf0e9cdd4d6d4e6dd654325d4aee288, 0x83baaaaa12a8f08c29b91ad44aa, 0x11e8665dcf99d57773d5b79b75957b3befdaee5e2, 0x1557709adbb8ed2e0a4365286,
0x4b22ec92191c1002288, 0x7de574ab206de4f52eaf6f36eb2a1f97d2aaee1dc, 0x7c7a55136f26eef36eaf6a736eb2a1f97d2aaee1dc, 0xb87ba14800053b1, 0x32a6fb32dd4a4323e9520b456288, 0x19537d3b56ea5c6199d1e952109dc5571278, 0x336e3f017b0bd651d5, 0x336e3f017b3d651dc,
0x336e09e37b0bd65278, 0xaa86642a4a85ec201286, 0x152403c56288, 0x151606c1215452, 0x852bfd01954aa, 0x66dc21017b0bd65286, 0x66dc1017b0bd651d5, 0x10a57e306286,
0x1550946fb4daabbdb21561, 0x1277c1185564, 0x1d25542518b7d7055cf215e2, 0xcdb975ded09e82bf5462c, 0x336e09e37b3d65278, 0xaa8a32cf6aa0257df, 0x19b72eb8b09e8239f547e0, 0x66dc1017b3d651d5,
0x66c7017b3d657ec, 0x55432991332178617ed, 0x86536128c125383d, 0x2aa19bf91c7250d72183e, 0x80000000000007432098e19db05653840, 0x1d70c37c173849, 0x564321375530ca27d6184b, 0x5323990ed6b861857,
0x14940eadb1859, 0x336e3f91213d6577e, 0x66dc191210bd657ed, 0xa9212743c1684b, 0x1b737a96309b6bb4857, 0x1550ca55471aeca86b9953859, 0x66dc1551c613a5615859, 0x66dc15514c613d65859,
0x66dc1914c613d65859, 0x15509755642a5999f0572185a, 0x66dc191c613d65859, 0xbfd425504c8f2393e85a, 0x66dc191213d65301, 0x66c791213d653a4, 0x66dc7e0213d651dc, 0x336e09e309f61f662c,
0x566adb82ee1412156bb, 0x66dc13c613ec2585a, 0x400416899, 0xadb82ee141c72189a, 0x36e0a8326309b6bb4857, 0x66dc13c613d65278, 0x66dc10109f61f660a, 0x1550986f7a1074dfa99562c,
0x15509bdd4708654dfa1559562c, 0xcdb820213ec2560a, 0x2aa12eba8e1990be472162c, 0x19b728c5cce87239b46bb, 0xcdb820213d651dc, 0xcd8e0213d656bb, 0x336e3f91c63d657e0, 0x336e633acb2f2106472183e,
0x336e0c8e31ebf683d, 0x21700195857, 0x66dc191c63d6583e, 0x15d1cc9d54e6c2a13539f45550c859, 0xa94326a752ccacc9aad7f4590c85a, 0x878654a03a802aeac134, 0x865527a9d6be13506aaeac134, 0x22c3ad550d257d4d008af,
0x10e8a7a9d4555d353744e8af, 0x19b71fc896abec25859, 0x336e3f9120bec2516d, 0x1d0ceaa537d0bc1b2daeac70d, 0x336e3f9123ec2516d, 0x10acaa675435adeea1680e2d4, 0x66dc19123ec2516d, 0x170d7231c7212d4,
0x20000000000000012aa1154a150cbfabe4654e2, 0x66dc19120bd652d4, 0x9336e90979b1e47214e2, 0x2000001b71bcaa98e1938323f73659, 0x336e0aa891ebf6659, 0xdbfa9cef556432e104365370d, 0x336e0c891ebf6659, 0x210079577e,
0x66dc19123d65301, 0x5543eb5074e2, 0x5fed55ee40172c659, 0x20000000000000015cceb632aa8d97547ed, 0x5cceb63793ad7217ed, 0x1758165383d, 0x66c79123d65840, 0xaa8417246f205721849,
0x66dc1724729125859, 0x540bb863fb1d65881, 0x2aa105cea9990a9a155768c6, 0x545ceba8ae106c2aa18c8, 0x2aa105d6a59970836197548c6, 0x5564bb51a58d5, 0x2aa105d4ea5997083619b48c6, 0xaa8417247e106c3218d6,
0x66dc13c63d65278, 0x52a155da9854aa12aae944aaaae2d0, 0x134aa529ca0024e1, 0x9d2a155da9854abe6555d0d5902d0, 0x2e00596aa8bb2a32fe8c303849, 0xcdb8202e25651d5, 0x52519cb2171bd612b881, 0xcdb82020bd652d4,
0x66dc1d0a3d65881, 0x5543c8c1970836155768c8, 0x55420bac21970836197548c8, 0xcfa98751b218d6, 0x55420ba9c2197083619b48c6, 0x11b801237b48c8, 0xcdb82023ec2348c6, 0xcdb82023ec2516d,
0x139675608260a, 0x66dc03708b6399348ec, 0xcdb82023d658ed, 0xcd8e023d65906, 0x777554a9047861907, 0x1594aaec8975bec321909, 0x4000000000000091fc9aa5970dbd63490d, 0x40010000000000000266fe4ebb1badf239b490d,
0x463c8975bd65909, 0x8c79120bd6590d, 0x55652aa714083619355490e, 0x100000015594aa94d769483619b490e, 0x10000000000100000015594aa94d769482b9b490e, 0x37a7a54582b9d3917, 0x8c79123d65907, 0x118e023d65917,
0xc8490e02b9b4919, 0xffac0237691a, 0x543254aca8b0565391b, 0x554320b57224372191e, 0x1950b2a03e0291f, 0x5554320aa9f225721921, 0x554320b57a143721922, 0x495a4035d6a6f4651cb923,
0x3ae4be801e9d00932, 0x66dc7f2a1805657e0, 0x2aa7e4eaaaa8b0565923, 0x12dae571b202b96b934, 0x55555a50f6a644942, 0x66de7774b69b233d3b944, 0x10b36f3aee1ca143612b958, 0xf9321d6403cb960,
0x336f3ba0d4a143612b932, 0x15512aa35c00958, 0xcdbceee8ea50b3362b881, 0x10f72addb97df0b0677d43369e, 0x21900dfc00d2f932, 0x801d033aa03aac806944, 0x19b77f770f552164650b69e, 0x2058c6f2a80eab21e98ab6532934,
0x19b72ee9f552164650b278, 0x6e433a16033237669e, 0x11614a401c16881, 0x2aa19dd0d5557764d991bfbc932, 0x4bb55b79d039d0b33ae1934, 0x87bd70ee5cae6ac8142c963, 0x21ef41993979d771d640b2391c968, 0x13b85fd92d6523e8396a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x40424d4932b2a1ca81f8296b, 0x2ab6f3ba11caaeec9b2575c932, 0x1b1b94f5555590199b95c934, 0xcdb832a180565278, 0x554fc971741056583e, 0x106774958cdf673cc932, 0xaaa677545254df6350bcc934, 0x1550c82a61fad412caaebcc934,
0xaa864154ac043721963, 0xaa8641530fc05721934, 0x66dc67517c05721921, 0xcdb832a00d65278, 0xaa866ce628405721921, 0x92925e1d04963, 0xaa864bae1c8a60cdcaaebcc932, 0x554320b9f7c0572191e,
0xaa864170fc0572191e, 0x1992a4b2e02b96b922, 0x296bad492aae9ec932, 0x102001d6c870000968, 0x418025554b3b72e39f3398ba142c3da, 0x1004e964eee5c6abe6735b6bb809bacfc3da, 0x66dc7f201d653da, 0x2aa15595d1e033235769e,
0x55433bb26140572169e, 0x15243c50691e, 0x3600590940bd000921, 0xcdb83201d6583e, 0x55544a8bdf17421922, 0xaaa89530421bec32196a, 0x2aa3577563aedc6196b, 0x15ac976aa196c,
0x3369f950c1bec2596a, 0x49492bd1e92b976, 0x2aa0b5526efa51e92b984, 0x155ff6a98210db7732198d, 0x80000000000000018468259550eb990, 0x1952aa9e54b24acc806998, 0x200d533aabd23640a6e99a, 0x3369f950c1bc72599a,
0x744c9561aae646199b, 0xcad8d4fc3d0ca8d527b9d399c, 0xda95c234d99e, 0x2ab6a5f08e557776de1f5372b99f, 0x155b52f8472abbbb6f99f56b522, 0xcda7e4769df336a3522, 0x8001fa9c9cd44cceaab8eb90eb590, 0x1555533c840e418399f,
0x40025556c6a7eba970e9df33ae1590, 0x5556c6a7e1aaa874ef99d7769a0, 0x2aaaa9550a86aad1b2b59a3, 0x1282003970407d04104a05d8, 0x42a00020854d1e55aa083b202c0, 0x137000eb642a680c1025d8, 0x3369f950c1bd652c0, 0x3369f95304037325522,
0x3369f950c037325522, 0x55416a982158f37321590, 0x2a32d54f0bd83373215d8, 0x1bd2ade47219a0, 0x12daa59256664105ae19a5, 0x66d3f2a1804725590, 0x40052ddabca9546b7ba192f4bd05d8, 0x336a53a8613d836f7215d8,
0xb8215a9af7219a5, 0x66d4a750c20836f7219a6, 0xa8cb54aceafabbb95c9a7, 0x155f2d54f3d83337219a7, 0x66d3f2a180565590, 0xa8a95143f264217e0, 0xaada97e553be9b558c219a3, 0x19b4fcaa41dbc7259a3,
0x155512a95ae557373219a6, 0x19b4fcaa46bc725922, 0xaada97d4df7f570e6c19a6, 0x556d4bf2bff4dbe6c219a7, 0x4bfeb1e47219a8, 0x3369f9502bc72599a, 0x3369f9502bec259a9, 0x554e54aaae1e4aa4829af,
0x556d4bea99df71dbe64619b7, 0x151aa1916c009ba, 0x9f5ca01b9959bc, 0x19b4fca8641dbd659bd, 0x55544aa9561be64619c2, 0x19b4fcaa41dbd659a3, 0x2b273f215041f71e4659bd, 0xa8c755375dd185d552b639d39da,
0xcdfa5554cfa4cbe46539da, 0x10f677ab2ba83b9d39db, 0x19b4fcaa46bd65922, 0x556d4bf2e597f4dbe64616ca, 0x1d04ba0946066d6, 0x43a3bce8058209da, 0x8025552aa7957f73d74ba928209e2, 0x19b4fca85dbd656f4,
0x566fd542ba097df57336599f, 0x1095d4659e2, 0x3369f9502bd652c0, 0x470e8674fd54cdf554d99f, 0x4737e7d54cd79952d99f, 0x435ab4156d9e3, 0x3369f950077325522, 0x239bf3eaa66adceed9f4,
0x66d3f2a00ec25522, 0x19513feb1f8ed7929f4, 0x555414a8be7b0647219f5, 0xcdfa55553a78337259f7, 0x11ab1d547219fa, 0x15152a2a4e029ff, 0xcdfa6553a78337252d3, 0xacdfaa85653a7dd0646539f7,
0x1155467fb9a56ee59d3a0a, 0x20022655a79568004a10, 0xac00d2cbd5a00a1a, 0x3369f95482d652d3, 0x66d3f2a00d654dd, 0xaada965ec2cbba9219cee9db, 0x3369f91c1bec2596a, 0x556d4bf26bdf4dbed219db,
0xaada97e4c7f4dbed219db, 0x32a24d6b1caaa429f29f5, 0x2036c8e5e399f29f7, 0x752d7708f614859ff, 0x3369f904bec259a9, 0xaada97ed7614dbe5619db, 0xaada97d5d6b71dbe5619a6, 0x556d4bf6b5cdbdbe5619b7,
0x42eeb74ed0049f5, 0x4003aa9557a40126e9f7, 0x151de56c6a736e39eaf84cff7321a0a, 0x477d391bc856e55f098ed547219f7, 0x1002caecaaabd217406cea1a, 0x66d4beaebf7bd9e864659a6, 0xcda7e5a6bdbd659b7, 0x19b4fcb41dbd659a3,
0x19b4fc87dbd656ca, 0x159bf550d8a5cbe465271, 0xd9fcbec216d6, 0x100b092a001720cac21d, 0xacd8d4fd5d61dccbe46521d, 0x654b27952c8004966, 0x19b4faab4d0bd65109, 0xaaa9c8d4d6c3cb9d9d86e4ed20c,
0x564e46a6b62abee65ee52ed20c, 0x19b4fcb4d0bd65109, 0x19b4fcb46bd6520c, 0x1d4b54dcf1caaa7c72121d, 0x3a1755a4eca4c65271, 0x3369f904bd6521d, 0x555414b5635572c3212b2, 0x42cfa8ea79f23c0,
0x555532930a35b06c3217ec, 0xbc7e539bbfac6015c922, 0x17daaf94e6b58d55f56595c922, 0x2abf76730a35b057217ec, 0x80c95472a8006922, 0x835dda96ccca99d54dedfed55ce7211cd1967, 0xbed57ed5ce6bb085d5dfa195c323, 0xc96c7e51e854a1ad1cc99f,
0xbed57ed5ce6bb085d5ded95c323, 0xc95472a800699f, 0x155fb5739ad67b05721323, 0x65c2a680c1029a7, 0x10401aa5597a40800caec9b7, 0x66d4a730a7b0572120b, 0xb565d055c321323, 0x32a907df8fa3e3c0,
0xcda7e5b619f617e7ec, 0x19b4fcb9ec33ec257ec, 0x19b4fcb6c33ec257ec, 0x19b52fdacabd0554659a5, 0x74b263b52a55f7cb1e47219b7, 0x2ff53952a9565729b2b3e9db, 0x3eb6a54aec233d05cc7219b7, 0x19b4fcb6c33d657ec,
0x2aaa0a5bbe33d06c3219b7, 0x19b52fdacfd0554659a5, 0x19b52fd8eec13d05cc659db, 0x19b52fd8e7413d0646512e, 0x19b4fcb4d3d65109, 0x107556d4b6b2d59f5b35d04617612e, 0x8a101cceed197, 0x36494c9280228e,
0x3369f9682d6512e, 0x401262d3, 0x292aca023a4, 0x15354354017ec, 0x2f50965080069a5, 0x10a01a90e806149f7, 0x15b4592a80003a0a, 0x132ca90a8007a1a,
0xa8a03c8fae6a25, 0xb9460a41126a2e, 0x545990aac8b05c7a34, 0x54599085aae47a35, 0x210616c7a37, 0xb941a41126a2e, 0x40000007aca817707a3e, 0x2a681c200a3f,
0xb942c1126a40, 0x400000f5142aa4350426a42, 0x261287aa94db9e6a44, 0x11db4554801a45, 0xb940aa435026a42, 0xb940a8750a6a42, 0xb9428750a6a42, 0x97211564001bcba44,
0x15b559786742b66701e14a56, 0x5ca7ba40e6a58, 0xb942870523ba45, 0xb942870526a45, 0xb942871266de, 0xb943404e6a42, 0x151541ac1c216a45, 0x800000000000000000000000aa2a94b26b48efae6a58,
0x15535aa9326b782fae6a58, 0xb940b1266de, 0x213d864fc2a52fdbbadc632ba42, 0x4a3072f1235a45, 0x4a512f1235a56, 0x4a1af1235a42, 0x4a1af126a42, 0x2af6a14eaaaa8b0461d3a45]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x940b05216a56, 0xad74d7f91e553a0a2ca58, 0x20000000000000048068061a5a, 0x4b35fe47d4e89dd52ca58, 0x4a781d1216a58, 0x4a78d1216a56, 0x940b1216a56, 0x5c2f4ac9ee05a58,
0xa8408b126a5e, 0x9408b126a34, 0x80004802802a5e, 0x40000000000000051564755599f4c854e6a66, 0x46990ab23aaaaa806a69, 0x259a593d2d126a70, 0x40400a8dc03555002a80, 0x40e593d2d126a85,
0x202094ab8c03555002a89, 0x8e005555546e82a8c, 0x2593cbb126148, 0x269bee9dc0b004a66, 0x205774035d000a85, 0x101e964bed12108100a8e, 0x26f0ef9da1ae840e82a8e, 0x2f0effc89755550af972ba6a8e,
0x80000140000000090eca9fce8392cf94b6ba35a8e, 0x20000000167aa80eaaaaa10eed4295a98, 0x372b2155166aaaaa806aa5, 0x400000002c7a1b2dacd5595990eeca95aab, 0x134aa50a8007ab7, 0x400000a000000000002654e6ac1, 0x2134a1cbb126a8e, 0x1289018efd64cb6b1332083ba6332,
0x20000000163b1d96d66cecca6cbeee35332, 0x134a1cbb126a8e, 0x564201aaaaa806a98, 0x4a1cbb126148, 0x9401b126148, 0x16b406484a8e, 0x150952a34e02ac5, 0x2196403126a70,
0x21940b28a6ac7, 0xca99f41e9540422cacf, 0x940b126148, 0x2a2864e0026de, 0xa8ab29b0051cba34, 0x1280066a42, 0x2000000b1bb853c26a70, 0x290011c26ac7,
0x14852090e6ad3, 0x11b85c249d4c277ffadb, 0x14a8a700322cadc, 0x1492090e6adb, 0x14a4090e6adc, 0x12a805d0e6ae1, 0x2550010e6ae4, 0x219177657af201ae5,
0x290010e6139, 0x9495d903adb, 0x16cc8164afae5, 0x150c954021386af1, 0xb805d0e6af1, 0x10000000000000000000000007f9c7e6af4, 0x10010e6903, 0x3a06770969be2cafa,
0x15c8f2bcfe2cafc, 0x5526380abe6afe, 0x55263850be2cb03, 0xa49b570532e82b06, 0x8aa9092bcfe2cafc, 0x54012bd47e6afc, 0x1d3f5bd5463a9ce375cb03, 0x1551aa5d6a8003b0c,
0xaa8d90eaa95475590000eb, 0x2aa3d521547e60eb, 0xaa9b3aa01aaacc802b0d, 0xac92054aaa6cea87a3cabdb92102b17, 0x2a551f6a970deab2b208645dcb17, 0x2a9d00bd47e60eb, 0x54500bd47e60eb, 0x5402bd47e60eb,
0x14949590aa5300b03, 0x4aa14bdaaa81698a6b17, 0x1d700e6b1a, 0x4aa17dca81698a6b17, 0x231aa503b1b, 0x4aa17dca8178a6b17, 0x4aa12642bdee6b2a, 0x5448d79426b2c,
0xa8057a8260eb, 0x4007ce6b32, 0x9541e505ee6b36, 0x12a843ca08a6b36, 0x1db0016a83b37, 0xa83ca08a6b36, 0x12aa41608a6b3a, 0x774a17857da6500b3d,
0x7744c940f8a6b41, 0x1d951277dd4f8a6b06, 0x14b8066b41, 0x29282c6602b43, 0xeca8417418a6b06, 0x1d9500608a6b44, 0x3675b17fc76e100b46, 0x255018208a6b46,
0x471f43a2f8a6b48, 0x25500608a6b3a, 0x1500608a6b44, 0x27500418a6afc, 0xcaa42418a6b46, 0x19500418a6b06, 0x9542f1ad828a6b17, 0xa9cb0418a6b17,
0xa9c2c18a6ae1, 0x1500418a6afc, 0x150018a60eb, 0x1f70996f7a509d844cdb17, 0x4e6b5408a6b17, 0x4e123f8a6b17, 0x8108f401b2a, 0x154954023b83b2c,
0xdf80ba1a826b3a, 0x10cfe2c28a6b3d, 0x4fe2c28a6b3d, 0x9c2428a6b17, 0x154855402683b44, 0xa895d51642384344cb46, 0x954e3ea8b211c290a7dcb4b, 0x2555182fa050d2e0d1b4c,
0x12aae92aba64d80050c6, 0x1000000000000000000000000000005165654000c4c55b, 0xbac1e1574a655b, 0x85cba99d2b72d0d818082945, 0xe8b2eb7feaaf4be96d66642e1a1948, 0xcb53f2590bac96d756424c8611269, 0x5a9f92c85d64b6bab211566d211269, 0x2001eaaa03eaa806931,
0x4004000244c945, 0x24837c6155532cc840eaa806949, 0x2003b4aaabd27d928a18dc319d2, 0xc87e76642fa5b5d5908ab2aee30dc269, 0x1001edccaa9f84aaa9aeaa5d54afae4dc949, 0x10018d66554ffd21aaa9aeaa5d54afae4dc949, 0xac1e1574a6269, 0x800ee42aaa6d496eb2aa9f34555b,
0xa8409bc9d9bc91592, 0x800186d0612ed4ba6949, 0x2555d255654c1c80010c6, 0x1583c2a826269, 0x10940045c94f22c949, 0x6490ca80610009d2, 0xd834530de874815d0005d3, 0xbac1e778a65d3,
0x84ac1e778a6918, 0x80996aa65e90000949, 0x80000000000000dc9554ffd230aaabeaa5d54dd42ba52c9c1fc, 0xc85ac1e72d8a6225, 0x4b6a9550fa43f50a5edd4365ac9c592, 0xa555e91eafa843c673948, 0xac1e72d8a61fc, 0x36d505e90000225,
0x2a950caa9e642e5d8c14a2c592, 0xac1e778a61fc, 0x1b583c28a65d3, 0x1583c28a61fc, 0x83c28a61fc, 0x23b6f5a2f8a6269, 0x22836124af3aa, 0x2167b9b4ead263d9,
0x4157d228a65d3, 0x20abe7f8a688e, 0x130797fd0c5f7918, 0x1775fd04aba782948, 0x2095e10a9e57554b65555900978, 0x835b2d6c8700009fc, 0x40470101e0029fe, 0x2e1fb6a5540d2a80005ad7,
0x200f548aa0df25034ca90554a48a9212c, 0xb540004e400c8062ab, 0x5fc157c68a612c, 0x94157c68a612c, 0x2e01e9280d20022ab, 0x400597979f48543210aa806328, 0x2695a02e82031957a19045bd, 0x66c006a3d25924132a430e,
0x2694007413c251957a19045bd, 0x2d51a02b545a80065c6, 0x8001ce7ee19064d08a62ab, 0x80801321000030e, 0x201927f247c84a6328, 0x4e7ee19064d08a6203, 0x85a05d274662ab, 0x4157c68a6203,
0x9cd4aa8384a62b6, 0x64b260d53648a6328, 0x74d4aa8384a6328, 0x4a952542cfe612c, 0x4d4aa8384a62b6, 0x4e55a8584a6328, 0x82aa8384a612c, 0x82a8584a62b6,
0x44ea858a6328, 0x82a858a6203, 0x23df6458a6328, 0x2000007b8db7b3a0be543d3b1, 0x400000f718c9d14eeea4fd5bd, 0x47b94584a612c, 0x47b9458a612c, 0x829458a612c,
0x46aa8784a62b6, 0x274b8d08c66328, 0x4f1a878a62b6, 0x80a878a62b6, 0x3b6f2d0c36186fce1328, 0x41423cfe65bd, 0x4e7878a6328, 0x82878a6203,
0x10018a6328, 0x81bc0e65bd, 0x10d4a4af5c6, 0x20000000000000001f332aafb265cb, 0x1fb2fc3d265d3, 0x54a2a964ae1af63d, 0x4000fdb6ea2e420c82a4650, 0x800000000000000000001ca92fde08ce6656]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x1fb2fde0926656, 0x7ec0aa04ca6712, 0x3f65f80e65d3, 0x7fdd25ac8208526737, 0x10006485c900023bf, 0x3f659a094a65cb, 0x83ae2809365d75a, 0xbbb5d41a083267f2,
0x4bf659a09267f2, 0x3f659a09265cb, 0x3f65869265cb, 0x7ecb00a65cb, 0x525878e65d3, 0x42633b955392102656, 0x5259e0e67f2, 0xaaa84b0282a47f5,
0xa4b2a000bfcd7f7, 0xaaa84b00a67f5, 0x40000000000508060f8725488e, 0xac84b00a68df, 0x10aa4b00a68e0, 0xaa4b00a68e5, 0xeb64fc355504104a08e6, 0x52583ce6918,
0x66d273948, 0xa4b00a65cb, 0x81868526737, 0xca8208c68d4a4af978, 0x10300a6a08, 0xa42083c73e6a9d, 0x219fb0c6926656, 0x80000000000002941ed28ce6ad7,
0x420846347f26656, 0x7c3e002a9d, 0x42083c7f26656, 0x10000000000000000061b3e6414, 0x2000000000000000e68546801ae1, 0x84e3038ce6aed, 0x42f020473e6af1, 0x4203c7f26656,
0x24eca84d60872b1af1, 0x403c7f26656, 0x8e048ce6712, 0x83c08ce6712, 0x8078ce6ad7, 0x922404e68da, 0xfa429008e6970, 0x92024e6aed,
0x9c240ce6af1, 0x83c0ce6af1, 0x10004e6b06, 0x8e2c3826b17, 0x80523aa554a3ab42cb1e, 0x2382d57b46a141c269aa, 0x21b765e8269aa, 0x40f605c7e6b22,
0x9c92102b31, 0x4236ec3826b36, 0x436ec38269aa, 0x5202d49663b1, 0x434a7c8263b1, 0x49025c7e6b22, 0x869438263b1, 0x10040b8269aa,
0x100438263b1, 0x859c0e549aa, 0x100f4e0aaa840c554614, 0x52127926614, 0x8027926b17, 0x40352ab3b6d51214b22, 0x54c5b8e40e6b36, 0x54c5bac0e6b36,
0x5c5b86c0e6b3a, 0x5c5bac0e6b3a, 0x5c5a640e69ed, 0xa546aaa414ee1b3d, 0xa9875041466b36, 0xa98b041466b36, 0x15021041466afe, 0xb8b040fa0b36,
0x2a92412ff7b3d, 0xb8b040e69ed, 0x954fda5040e6afc, 0x890b48ea96801afe, 0x47142e721f5d50941c26ac7, 0xdb57e7f4c847aa10182b46, 0x46e691ecf8c0e6ac7, 0x6540050caa83c16b46,
0x13253a7397aecca82c216b46, 0x276f8207f72b6, 0x40612e75554b6555504ad3, 0xa800d50a8b504b1e, 0x4e58207f72b6, 0x808207f7ad3, 0xa41b8fc0e6b1e, 0x52dd040e6b46,
0x85d040e6b48, 0x1f01040e6b52, 0x4e58249e62b6, 0x80bac0e62b6, 0x101040e6795, 0x8489954c95c50481d, 0xa42240ea49ed, 0xa42240e68da,
0x754f2524f66b, 0x99c240ee366b, 0x7c30a4e0c806ac7, 0x65493bd30bed9366a3456ad3, 0x12e93ba732fb6e155bb3570fdb11da, 0x99c240e61da, 0xa4240e61da, 0x1004146a466b,
0x40100414664e6, 0x3ab034f59901828da, 0x1004146613b, 0x74a11326b6cb4c50b4100271e, 0x4030040e6317, 0x850740e671e, 0x81740e6664, 0x40ba954cb65497f9bd8da5012c4,
0x802696a471e, 0x10026d54050040ea466b, 0xa4050040e62c4, 0x80d0040e6619, 0x20295995590078643456138, 0x840170040e6138, 0x17802083dc0f63a9a61c3, 0x2005c0f659a6138,
0x41fce94d75b031c3, 0x8070040e6138, 0x10040e61c3, 0x6c199f0a185a0a4066128, 0x366334b65f1ae8000222, 0x106ca008581a627d, 0x86461a4066284, 0x154a8020d5c2c4,
0x20d94010800e6124, 0x206542c8381000128, 0x6ca0085c3c0466222, 0x6ca0085c3c066222, 0xbec1a9000ca627d, 0x43f650952869c0a6128, 0xbeca009c39c0a6128, 0xd94010b80026128,
0x5f60d481c06f26222, 0xd94010800e6124, 0x865412066128, 0xbec0286401e6222, 0x5f630b48013e6121, 0x17d8050800e6121, 0x6c1a90800e6121, 0xd8050800e6121,
0x86540166124, 0x86401e6128, 0xa8dc0166139, 0x80509c0026115, 0x8050800e6121, 0x20343ba01e61cf, 0x40687401661cf, 0x876c0026115,
0x8740166115, 0xcc800e6124, 0x430800e6121, 0x10800e6124, 0x15000e6128, 0x13000a6138, 0x1000e6139, 0x1535403d021cf,
0x1000000000000000b548540a0e61d9, 0x150b25dec94e61e4, 0xa9542a0aa859261e4, 0x4f25594c85853a0222, 0x9542a0aa98492627a, 0xc954016e5127d, 0x26000000000000000000381284, 0x76542a586408ce6285,
0xaa80a87742a3aaac80262cd, 0x10043b2a151d555458c32a4315, 0x11a101e0926317, 0xb98d42a0ab84926315, 0x1000000000000002d40046ab3b6, 0x5767433dad214e5, 0xea9542a0ab8485262cd, 0xda56c19d82eaaaab21f0ec54e6,
0xa9542a0ab8485262cd, 0x98d42a0ab8492627a, 0x1b56eab42a87a6285, 0x5406aae40c315, 0xbdb6aaee2baacacaacfca827ae51285, 0x2aa555d154d4907d66285, 0x8025676554e39d3256554a2b54a0315, 0x2b25553cabfb992b2aa515aa594315,
0x21b3674bd0025db, 0xa98d422a9a84926285, 0x7429dd24066315, 0x2f7eaca636412a45dd, 0x20e6b2993b32aa912a45f0, 0x9aca7ea53d995d057ea45f0, 0x98d422a9a84926285, 0x12c945930065f6,
0x33bef300660f, 0xa83ba155552f93fbfa0619, 0x10000007aa40948161d, 0x98d422ab84926285, 0x940be6619, 0x2a9b7506d646853a063d, 0xaa42a0ab84853a02cd, 0xaa7554795559f0fd6663d,
0x3aa9b02b2aa97584322c650, 0x3ea9b7505d5554685264e6, 0x2a90a82eb2ab95852627a, 0x7552a2d4504b3a64e6, 0x400000000005b00d0c85554db2102cdefdc3d299, 0x806932feb721752d4a10842b3a6299, 0x2a370aa65d74a908526650, 0xa8dc2a0ab8248526650,
0xa8dc2a0ab824926414, 0x2a90aca4fa7b08ce663d, 0x4ce1155d27592627a, 0x99c22aba408526299, 0x99c22aba40926299, 0x99c22ab84926285, 0x2670bb7e7926299, 0x1015280d866d62b6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x89559953fee57e162cd, 0x84aaa9eca7e4e57e12c2cd, 0x20835fe6d6a5536414, 0x9ad55532a7e4e57e12c2cd, 0x10003f51b856c9559d9684326414, 0xa8dc2a0ac9c08526414, 0xa8dc2a0ac9c0926414, 0x8000005aa4056814e6,
0xaa42a0ac9c09261d9, 0x2d50564e0437e61e4, 0x99c2a0a879261d9, 0x4000003954d50824e62cd, 0x2000000000000006dd06640a8fd613b414, 0x33a00f3fc63d, 0x4aaba086c273ab85650, 0x8f28154a51655,
0x152aae8bb7a06ddc6e3650, 0x3ba0ce858200655, 0x6e4002baa50ed141a9541fe, 0x2670987b636de154650, 0x99c22a879262cd, 0xcde8c01e16650, 0x10000000000000007938c5016154664, 0x6ca6e52f6655448266b,
0x20069dab53f5641052a15271e, 0x556c72a14ba41092a1471e, 0x12774c100676e, 0xcaa80f04b3a67f5, 0x337afa2abc10925471e, 0xc94c661abc1092545f0, 0x98e61abc092545f0, 0x66f462abc0925471e,
0xc9c6a0abc09254664, 0xbd80e54ba1094a2c7f7, 0x6f43aa0aba4086e68da, 0x4eda2abc086e548da, 0x4eda2abc09254664, 0x200000192a9d0b50618da, 0x10e16eab556d1c9852e518df, 0x55b2aa0abc08432548df,
0x55b2aa0abc083254656, 0xaec9f78df, 0x19132ba2ac8e10008f3, 0x98e2abc092545f0, 0x10187c0e65bd, 0x1192a083e8526656, 0x98e2a879254664, 0x925b40e671e,
0x98e2a821e926656, 0x4a635055562e8ce73950, 0x4c7505547e926222, 0x4c715547e926222, 0x205ed273414, 0x98e2a81e926222, 0x263071edc3f93656, 0x4ca3071edc3f93656,
0x2616a0a745ff77f2, 0x4000000000000002d60382ff3e6948, 0xa9d7d4175dd5d0575268e0, 0x4c271543349f71d9, 0x44cb47e81268e0, 0x4c71543349f71d9, 0xb41234e6948, 0x1d08138c1066950,
0x6da02cac5ab951, 0x4d7a2a8d1926950, 0x2194be6953, 0x4d7a2a879261d9, 0x800e39fdb3955, 0x98e2a878ce6656, 0x22c200d4026664, 0x98e2abc09261e4,
0x98e2a879261d9, 0x2531e50011fc, 0x12cbd6003222, 0x10000000000000001964a1286037e62cd, 0x4b2151543d7e62cd, 0x2b3805615f0, 0xfaa44ca82422c1b1, 0x2a3ebf640215d622b,
0xa8ea3ec8042a4614, 0x10f3a5cac80671c, 0x21d964a128ee1e548e5, 0x1b99d0b527cae32b951, 0x8e2a879261d9, 0x36599d094716575f31b2cd, 0x9666542502c262cd, 0x11a68016552614,
0x81268e68e5, 0x1048743c802a152951, 0x966654251c0a6956, 0x4b21551f554258e6961, 0x1281a48e69aa, 0x9642a129c78e6956, 0xcc947e954026961, 0xddc9425500e69e4,
0x2bad517cb33a8669ed, 0x1b7393e5a75669fe, 0x2d0a9742e55d0fe6a14, 0xddb45500e67b2, 0x9c000090090c9fe, 0x15954aaa9b520565540ad50ca2e, 0x5655aaa65957f732565540ad50c5db, 0x42eeb7400ed4998,
0x1b9bf7146a15d798a65db, 0xc9641fc0e65fd, 0x491552eb09d26a2e, 0xaaddfb8aa7a55f2d2627a, 0x6c7ee2a9e95402627a, 0xbcc006929600025db, 0xdaa99652ed53aaeaeeaf8e61fe, 0x6c7ee2af9540261fe,
0x1d2434f40027a, 0x127434c1062b3, 0x6c7ee2afa40261fe, 0x2baa12658e62ce, 0x2baa1658e62ce, 0x554aaba2a846a58e6605, 0x1b05c551c0261fe, 0xcaab400f3a5525fd,
0x1b1c551c0261fe, 0x100367c65977f91529502925fd, 0x19f19addfe454a5a92aec5fd, 0x200092402490c605, 0x27199d5dfe454955a92aec1fa, 0x3ea67577f59261525521fa, 0x6da2cac7015fd, 0x1b1c5500e6605,
0x2e75df70a8076ae161fa, 0xa401253ee51650, 0x2e75df70a81b6161fa, 0x2e75df3a81b6161fa, 0x54dd31a92528ca6a2f, 0x400d4eaa55dc3ca5b3abb22ca40, 0x10035eef32eaee5b9acc83b3abb2a0c949, 0x107d1f24aa4a16a45,
0x5ceba2a81b616949, 0xb83aa1281aae35970, 0x5ceba50a81b66970, 0x1286929fd791a2f, 0x2ed286929fd75a2f, 0x5ceba2a81b66a2f, 0x2b7eae79aaaca5dfaafea0ca2f, 0x2a73ebaa29ac8f65d59d51fca40,
0x8004ed54aaaf52802424a45, 0x4000090090ca46, 0x40002b7eaeea29ac8f65d59d52eca6f, 0x2a73ebaa29ac8f65d59d52ec908, 0x1533aea8a6b226cc32eea52908, 0x1001b832154abb8f90874ab3aa4a6f, 0x40063c856fd5dcb59990ae82b3aa529f6, 0xeaa5495f905d5bf3a92a7f,
0x20031e42b7eaeedf5999084f6b3aa5255b, 0x10019e15bf5776faccc8427b59d52ec55b, 0x42a675d54faccc84235b59d52ec55b, 0x42a675d54faccc84235f9d52ec55b, 0x4a06c8e69f6, 0x20f552ba787ec25d59d5dca86, 0x8d548540c126ab3, 0x2a675d51407ab2eea47f2,
0x54cebaa9f5956846bf3aa0c55b, 0x2a675d5141eb3aa4285, 0xab7542840e6592, 0xab7433840e65d3, 0x800000000000009006acafa0908, 0xab744840e6592, 0x43a0acac840fa05d3, 0x43a01b726945,
0x200000000000001e1d065564950473a0950, 0x840e6592, 0x4000000000000049c6ea81504afa05d3, 0x14b4063b067db, 0xa82d520b726908, 0x543f5529157a05d3, 0x10a6ac0e6908, 0x543f5a9157a05d3,
0x17b54004dc66950, 0x2b650dbad4879d94a40, 0x407ad48abd4c299, 0x80f5a9157a0299, 0x83ad48abd5b3d9, 0x2d075a90557a0908, 0x1075a90557a0908, 0x1192551dc66a40,
0x54684eda9d1826a6f, 0x1075a9157a03d9, 0x3ad4bdd7a03b1, 0x47875a91647a0908, 0x148213b686754bbe6a6f, 0x47875a19157a0a6f, 0x47875a9157a05d3, 0x43f5a9157a05d3,
0x2a06c1bb6abdf1908, 0x8f5a9157a0908, 0x75a9157a0299, 0x546b5a07f73b1, 0xa4ba1d93753ad73d9, 0x46875a915663b1, 0x2ba0d8c3ddad665d3, 0x2eab68f428abf7908,
0x2a13ad4ea566269, 0x54275a91566269, 0x29901ff5665d3, 0x5429991a1ad66a40, 0x4375a91566269, 0x2600000b04004d26a40, 0x40000000000000004c0000000781a6f, 0x217ad4ea566a70,
0xb96d0d6bf7a86, 0x42f5a915663be, 0x3a0c004dc6b1950, 0x2e3b92d0d669fd1950, 0x2e692d0d669fd11da, 0x3a775051a77e6950, 0x1494efa1753a9573d9, 0xb75a914d2b11da,
0xb75a9156b11da, 0xb75a915663d9, 0x75a91566269, 0x40000000000000000784299, 0x4e0263be, 0x12c0e6657, 0x1040eb122b, 0x40eb11da]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0x41c2613b, 0x11c29040e62cd, 0x749040e62cd, 0x47040e6269, 0x101c0e63b1, 0x40e61c3, 0x5647274aa246e6592, 0x2e90643a83452657,
0x4000ed42190eb213ba92795, 0x2a179324bfd292795, 0x65a7274aa29a6801, 0x11b95433327ea450452950, 0x542f240bfd292795, 0x4a9296754fd002956, 0x36a199b3468fd292a14, 0x32d393a557d1e6801,
0x542f243fd292795, 0x1480816a48e0, 0x542ff027d292a14, 0x372f0d2fc6e6a70, 0x4aff027d2921fe, 0x8fae04a8254a6a14, 0x2ff027d2921fe, 0x8b264e16a49c7,
0x5e01fd2921fe, 0x41d4320f56b5264b2, 0x1955283d4026795, 0x540450c96f000d26723, 0x433af2d9e401526723, 0xaf42e83d6800471d, 0xbc03aa0860002a70, 0x36f0157fd26180,
0x36f1e27d264b2, 0x36f03f8fd26180, 0x8049552aa099543640424332, 0x36f04bfd26180, 0x6de01fd26180, 0x2aba6aa81db6ca64b2, 0x4f01f4d4a6801, 0xeaec9bce0555642526961,
0x85e01fd26a70, 0x20b39c3d2cbf4d4ab1a86, 0x21ae92702aab23754a6aab, 0x292e94606f2497526ab3, 0x178d3f7d3a0abc, 0x36f78d3f7d265dd, 0x279714ad03e75cf1ad0, 0x179a13f4f526a14,
0x178d3f4f5260eb, 0x4978d3f7d265dd, 0x178d3f7d260eb, 0x801ae5a3c050522c5dd, 0x2f1a2fd260eb, 0xbde01fd2671a, 0x5e01fd26180, 0x10000b1325001661fe,
0x215c2000e6801, 0x25d3c61c04a6a14, 0x80002c3769e401526a70, 0x1773a5c015264eb, 0x80002c376bc015264eb, 0x100007d02d001667f9, 0x15032874038526a70, 0x800048b92a5c01526a86,
0x800048c96a5c01526a86, 0x8b739e401526aab, 0x545cec85c03526ab3, 0x800048c96bc01526a86, 0x845570a12e1d2a4abc, 0x80002c96bc015264eb, 0x800024b687400f261b0, 0x100000373bc015261b0,
0x10000036bc015261b0, 0x2011c28052a44eb, 0x37b2b126aaac8026945, 0x4ecfb2bc0a0526229, 0x1b786d433360b55852622a, 0x544ca9293d26761, 0x15586eee41c73d2688e, 0x105249cefbedd2a4945,
0x4ecfb2bc01526229, 0x22b743852a422a, 0x20a75a65f7852a488e, 0x989b2bc01526146, 0x8bb2bc01526146, 0x2fa780ca68526229, 0x10dddbc01526723, 0x10e8cf23c05d26761,
0x21a754aa87032b2b0aa85e688e, 0x10d95e123526945, 0x803af4f653a8e476db6ca6121, 0x21b2bc01526121, 0x4ffb28452438526723, 0xd95e3c1d26723, 0x956a5242526761, 0x15032bc6080d26945,
0x1b2bc01526121, 0x179e401526146, 0x17bc01526220, 0x41ecec85dca180854a671a, 0x1065a63425262a5, 0x65a63425262a5, 0x65e3425262a5, 0x82de3425264eb,
0x5e3425260eb, 0xbc180d2622a, 0x1032bc015262a5, 0x899b2401a64eb, 0x8992c8a01e6637, 0x12bc01526121, 0xbc01526180, 0x124e481a814a61b0,
0x44b85b1d235261b0, 0x8970a4c815261b0, 0x1f48024662a5, 0xa8a16824d4a62cd, 0x10414aa8750025bd, 0x3214015265cc, 0x214015261b0, 0xa93ee01e5522cd,
0x2505c08152636a, 0x643cacf8e01d4a63c6, 0x251c08152636a, 0x251c0152636a, 0x8f2580d2622a, 0x8f20352543c6, 0x8f20352622a, 0x11c0152622a,
0x22e4015263c6, 0x64015263c6, 0x1004976ae3559181db09ade16592, 0xc8a1501aa7a65d1, 0x100f0a240840ba1925f1, 0x200076aa9593f500fba12c6a1, 0x150640124bc71a, 0x8001daa98d564202d212c592,
0x80028d1ad35266a1, 0x100051a342526723, 0x4000ed55b27e012d212c761, 0x11b618e0d2165f1, 0x124aa0c80c504761, 0x200956aaeaa995e4228a0e4212c767, 0x11b6120d216592, 0x11b602d216592,
0x3602d216592, 0xc8f52403ca65cc, 0x117602d2636a, 0x134017264eb, 0x11403fe42aaaf04d080265d1, 0x3602dc66219, 0x4c03ff7312, 0x1003602d265d1,
0x3602d26219, 0xa8321453bb0a636a, 0x20e3425260eb, 0x4015261b0, 0x1b2468026219, 0x1d05c01a636a, 0x20c68026592, 0x64680265d1,
0x1d2ca4ab5dd, 0x2340de65f1, 0x20ecf0665f3, 0x20e4ce8026269, 0x20e3468a60eb, 0x41c680260eb, 0x4680260eb, 0x5c00b26269,
0x4900a6328, 0x12405866219, 0x405866592, 0x11c01a622a, 0x401a60eb, 0xac48b706612c, 0x1000000d000ad63b5f1, 0x80c092bd5b5f3,
0x10c003d5b608, 0x640334e6610, 0x1f09d40908526146, 0x520592bd5b64a, 0xa807bc363b669, 0x8019269d5b6a1, 0x80192bd5b5f3, 0x8016a7d5b64a,
0x47004693ddd5b656, 0x2a0b080d436a1, 0x40b86e118a671e, 0x8016bd5b5f1, 0x8e0161bf4b5f3, 0x131c01563b608, 0x55406b8e439f764a, 0x9caa39f4b656,
0xa8e01639f4b656, 0xa8e0b06dd63b669, 0x475013ebf4b5f3, 0x101f2beee3b669, 0x10402d63b5f3, 0x2097f7608, 0x400000000000000003dc6ab656, 0x15143a00e3b669,
0x1002d63b5f1, 0x543210f50e7ba92637, 0x2a7f213ca0e7ba2c637, 0x148ec24481669, 0x654fe42782a2ce2c71e, 0x9da8527940ba2c723, 0x27f21334a0ffa2c637, 0x9a866682cae61b1,
0xb866682cae61b1, 0x10b51640628640c637, 0x11a168016671e, 0xb86782cae61b1, 0xb82e5816ae622c, 0x74177081c7aee7a2c723, 0x15d6e85da7566723, 0xb8e582cae622c,
0xf8dc0aaaca5e4eeea5f3c55b, 0x3e375374f3182e2c5cb, 0x7c6ea68b3182e2c5cb, 0x100000000000000000000000034997f7723, 0x21540490526767, 0x7c6ea681ee2c5cb, 0x82ea682cae2c315, 0x170082cae61b1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0x10082cae622c, 0x190181ae2c315, 0x4701c7afee61fa, 0x47013afee61fa, 0x401fafee61fa, 0x2b695012757ae6115, 0x3a00308f415cb, 0x40a9643f3c5d1,
0x151cf0363599d7f3c5d1, 0xa8145947ae6203, 0xa814f71566605, 0x104181b7066723, 0xa800f8fae6795, 0xcaab4f201a6303, 0x8795543a8012d4c39e, 0x40106aa65e900005a4,
0x5615343d4a007f2, 0xa9ca41376abe1957d4c115, 0x271a6da0805263d9, 0x40353cdaada5a3ccaaf37bd4c39e, 0x1f53948076abe1957d4c39e, 0x98068f4ae6115, 0x8068f4ae6115, 0x803f4ae6115,
0x19000cae61b1, 0x100749261fa, 0x13002cae6203, 0x10f53926219, 0x429083265b87d66303, 0x432133c29fcae6303, 0x1002cae6115, 0x80c2fd661b1,
0x856683b08322c146, 0x12ca40ca81092a4223, 0x65552d03905ba622c, 0x801d87d66146, 0x80687d66146, 0x23a9ba08fcebe6219, 0x8037d661d9, 0x554302783bbeb1219,
0x540a35bbe6223, 0x2aa183c1ddf5dc219, 0x15500074722c219, 0xa9820d3d66223, 0x2ad950db08df22c148, 0x2ad9503bb5f22c12c, 0xa980d3d6612c, 0x153002d6612c,
0x13002d6612c, 0x1002d66115, 0x401da6148, 0x6da6166, 0x20040a61d9, 0x2000a6115, 0x5a6166, 0x258ce61e4,
0x8207cec2ed203, 0x401c25c615d0684bb2a41b2, 0x10c7682d4a6219, 0x40055524615d01abb2a4223, 0x8002b240f26124, 0xaa41a12a68c2ba0a0a54aa412c, 0x10c615d35290854aa33124, 0x574028d5d003c20012c,
0xe9c065926124, 0x10c065926124, 0x10186592612c, 0x100a5926124, 0x82592612c, 0x25926138, 0x3a78bb04f3a6146, 0x4f58686e2c146,
0x2000000000120000072501d4026148, 0xac58ed2e2c146, 0xac58ed2e6146, 0x4e02043e6148, 0xac58ede6146, 0xaae81ea08526121, 0x10003d1ac04aa08526124, 0x10002eac04aa0854a16121,
0x458ede6121, 0x8b1926121, 0x40000000000000000ed3490a4be6124, 0x2028d7e6124, 0x4051926124, 0x42c9d2c86613b, 0x11852613b, 0x11926121,
0x85926124, 0x40492612c, 0x926121, 0x1d02c026124, 0x8024be6128, 0x4be6128, 0xd801fe9212c, 0x801fe92017,
0x801fe6017, 0x10013e612c, 0x3e6017, 0x26002, 0x99e029546ad005, 0x4cf0e0873764d007, 0x1306008a66aac017, 0x9ba4a008add3023,
0x1d0d41f801024, 0x133d4196bff2761ae017, 0x133d4196bff761ae017, 0x1d0001cf0eb, 0xa853748cf52815115, 0x99e1c10e6ec1007, 0x327e0e947087372b5017, 0x13d1c011493121,
0x267ca43873272b5017, 0x99e1c10e64c35017, 0x99e1c10e6c0e017, 0x99e1c10e6c6005, 0x967010007, 0x267872d46eb676d017, 0x980c1053eb4d121, 0x26787f6a8dd6c1d121,
0x1930f5c96dc2eb6572ad124, 0xf9f823aaaaac80861128, 0xe985c7ca954042c12c, 0x4fc10e0daa56c1d138, 0x4cf0e0daa56c1d017, 0x149f9bf5eb2b3203251f121, 0x4cf0e0fa56c1d017, 0x4cf0e0fb6c1d017,
0x98da028e79e124, 0x3267a83f1b67f024, 0x985e5ee97df25af138, 0x261787d2f8ca1caf121, 0x2678707db67f017, 0x1dd90132121, 0x1096c54124, 0xe95df4932138,
0x985e1c190ec6139, 0x1052636a56461ee5af13b, 0x149faaa541ecbb55dd55c732146, 0x99e1c190ec6139, 0x2a1554805ec1395dabf146, 0x131fa4853148, 0x98da1c12ec92146, 0x13f94aabd6575f64aeef2a175c166,
0x3a674a86b2a1537642c180, 0xa41214c807810018d, 0x1364d46d68a155094bacab8051b0, 0x98da1c12ce46128, 0x98da1c12ec613b, 0x4fe521c12d5c6146, 0x4f430292b67f166, 0x99e1c12d5c6146,
0x49900e956e4f180, 0x64fc1035a994a52bf180, 0x3267a831d4caeb64bf166, 0x99e1c12ec6005, 0x99e24065af017, 0x13f04480cb1017, 0x4fc12f0a39acc166, 0x8000072640f2183180,
0x9f82072ecd01b0, 0x1000000037c112136b2bc1b1, 0x9f8207b06c61b2, 0x9f82072ec6017, 0x13d0c4800f1b0, 0x99e072ce43b1be, 0x99e072ec541c3, 0x99e072d5c6146,
0x99e072ec6005, 0x1000000000000000d072700642c1b0, 0x17125015a111c3, 0x5de30cea8531d9, 0x20701d29608501da, 0x299dd951975e928071e3, 0x1525c21bbdaf723bcc1e3, 0x278437796723fc1b1,
0x4f086296723fc1b0, 0x2d59fc20e6bd31b1, 0x4f06296723fc1b0, 0x4f0396723fc1b0, 0x11aaa8c17505e1b1c3, 0xaec8065714e4a30b1e3, 0x9e072ce4731b0, 0x3a0c63546b1e4,
0x98fa0a3546b1e5, 0x9564002eb1fa, 0x131d640055c70b1fe, 0x14d808061203, 0x400001cc759d0b2d45c219, 0x3ea5ac96ba0f5412f21e, 0x4000000000000001e54a5555978740c5c220, 0x54fd00aae5abc21e,
0x9e072ec7321e, 0x4ab2072c3db223, 0x80000394baa0306d4292b229, 0x9e0652ec6229, 0x9e072ec622a, 0x11820706ec51b22b, 0x98eb2072ec3b1fe, 0xb540e598222b,
0xeb540e3a8322c, 0x9972072ec3b1fe, 0x98b72122414d23a, 0x9b92aa032d46b1e5, 0x32b3beea0315d46b269, 0x2000000000000001bb3a0651d55ca1b27d, 0x1306072d5c3b1e5, 0x13060652ec3b269,
0x1306072ec3b1e5, 0x2a2ea809f6b65d3b1fe, 0x5425d502114aa61cecb27d, 0x55540bbda295cb5285, 0x2aba5d5016c954e43b1fe, 0x54a5dd1c52ce43b1e3, 0xa94ba0c52ce43b1e3, 0x94ba0c52ce43b1e3,
0x94ba072ce43b1e3, 0x15156417f494dcaa7a792b27d, 0x24e82fe19672bb1b2a0, 0x45591fc0a9492cb2a5, 0x66d207bcf0b2ab, 0xaad9f47f3554aa72bd0b2a5, 0x24e82fe19672b6b1b0, 0x1141a427d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x2301c7822a0, 0x24e8fe19672b6b1b0, 0x230c06a98222a5, 0x405e0a12ab, 0x66dc1140572b6b2ac, 0x33670ace1f2b6b2ac, 0x93a1432ce43b1b0, 0xa82ab202a9492cb2ac,
0x155b3ee9462fb4c7b2b6, 0x49d043fb4e43b2b6, 0xaad877eaaa61d5ab6b6b2bb, 0x93a0872ce43b1b0, 0x93a072ce43b1e3, 0x10a072ce43b2b6, 0x556ca959270dd612bb, 0x15f2fd86d9ad55d612bb,
0x41e0a12cd, 0x230ec36cdf6b6b2bb, 0x233e81ecdf6b6b2ce, 0x200001aaa14ae94d29b955416b2d3, 0x46181ecdf6b6b2bb, 0x8e390bf4c8212ce, 0x556d47ba0eb628212d3, 0x461e85d836b6b2ac,
0x4d570b0a555c3b303, 0x467d5097f05492b311, 0x8c303d836b6b2ac, 0x15340f21832bb, 0x1186072ec3b2ac, 0x674105baa555c3b311, 0x2aa09da85bcca555ca1b303, 0x129a0251564312,
0x850f92ec3b303, 0x10a072ec3b1e5, 0x1d02e003cf2ac, 0x175d054392921bfdf5311, 0x5d74103b50c8dd4d0b315, 0x175d040f60810b315, 0x400000000000000138b226542821317, 0x2e7075abb282a4aeab008,
0x75df742aaaf928f5fdf2b319, 0xfbc166c121328, 0x8207b06c3b008, 0x10f800995315, 0x2364a1dbcb99e542cb317, 0x6ed3f21ed426e955dceab319, 0x800000000000000009ced439d9b28abf2b332, 0x5643dabd82ae57ab319,
0x2000000000000000000014e9b5552876fe6e95b7aaacb332, 0x76dd2ab21ed432955fadbb332, 0x2af50d33d43bb36a, 0xac87b57b055ca1b319, 0x8000000000000000000001dbd3a8f1ea4ecb332, 0x2151e5b055ca1b332, 0x151e5b055ca1b319, 0x1bb0dcac8652d826df50b245,
0x5d6c33f2f52856fe75a4332, 0x5d6c33f2f52855d6f75a3336a, 0x6ec336a1c942ae5997fadbb39e, 0x44c865f2190000396, 0x2351e5b06ca1b245, 0xcadfabfcad5766dffc5d6e36a, 0x195bf577997a96dfe4c6a3d1dbb39e, 0x76fd75547d964ab656bb3a1,
0x151e5b06ca1b3a1, 0x3b7a3550411a2cecb3a2, 0x544d9f259073b1, 0x42a03b06ca1b3a2, 0x377e55011d822cacf3be, 0x2a03b06ca1b3a2, 0x2a0a36c13b3c6, 0x20000000000000001d299132249533d9,
0x1db0bc90cfb956cb5414, 0x46a023b06c3b414, 0x3eb72f6ea0baaaaacbc399f30ce4af, 0x1bb9775b56baaaaac865c399f30ce4b2, 0xbc6a03b04e43b1be, 0x41ab865e4fc3555554aa92ba10ce4eb, 0xbabdccb843555554aa92ba10ce55b, 0x46a03b04e43b1be,
0x92a0b4f83245, 0x2000000000000000003ec32553c291d4d32269, 0x46a03b06c3b1be, 0x23ac0073269, 0x377ea151ef055ce0b319, 0x6ef4e0757c83414, 0x1bbf75b50d55556432eaa5799f1ce55b, 0xbadfaa9da86aaaab3aab76999f1ce2d5,
0x336af36a763aaaaac96c3559f30ce570, 0xddfabda86aaaab3aaaaeae999f1ce2d5, 0x151e5b06c3b2d5, 0x2a03b06c3b1be, 0x207b06c3b1be, 0x1254c04025ab3a2, 0x2ee4aa8f57b9030eab4eb, 0x10eaa2fc995f2bacaab570,
0x9d20e0db2d585, 0x1b340cb21810b570, 0x2072ec3b592, 0x9c9746a0354dc935a7, 0x15051976f555cc, 0x32a19282c94dd725abc5d1, 0x1b737282c94dd725abc5d3, 0x8000017a99d05375174c7935d6,
0x15051976f75d6, 0x1d0a00c2c5e8, 0x2a0a32ee425d1, 0x2a0a32ec63be, 0x1020a32ec65a7, 0x20a32ec65d1, 0x3a264ab2faae5615d3, 0x1047a4ed5f1,
0x29d2bd862fb4e465d3, 0x674a0c52ce461b1, 0x1182072ce461b1, 0x1096491940d6c615d3, 0x1dd9599551e53d6e15f3, 0xbbeecca9e529eb7ae15d3, 0x2000000000010000f77dd0a8194f56eed5d3, 0x40000afba1503296aadd3605,
0x40000afba503296aadd3605, 0x2a634aae87bb2d5429c219, 0x1182072ec6219, 0x2900010002220, 0x17a8d51628006220, 0xea80d55220, 0xac80997220, 0x2a50013220,
0x3a500413220, 0x2a10015220, 0x151aa05220, 0x2a0820b220, 0x151aa023605, 0xec80993605, 0x129a5013608, 0x2a5013610,
0x3a50413610, 0x4a0680000614, 0x4a00680000614, 0x4a0006800003d6, 0x2080023d6, 0x3200200023d6, 0x32000200023d6, 0x5a00023d6,
0x2080080063d6, 0x4080063d6, 0x208000080063d6, 0x20800080063d6, 0xea8d553d6, 0x21021015614, 0x2a1015614, 0x1094d2b619,
0x1d0ba143623, 0x3a2840b63d, 0xe85d01764a, 0xec899364a, 0xac899764a, 0xc800264a, 0xe800264a, 0x32024000264a,
0x3200024000264a, 0x320024000264a, 0x3200002000264a, 0xc800664a, 0x41000264a, 0x29001000264a, 0x2d001000064a, 0x21000264a,
0x45000064a, 0x81000064a, 0x42004000664a, 0x54000664a, 0x4200004000664a, 0x420004000664a, 0x64000264a, 0x2d0001000064a,
0x2d00001000064a, 0x2a00b50de364a, 0x101cd081650, 0x200000000000000016a020b650, 0xbd80793650, 0x36b1c7b650, 0x8a00b1c7b664, 0xf9cb97694,
0x6c249081694, 0x2080793694, 0x765be568004694, 0x4759550e10000694, 0x207e8be568004694, 0xdbc6149c0002694, 0x216c29003694, 0x154df804081694,
0x1013202694, 0x460053694, 0xa6fc2dc081694, 0xeeeaaaa9e67546c8581697, 0x153773a406a482697, 0x4003abbaabe4a80066bb, 0x801fa04f400026bb, 0xc81d24816bb,
0x20000001b67535e816bb, 0x105e0b6bb, 0xe81590c6971c9326bb, 0x2e28420b6c7, 0x4c200046c7, 0x1d71c01e26cf, 0x115da506cf, 0x1d02e2c0d370d,
0x231c0782270d, 0x1956a84ba5f59735a0b70d, 0xfa9fe68170d, 0xfa8d7f8170d, 0x231c01e270d, 0x151606c09570d, 0xa92a0591cb570d, 0x296bad494ae9ec712,
0x19b70640382712, 0x15ac97ea1712, 0x4bfeb1e561712, 0x1095d46712, 0x435ab456d712, 0x11ab1d5561712, 0xcda7e540182712, 0x66d3f209782712]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0xcda94e614f60861712, 0x1142030eed712, 0x66d3f2d0582712, 0x6576c6aa032d5493712, 0x332bb6703296aadd3712, 0xdae83a1ca5a821716, 0x65774aa3c66a82171e, 0xa57720251547723,
0x40003d74103296aadd371e, 0xe85c80b65c723, 0x2b3a5d03b2c95e42c737, 0x5252c59db55043c741, 0x1482072ec61fd, 0x82072ec6716, 0x9fa072ec6621, 0x116072ec671e,
0x5542c94d29bb547737, 0x2aaa6ac943d9bb547737, 0x8243d19b95dcd61742, 0x85043d9bec6737, 0xaaa82b20817b06493747, 0xaaa82b2a3d64506173c, 0xaaaab5425a9640475a, 0x40aaa9de6476d9faaaae42c18d,
0x428e4cbaab4e4618d, 0x428e4cdab4e4618d, 0x10a087b04e4618d, 0x10a087b06c6200, 0x74285c08d54ba675d702ce, 0x159b16ee53cdc8673cc2d3, 0x10a07b06c6303, 0x9badae5e2f865326bd36f1,
0x4ec3321ef904cea1747, 0x4eefe75e2da9fca6c2c747, 0x817837b06c66f1, 0x81789b06c6005, 0x420280612ce, 0x749094f9b370523747, 0x5a07b06ce3767, 0x10995b1bfcad6666ded64bd1de779,
0x10f6b4030142c795, 0x4d779968e433e1aac8142c0d7, 0x1d3948150c855d64355d6ac7ac, 0x1d390cf86b332150b3a0c0d7, 0x744cac95253704c6271, 0xe9ca5cbd990abac86aba0c0d7, 0x82e832aaa1aaaaa815207ac, 0x5a017b06c61f2,
0x86dd9beca40d7, 0x86dd9bec61f2, 0x5fdda0f5ac271, 0x10dbb04e4e3697, 0x3aa509b9d4ae5aaaaac818217b2, 0x10dbb06ce3795, 0x4dd4e46bab2b5550abdab823d6e414, 0x76c6eebab5550d856523d1dac779,
0x276721eae542af76ad1efadac414, 0x10dbb06c61be, 0x207b06c6414, 0x2072ec67b2, 0x1b014b20e17f5, 0x218080617f7, 0x5454a97d617f8, 0xa832381935617f9,
0xa83207935617f9, 0x125455152ad75ffb801, 0x22aa8ed1db84f616b814, 0x4555501f8eb51e859, 0x8b20793561801, 0x1dd9d9503bb1b4152ab814, 0x4cb03c9b23f2814, 0x99607936461814,
0x9960793561814, 0x9aa3c61042192b859, 0x5cd51e3082f616b859, 0x1080e92950c1685b, 0x2ea3df01faca3953876, 0x9a0793561391, 0x1d52d8c5abaadb83ad53801, 0xbbabee45abaadb83a1d50b801,
0x3aafb91e1971c35801, 0x75419908950821fb2b859, 0x400000000000003f547eab22d5ee5d33a1d50b876, 0x400000000000003f547eab22d5ee5c1d3fd50b876, 0x400000000000003f547f322d5ee5c1d3fd50b876, 0x2a5f01aaddb495388e, 0xea97555545abdcb82dd50b4eb, 0x754991e1971c354eb,
0x179295077f9, 0xa920e1971c354eb, 0x13141b204801, 0x84aab6246105c3b859, 0x4c39b0d971c6876, 0x4cbb0d971c6876, 0xaee9bfba8eaaaaba155254688e, 0x3e5b6961971c3588e,
0x775ba31614983389a, 0x7de0e1971c35876, 0x9a0e1971c354eb, 0x4295037590ab5ce0b814, 0x42d09f971c6814, 0x4d09f971c6814, 0x7c70c8792d23859, 0x9a07971c64eb,
0x192540c015ab814, 0x3e04072084859, 0x1f09640f208a2876, 0xe9a06fa046b3a2, 0x9a079346391, 0x211a540c014e876, 0x8469503b570d7b34c, 0x109e6036ae05b7f4,
0x92b2a12a146b88e, 0x207934689a, 0x4f03b573c6b7f4, 0x9e602f6858b9, 0x13c0e14613e, 0x40ea80fd3eb571d1, 0xbcf2a172156122a, 0x8424ca1818b9,
0x112ee1ad618ba, 0x13072a17215618d0, 0x10b2a1721561266, 0xaeaa755543c8f3b2766f0b705, 0x55a5950b9d2462c5, 0x212ec87b2aa965a3705, 0x4abe24348158d0, 0x212ca8fb2aa965ce0b705,
0x104b2a1721462c5, 0x495950912f7b8d0, 0x21f3aaa8fd16e46b8d2, 0x2b20aaaaa8f593e5e28df, 0x5efceaaaa2f66e5af7b8df, 0x10b2a172146266, 0x4e6ea1721462c5, 0x4f2a172156122a,
0x27e2aaa800628df, 0x4f2a1721462c5, 0x212ca8fb2aa965c3b8e0, 0xbdaa06f68a38e5, 0x10caaaa031fd22705, 0x32a172146705, 0x322c1c5858ec, 0x108dc0459298e18f0,
0x437912131c94f5618f3, 0x1700000061ed20818fb, 0x2af592b94b214352c5, 0x1056aa172156122a, 0x116aa172156122a, 0x2ea17215613d6, 0x150b9f1d611d1, 0x20c215548f29fe3952c5,
0x2042aa01aaac85818f0, 0x40000000000000000000000000000035b3aaa021c80740e732, 0x2a172156122a, 0x40000000000021baa8e28e4a7a76d3d6, 0x89556baa832a04670a, 0x89556baa83214670a, 0x89556ba8b214670a, 0x5c1f496e9dca80e28f3,
0x112aa1a8b214670a, 0x10dd553a6f24c94f46902, 0x112aa38b2146902, 0xc8929833903, 0x1501ec181904, 0x4375254131c94f46905, 0x14dbca9fccb6736281908, 0x1b5bbf90f6736281918,
0x14dbc86e65b39b15a391b, 0x43790dcc19b7863596, 0x107dd696ea37b7d228f3, 0x112aa172146266, 0x13bc28929833596, 0x16a742809848f3, 0x27550b9d246202, 0x177f3abd2055565a484227,
0x2aa172146266, 0x2a172146266, 0x21f2146266, 0x323095540c07b2aa, 0x2195540e14630e, 0x115f61a8ef5504ae93cb668, 0x203211555be1a84dca7a7f668, 0xc8425550d50c9f40e668,
0xc8425550d50c9f46668, 0x1000000000000001a551a550bf4d0747, 0x800000000000001a14a87d2dc87bab902, 0x95540e14d0747, 0x95540e14630e, 0x2aa070a7f668, 0x100000000004a00005f9d543eda853add58e0, 0x2000000000080000ff3aa81da853ae75e8e0,
0x5540e1468e0, 0x1df5aa8252a865ae6bab902, 0x37692a815903, 0x3e5750d50c9f4d0902, 0x21ba86a864fa6ae596, 0xe85333ba52adbf4d3905, 0x43750d50c9f4d0902, 0x1d2555fc14a43ae93cb91b,
0x43750948af66b922, 0x2a25e18c691b, 0x21b86561bba9b433f3924, 0x2a25e1642924, 0x2a25e146936, 0x540e16c1922, 0x46a07f1c6945, 0x29b75d5aaeb6d4ae5d795946,
0x536eba1b55d3bda95cbae1946, 0x2a07f1cae1946, 0x2a07f1d61948, 0xca966fdb435949, 0x8b52c954b4e3795, 0xbadd855ca335f0d55555a484951, 0x1794d3b52e45f1c64eb, 0xea966fdb4354eb,
0x1d52cdf1c354eb, 0x36ea03aac806795, 0x40000000000000000000000000000006ea50ab9433e1aaacb55efa3cf29a, 0x86752cdf1c3529b, 0x4df52cdf1c6320, 0x152cdf1c3529b, 0x152cdf1c6267, 0x2a07f1c6267]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0x22540e14629a, 0x540e146227, 0x40e146267, 0x212c801cb129b, 0x20000062f80581320, 0xeeaca45b9bdd531c37323c3, 0x1d538da6be04fdd6bb, 0x1dd59f52cd7ab2ba1d6bb9dd3c3,
0x126432efea598eb2ba1d6e9dd6bb, 0x24a74de542b8b38616bb, 0x8000000000000000076475696a18270a, 0x1dd59f5395a7f2ba1d6bb9dd3c3, 0x2eff0df370bc2c3c3, 0x5dfe1aba1463c3, 0x148125506ce36bb, 0x10000070ecf800a4732,
0x40000048c4801881, 0x8d58f2bb4902, 0x433bea16552c6949, 0x433bea1692ca4951, 0x84a30451ba6d4d55c32953, 0xbbfc03a146955, 0x400001c185801957, 0x8000038677d4334a03732,
0x1bb2b54e4e0b959, 0xbbfc1a146732, 0x211d600c2c95b, 0x100bbd52c9ba4caaa136435415095c, 0x3600549400069d095d, 0x97410012e80003d0762, 0x64002ab3baaa715400dd0165, 0x1004aacaaaec99752a14812dd0221,
0x400309655e1d02342, 0x22daf9c5bb3642c762, 0x22ff9c5bb3642c762, 0x45f145bb3642c764, 0xcb6d45b538feceed773961, 0x65be50dac7f6776ebbd961, 0x196f9422cdeb9de42c961, 0x8be28a50b642c934,
0x32918d7c59d1adc3c961, 0x8be28a53642c723, 0x32a9f5f7b2c9cbe856656c19bb4da, 0x8be28a536461e3, 0xa8cb7f6f0c7b4da, 0x27a8cb697dd0c7b4da, 0xea7c25f4d639b4fbb4da, 0x2a1dd464da,
0x1280c8cdd0026a7, 0x125c70d4e080b6f4, 0xa574d7ca1a9d5af2b77369e, 0x173f9064fc76be83a4cad934, 0x493fff8b55d0ee42c172, 0x13fff8b55d0ee42c172, 0x56ed7d65ca1a9d5af2bd3953, 0x27fd30955d3642c3bb,
0x27ff0955d3642c1f7, 0x33332602aaaaac8023bb, 0x10d300da169e, 0x8e63ace800050fe, 0x415e6754e2848061723, 0x803c33aa714d900e176b, 0x1dd55b9001003953, 0xdaaabfc940d003961,
0x154e8640005963, 0x6df6928c0006970, 0x25d39296ba485003974, 0xe936500138c03f4f5, 0x800000000000014b4975, 0x4000000005ccc9725b72468074978, 0x52d3c20f553802e985, 0x14b42aa559080001988,
0x4fd55fe6dd40d00310d, 0xbd7d2b2ab2b61e50034f5, 0x7d55fe6dd40d00310d, 0xcbadfb40e70034f5, 0xcfaa856656412500382c, 0x2955b9080100310d, 0x2aa07400034f5, 0x10a7256c1800582c,
0x8c23f552955448005830, 0x2a6afdaadc841ab000101, 0x129edd55dc9592ada9602ab107, 0xf8556e6de5dc956fac803ab831, 0x4519c2b36ea0a3e806953, 0x2ef099c2b36eaae7839000953, 0xbcbdaadc841a005101, 0x3a05c0006831,
0xbfdaadc841a005101, 0xec9e534a1c00953, 0x7556ed520bc2a0083961, 0xeaadc9a81c2a003961, 0x75557217bc2a0182970, 0x8f556e4fc342a000b55d, 0x3aab72ab0f5f004961, 0x174aadc841a005101,
0x19dd55b90000355d, 0x29d5557f9280001961, 0x8dd215280005557, 0x14b6dd54baf6091806e970, 0xcfaabfc941230282961, 0xfb9cbaa85754dd41230381627, 0x190285254caaca80001974, 0xb9faa856554dd41230381627,
0x525c95c28004970, 0x10c8d42b2ab2ae002c4d970, 0xa556e6dc1a005107, 0x835646beaa150aaa80001627, 0x806aa966555438006830, 0x765544a8005970, 0x14aadc841a005101, 0x403cfaa8566555448005107,
0x46aff21513a3da8481107, 0x2955b9080003101, 0x2002aa66656d20000107, 0x1001aaad28000110d, 0x4007afdc856d20000107, 0x40056c945000713f, 0x148e002a90ca80001557, 0x155bb90a80001107,
0x1256c5000413f, 0x8001b54b6d50004398, 0x4d002ca966656430004557, 0x290015d676655545000755d, 0x29002d64ee755450007394, 0x20802d536b7000455d, 0x1002d64ee75545000715c, 0x2f1202ba964b2d0007394,
0x41202badeb856430004627, 0x564ee75545000715c, 0xa400b52aa96560000394, 0x8001a9557554390004159, 0x1000352aaeaa860000159, 0x8001addceaa860000394, 0xb40172a592860000557, 0xb4100352a8554390004584,
0x299b9080003101, 0x156dee852a51765907394, 0x200000000d7437ba14a81a00b394, 0x400000000292a37012cb46b3cb, 0x1000000006cae92a1433c9555a0b557, 0x8000000036574951b85dcb46b584, 0xba6d21a8f16bb4b5ad, 0xadd766d360b3cb46b557,
0xadd2ae3a475965ad97584, 0x191baeaada6c00cb46b01f, 0x6575ed2917650da4557, 0x5d7655ed2a5052cac7b557, 0xfadf690d4369e56f97584, 0x8001f5baecda6d2099582557, 0x821852738e3ada4584, 0x410dc72565721791232b7,
0xa5cfd7547b00035ad, 0xa67d7547b000301f, 0x33e374abda5460b92b822f9, 0x800f56c86c7000139a, 0x32f23779bb4d80192b822f9, 0x10000002800000003e7cd0b67c9646b557, 0x20000005000000001ecf852a144c9646b3cb, 0x14cfa847b000301f,
0xb54b6d500042f9, 0x8000ab4bed00043cb, 0x74e168be000557, 0x212ca82d001584, 0x41ca080807584, 0xa665d5e9900045ad, 0x299f508e00005ad, 0xecc8e5903c00606,
0x5249fb3f20364d, 0x83aaa87dd4207f20365f, 0x1075550cbba840320365f, 0x1514212b781830, 0x2d7ada80075e5d6393f, 0x3b6370aaac99dd601f68293f, 0x20000000755f79781961, 0x76c6e1555933bac03e0093f,
0x2682d2baabed00381961, 0x235bf5d55594807b681974, 0x5e192ea515c26c835582978, 0x9d61486438378097a, 0x46b72ebaaab2904020765f, 0x8085e9a75ea865efc6802325, 0x107d1564480733a, 0x4675aca85575664020733a,
0x400000000000000000000000003c01d2baabed00381349, 0x299f50840003325, 0x199d596565640146b33a, 0x14cc94aa3503c0065f, 0x800000004000000007a08d428df78193f, 0x8014cfa846d00381349, 0x8361672c7b961, 0xa6675aa7700282974,
0x14cfa846d0004349, 0x200f336d35cc80681974, 0x403d332ea77391caa80681978, 0x8a0590957c0018197a, 0x5a014cfa846a00781989, 0xa6641cccc80681999, 0x40299f508c00181978, 0x2ed0146ea15b57e8048192c,
0x10c12496c3000392d, 0x299f508c0018192c, 0xd8d4b1d63a42ef2fa52a85802974, 0x4a00590957c000297a, 0x107fe50f4cfa9f8d40000974, 0x5333a3ccea8007989, 0x20fc30f4cfa9f8c0002974, 0x83f701aa3753f5f7e8005943,
0x168a3b000000617a, 0x41ffaf805332ef2fea70058217a, 0x41f8014cfa9f8c000217a, 0x400a67d4fc66800417a, 0x8014cfa9f8c000217a, 0x85d543261aa8007581, 0x299f508c000217a, 0x81e99f5080003349,
0x299f508000317a, 0x406eccab8a48002b325, 0x800000000000034000000480000b011610155e5c00081349, 0x400a647aafe48005349, 0xcc8b550a8038238a, 0xcc9479282c00581, 0x8014c8c2fe4800510b, 0x2f732a1f590a8541a07349]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0x8085e8173a0002560, 0x53a1f4b400f6194, 0x41d77557df45001565c, 0x32f732a1f590a941a07349, 0xa490c893784765c, 0x2951f75b2a90ce0792c, 0x32f732af590a941a07349, 0x53a1f4b40f06249,
0x8014c8c252941a07349, 0xccaca63282c00939, 0x4332b9dd9282c0093a, 0x100299184a528005237, 0xfdcabddd5cf20ef907349, 0x2000000001774a035ca84d556a3, 0x4332a1fd56c8002b93b, 0x2b1d60279b5bcac81800093c,
0xac75800ed000693d, 0x100299184a4800510b, 0x532af0c891879145237, 0x400d6e55ca119407907325, 0x2005323094000110b, 0x5323094000110b, 0x80995694e40004349, 0x195694e5400025ad,
0x108716103e6400006a3, 0x14ccab9e54000233a, 0x100153b956c00023db, 0x2007ee66e42ea7900036a3, 0x2007ee66e42eaf000301f, 0xc866564e192a80072b7, 0x2013c94df56ffff406816a3, 0x190ccabbd4000201f,
0x2182655b32bed00042b7, 0x299187c000401f, 0x532308000301f, 0x1700ba9480001101, 0x102a8365408000110b, 0x2e02770000004170, 0x1904037f2184000317a, 0x4255665a8554a7c000214e,
0xd835b5530e1a80000213a, 0x104037f2184000312a, 0x46aad83d321840003136, 0x46afc81d321840003136, 0x46ac0f7f21840003136, 0x42f28d534a0313a, 0x8d0037f21840003118, 0x1000b2a948000112a,
0x2020ea01d40000136, 0x37f21840003118, 0x2001d6c3eabe02ca00b13c, 0x1000000001fae0001140, 0x85e5010eca0313a, 0x53218401c00133, 0x3af9285e5296280213c, 0xa942f29290cf203149,
0x54a178d16749e414a, 0x545794948674ace314e, 0x5321840003118, 0xf808674b4a0b14f, 0x54fd9082a1e0020b154, 0x747d9082a1e000b154, 0x42ab294d0c1a415d, 0x3ab2cea4a003168,
0xe839082a1e000b154, 0xe839082a0007b170, 0x642bd0b010f5174, 0xfdc87a496004174, 0x1fb90f406004174, 0x2990f406004174, 0x3bb218000317a, 0x138652a60941c80717c,
0x2990c392004183, 0x2990c1e004174, 0x1d0725bbeb45480717c, 0xacfab51e1b183, 0x8000000000916125c16b298, 0x3a30642bdd0138085b2b1, 0x8000000000000000028eb15492b33a, 0xe802383011546b34a,
0x13f5699edaf4fc82ea997ef9e397, 0xcfaf84f6d7a4e0baa65e43a3, 0x800000000091612476b298, 0x19975f08d6daf49c1b48e43a3, 0x32990c00e1243a3, 0x32990c001e43a3, 0x1000000000bbb260d490a6742f3a8, 0x20000000017764c60a92171c80f3a8,
0x653218000317c, 0x1000000007656fb9c1a8971c80f2b1, 0x21214b55643b2b6d0006147, 0x8000008003dfd543255b700c53ce81147, 0x112bbb26314909dee8514d, 0x5e5d3255552c94151dd2030158, 0x2aa55fb756de80020b3a3, 0xbd7e95000070ff,
0x2feab611adb869c375870ff, 0x5fd56c235b70d3860870ff, 0x2990c027c00147, 0x12bcbaa852b6ae48005158, 0x2990c036c00133, 0x2990c004870ff, 0x53218000301f, 0xd9cb85554a4700060f3,
0x4d0aa4bed00060ff, 0x765c2aaa523835406147, 0x17528ed6c080024154, 0x94652aa864aa100fa124158, 0x128ca5550c954201c0a4158, 0x1d243c20617a, 0x252dc84650d2c06158, 0x16870cea0517c,
0x7645aaa5238357400147, 0x24dc84650d2c06147, 0x190e775aba0361e1154, 0xdc84650d36c00133, 0x8000000000000007083b5b43bd3748713a, 0x8400b4c8e4158, 0x1276414670325f, 0x8000001a086298,
0x8000000f186e9969dec98c1a67023317, 0x49b908ca1a0030f3, 0x5a6b6065df452eec8260e3147, 0x943402a805158, 0x2f0c4842b1, 0x5af656aabbeb42c82123317, 0x132fdf5aa07b012eb34a, 0x8390e5df5a16556163397,
0x8cbee9002d8023a3, 0x9372119400010f3, 0x41c847ea03800f170, 0x20e42bf2ea1a004317, 0x49b908e4000734a, 0x3332aa733aac9a00323b, 0x937211800030f3, 0x178546f76b6aa706004170,
0x279d52967d40002198, 0xbf555376bea1200423b, 0x17eaad846be1a004198, 0x372118c0002198, 0x65cabea1294bd00223b, 0x17eaaa4c6a1f71200323b, 0x1b908ce161c00133, 0x1b908ce16003133,
0x37211802003133, 0xeb65ec08000313a, 0x37211800030f3, 0x2ea190aa84000123b, 0x10ac84bea900060ff, 0x1d90bca081c002e7, 0x643372f2706004170, 0x17308e5ca0002170,
0x10a85565319a180215d, 0x127642f29740c807174, 0x1908e5ca0002101, 0xec85e6728e004136, 0x642f339490c80715d, 0xec85e670a8900315d, 0x1908e5c00040ff, 0x1908fc0004101,
0xc84628df004136, 0x12852e534a1180215d, 0x1d908a315210023170, 0x1908dc1600315d, 0x108018c1a4170, 0xec8577e0210031a1, 0xec8577e020030c9, 0x32118020030c9,
0xe8b4c807133, 0x3b217ec99c4c807136, 0x12cc64a8d40000149, 0x1342a90a8000314a, 0x546000bdedc0614d14e, 0x321183800014e, 0xb9272508c261ce280213c, 0x321180003136,
0xc863704c80713c, 0x1b90c6e0aa00314e, 0xcbd46f20100313c, 0x55bb3eab000315d, 0x20024ccaa42abed0004170, 0x10cc9d46585003174, 0x10cbd46585003174, 0x65ebea0f003198,
0x42e55b32ba6d00041a1, 0xccad8f5574d4000012a, 0xcbd460f00313c, 0x1000354a942b0004149, 0x464bdfacfcfb99ea2ce07170, 0x400000000000000000000000000000000000001493c32aaa729fcb490031a1, 0x259feb557e400001a8, 0x10cbd4e9030031a1,
0xcbd4e9030031a1, 0x363d93976e80052e7, 0x8b1cb25ed6f7d565dcff4a68ce072ed, 0x22dc1019adac9efaacbb9aca68ce072ed, 0x4000000000000500000000000000000000010000160080ced542555f7241a0730c, 0x2000000000000280000000000000000000000000b0040615bdf5555d35809207170, 0x1b79adacf8d74dca56ee9207125, 0x404019adac9efaacbb9aca68ce07125,
0x42b7afaaa135809207125, 0x40000000000005000000000000000000000000000035ed5c6b2aaa1241a07170, 0x56652bee480052ed, 0x20fe8be56800430c, 0x2002f5b3f20c8004317, 0x101012ff5b3e52c800430c, 0xcbd4e0b003125, 0x107f45fb1d7a001147,
0x400000001b47d5954840a083170, 0x168e14a801e21a1, 0x1001219f0a801003159, 0x219f0a801003159, 0x13c3d4128000112b, 0x10cbd4b070031e8, 0x1000016b011a1debfcaacbbacbde98060321c, 0x1010785cdeb29685003147,
0x2020f0b9bd64285003170, 0x404019fe82be68006170, 0x3ad9b281de0321c, 0x1145b7f183180223b, 0x21737a801003147, 0x10cbd4685003174, 0x2197a801003147, 0x197a80100313c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x20995696c000410b, 0x8100855baab6ad0004147, 0x2680056c7aab61c8007150, 0x450017b5b4ba8c000214a, 0xcbd65d4000214a, 0x86439776d8e400112b, 0x14cabd656742195099145159, 0x24800c321cbba957fe4001159,
0x404bdc872ee719824000f3, 0x400165eb2f6900030f3, 0x7c04aba8b2b6d000612b, 0x13c08042ad9555b732eb800512b, 0x202049adac9ad565dccf6f2594e07159, 0x8002cbd65c300030f3, 0x11f7d404f0a84aaaaaee483004125, 0x11cc3aa8000312b,
0xcbd65c300030f3, 0x2e02c1ecc9655540b00413a, 0x8564b2aab6eb0100413a, 0x3e083541d5509557dc000113f, 0x16800ced542555f705db00412b, 0x855b2aaaaeeb01004125, 0xcbd65c00040f3, 0x856c7aaa72e0b00410d,
0xcbd7c0004101, 0x197a80003101, 0x3efe0fa3ff01f00410d, 0x801a59bb3f5ff0f00410d, 0x7554776ebe0d00410d, 0x2ee4868e0aecca807125, 0xf9743dcd3b5d3bce9b820abbdba807125, 0x5dfe1d140a1480512b,
0x4ba1ee69fe8a1b22ab8020f9, 0x2be5df01735dd7cae6eb26e0361004125, 0x8cbb2e020c3c5000213a, 0x10030390f40300410d, 0x25d0f734ff4597724324b8020f9, 0x5ec3318ee09d3806125, 0x10030390c0f0040f9, 0x232eda86f5f043a508000310d,
0x2be5db50dea79fe966434380210d, 0x1000590c0f0040f9, 0x77d5e1dea42ea8000110d, 0x1528c50000002122, 0xfb5432dacc84c00d004125, 0x17582a3ccfd524dd6c0100412b, 0xbfb5432daecc24057001125, 0x15280c5000002104,
0x4afe70df69dd2565408b7001125, 0x2fe031974012e17001130, 0x1f7f3bdeb6a5d3b96ca38a77001130, 0x2058b90c0f004104, 0x400590c0f0040f5, 0x170584fa6007db004104, 0x5eb91c52c8000711b, 0x2ef23011f420940b00411d,
0x77d5ef505e40c9ba80001114, 0x23c8d46a8f21064dd40b004114, 0x105e4602bf3ba104e6c0b00411d, 0x23c8d46a9e1064dd40b004114, 0x4590c0f00411d, 0x6fe7643c80ca1802122, 0x190c0f00401f, 0x6ce64820ef,
0x6db6e7d080050f5, 0xa64007d60f9, 0x8af0a400fd6104, 0xb540e682105, 0x2537800251107, 0x13000000038110b, 0x12540070bd114, 0x2000000641d91e26c7d011b,
0x20000000006800003956caaa8f573b04999311d, 0x13efaaa8fd36c6b11d, 0x27df5551e26c6b11e, 0x4fbeaa0626c6b122, 0x80061123, 0x9ddfd540c4d81125, 0x9a1fa6d821126, 0x9f7d540c4d81122,
0x5540c4c82127, 0x649579226c15c129, 0x2ffd5568e70dc54d12b, 0x9d6a0e26c15c122, 0x8aaa0fe1412bc12b, 0x4dfc6675552a83dd42f130, 0xfacea08e26c12bc130, 0xacea08e26c12bc130,
0xacea08e26c15c132, 0x102a08e26c15c132, 0x102a0e26c15c122, 0x40000000000000000000014ef67654a7dd9eb752d129, 0x2efa5950432da4cb57135, 0x13491ce1a1136, 0x2efa5950432dacb5713a, 0x2efa595032dacb5713a,
0x2efa595037acb5713a, 0xa4b260a79055713c, 0x1dd2c9b85bb50aec5713d, 0x432639313b6550415713f, 0x3ab2639313b6a114157141, 0x2efa59077acb5713a, 0x1dd9959313a30b752d13c, 0x49db72f4035713d,
0x2efa59313a514575713a, 0x1000370ccca9be87baa5d1e113c, 0x1000000000000000b5538ec0a8154613c, 0x153b93f593b3f56c37d77ccf025, 0xacac9fac9d9fb72057025, 0x259d5296402d46145, 0x5d676656655faab3720d46147, 0x2eea5995992a8f6fa04149,
0xbaceccaccaaaf666c6480149, 0x1752ccaaaccaf5ce6c498014a, 0x1fd52964030a954614b, 0x1752ccaaaccaf666c498014a, 0x1752ccacccaf666c4980147, 0x5dd33b3a0f0cd114a, 0x2ea59959995966c48114c, 0x2a599dd3f500d714e,
0xbbeeaace858200150, 0x2ea599d90cb361546b14e, 0x2ea599d90db61546b14e, 0x2a5912b9b5acdee014e, 0x7c90d736b16e014e, 0x11ce5861154, 0x6415aaac6a0da4156, 0xf921ae6d6020159,
0x2a51ed9bb0b5ee0159, 0x2b648d9bb0b5ee014e, 0x3648d9bb0b5ee014e, 0x5da039b286f97159, 0x2ad0bbb819b538b55f015d, 0x1685dc29cdd85af55715d, 0x1685dc3cdd85af55715d, 0x1b9046cddaeb5ea1160,
0xadca674ad95085aed529c0ed, 0x37208d9bb0b5ea116a, 0xbadd9955426ca875743aa3f5016c, 0x2001ecba085016e, 0x3648d9bb0b5ea114e, 0x448fbb35e62159, 0x6c059bb0b5e315d, 0x428b9bb0b5e3165,
0xeb9ab02521165, 0x320ea955e357b928a316c, 0x200995d55553ca95400dd5016f, 0x8015652aa7ef2a5571c9142aaaacc170, 0x42dca955df2595950219aaaacc16f, 0x274806eaccaae54950b40d55550170, 0x1d004caaccaa9e54950b40d55550142, 0x4bf795398542d95924f3d50142,
0x8539a3bcd98cbf6553d2142, 0xdca9c656cecb42e95f2170, 0xdca92a16cecb42f53d2171, 0x118000f534a280ce173, 0x542ba6800dddca965fca59d952455552144, 0x139a6cd9c9b655f2142, 0x2734d9b3936caa1142, 0xda5f6552f151,
0xae8007bb952c94a59dd243355550144, 0xdca94b24ceefd8433d50144, 0x9c13366286caa1171, 0x139324cab9cbfecaa1173, 0x6c70c80e9504174, 0x520fb32836fea1175, 0x19d05e70177, 0x3210a5eddca6c5178,
0x214bdbb5b82178, 0x24e80ea6ee4253cc17b, 0x8b5484d9daa965d5c517f, 0x1dbb5b82178, 0x20e9280717b, 0xf92e1bf1a80182, 0xacf26ddacdfce81184, 0x116c254281185,
0x113e4baacc9f9c3d18f, 0x10326dbaacdfce81194, 0x37e4802198, 0x227c97559bf38018f, 0x227c975dbf38018f, 0x7c975dbf38018f, 0x5aff2401af194, 0x3a303785adf1a8,
0x7c973fbf2811a8, 0xf92e1bf28118f, 0xa40370a5f5e3194, 0x148206e1908de31db, 0x9740013d41e8, 0x740ae48cd901db, 0xe97af74867bbd1f8, 0x1d2cede5b08cf35021c,
0x1d2f5e5b08cf3501f8, 0x1d2f5ef08cf3501f8, 0x1d2f5ef0cf3501f8, 0x3a5e8d0cf3501f8, 0x3a5e8d0cf701f8, 0x74bd1a1833021c, 0x3bedd1a1850237, 0x74bd0b21850238,
0x8eea1aa9283239, 0x1f75b3975214d23b, 0x2d505ddeb7afe76190fabd249, 0x5c2ec83d000427e, 0x8f2b3abddd7ec80b5d027e, 0x2aaab32aa7ddd7ec80b5d027e, 0x74bd0668501db, 0x4fd2cd58afad31f8,
0x4fd2f42b8afbae01f8, 0x74bd7808a10249, 0x195b9ed820132a6b27e, 0x74bd078a101f8, 0x80000df1564183d85027e, 0x10f8f4bd0785027e, 0x21074bd0785027e, 0x6c7abef1d740361adb2a3,
0x2074bd0785027e, 0x2192996501d632a4, 0xbf4bd078502b7, 0x74bd078501f8, 0x14e9605850238, 0x9527d000427e, 0xe96058501f8, 0x14b847ed00502b7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x100000000068000000e83d569a281502c9, 0x5cb360cb72fb502e7, 0x20000002b3a3bcecd9a281502e7, 0x4374b55c00d232ed, 0x36529cb86f0ac832f9, 0xe830814bbf815530c, 0x27d0028502c9, 0x13d5042d3752f972e7,
0x3a934d3f8502e7, 0x75269a28502e7, 0xea41228502e7, 0x1d31fc0010312, 0x1d002850312, 0x7f5210b0de3317, 0x4374b55c1618231b, 0x7f5210b0dc7325,
0x800003c00000000000000000c82326, 0x200000000000000f99b016b86133d, 0x3e977b70093acb349, 0xfea4216182325, 0xea4216182349, 0x20000000000000000068451e3c3f34a, 0x5f75aae3091843f34c, 0x7523da18234c,
0x208020862364, 0x8001e8ca76e6aaceebda5450e12d, 0x4252d14f2ecae9aaa5d4945627e, 0x7f520b0c7b008, 0xfea416182008, 0xea4161821a4, 0x9752b3ef59043d61de, 0x654057d7f227e,
0xf84a590cef2c1, 0x412a61a9254fbf335, 0x20000b502c90c20a, 0x1038a10b34a2800ce20d, 0x13e8b1218121de, 0x100001f3a52e8eb217a6c3ad20d, 0x100001f3a52e8fa15587a2bf20d, 0x20116f2aa15771bfdd318,
0x10000000000000000120e4e0002335, 0x11665d0061812335, 0x866a00bd52aa9a6314f5432e4a83169, 0x100137665d0061812169, 0x800000000000000001727b00052ba, 0x265d0061812169, 0x2a0a10d77d214fbf20d, 0xa849d990c36a95d1bfbf318,
0x800000000000000001727015406327, 0x27d0061812318, 0x13e8164e182334, 0x129c655385caadd90cef335, 0x13e815e182349, 0x9f5a70f6182357, 0x1325a4366, 0x13e8334a182024,
0x4a6f919655090af36b, 0x9c7f91c00af36f, 0x13e96032182370, 0x13e83ca182024, 0x23b80039137b, 0x200000d9f4b8dd633edda71285, 0x13e8136182285, 0x27d00618236b,
0x74d7a34aaa30236f, 0x1d00618236f, 0x1d028082370, 0x1d0028237d, 0x5ba96ab8000385, 0xba5aaef1628238a, 0x12bbea7c6931410dd393, 0x40000007b99fc1bc34d394,
0x9de0a93145d393, 0x1295df520a4cfe1fce397, 0x13bc1526282393, 0x8ef32ab8ab63bb9554130ce397, 0x674aefb67976674153e398, 0x9de0ab144e397, 0x13bc1562861398, 0x6c2097d38410b399,
0x13bc156282397, 0x200000000000000002aaba6dfab4d22a80399, 0x9477bf57ad864af613f3399, 0x4e0ed5f9c1f32399, 0x1254a15086f2ece92339a, 0x4292a976c606bd5339b, 0x800000000000000000d9686ea30baf9d4753a0, 0x9c035f9c1f3399,
0x13806bf3822399, 0x5752a1012bbbfc86239a, 0x2700d6282239a, 0x9c035ea5c739b, 0x13806b15c728b, 0x2700d628228c, 0x6ecfc1f5bbeaaeb37b149, 0x293ac031554630c,
0x13282891543739b, 0xa8dca5891554630c, 0xaaaa6542553815463a0, 0x654a58cb69b2b3a3, 0x640482aabb327d680043a8, 0x9dc789154355149, 0xfae9bca3595ddd7d842122d2, 0x138289154355149,
0xdd9a8016175b2a3, 0x129495034a6239b, 0x33766f290aabc8254e33a9, 0x13828915475149, 0x2701a2a80149, 0x2701a282149, 0x82a9870f5d22a3, 0x40bad501eecc8063ab,
0x5406a94f08041040e1f3, 0x105eb85d4b0eeeecc8040e32b, 0xea8dd43550aceeecc841040e1f3, 0x3675068082a0321, 0x275068082a0321, 0xfa8125492ba35f2791e32b, 0x32750358082232b, 0xa400c27686e7400343,
0x547056ed5e76399d5bf75b6bdce1ce, 0x275035808221ce, 0x27506808221ce, 0x852a50a9acc35a21f3, 0x3b332a2a98706d96280, 0x15d999577ab4c36ee08621f3, 0x2aa1995157fcc3aae0862280, 0x4e00808221ce,
0x6ecc59f9ec3821f3, 0x4fd504368004221, 0x801329db9d1a9d0280, 0x432ca94b7672f654cddaabbea8b2973502a3, 0x6ecc59f9c06461e3, 0x2aa760195d4d7f5f22bd, 0xaa9d8a3c66eadd52afdd2bd, 0x865d2c9f5a004aecc2be,
0x219654b3b766f326f50efab84de3acacc0fe, 0x216554332b7732aa60ceaa0d5555011a, 0x95253015406321, 0xdd98b3f380820fe, 0x2a003add4a9eacc197, 0x4a0f147ab80232b, 0x377a2cfceaa2453d386, 0x6ef459f9d5448a0386,
0x54637cf61c52ac3ab, 0xcda8df3d9c9a2fdc2d3, 0x965a198a0336149c3ac, 0x1f75b36dc614d23b, 0x1bbd167e751a2fdc23b, 0x377a2cfcea3454c16f, 0x6ef459f9d468a0170, 0x54634557bc93b1f3,
0x2be0b02a942bc9623b, 0x6f459f9d468a0170, 0x336a583b61bc7723b, 0x372a494632fbdc129c2d3, 0x3f32efef4b82386, 0x46a2cfd461bc772d3, 0x4e2cfd461bc77386, 0x852d480ad5363ab,
0x5ed2bbe013ac, 0xc854ff252303b5, 0x17b6ef8a4ed3c1, 0x5212860213c1, 0x212860213c7, 0x5a09c3b376686114e, 0xbd253832b5080e9d03c8, 0x640480c9c55b3555d5a1023d8,
0x9c25bb3656114e, 0x1384b76156114e, 0x190aa84091bd3c8, 0x1b3cdcf9bb0690ed3d8, 0x545bca4f7616a303d8, 0x2601a14163db, 0x840b2e8e9530ae4ea, 0x4a000005e9ead54553857435555d3ae4f3,
0x1484b761e13c1, 0x15d57eb9cb7eae3d8, 0x84b761e114e, 0x2177527f548551bd3c1, 0x54d5e990940a551bd3d8, 0x1384a50e94d4f3, 0x84a50e94d4f3, 0x21a78cf5f321530ae4f7,
0x1094a1d214f3, 0x865952bf64254cddceea8b29d02a3, 0xf9a52801e4124f7, 0xfaca34e481242004fc, 0x815492a93b7ebf480f26c187, 0x7f4d28f00ba142c520, 0x4257e50a85bf15c217f9d08b20ec116, 0x85cc94a1e1116,
0x74e092c96954d187, 0x10b094a1e1116, 0x1094a1e1166, 0x10d094035c1c2, 0x74784af054d1d0, 0x15513a7a34cded871e3, 0xc82584af054d1e3, 0xc8584af054d1e3,
0x3b65b52a4e72451bd280, 0x8584af0454d1d0, 0x261d540c033e1e3, 0xc994ea03670d3ac280, 0x400000b96aa843c21812a3, 0x129cb094033ac280, 0x128084a3c53ac280, 0x1905420ff28133c,
0x8084a3c53ac280, 0x84af0455c1d0, 0x84af055c1d0, 0x80000000003468f3db5d47280, 0x1095e0a11d0, 0x1000000000068d1ee1495473c1, 0x21280611c2, 0x149860f0d6420b280,
0x94000018b50941d5433c1, 0x94a0000b342155c3c0b4f3, 0x800003ac50941c30e4fc, 0x8f09405c7520, 0x84aaf287539, 0x109541a43540, 0x852a109ee96a194b54a, 0x8276e573496a9754a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkPacket oracle packet58 state58.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state59 : {s : Snap // s = advance oracle packet58 state58.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet59 : List Nat := [
0x4256bce8754f, 0x8000038f0941c130e4fc, 0x8000038f0941c1364fc, 0x2657c853b6e0747d011b, 0x8eb095c083d011b, 0x1143d80254a, 0x8000003ec285b550, 0xe80e0c8755d,
0x10109409d011b, 0x148012e33962a3, 0xa56071bca5262560, 0x5424984ae4aa85e0565, 0x109409d011b, 0x86148052a7, 0x212801503c1, 0x11e1280504fc,
0x1db50c1468154f, 0x212805011b, 0x84aab4873c1, 0x1010943872cc, 0x101095c073c1, 0x4ae94a76c03cb539, 0x171541040b3f560, 0x202128023c1,
0x292802c662565, 0x8332b094387567, 0xa666561280256e, 0x6efd612802574, 0x108c0124cb575, 0xda4009f81576, 0xda56128181574, 0xda561280256e,
0xe822578, 0xa4a0a4e4ed846257a, 0x2933eaded62a46b57c, 0x4fab09478357a, 0x9f561280256e, 0x86b0942cb812b1, 0x86b0942f812b1, 0x10d61281812b1,
0x10d61280257a, 0x49916c0413f57c, 0x1584a9787580, 0xa5b32687c3d6dff581, 0x46b094387540, 0x2b0943872cc, 0x20856129400540, 0x119292807567,
0x100000000006aa41904e7591f81580, 0x85612802540, 0x14801e3396580, 0x21ff284057dca11fb581, 0x5612802581, 0x21280211b, 0x10ec628023a2, 0xbdaaf6c80257c,
0x4a03d0e6d802584, 0x2a5d4aa800358d, 0x5aba314a19d82158e, 0x9d52ba36c80630595, 0x9d52ba36c8050595, 0x100001f5abba08080f59b, 0x9d52ba36c802595, 0x2000000000000000000000009d15618459b,
0x80000000000000000000002f5aaf14a58359d, 0x775aabfa285005a9, 0x1d14e0875aa, 0x5aba314a198658e, 0x552ba37b8025a9, 0x675aba314a18758e, 0x800000e675aba31438758e, 0xaa5746280258e,
0x57e31429e1595, 0x1548462850059d, 0x10a4314e0875a9, 0x80001499918a557c835ad, 0x171a983434635ae, 0x14b4611434e15ae, 0x200000000000001296862fbb9676c45b0, 0x8000000000080004a55218a576e815bb,
0x154846280258e, 0x149228ca04c59d, 0xe84f63ca78215ad, 0xa92314ae055bc, 0xa401c352c8074f8, 0x200eb952c9e400291, 0x5204a49686e74004f8, 0x15246294001d3,
0x520aa8c53eb5d464f8, 0xa9231401d44f8, 0x15246280224f8, 0x1492314ea50a14f9, 0x1524628021d3, 0x15153fe1b1f81bcdd4f9, 0x4d18a7bd18a1503, 0x4d18a7b78a1194,
0x4d18a7b783194, 0x9a314f602194, 0x9a314e07503, 0x8c52fe94d0b5bc, 0x268c557e95e25bc, 0xadaeb1466e150a8215bf, 0x2314bfb254dfd5d8, 0x4d18aafd2815bc,
0x9a3143d2815bc, 0x13462860815bc, 0x52502eeac8455b905d8, 0x9a31406d2115e4, 0x268c595c89b905d8, 0x4d18a1dd8f05ee, 0x9a3143b01905d8, 0x9a3143b0904fc,
0x9a314306b5d8, 0x1346286014fc, 0x2b18c51b66ed215d8, 0x3235ece855ee, 0x158c628dafaedf23d8, 0x4d18a368c35c3d8, 0x4ba2a4fed4196aaba859509eec11a, 0xac661b5aa9ae90fdd5d8,
0x268c5937435c5d8, 0x7dec1fb51f8bfa1435d8, 0x326986d722435c343, 0x26986d722435c343, 0x268ed722435c343, 0x4d18b22435c11a, 0x942a915a5306c343, 0x9a3140435c11a,
0x9a314035c11a, 0x9a315a0e1187, 0x13462806111a, 0x13462802187, 0x8c52eb65a2280, 0x118a5d15a2280, 0x472b8e5f2a181343, 0x118a5d780b3a2,
0x10a55f6b5ec95ea03d8, 0x2314ba022280, 0x118a7b6b81194, 0xb852a641757833a2, 0x46282022194, 0x2314e162280, 0x2315628623a2, 0x933292876013d8,
0x4628022194, 0x462860811d9, 0x20631461241c3a2, 0x23143283c3a2, 0x231432873a2, 0x40462860123b, 0x1d241610b8553c, 0x4628601005,
0x1d05f00f4114fc, 0x4c04adede7530ae5bf, 0x10318a3fbb823c0, 0x2063142bb823c0, 0x2352a555593a40610fcd12b4, 0x1000caaa85554f290000595, 0x526f252aaa9faaabd21a49b086c595, 0x2063142e822b4,
0x2063144c823c0, 0x2063142e582178, 0x21f4628082178, 0x40c6280822b4, 0x4e39680823a2, 0x239680823c0, 0x2004b5755c055d0595, 0x986d57975a0a022aecc5bf,
0x46280825cb, 0x2ab6bd9494b3e815d8, 0x202314e075aa, 0x40462802343, 0x19046284025d8, 0x1904628025d8, 0x124628025d8, 0x4628025e4,
0x7ecb609d3815f2, 0x15001f2815f9, 0x3ffaaf141f2815fc, 0x4d6af144d815fd, 0x7ec2af1417a815f2, 0x6c2af1417a815f2, 0x5e01b5da35fc, 0xd95e282181574,
0x16822821815b0, 0x965403a2820b5f2, 0x135862821815ff, 0x46f4a6471aac83602, 0x131a2821815fc, 0x11a282181574, 0xcad8cae24304d35b0, 0x151a2818215fc,
0x151a28181602, 0x3f6150a85239ed3d4604, 0x3fe78a53de2605, 0x7fcf140de2605, 0x1d3b09542e39786e75aa1606, 0x7fcf140cb4281, 0xff9e28181269, 0x173d1a281821281,
0xaf8d145c8215ff, 0x15f1a2818215ff, 0x1f1a281821281, 0x1f1a28181269, 0x252acabfa640eda625fc, 0x1254714329b840b5fd, 0x468a26de25fc, 0x468a735e25fd,
0x1338429979ed33f5ff, 0x8d140de25bc, 0x94cf20275a35fc, 0x11a28181574, 0x24aeb8276e55a0b5fd, 0x252aca53259f5a35ff, 0x12ce8562ca7e6546b602, 0x129547143e815fd,
0x9543140b55ff, 0x542bfa956394292b602, 0x252a8e28181604, 0x12a8e28181605, 0x964de6281821606, 0x9a1dd070f4360f, 0x2a0228420b610, 0x12964de628181606]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkPacket oracle packet59 state59.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state60 : {s : Snap // s = advance oracle packet59 state59.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet60 : List Nat := [
0x9655a6281815ae, 0x12c826281815ae, 0x4b6f3140de2606, 0x1d085ed2381821611, 0x12926281815ae, 0x2aaa5bacb6e53cda2611, 0x4b608a06fd4606, 0x96c1140de2606,
0x12d8228181606, 0x1296281821611, 0x1296281814f3, 0xa41558a35de24fa, 0x1482ab140de24fa, 0xaa54da28025ae, 0x82f140de25ae, 0xea5554065a8230122,
0x7f5aaa033daa30606, 0xa65e28181122, 0x82f146b81605, 0x105e28181605, 0x291e281821606, 0x11e281821612, 0x2b1e281811d3, 0x8ab14ae4815bb,
0xa9556c60352da3612, 0x8ab14a7815bb, 0xad43d802613, 0x11e2818161c, 0x4514e68161f, 0x114e681627, 0x10a7c2480262d, 0x21bdc2f8159b,
0x43142f81539, 0x741e44c8759b, 0x43f3818162f, 0x862818162f, 0x22818159b, 0x400653d45ad, 0x13b58a295cd54fdd2bd, 0x84e28a7c872bd,
0x8e28a7c87269, 0x1001c94061928062bd, 0x830005aa1e1680630d, 0x14afbaa85a864baa0d95502bd, 0xfca9554f7fabab6f377aa0d955031f, 0x400784aaabeba0952322, 0x228a7c87269, 0x4a16c85002a8,
0x22b64f032cc, 0x16e9bdd650a130d, 0xaec53f74731f, 0x27f14e90332e, 0x27f14f0330d, 0x1068af50a80b5432e, 0x9da920374ed654aaa3075080b55550163, 0x21c06ffca964d7542cb956ba0155550342,
0x8008909a17250014c324, 0x4514ab03163, 0x4514f03269, 0x2b7514a0cd1163, 0x10a401aacc2d7, 0x2b75141c7163, 0x453a8de999131f, 0x56ea2803131f,
0x1071403d3322, 0x2a3540c200324, 0x401aaa59319ca954148354121ef, 0x401aaa59319cb4eaa67948d5553a0ec1ef, 0x56ea2802163, 0x138b31435017175, 0x1901931740e1175, 0x2174200261017f,
0x56fde5971ef, 0xa98abb142d21175, 0xb8abb142d21175, 0x20e28061316, 0x57628061175, 0x5762802163, 0x8a28022175, 0x45f386011c2,
0xa456c80231c, 0x157f0435efde55571ef, 0x2aba500edbaa5530cc31f, 0x11c56c802322, 0x456c8022a8, 0x7743b2aa35035080fd02cc, 0xa8d50a8000b5431c, 0x460016540f590322,
0x426a854272400d5431c, 0x248a280231c, 0x4fa01a4ca805339, 0xa8303c5f380216f, 0x8c03c5f380210f, 0xce80070b0e116f, 0x29024e7f17c03282, 0x1000451409610f,
0x156a82098000216f, 0xac5141c711a, 0x52a02c514096282, 0x5203c5140961f5, 0x5660164e8030c100, 0x8e0a2c514096100, 0x8a03c5140961f5, 0x203c514096100,
0x45141096100, 0x4514096100, 0x22451404e10f, 0x1514bdf27dd25d9111a, 0x448a280210f, 0x8a280210f, 0xdc808a1dbc9111a, 0x49503df96ca51158,
0x114fa01163, 0x858a1dbc9111a, 0x8a1dbc9111a, 0x138d142461c2, 0x11431c61f5, 0x29162860111f9, 0x4062860111f9, 0x21e28601111a,
0x2e1e28601269, 0x878b69343282, 0x21e2860601f3, 0x21a628601269, 0x21e286011f3, 0x15145872269, 0x11430f2269, 0x228601005,
0x138b145891282, 0x2011458910fe, 0x138d1458910ed, 0x5c5f9c5891170, 0x2301145891290, 0x2031458910ed, 0x8b145891170, 0x11458910ed,
0x57a4e83820fe, 0x2a2802158, 0x228020ed, 0xfaf491da5f697552151, 0xafc6380861151, 0xafc638082170, 0x52b087493652eb171, 0x2a0238221f9,
0x15825180822282, 0x14ac128d2482290, 0xaadaac212e11b822a1, 0x15f558754a5bb5e4e512d3, 0xac128c05e512d3, 0x2eab590945ba95521952db, 0x560946925a42db, 0xcdaaf55417d2b8e30c9baf30d,
0xcfac2f77d2b8e30c9baf30d, 0x13ac2f77d2b8e30c9baf30d, 0x15ff9550eb216c8640c31c, 0x158251808312d3, 0x200063b52ba8399056fa17f230d, 0x24e974a6bfe8531e, 0x17f591a87590b7dd640c32b, 0x14ac128c05a420a,
0xc9eaf5547dbb71c3b5230d, 0xfac128c05a430d, 0xac128c05a420a, 0x215825180822db, 0x1582518082290, 0xca92193eeddfa521f22d3, 0x36ab0bd4a552461f231e, 0x13a5543a84a686132b,
0x7d608e5524d52155, 0x43a10f656a81315b, 0x37eb0bd4a55243d32339, 0x7d608e55243f231e, 0xfac11caa4812155, 0x7d608e55241f3339, 0x56d608e5524f3341, 0x7d608e5524f3339,
0x67d6128752461952a1, 0xfac11caa48612a1, 0xfac11caa4822a9, 0x932a07be8531e, 0x4babedf509cf607c1339, 0x6fd617ace95c79b0ddf29e, 0x26750a8d0a9b9420bbf339, 0xdadac2f52ddb8ed7b4297,
0xa9efcaa9f2b2148d5e4431c, 0x757ed742575593bfd8ee44339, 0x37eb047bb34d4297, 0x6fd608e534d4297, 0xcfac2f59d9d71c6193429e, 0x66d5612de71b8c1342, 0x7d608e534d4116, 0x67d608f6ea68c129e,
0x3e90b9b04ecf344, 0x7d608f6ea68c129e, 0x3e35d0186cafd73339, 0x6d7f5756aaa1b5d594ebecdfc346, 0x3eb568f6ea7382339, 0x20a549fb7b537093346, 0xdffeaead55436ff6b6abeba33348, 0xd9efeaead55436ff6bebeba3331c,
0x9efeaead55436ff6bebafa3331c, 0x13dfd5d5aaa86ded64c6bafa3331c, 0x119caad4795085774aa9776164, 0x3eb047b7536c5164, 0x4f5608f6eba0821f2, 0x15719654b9b0e1ecf31c, 0x801b3f64aa9f332115fe461339, 0x7d608f6ea6821be,
0x4f4ea08f766821f2, 0x4f5608f7668229e, 0xabaac2f59db0e1ecf2c0, 0x7d608f7668215b, 0xa9645298e9051be, 0xabaac11ca6821be, 0x2a94a8bf49ca82c1c29e, 0x1d00076555401c8062c0,
0x94ded2d5555645b86131c, 0x1d003656547d0000339, 0x9faaa190ac837257b545761d0, 0x5d5615d1c06d43348, 0x4f0a85b20dc94043761d0, 0x6dc0395002348, 0xac85ad2d554f68536a, 0x4003ac8403d018136a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkPacket oracle packet60 state60.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state61 : {s : Snap // s = advance oracle packet60 state60.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet61 : List Nat := [
0xac8403d018136a, 0x2ae11291c80f5376, 0xec9c04b5386, 0x20a32a8049639e, 0x94e0075990050fa, 0x206c9955955eedd323b, 0x10c15d3c1, 0x23dd932ab286ed77314e,
0x321020dcd45364614e, 0x20c00a92f39e, 0x1d708f74d4ecf434, 0x410d537f7b38562aa65ba42c2, 0x8764723b571ec6e1336, 0x116c23bb1ec6e130d, 0x41042ec6e1336, 0x10e8190f692f3c5,
0x754d732a18566ded4dd42af1de0d7, 0xd8a7b4206c6e10c6, 0x9a7b4206c6e12c2, 0x27b4206c6e10c6, 0x279a06c6e10c6, 0x6d720b530d, 0x5fe06c6e1346, 0x25298eae10b941d90cef335,
0x2aa0b5640b5ef213e4e5, 0x47b65c9d8180824ed, 0x4d083637b4137, 0x4d03637b4137, 0x20a665a394bc86aaaad175c931d8, 0xf86d0ab84f66ba331d8, 0x3e9790d54a11ca6bb202a2, 0x7c36aeae836fa33103,
0x7c2a15a40aaaaa8061d8, 0x7e57250aa4b6fa42a2, 0x9a06c6e1103, 0x199952e8b75009bf137, 0x6d427f21d42aa0a17f2164, 0x15df0656150d9a37d3137, 0xaaaa654206ad904164, 0x1500b406c6e1137,
0x19d930d36d2d983729722a2, 0x102b406c6e12a2, 0x2aea5f95d1ca6822c2, 0x452da03637952c2, 0x361542d92d5674043761d0, 0x8a5b406c6e1104, 0x1569f4665552555665540ae11be, 0x43da03637761be,
0x87b406c6e1104, 0x4a1be98aa71e84666821d0, 0x41cf525a03637951d0, 0x41cf35a03637951d0, 0x2aad08ed198eba379529e, 0x10593d4a92b219b3dae12c2, 0x2001acaa943055d0002f4, 0x1500b48000242410e,
0x2047d500005110, 0x4f35a03637951d0, 0x9e6b406c6e11be, 0x9a5379d15e7754061d0, 0x12d64ba1eaa13ae11ae, 0x43aa7420fa6821e2, 0x155b3a642187df692f20d, 0x105b406c6e11be,
0xb406c6e1104, 0x106bc16e11be, 0x2000e92f316, 0x1300836c6e131c, 0x100836c6e1137, 0x102836c6e10c6, 0x836c6e10d8, 0x7756fce10b61d5d55d52f103,
0x3aa1ef1f692f104, 0x7543de3ed21104, 0x1bbb5497e1d86f51cc137, 0x2eb276a92ed5490ed2302a2, 0x100000000000006eb276a92ed542ed2302a2, 0x864d4c8e28231c, 0x7741eca3ed2302a2, 0x7741de3ed2302a2,
0x2a14acdb5cd0ecaa30327, 0x542da8401aac332, 0x19548552d55f87653db335, 0xe80ded0ed230327, 0xe80de3ed2302a2, 0xe85d7cef61e3b55d52f327, 0xeeadf9c21563b55d52f103, 0x1dd5bf3942c7692f103,
0x20d5f1855fef25fb2dad9ac134, 0xf8357534a3335, 0xe80de3ed21103, 0x1d54976a71a86f51bd104, 0x2bf2ed42d0ed21134, 0x562855ed0ed21291, 0x56155ed0ed21291, 0x7f4284de95074aa12a2,
0x5625ed0ed21134, 0x804ded0ed21137, 0x75c3b2b2d810dea610197, 0x80ded0ed21104, 0x4000000000000000000000003900e0c9ed21134, 0xa8f6ad5a957cde4d675e749bd0137, 0x80de3ed21134, 0x8009752aa0005cce137,
0x19099e1e5c8316d, 0x2012674aab852126c05cce197, 0x1b3a56c24e9decea514559501c5, 0x5eb16d21197, 0x1fd91c7686f56b1c5, 0x1090924d80f0c28b, 0x4294921b3e424c70070291, 0x45b02e7b0c8db65686f530bd104,
0x4a1b06a355adb7a1ba4d212, 0x19017000002102a2, 0x42090d877d55adb65686f530bd179, 0xcab647dc8d53ae471c0139550176, 0x1956c8f18d53ae471c0139550176, 0x43beaaff5b65686f53d50104, 0x1b3a554102cd52176, 0x26dd95575400fd2179,
0x1097847b2bed86f53d501c5, 0x23d08f657386f53d501cc, 0x741cd1f655571cc, 0x27d0a9e29c37dd5f501d2, 0x5e4de4d429b336d7a68c21212, 0x6426a1bfd36c086f1aae213, 0x10a42e14849b00328b, 0x8577ff42db5ed86f53d50212,
0x1f49ded2eeae1d95ef5aef7d50213, 0x10080eda5dec3b2ae9d86f7d50291, 0x321aa515546d0012102a2, 0x87ca59421f2a80b542bd, 0x1d689b2bed86f53d50212, 0x13081fa4d213, 0x14841bdfe41959d5f50216, 0x1005e3ed21104,
0xb5e3ed26101c5, 0xb5e3ed2301c5, 0x2192a956f686f51bd1d2, 0x5e3ed2301c5, 0x2f298d0a5405521d2, 0x800000b775f33d4273215386f53d2169, 0x5e3ed21104, 0x41b692f134,
0x102836d210c6, 0xe80c3b37a023169, 0x15154ab1807197, 0x3a09d5c6d9b25dea11c5, 0x1596aa9ed9d35ea301c5, 0x2a339cbbbb526caa1142, 0x4e73a4659336d211f8, 0x554534c27bb34aa30212,
0x4e73a47b36d21142, 0xa9c6a78136d21142, 0xa92a78136d21142, 0x742e86b84b97177, 0xa92a7836d21142, 0xd8a36b405ea301c5, 0x9aa7836d211c5, 0xb95b2350de701ef,
0x3b69f91e126c51f8, 0x9e75836d211ef, 0x54076391a99d453cc20b, 0x6540476391aa6de70212, 0x9a08c3be6d21174, 0x13411871ed21174, 0x9e04a0936957005, 0x13411836d21103,
0x1341836d21005, 0x41836d21103, 0x836d21104, 0x741f5e5592c862134, 0x10e5bc7822144, 0x101871ec5173, 0xa8aa7bc0773174, 0x871ec520b,
0x4000001d56c05d96eca3212, 0x14861485216, 0x871967b2a85290, 0x815e3ec5212, 0x102836c5212, 0x9a7b406c5291, 0x27b406c52a2, 0x54b60f3e840b2bd,
0x1482b406c5171, 0x1d0854ec7559595912d2ae118, 0xed941b406c52cc, 0xebc1b406c5005, 0x2d4b96aaaab2d7b822cc, 0xbbad95470ee6a2841502d0, 0x1000b75b2adb57a17351420aae2d2, 0x800aa45548e900002d4,
0x3b27adba16c532d2, 0xbbad95473cecab9a8a16cae2d0, 0x407590f2100002f1, 0x47590f2100002fc, 0x15908f2100002f1, 0x3b27adba16c52d0, 0x6764f5b406c52d2, 0x764f5b406c5178,
0xec84b406c5178, 0xa556433f1f8, 0x401cf7dd18565401a10ce218, 0x2006eca8c2b2a05741a10aae218, 0x2fa159502ab21913a10aae218, 0x1d00b406c5005, 0x106b406c52bb, 0xb406c52d0,
0x25836c52d2, 0x4735e775484e2224, 0x836c5224, 0xb45f15c7b2fc, 0x2e00292872fe, 0x26bca5822302, 0x42d065822175, 0x2e0cd06582231f,
0x10003834d9dd9d9d33be8504204143, 0x103f4299f24035a2152, 0x20cd065822143, 0x4ecce30cff325546152, 0x4d065822143, 0x124d06822152, 0x12cd0682216d, 0x4d06822143]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkPacket oracle packet61 state61.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state62 : {s : Snap // s = advance oracle packet61 state61.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet62 : List Nat := [
0x8d20496e43b152, 0x41bc7822175, 0x2e5183504822181, 0x2e30a8355028221b1, 0x14dbfcfaba6f26e59a00ce2ae, 0x2ae1a83550282120d3, 0x32902454eaaaabd2364024ce0f7, 0x170d41c8141b50d3,
0x4b6edd82e8621b1, 0x1bb00d556404ce2ae, 0x171c18341b50d3, 0x21c092a85181, 0x2383068220d3, 0x4f6817299619d, 0x23d77554b2d75d54cda7d2501c7, 0x2e0903b82214d,
0x2e090682214d, 0x209068220d3, 0x40106822144, 0x10e3822134, 0xbc7822175, 0x408502682219d, 0x85026822159, 0x5654aa90d555aa55241219d,
0x128506821219d, 0x8506821219d, 0x1010175d52311c7, 0x850682219d, 0x9c506f8231218, 0x65e0f4f862269, 0x4e796969265231218, 0x106823111a,
0x810c9e9265221c7, 0x10706822118, 0x8cce51f4e90d5a21c7, 0x837476f8220ee, 0xacaa955423aa82a34120f7, 0x106e8a68220f7, 0x20dd008220ee, 0x20d068220f7,
0x10682211a, 0x11bcb0a48214d, 0x159b39f2abab05cb5155, 0x8d4ea5e85b82163, 0x11a9d4b03b82163, 0x11ba4b068219b, 0x11a5cb0682153, 0x11bcb0682153,
0x1126480861163, 0xb49318a3821b1, 0x52ea1c0094d1c2, 0x522b5edf1f2b761c7, 0x2049302c821c7, 0x170258d4c821d8, 0x2e04b02c821d8, 0x204b02c821d8,
0xa647d4821ea, 0x14b5b672e8c6f2b951f2, 0xa811d47d1a4b51f2, 0xa812c7d1a4b51f2, 0xa5a5832c961f3, 0x2a04b0634821f2, 0x2a04b065821f2, 0x1502498524b51f5,
0x150258524b514d, 0xa9dca2bcb4482152, 0x42aa4840d4061d0, 0x2552cecca8f56866be20a, 0x5f7556742c102e218, 0xa9556764355552beab741ac20a, 0x54aab3b21aacaf55ba4fc20a, 0x490a11a574995002228,
0x66d2a1745346c159, 0x5435b2c1aee16ac228, 0x5536b6539431dce0c0d8, 0xba554a58209dda4159, 0x15025839cb50d8, 0xa5a5811dc96152, 0x2a04930682159, 0xa95a2b8e50d51f5,
0x1bb0019120a, 0x2a04b06820d8, 0x811d54d34b514d, 0x2d28542a7ed53cb5152, 0x10d42a58d044e1f2, 0x16cd8ca5e807420c112, 0x408527a9d37420c112, 0x5b2d296aaaa53da7440d9,
0x812d4d34b50d9, 0xada49a9e2b82112, 0xb4a5a870cb50d9, 0x21c037b82112, 0x1025834b50d9, 0x204b06820d9, 0x96f919bb332294296103, 0x4a6e5f3edfc24960ca,
0x554a01aaaaa80614d, 0xb941c6adc960ca, 0x1b970640382103, 0x1481834960ca, 0x2324241614e, 0x323a8d67750ba87e0ed152, 0x56e52b73aaf9509b2fe4156, 0x82c1add6152,
0x10583496156, 0xab870d96405e3159, 0x8d3f209782160, 0xa8d0d96405e30e6, 0xa8d0db405e30e6, 0x92ad0a5e1b82159, 0x2a4956772fbda4159, 0x2beb2acee535a40eb,
0xa8fe4a1b3b80820df, 0xfccccaa9c557daaa8035c10e, 0x1f9550aa9ff64d5f6aaa5518433cacbc110, 0x2721c010203ca83520142, 0x9de6d540c9eaaaa1518437acf0e4, 0x1f952aa85ff64d5f6aaaa1518433cacbc0e4, 0x100276564075555000110, 0x1b50aec8b7aaef29043f0cf,
0x15064a1b3b80820cf, 0x654d402b255d346c0df, 0xecacea57e9355550000e4, 0x864ab3b76b6f7e93555500012c, 0x1524a1b3b80820cf, 0x8deecb3a95aacac8020df, 0x12eeee455ccac80820eb, 0x2a135732b25346c10d,
0x20fcb3ab295fae55564047b10e, 0xb8e4b3a92baaca806113, 0x54292ae6564a6820eb, 0xe84abaaa6f765b792babd80610e, 0x134dd4fdfebb759252a4ee0c6, 0x2e7696d8497dd81e40f8, 0x80dd4acacaab8497dabd80a40f8, 0x412aa0dfc86554e2a800410a,
0x150a4a1b680820c6, 0x5ab355872535ae10eb, 0x1255a10e48c210f8, 0xac82787560b8210a, 0x655e4e15555033646103, 0x1524a1b680820c6, 0xebceb680820cf, 0x55574d5874a682103,
0x151a1b680820c6, 0x2021b680820c6, 0x202b680820c6, 0x2a381680820cf, 0x2a07680820c6, 0x20b680820cf, 0x9af006b950d8, 0x5c9293af0dc61950e6,
0x2e0e5026820e6, 0x2e0b026820e6, 0x2e0b0682103, 0x20b068210a, 0x4a79c1cb510d, 0x6ec31cb510e, 0x4a7834b510d, 0x819431cb510e,
0x11810a48210f, 0x37228efd5117, 0x81834b510e, 0x103068210f, 0xfb8482117, 0x12848212c, 0x10682134, 0x2550233018d6108b,
0x1069dc256108b, 0x1069c3d6108b, 0x20d2d8021142, 0x212501561117, 0x1581f81d61152, 0x106f81d61152, 0x17fa555a3959d5a8d59750153, 0x12c185729cea1153,
0x25d8959b374d2e1130, 0x1d0f9c327aaacc82810155, 0x12c18559d610d0, 0x25830a05610d0, 0x2583015610d0, 0x100000000000000012ed7f50d555564320d0130, 0x100004800c802153, 0x21d540c033e155,
0x80a00000000000000f201aaac800e156, 0x20d0156108b, 0x80000000000000016f24ad8eaab32f90c0e0d0, 0x176ceae85ac2fb5117, 0x2f26d8eaab32f90c0e0d0, 0x170eaa90e4e087142, 0x2000000000162e56be7295b846159, 0x800001400003860a9d432792b846159,
0x2f21c7555997c86f70d0, 0x2feb655d0b585d22159, 0x2ed9d5d0b585e2160, 0x5e438eaab32f2c60d0, 0x2a726d8eaab29d58c6161, 0x292aa9ca7dec755555d19a85de3f16d, 0x5e4db1d556642460d0, 0xbc9f23964e07161,
0xbc9431f664246159, 0xbc871f6642460d0, 0xad9c156bf8e122159, 0x1790e39642460d0, 0x9b24ff8022152, 0x190a4fbc8022161, 0xb9d32a5aaaaac80220c9, 0x1793dc950c80220c9,
0x22e5fe7291d5e2174, 0x179069642460c9, 0x3eff4d874246003, 0x477b51ef055ce0b161, 0x9b6bba3a5f2aee33f161, 0x400000000000000000000000000000000000000000356ce08ebab2d3460d0, 0xf9a042b2d25460d0, 0x1f340856415460d0,
0x1f34085642460d0, 0x400000be83d8ec2460d6, 0x1f3409642460d0, 0x299505872ba4cb117, 0xff879642460ff, 0x2b7a180240b117, 0x1f069641546125, 0x65f65655b54661c0b117]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkPacket oracle packet62 state62.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state63 : {s : Snap // s = advance oracle packet62 state62.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet63 : List Nat := [
0x2eefeb91e56654616310ee, 0x1f069642460d0, 0xe8679642460cd, 0x9e79642460cd, 0xf87964246003, 0x106964246003, 0x8bf29ae6060cd, 0x1340b42460cd,
0x106b4246003, 0x20d01460d0, 0x20d78010d6, 0xe84516b3023b7320ee, 0x158218a3094109fb0ee, 0x15832e5004c0ff, 0x1582182a30509fb10b, 0x158f59f957420b10b,
0x15832e505c90111d, 0x15832e504f010ee, 0x21c1d74000ff, 0x9237929e658311d, 0x1129f5594df4125, 0x1247e504f0111d, 0x248fca080011d, 0x12de500f114d,
0x22fca08010125, 0x22fca08000ee, 0x81afcb61e311d, 0x22fca0000ee, 0x1161da407125, 0x554252abf9bc9dc5314d, 0x20000000000000000000340ea83b3866ee51f152, 0x8b0c3f59e414d,
0x116187e12414d, 0x22c30c0e414d, 0x22c30c0711d, 0x2b043061270117, 0x11618369a53011e, 0x11618369a70117, 0xce9c0024cb11e, 0x179161837382f0f0,
0x11618369a30f0, 0x22c3061230f0, 0x361cec8eaf61caa1117, 0x251c30320a2125, 0x2e50d431c0a3130, 0x2705431c0a620f7, 0x54608b9b3ecd6a1132, 0x2e1d431c0a3130,
0x1000000000000009d0327cabd9e6e537b142, 0x2e39431c0a314d, 0x2e2c31c0a314d, 0x22c3140e314d, 0x215c30163142, 0x2b7e4ce9eaf61caa1152, 0x1f3430163130, 0x27143005630f7,
0x22c3005630f7, 0x22c30163005, 0x8d2b8ea76a04130f0, 0x128c2a1879470d7, 0x1286a1879470d7, 0x250d4300c70d7, 0x250d4300b30d7, 0x4a1a860000d7,
0x21d4300940f7, 0x2e054300370f0, 0x21d4300370f0, 0x5a2820117, 0x43a860000a3, 0x851b2ae24dc640f0, 0x4586000005, 0x41a10000ee,
0x41a0000f0, 0x26980020f7, 0x429800211d, 0x43800211e, 0x17a9545e8022125, 0x21954c968022129, 0x2a152c763c56b12b, 0x2a11554ca0fa556b130,
0x2a1506c176b73b132, 0x542a0d82c54ab135, 0x15577a854bd99183aeb51db142, 0x400000000000000000000f17d20c7e3d573ee9bb14d, 0x8655324b33e123152, 0x3eaa101cbf415372b159, 0x150a96599d2c21531cb159, 0x292c32f94ecacb160,
0x8655324b320771f159, 0x8655324b32074f14d, 0x2aa2a9fa96599b34151db160, 0x10caa6496640e314d, 0x10caa649641e3152, 0x757d74d73840aa1160, 0x10caa64b41e3152, 0xbd42aa64b64605160,
0x86155325b3ae05160, 0xb9d542a294aeab2a1dd90642161, 0x8655325b3ae05160, 0x5aaa50aaea82aa612ea84ef76b161, 0x5aaa2a854b6cea84ef76b161, 0x10caa64b66cc00161, 0x154aabbd422deaac8d33b6b92b162, 0x10caa64b66c0116d,
0x10caa64b640616d, 0x21954c96802152, 0x12479359b05171, 0x3252c794941f1b173, 0x255325b726a305171, 0x40000000002673255376506174, 0x255325b76506174, 0x255325b76a06171,
0x82a116db6ee6380b175, 0x290000000000000003c568001178, 0x5a3384c91e4010d9, 0xb80000000000000000fb680217d, 0x65caa64b6c0517e, 0x40edb5b94d2b191, 0x157196a9b97d7280b191, 0x255325b7e060d9,
0x252c7b714b3b171, 0x4aa64b6c050d9, 0x98d4c96802171, 0x865542a584baa0e3174, 0x47a1552cb233f485175, 0x4cf26dbe29e1217e, 0x2399d9280a9b6e129db194, 0x263d5d552cb2fa6a1a80b175,
0x4baa152db3aa380b174, 0x26f5b752db3aa122174, 0xa5b2b26baaca806175, 0x32d959906e65640755194, 0x22acc8361597950f77199, 0x137aacc83615979570d437b199, 0x1316d45b6bcdcad437b0b1, 0x26f50a961d9d51c37b0b1,
0x26f50a96d9d51c37b0c8, 0x82ab24db4181950c8, 0x137aec836592bc0cfbb12b, 0x2f5d553243b3aa16112b, 0x2f5d552c3b3aa161130, 0x8f35400135, 0x95a571475b19a, 0x21edffbe9bf9c7b0b1a1,
0x4771c6b2a5597f0a331a5, 0x23b895d2ebf859b0b160, 0x23b895d2ebf8db0b159, 0x4000000b7122ebf8d750b159, 0x23c5d7d30353160, 0x33a776703198eaaadd319a, 0x800000f2ce3b466fb3ab2dd3166, 0x14956d347ab4c1a1,
0xc956d9b348c74c1a1, 0x11e05f47dfc166, 0x21954b0ac802152, 0x2000002419d087a3370a47619a, 0x54aa6f27856560519a, 0xee820ba8ea672831a1, 0x4dd23a8ee17050a3, 0x5722996a0761a1,
0x524c83f12a9761a5, 0x1339edf1a9761a5, 0x52aa13cb530e7961ad, 0xb5432396a60561ad, 0x14aa849701d211b0, 0xa55427830d761b1, 0xb5432396a0761ad, 0xa54c6780d961b1,
0xb4b2396a0761ad, 0xad4c723b7d4011b1, 0x4991cb50f961b2, 0x8391cb50f961be, 0xc9d4780f761c5, 0x4b2396a0761ad, 0x32396a01761a1, 0x32396a0761a1,
0x251b5a174c920b1ad, 0x53239a0196118, 0x238d24161b1, 0x54b239a096122, 0x5323960b6118, 0x323960b6118, 0x21528dadf94c94a0b122, 0x253cb1a976122,
0x7ca153f640329d014f, 0xafabd99a56b95729d00fb, 0x200006800005ea53ea2ae64dde75a02111, 0x8013aa199553508aa4cac8aa021a1, 0x983daaf144c8061ad, 0xc80012caaa994aba6cac8061ad, 0x253cb70f76132, 0x4a7960576122,
0x13cb16b76132, 0x27960576122, 0x8280d96132, 0x4a099c61673f1a5, 0x13cb0eef61b2, 0x13cb1af61b2, 0x2a02c9d07d90c73ab1be, 0x1533cd806b91d129,
0xd8be0471be, 0x21334508f6993b1c5, 0x21334515a99b1100, 0x10aaea9ea10fbf296143, 0x46aa7666bfb5cbbf2960fb, 0x400000000007a754f15b7bf21960d0, 0x1000034000001f4d46358dde7540416088, 0x9278ae0b6088,
0x278ae0b6088, 0x27960b60d0, 0x4e68ea0b60ca, 0xe818ea0b60dd, 0xa64780b9360fb, 0x818ea0b60ca, 0x5dcded518e0f60dd, 0x8ea0b60dd,
0xd87960b60fb, 0x104960b60fb, 0x960b60fb, 0x2a032c03100, 0x4553db320b5111, 0x8db36aa015118, 0xc81dbf207120, 0x8c14bfd383122]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkPacket oracle packet63 state63.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state64 : {s : Snap // s = advance oracle packet63 state63.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet64 : List Nat := [
0xaeabf874030a9546129, 0x20e466ea4a104131, 0x400e65c9857526aca8a9020dc, 0x193559b6b219096d4fea113e, 0x326ab36d643212da9c6113e, 0xcb80743f6060dc, 0xc81f43f6060be, 0x1b0f7f00113e,
0x5321dbeee05143, 0xcb805beb06146, 0x19700b7c030dc, 0x2371edf770d7017, 0x1903b7c03017, 0x32072c030be, 0x1141bdc035120, 0x36379d2e85122,
0x40e5ef8f7122, 0x10000000000000000f29e15996a8ab553146, 0x436ca758f1e14f, 0x800000550a436d9b382fd173, 0x436ca758f7146, 0x436cb58f7122, 0x8d596b06122, 0x10396b06122,
0xd9231db643015146, 0x495b554301514f, 0x15b7ba9eaaaab33a05646300c9, 0x400000000006800006da5dd4f5555599d535646300c9, 0x20000000000340003ced55ba3b5577bf49aaaaa8060e6, 0x436cb75ea8a10c9, 0x5536a1845bd5591a4b6b92b173, 0x86d96e3a8a10c9,
0x256ac9d9921deaac8d33b6b92b12a, 0x256e9d9921deaac8d33b6b92b12a, 0x4ecc90eca108caef95113, 0x86d966a8a10c9, 0x86d9669210c9, 0x1000000000000000b3b154f5595973d50c65f30d2, 0x86d966850c9, 0x10db2c030c9,
0x2072c030c9, 0x4b3c6ae51d47c0d2, 0x10f5b2eee050d2, 0x10f5b2fa050d2, 0xeb642060e0, 0xeb65c030d2, 0x23d01553113, 0x1d15c03120,
0x85d2c03122, 0xb746480212a, 0x1d2c03122, 0x4d2c0310a, 0x9e0dbe68e12139, 0x13c1b65c032139, 0x10aa800997213b, 0x200b65c032088,
0x495b5540350b1, 0x20f0cdc501125, 0xb65c0320d2, 0xdbc0f20d6, 0x963c52139, 0x20ab2c032139, 0x2b2c032088, 0x12c032088,
0x2d2c501139, 0x2d15c03120, 0x2d2c03120, 0x1385403139, 0x23c831d4030d0, 0xcc831d403140, 0xc831d4030d0, 0x228b1d4030be,
0x8b1d4030be, 0x851d5c000d0, 0x851d4030ca, 0x8eb2070d0, 0x8f1d4030d9, 0x8011d403140, 0x10071d403139, 0x11d4030be,
0x4570b41c97c030ca, 0x170b41c97c030ca, 0x437341c97c030dd, 0x1500dee2cc968020e7, 0x1fb34a64cac806139, 0x17341c97c030ca, 0x5ea66da80050dc, 0x17341b7c030ca,
0x9a0dbf6060dc, 0x13d83a050dd, 0x9a0dbef040e7, 0x806dfd0d930a3, 0xa83dbfa0c330a3, 0x1341b7c03017, 0x20dbfa050a3, 0x41c97c030ca,
0x41b7c030a3, 0x832c03088, 0xbf4030a3, 0x972070ca, 0x12c03088, 0x6c2b4a0750a3, 0x6c2b4670350b1, 0x6c2b490350b1,
0x100000247b42e50150d0, 0x4000000001da7f70150d0, 0x6c2b40b50b1, 0x215a7bb0150d0, 0x42b4e50150d0, 0x215b65528550d6, 0x42b42b0150d6, 0x42b4b0150d0,
0x2e7b4a0750d6, 0x42b4a0750a3, 0x4aa05a12b95089, 0x173da12b9508b, 0x215a12b95089, 0x40a0206208b, 0x42b40b50a3, 0x42b42561089,
0x42b4246003, 0x8568022089, 0x856802003, 0xb412caa109d, 0x16b42caa10a3, 0x9205c53aa895570cc, 0xb42caa109d, 0xb640d2600a3,
0xb640d2109d, 0xb42d2109d, 0xb42c509d, 0x16b5a0900a3, 0x2b056810250017, 0x20f6810250017, 0x40568102500cc, 0x16810250017,
0x100000ca7699f2655565a4800cc, 0xb4d0a500cc, 0x2be3893655565b2000cd, 0x4036802500cf, 0x16802500a3, 0x44f81f5764122061, 0x1038ce5a040cc, 0x89f03e864122061,
0x113e07d08022061, 0xe831c050cc, 0x23830c59010cd, 0x22405d08022061, 0x3a0e3680220c1, 0x87018db2fb0220cf, 0x52ff051b64a7010d0, 0x10e031b641220c1,
0x1b2831c0a0b0cf, 0x405d08022061, 0x1d081022017, 0x10000000001aa0b0d67645930c1, 0x1d08022017, 0x168022061, 0xb5a04089, 0x6c1db3e7040c1,
0x1000000000000000d2c22c87d0020cd, 0x3321db3e901320cf, 0x5f23db3ef000d0, 0x2a559245585646a5050ce, 0x3723db3e093201f, 0x3723db3e09301f, 0x6c1db3e09301f, 0x6c1db3e0701f,
0x52a155d3f43215895017, 0x1bb1ed9f4844f017, 0x3763db3e9083017, 0x954de5c9555999b245db0a3, 0x376725b3e07017, 0x1535cc8eaab320e541fb0a3, 0x80000000000d00000bd4ca83d0020b1, 0x463db3e07017,
0x33a76d964e12850a3, 0x805b3e07017, 0x33fa7b640601f, 0x6567b640601f, 0xc84b640601f, 0x1040b6406005, 0x249ed70a1ebed072, 0x100b64305072,
0x100b6406005, 0xb6406005, 0x16802003, 0x10f1c05005, 0x11c05005, 0x2000003, 0x14a835c581005, 0x1bf005c581017,
0x1b03dc58101f, 0x103dc581061, 0x202dc581065, 0x5c65281066, 0x2035c7281072, 0x2035c581077, 0x5c5381061, 0x5c581005,
0x955ba9065982078, 0x2e02905c7013088, 0x2e0225c7013088, 0x94d2895094f4089, 0x2e0270dc05409d, 0x15b5406a9820a3, 0x954933855094cd40a5, 0x974003d40b1,
0x52159d4823cd40be, 0x2e0225c7030c1, 0xa8f6ba905c0540a5, 0x4aa95d48e1cc3b40c6, 0x1502ba905c0540a5, 0x7e4b50c6, 0x1000000000010000001553daeac98a93eb84619340c8, 0xa9d2fa25c0540c8,
0x85d482e38f40a5, 0x29f1b8cb530c8, 0x4f7d482e0b8d50c9, 0x85d482e0b8d50c8, 0x54a3fd48e384cf30c9, 0x2148c9730ca, 0x10ba905c17030c8, 0x152776420bede86f0cc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkPacket oracle packet64 state64.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state65 : {s : Snap // s = advance oracle packet64 state64.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet65 : List Nat := [
0x9dfa905c7030c8, 0x10ba905c703078, 0x101386fe90130a5, 0x10ba25c7013088, 0xa85d386334d40a5, 0x521dd38652cd40c8, 0x10ba25c703088, 0x1528ceb678010c9,
0x85add29a5030cd, 0x16a43c24820ce, 0x5249c37f48f40cf, 0xa429386e38f40d0, 0xa49386e38f409d, 0x400000000000002567552148fae0340cf, 0x5777d6905c0540cf, 0x12a8529024340d0,
0x149409f38620d1, 0xaee92905c60340d2, 0xa4912e38f409d, 0x10000000000000042d71a7c6e109d710cf, 0x80000000000000216b8d3e37d571a4540d0, 0x10112e138f40cf, 0x2ba954a414a8769b710d0, 0x408e10150d3,
0x10c85529f1b8d6542155b7b40d6, 0x5252ca91ae8aa1950d7, 0x2d71a86377d0cb5410d9, 0x210a617f1a755ad72c0db, 0x4f18971f429b40dc, 0x4f18971da9b4089, 0x2bb6b0afb82e3029b40dc, 0x2ba954954171a9a9b40dd,
0x808971da9b4089, 0x10112e385b40df, 0x10112e38f409d, 0x200000000000000016a0620cf, 0x21b6f891e1efc0df, 0x57654918e92b4aa1089, 0xbdf9630d25030e0, 0xa83f12928de13089,
0x2a0fd5fc149467fc0e1, 0xbdca8408e3284da30b0e2, 0x101579705c65030e4, 0x1015f705c65030e4, 0x17a7f657c6371da330e6, 0x17b93ff0d1a8755d460e7, 0x202a505c65030e2, 0x101bf05c65030e4,
0x202905c6503078, 0x20225c6503078, 0x94a48c12b9d10e2, 0x1526fd766cea15c770e2, 0x1526fc33ae87655cf30e4, 0x1526fc4ae87655cf30e4, 0x20225c703088, 0xa4c36b006109d,
0x2f759d552fc863fd35385210c1, 0x2a380dc7030c1, 0x10b76575d9b9f57933a9ab8b94032, 0x1506f25c6503032, 0x1bb50abed853fae5098209d, 0x376a157db0a7c65098209d, 0x2a0c1dc6503032, 0x74b29d0478209d,
0x3212acc8ce77fab09820c2, 0x150f2dc650309d, 0x2a025c6503032, 0x2a025c703072, 0x5c290d8542a51a922cee0c1, 0x2025c27030c1, 0x100bedc7030c2, 0x20125c7030c2,
0x12850a4021ccc0e4, 0x29b9001300e6, 0x40000000000000594b0b4a35d084390007, 0x5ca585a57d0854c3b4007, 0x10126a3e921007, 0x199b03bc8010e6, 0x200000000000000000009751612f75b769760e7, 0x102fcd470a10e7,
0x2024d470a1007, 0x20f49182066, 0x2025c703007, 0x6ed4709610a4796078, 0x21bdf802eb5183b017, 0x100000000000000000003dbbf6dfb023eca3088, 0x11e12dc122017, 0x171e12dc086078,
0x11e12dc086078, 0x151e12dc06088, 0x5c78d5184ba9d309d, 0x11e12dc0c509d, 0x11e12dc06017, 0x10b496c54078, 0x158205498cc695088, 0x1507c8209d,
0x2e5703d27ea772b4088, 0x11e2dc06017, 0x17011215fb842088, 0x25d69c30c8fe620a3, 0x54f769b82e0b570c1, 0x54f7692e075570a5, 0x9ee0ae0cfe30a3, 0x12b540a4a9820a5,
0x1549c624214863510c1, 0x80000000000060000002b4be84a508642e7cf0c2, 0x21415c19c20a3, 0x843d790f8c219086710c2, 0x400000000000001fb673daeafd30cc, 0x4e90b75a4fa40c2, 0x4f0b75a4fa40c2, 0x565431ab9ef05cc730d5,
0x2ba18c4bec2edb930e2, 0x9e16e0cfa40c2, 0x2bbbeb482956b8610e4, 0x57428933a9adc233b30e7, 0x15ddf5894ab5dda10e8, 0x404ba57b7a40e9, 0x80974acfa40e9, 0x80614850ee,
0xea412148640f0, 0x1012e0cfa40c2, 0x800000000000000b486a705d630e9, 0x13806eb49c20f0, 0x1012a6b49c20f4, 0x15dd0104fe66fdde30fb, 0x1012eb49c20f0, 0x1000000000000000000003ae851a866d5b8420e0,
0x2f3e85406ad8610f4, 0x29004d419c20d5, 0x10c81292cb820f4, 0x2025c19c2088, 0x43658935f6bc610a3, 0x15d92a44eca865e3760d5, 0x15d034d520420d5, 0x842893559d23760a3,
0x15d034d42420a3, 0x55544a4ba736e2820d5, 0x555448939b533f8420d5, 0x2a024d424201f, 0x149e51d203032, 0x200000000000005ea941d30ea55d9010a3, 0x190b74ce08433a72f970d5, 0x56c3895d4fc8420a3,
0x3b22c84ab8b66f0d5, 0x2a536fc52aadddd4a10e0, 0x2a025c24201f, 0xba84f28f05760a3, 0x5d5d420e987af94960d5, 0x2025c242088, 0xb94d3860db60e0, 0x52a49c349f9964160f0,
0x95493865d24a30fb, 0x150386e50d6100, 0x10c94a95103, 0x2070dca04100, 0x10000000000000000b34a4ab104, 0x2025ca04100, 0xac1e1d0c196107, 0x560f0e8765b3b0f4,
0x10112bbaa97b9b7d30c1, 0x404ba9d215f7d30c1, 0x4102e974a6b0cc, 0x404bac95f7d0b0c1, 0x2025c013b0c1, 0x400000000000000000000ea49e11ee8f6f60cc, 0x92017496f60cc, 0x8097496f6032,
0x954c05b093215c0a3, 0x1012e06f6032, 0x800002a5fd224b2af74aefc0a3, 0x125224b2af74abbfc0a3, 0xdb80894af94960cc, 0x8000000000000034194bfe828777e5c70d5, 0x12402eb0760a3, 0x75c07501b771d0cc,
0x10cab8767eae93a171d0cc, 0x24805c0160a3, 0x2025c016032, 0x1000000000000001e5a7b5c34d0c1, 0x404484dd5af36909c0cc, 0x54a55508e5aecc8410d0d5, 0x400000000000000166bf89484f63f1c0c2, 0x125435c01d0c2,
0x24805c01d0c1, 0x2025c01d0c2, 0x2380dc060cc, 0x14a4515c060d5, 0x14a425c060c2, 0x2700dc0601f, 0x2025c06007, 0xa4354bdde1032,
0x85a515ce6280072, 0x6575a515ce00b072, 0x6575a25ce00b072, 0x6575a31dce03088, 0x6575a25ce03072, 0xca9225ce03072, 0xa940094805088, 0xc940056805088,
0x16b40244801088, 0x29500152001088, 0x2590014a003088, 0xaa494801088, 0xaa400948010a3, 0xc8095550a3, 0x1080d550a3, 0xb4592850a3,
0xaa8990050a3, 0x15001970a3, 0xa4952850a3, 0x3a6ce850a3, 0x12809930a3, 0x3a06ced0a3, 0x94dd9030a3, 0x149295070a3,
0x129a59070a3, 0xb40592d0a3, 0xc94d28010a3, 0x16b6448010a3, 0xa94948050c1, 0x2951520010c1, 0xc94568050c1, 0x25914a0030c1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkPacket oracle packet65 state65.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state66 : {s : Snap // s = advance oracle packet65 state65.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet66 : List Nat := [
0xa8d001570c1, 0xc89001970c2, 0xc80809930c2, 0x148129570c2, 0x1281a5970c2, 0xc8955050c2, 0x1081d5050c2, 0x80c89970c2,
0x80a8d570c2, 0x101d0170c2, 0xa8d59070c2, 0x10010170c2, 0xa40952d0c2, 0x26000000000000000000000000180010d0, 0x4c0000000000000000078010d0, 0x4c000000078010d0,
0x219c03d20010d0, 0x10807930d0, 0x3a0f970d0, 0xac8007e8020d0, 0x150375820d0, 0x2d92808010d2, 0x8000002e5e4836f970d2, 0x7401770d2,
0x1140b970d5, 0x2534e4000d5, 0x75a0b09ea128010d6, 0x5201e8b908010d6, 0xcae4040d6, 0x14a4095360d6, 0x4001940390c0d6, 0xcda7e403820d6,
0x5546ae8e3aedc610d6, 0x65410c9b635346b0d6, 0x55544aa9e1be64610d6, 0x15352aa060820d6, 0x2aa0b556efa51e92b0d7, 0x14a94970060d7, 0x155076a030d7, 0xc800a152c2060d7,
0x40352bbb6d512140d7, 0x14c8409570d7, 0x1f24023760d7, 0x8daa99683820d7, 0x40090755c055d00d7, 0x6cb08eb505dd210d7, 0x56de25ce030d9, 0x10000000000000143d5af705ce02e00db,
0xa9231dce030db, 0xa9225ce03072, 0x14942c51830d9, 0x21c2f4000db, 0x12861628de40dc, 0x95da161dee10dd, 0x4928ae71e40ca, 0x2b5ffb8a0d55c0e2,
0x2b6efba94095b0c0e4, 0xda80ae31cd00000e8, 0x756403aeeb295b2a4002aace0e8, 0x16bbc34ca35d35f0d29e0f3, 0x1530eaa242c3f0f4, 0x261d54003ac82103, 0x24ec8ae70f4104, 0x4928ae70f40e8,
0x92515ce030ca, 0x2a61d54485820e8, 0x8507286efc0f3, 0x15786275c504061, 0x2af3cdd7f0dd30f4, 0x24897d0fd3104, 0xabdc918ee0bd3107, 0x86e2d3ee0bb410a,
0xabddc2af5c16110d, 0x2579568d7a1295c10e, 0x4000068491b94148ed2110f, 0x2a29225ce030e8, 0xb9231dc0ae1107, 0x24897064efc104, 0x95dce00b54154d098, 0x12aa80fdaa3f54d10a,
0x20000000000ff918b48edc63010d, 0x5ba25ce03098, 0x9225ce03072, 0x22dc060dd, 0x525d2940d3d40e8, 0x743215d294b14d4104, 0x8d74c3f107, 0x53eb502ca0010d,
0xc9460dc0610e, 0xb460dc0d010f, 0xb460dc0610f, 0xb415c0610f, 0x10205c06110, 0x802e3c7111, 0xbbc1ad96112, 0x1005c06110,
0x235c06113, 0x2e35a2118, 0x55e0f3ac862016, 0x825c12211a, 0x5c12211b, 0x11555404c83120, 0xb4a0ae568611a, 0x10c15ca0411a,
0x101dca0411a, 0x10d4aa7d2001120, 0x40041d2982592aa406caae085, 0x86a5be9281e100ec, 0x1480129281e10122, 0x1d480b754209ca94b494e1095d0122, 0xea41aeea1d0a9ca94b494e1095d0122, 0x1003d50827296804204125,
0x5ca04085, 0x42fd541d2a554daa500000ec, 0x800ae0d9900ec, 0x15d93eba469415c0e3102, 0x75c1a10061, 0x75c0d0061, 0x13dc0d00c5, 0x5c0d0061,
0x2fa1630c5, 0x5d224257bddf0ec, 0x5f4000c5, 0x12743c1060f4, 0x415c0a40dc, 0x5c0a40dc, 0x5c06102, 0x1338400e94dcc2c106,
0x4ce138f484ee952f10f, 0x131c0d0b4c2c11a, 0x4c738f484ee952f0d3, 0x4c738f485a952f0d3, 0x200000000000000000e08082110f, 0x2a6eab9ed70393122, 0x52d0a9252dbd23125, 0x4c738ab1de952bc0f4,
0x4ca33843d49a952f126, 0x4ca3384f49a952f126, 0x2639c7a4d4acef0f4, 0x4c738f49a952f0d3, 0x1d70012f0f4, 0x98a91d290552f0ae, 0x10000000000000000024aa481126, 0x12ac61529a3129,
0x52b6b54800ca012b, 0x26347a4d4abff111, 0x4c68f49a952f0ae, 0x4c68f392ed2f0d3, 0x98d1e0a952f0ae, 0x74183d396d4cb111, 0x7418f396d4cb111, 0x260399bf04c76e93709e125,
0x4c68f39e94f12b, 0x863571eb143cb12c, 0x4c68f1ee94f125, 0x98d1e0a94f125, 0x98d1e90533f107, 0x12e800e0cf112, 0x98d1e0d33f107, 0x2002f5c112,
0x98d1e7074f111, 0x98d1e0d4f107, 0x11e92d6a30118, 0x478f49969592b10f, 0x42d8f4996956b10f, 0x131a3d2606a110f, 0x98d1e991aa1125, 0x1348069531cce70126,
0x1348a3d20aa1126, 0x131a3d204aa1119, 0x986571e9692a11098, 0x261402c9312b, 0x98d1e9692a11098, 0x98d1e9692a1072, 0x131a3d20aa1072, 0x261dc79cf6ebcc098,
0x4c3b8f054aede10a, 0x98771e0a95d3098, 0x130ee3c152a1098, 0x131a3c152a1098, 0x131a3c1aa1061, 0x80000080000061482793920b072, 0x98d1e70797072, 0x131a3ce0e3098,
0xb5dccf2f04cb5c70ae, 0x124c68e95c8edd6a10088, 0x131a07c1a3088, 0x1000000069a20ae, 0x131a3c1a3061, 0x3a1468081088, 0x1df1c6801107, 0x45358082096c5b0b10a,
0x131ed041516a010f, 0x131ed0411ea010a, 0x260b041a6210a, 0x10a5436fdef9710f, 0x200000018423836f97111, 0x10000014321518431ef37710e, 0x10965302118, 0x432151843efbc8262119,
0x14fa9c79017d78211a, 0x4000000000169f5803e568211a, 0x554204aa4fc62125, 0x57259b08652de6a0119, 0x2602c1a6210a, 0x13f24141a0b10e, 0x26e04146160b105, 0x926f52cb10f,
0x130e186530797072, 0x26e04141a0b104, 0x261c141a0b104, 0x13d3a541e2861105, 0x975aa306d0de310e, 0xe9fe69572f55c10f, 0xa7d4e2dcb8bfe030ca, 0x5fa6a0c141a30ca,
0x108139f0017c119, 0x4000000000000038752b37e6bfb45b2c119, 0x26a0c1448a3119, 0x26a0c141a30ca, 0x5cc7abe9c12934c105, 0x261c146ae023098, 0x130ef1c6163098, 0x13028e508a57c105]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkPacket oracle packet66 state66.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state67 : {s : Snap // s = advance oracle packet66 state66.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet67 : List Nat := [
0x21482c2c10f, 0x130ef1c1a3098, 0x4c3a5252fdb4a3105, 0x9874a4a5f1ca3105, 0x98749a5f1ca3105, 0x98749a5f163105, 0x98749ad9123042, 0x130e9345123042,
0x130e9341a3042, 0x261c1424a3119, 0x130e0a579163072, 0x130e0a5f163072, 0x261c14a123042, 0x261c141a3042, 0x2602c1a3042, 0xe960e950dea1061,
0x80000000000000000ea85482096e561072, 0x564bf18e770e561072, 0xe960ed0dea1061, 0xe8728e155cb5089, 0x159d254639dd4abe9b5098, 0xe960ed0de3061, 0x87f127515e62098, 0x74bd163de309e,
0x87f12b15e62098, 0xe960e3de3061, 0x1d2c1c1a3061, 0x40000000000000000000249008081098, 0xa4a1a3de0b09e, 0x10e0e79e3098, 0x21c1c1a3061, 0xa5423cb377383098,
0x152402931646098, 0x49dd1c6b3f82098, 0x9a716b15e3098, 0x13402b15e307a, 0x134023de307a, 0x101ad0de3085, 0x101a3dd23098, 0x95aa0f08ccb50a3,
0x101a3e4e30a5, 0x101a3de30bd, 0x20341a30c7, 0x4c058081065, 0x4068081077, 0x543241a7d3088, 0x55c018010c8, 0x2a3c5801017,
0x108b700364089, 0x2a90040b407d, 0x2a0240b4085, 0xa9c03dd0f60c9, 0x153807ba05024, 0x2a024e06072, 0x54e0180101f, 0x540e1801024,
0x54c03801083, 0x5404801007, 0x3f60a0801024, 0x800e684da1082072, 0x467aa8b5d0000085, 0x190b86d04a070c8, 0xcea92aa0016a6e0c9, 0x190b8f04a070c4,
0xc8774bacec030c8, 0x191a994981000c9, 0x15247d0e0ca, 0x8000000c8774827605e0ca, 0x2f0dcc040cc, 0x1000000193e5e098000c9, 0x1d04b756c1d0ca, 0x25074a0550a166e0cd,
0x32171e0801027, 0xbb800bf5072, 0xc9c748231fc6061, 0x8000000cf9e90424507e, 0x80000000000000320a1044815085, 0x201d04a070c4, 0x767cf718fc0555074, 0x67dc97197405550c5,
0xc9c7482247e085, 0xc9c77197403e0c9, 0x320a758010ca, 0x1938e90403e085, 0x191a8e92e8010c9, 0x1938e92e80106f, 0x10000000000000000191a9041c11d098, 0x400000000000000000000000191b21040950c5,
0x3271d20801061, 0x40c5801017, 0x174da4680106f, 0x1698f040b4074, 0xa5ecef05e280027, 0x169d9de080107d, 0x800000000000000008766433a520507a, 0x2d305e0801074,
0x2d31e080106f, 0x178f052e02027, 0x2f51608201074, 0x178f05e0207a, 0x2f1e0801074, 0x200000000000001c259181ccabdc59507d, 0x1f0f05320107e, 0x20d0532300083,
0x20d05320107e, 0x200000000000001cfc33e0715437d083, 0x210982c261187085, 0x10ccc814231a85083, 0x108c5821f5187083, 0x154e9fcc8165682020, 0x108c582f5187020, 0x2118b05ea00020,
0x2118b045186074, 0x2118b05e02020, 0x1902d9c5055074, 0x218b05205020, 0x2e118505205042, 0x55de405d29e4065, 0x27185053600042, 0x2f95a81651e60061,
0x2707053600042, 0x2d01053600065, 0x20d05360001f, 0x20d0520501f, 0x41a080101f, 0x42907eb5a4020, 0x12540e15982024, 0x20340a817026,
0x2037ca00027, 0x20343187020, 0x3a2b820026, 0x4068600020, 0x406801007, 0x109a70da03027, 0x269aa0a3c32f028, 0x1022823c32f01f,
0x851a2ada4028, 0x41e3c3bc038, 0x8d3865395e3042, 0x23eca3061, 0x10a345582028, 0x20045582028, 0x2004507063, 0x4008081005,
0x292837c02065, 0x14941afd04067, 0x9419658b93020, 0x2506581820067, 0x12832c0d3020, 0x25065801020, 0x2502c801028, 0x2506801020,
0x23ec5028, 0x21c5801017, 0x200416401f, 0x400801005, 0x23c6c017, 0x201478201f, 0x4782017, 0x801005,
0x2002007, 0x4000017, 0x200401f, 0x2352846006020, 0x2729840054027, 0x131aa941024b4028, 0x263528c0581020, 0xa4b32e480cb4027,
0x171d4fc0681038, 0x26348c0581038, 0x1319602cd303e, 0x2633240581042, 0x2e738005405e, 0x2632c0581028, 0x232c0581028, 0x2340581028,
0x2b6182dfa6eb94038, 0x1011a5fb18103e, 0xbfad4a1df042, 0x4caff18132b9403e, 0x1307e303c54042, 0x995fe3024b403e, 0x995fe02cb405e, 0x13bfc200605f,
0x102e0d63c81061, 0xacd9a3024b4038, 0x9dfe02cb405e, 0x5fe02cb4063, 0x171e31a9281065, 0xbc93e02cb4066, 0xc93e02cb4066, 0x93e02cb4066,
0x10be02cb4027, 0xa84a719e5a09405e, 0x3616e93ab5e85067, 0x3e02cb4027, 0xacb1bc2cb4066, 0x15963024b4065, 0x1083f4b4066, 0x159602cb4020,
0x2102c1b4065, 0x20a02cb4020, 0x9a02cb4038, 0x230241b4061, 0x23024b4020, 0x202cb4020, 0x40581027, 0x54107645028,
0x23479b22fc061, 0x43b8d3e41c063, 0x4681722fc061, 0x81722fc061, 0x85702e453063, 0x21dc3da6de066, 0x9ce10d7957093067, 0xb8dd0e453066,
0xb8d3e453066, 0x41c4beab4d3068, 0x1702e453063, 0x64700d5f7b068, 0x8f36453068, 0x86a98db2aa6b06f, 0x102e453061, 0x473603063]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked67 : checkPacket oracle packet67 state67.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state68 : {s : Snap // s = advance oracle packet67 state67.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet68 : List Nat := [
0x20eb603068, 0x102bb90706f, 0x158e581070, 0x8d5714d3072, 0x8d52cd3036, 0x238d16cd303b, 0x134203735748213067, 0x20000000000000000e5bff00ab55072,
0xa453cd3066, 0x238dd0cd3067, 0x238d3cd303b, 0x8d3cd3036, 0x21040aa611a81061, 0x4901d4d3061, 0x1035054d3066, 0x2a1c005067,
0x238f74f81073, 0x47051cd3074, 0x101d4d3061, 0x208e02581066, 0x114702cd3075, 0x10714d3045, 0x102cd3030, 0x3eb16a681061,
0x4912ee381074, 0x3eb1e681028, 0x7d60581028, 0x920581045, 0x2d1b6281031, 0x9ad1a78103b, 0x2d03a7821061, 0x1f06067754070,
0x5ed1a781061, 0x2d1a781022, 0x21ef875127d4031, 0x8d1a781031, 0x11a781022, 0x10560581028, 0x21605821036, 0x11a12181036,
0x11a0581031, 0x20581020, 0xdbfc005022, 0x2a11424c381028, 0x12a8521a7601030, 0x25280a681031, 0x25012681028, 0x100000000101325081031,
0x8640d4c8e4035, 0x5d42d681d75387036, 0x1180f6181031, 0x1013a081038, 0x1012681028, 0x2480f6181036, 0x2580f618103b, 0x20bdb3e81061,
0x407b3e81035, 0x80f6181031, 0x80e681031, 0x3a081035, 0x26c967d5b066b02f, 0x134cd202f, 0x13547036, 0x2681028,
0x418102f, 0x8002031, 0x80000000000006038, 0x153ac49a18103a, 0xb9d2a1c2d015d03b, 0x10e0ed0fc66003e, 0x2b0185a18103a, 0x21c1da182103b,
0x2929202286203e, 0x10b406d3520045, 0x20685a18101d, 0x21425a181032, 0x2035a18101d, 0x98f783d45032, 0x2d0e560036, 0x2d0e45036,
0x2d0d6403a, 0x981f16d352003b, 0x5a18101d, 0x4247860033, 0x11c24781025, 0x424781025, 0x32d7033, 0x478101d,
0x404004a62025, 0x4015a62025, 0x400581032, 0x4015a3025, 0x80281025, 0x6c00181020, 0x400781025, 0x8101d,
0x4000000000000000001020, 0x84025, 0x64cdf1a0997027, 0x200000000000c1212c00028, 0x193163412e10023, 0xc99be34123014, 0x19337c1005019, 0x99be2c05c5027,
0x1337c58080027, 0x19337c005014, 0x1b37c005014, 0x2ba0c006019, 0x2aa14006027, 0x36240161028, 0x3624006028, 0x361c00702f,
0x6c00050023, 0x6c0002014, 0x2e0007023, 0x100f0f4027, 0x2000d4014, 0x40002014, 0x4040604023, 0x200fa04027,
0x400604028, 0xa494c804a500302f, 0x47ea554e2a8004030, 0x2d164aa124e80614032, 0x20350a0000ea6e033, 0x1bbb34f9c81752a6e02f, 0xdd920b2128702f, 0x82015dd085030,
0xdd921a128702f, 0x1d931c007032, 0x25283c02033, 0x1bb241a0102f, 0x37600a0102f, 0x4320c81c106034, 0x4a080a0100a, 0x801bb2b26f93513215d0c83a4034,
0x4a00a0100a, 0x4a3800001c, 0x3b2000301e, 0x129b43450402f, 0x1b29b43406030, 0x129b4340602f, 0x12b85caa74ea2839c24030, 0x9c275952d9752a02d41df032,
0x2536800402f, 0x1b05a0a602030, 0x55412aca6ca2a8004032, 0x6ca0003032, 0x4a000301c, 0x8b9686091a402f, 0x8b9680b1a402f, 0x196e81e0202f,
0x4beb2555db157fde970b7c030, 0x81d8aa09d1e3030, 0x17a520001e9d0033, 0x81d8c610fb1e3033, 0x929095b1e3034, 0x8083ba87f7c027, 0x10159001d51cc035, 0x103b154051e3022,
0x9a52526807027, 0x1b154051e3022, 0x654b3b6fb01a85ccfd027, 0x362a80a02015, 0x3674aa8000f022, 0x1bd681205022, 0x20700931e3026, 0x1d681e02022,
0xce93ba6807026, 0x2781202015, 0x7c2006027, 0x1b7829602026, 0x125210703f030, 0x1b781e02026, 0x3601a02026, 0x400e02022,
0x203e00602f, 0x2026807010, 0x3a024023030, 0xd81213c7033, 0x3a00123030, 0x3a0007013, 0x10193807f01e, 0x202381a401e,
0x202281e4023, 0x134c04354a4015, 0x20201364030, 0x202340e4015, 0x404006401e, 0x40006401a, 0x25941006019, 0x200a0a70e01e,
0x12c160a7601e, 0x10161a5d01e, 0x11e3540601e, 0x202dcc0400a, 0x11e34056023, 0x23c680000a, 0x23c00600a, 0x2034c01600f,
0xd832a5416c84e010, 0x2034d404010, 0x2034c0600f, 0x400405010, 0x4000500a, 0x8000000f, 0x8006010, 0x21e468121013,
0x4c06008, 0x13c207009, 0x42e0400b, 0x4207009, 0x407008, 0x11616a1009, 0x216a6000b, 0x216a1009,
0x2163009, 0x100a05b00b, 0x200c0000b, 0x400004, 0x20007009, 0x800400b, 0x10051e1012, 0x11a1013]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkPacket oracle packet68 state68.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state69 : {s : Snap // s = advance oracle packet68 state68.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet69 : List Nat := [
0x21012, 0x24006, 0xc000, 0x100013, 0x2006015, 0x202018, 0xd019, 0x8601a,
0x20501b, 0x1701c, 0x80701e, 0x401020, 0x406021, 0x102022, 0x42023, 0x203024,
0x104026, 0xf026, 0x80011, 0x400403027, 0x10340300d, 0x20001004, 0x1000200d, 0x10004026,
0x4006027, 0x1003028, 0x20004004, 0x11013, 0x4400c, 0x107007, 0x4007016, 0x40003000,
0x404022, 0x1006023, 0x8000201a, 0x80004016, 0x20000000, 0x805025, 0x15001, 0x800001002,
0x2000006028, 0x100003000, 0x46001, 0x200000200e, 0x2000004012, 0x800006002, 0x1000007026, 0x4003001,
0x400000200c, 0x100000201c, 0x1002001, 0x4000005020, 0x4000000009, 0x1000005001, 0x10006001, 0x1780005009,
0x4100002009, 0x3a00004009, 0x2480005009, 0x2500001009, 0xc80006009, 0x1b680006009, 0x400001002, 0x200004003,
0x100002000, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet69.map decode) state69.val = true := by decide +kernel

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

private theorem good53 : Good state53.val :=
  nextGood state52.val packet52 state53 good52 checked52

private theorem good54 : Good state54.val :=
  nextGood state53.val packet53 state54 good53 checked53

private theorem good55 : Good state55.val :=
  nextGood state54.val packet54 state55 good54 checked54

private theorem good56 : Good state56.val :=
  nextGood state55.val packet55 state56 good55 checked55

private theorem good57 : Good state57.val :=
  nextGood state56.val packet56 state57 good56 checked56

private theorem good58 : Good state58.val :=
  nextGood state57.val packet57 state58 good57 checked57

private theorem good59 : Good state59.val :=
  nextGood state58.val packet58 state59 good58 checked58

private theorem good60 : Good state60.val :=
  nextGood state59.val packet59 state60 good59 checked59

private theorem good61 : Good state61.val :=
  nextGood state60.val packet60 state61 good60 checked60

private theorem good62 : Good state62.val :=
  nextGood state61.val packet61 state62 good61 checked61

private theorem good63 : Good state63.val :=
  nextGood state62.val packet62 state63 good62 checked62

private theorem good64 : Good state64.val :=
  nextGood state63.val packet63 state64 good63 checked63

private theorem good65 : Good state65.val :=
  nextGood state64.val packet64 state65 good64 checked64

private theorem good66 : Good state66.val :=
  nextGood state65.val packet65 state66 good65 checked65

private theorem good67 : Good state67.val :=
  nextGood state66.val packet66 state67 good66 checked66

private theorem good68 : Good state68.val :=
  nextGood state67.val packet67 state68 good67 checked67

private theorem good69 : Good state69.val :=
  nextGood state68.val packet68 state69 good68 checked68

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H3 := by
  intro a hF hU
  apply finalPacket oracle a state69.val packet69
  · apply good69.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := RamseyCubeCopy.cube_closed
