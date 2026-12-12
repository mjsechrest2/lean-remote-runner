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

private def cube4 : List (Nat × Nat) := cube0 ++ [(0, 2 ^ 96), (0, 2 ^ 33)]

def H4 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube4, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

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

private def keepMask : Nat := 0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a00000000000a000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000a0000000000000000003200000052000002a218b2000a18a203f203620052abf21bf2b8fa0000000002e2000000000000004000000000b9f31af3baaaabfa1bfa03fa03321dd30000033202a20000000a0222000000001bb2bbf202f21bf218f21bfa18f214f718a20000020000000000005200001de503fbaafbbbfabffa03f21bfa032a4f0ffffe0400000000000ff0400000020833889eb5001c21d7b00dfc341407bb0000ffebfffd7fefffffffff7fb7bb7f00fffbff7bf1e4000ffff3e7c75fff0000000008048b7d001080115befff100048010e8fff100dcffffff4003429edff7d1585fffbfffffff000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeb6fffffffffff000fffffffffff000fffffffffff040c6925008779f6800393de0877bff80ffffffefffbff84ffdcdffdd9e2000ffccfbffb862000ffecffffe92607e7b3717b1167e0805f87ec990479a80ffffffffffffffeff74fffe71558fefbe842adf967980f3680e2f79e79807fecfffff9e79ffe060efce69e697f19b953d994000081f3c0a81802007fbfffffffef3de4ffbbc74e95ffffffffffffffffffffffffff01fcffffffffffffffe4ff7bf78e95ff

private def start : Snap := loadFiltered oracle keepMask (baseF ++ cube4) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x800000026e2, 0x800000000076e3, 0x1000000000016e3, 0x4000000001800016e4, 0x8a7d0ba17e4, 0x40000001e000000000000000007a7c5, 0x9355, 0x20000000000000078000b6ce,
0x2a6f6a8201826d9, 0x82600b56805745, 0x3201a4097861779, 0x106c00ea382082779, 0x22a5454a8690000782, 0x80ab415686d00007e5, 0x1001d4e2a80047e6, 0x100028080000037e7,
0x2a603eca800057e8, 0x21bde1a80f6a80067e9, 0xbdc003a1280003131, 0x134e0205827ea, 0x20000000007808027eb, 0x20b54c4c8027ec, 0x20b54c5b8027ed, 0x20bd4c5b8027ee,
0x23d4c5b8027ee, 0x54c5b8027ed, 0x46a9808027ec, 0x8219808027ee, 0x2977a554c002db7ef, 0xaa9808027ef, 0xa9808027ee, 0x3a00fa1ece8077f0,
0x1047a4e857f1, 0x400000000000000000f1817f2, 0x1d24b0b8057f3, 0x2a00627f4, 0x20000000000000000000000f8017f5, 0x9ec0bd9037f6, 0x16c7f7, 0x24c7f7,
0x20e7f7, 0x22e7f7, 0x2907f7, 0x2d07f7, 0x2a27f7, 0x3227f7, 0x3247f7, 0x540006c7f7,
0x640004e7f7, 0xe8000507f7, 0x208000227f7, 0x114001a47f7, 0x124001267f7, 0x268001407f7, 0x5400006c7f7, 0x6400004e7f7,
0xe80000507f7, 0x2080000227f7, 0x1140001a47f7, 0x1240001267f7, 0x2680001407f7, 0x5406aab7f7, 0xb4056ab7f7, 0x124124ab7f7,
0x5406acb7f7, 0x124124cb7f7, 0x6404ceb7f7, 0x940d2eb7f7, 0x2100212b7f7, 0x1481292b7f7, 0x1501aa0b7f7, 0x1d00ba2b7f7,
0x1501aa6b7f7, 0x546aa837f7, 0xb456a837f7, 0x12524a837f7, 0x546ac837f7, 0x12524c837f7, 0x644ce837f7, 0x94d2e837f7,
0x210212837f7, 0x149292837f7, 0x151aa0837f7, 0x1d0ba2837f7, 0x151aa6837f7, 0x5544a8057f7, 0xb54168057f7, 0x1254a48057f7,
0x5642a8077f7, 0x1264248077f7, 0x674d90017f7, 0x12e8250017f7, 0x1095a10057f7, 0x1494a90057f7, 0x1505aa0037f7, 0x1d143a0057f7,
0x2a68540017f7, 0x554004a8057f7, 0xb5400168057f7, 0x125400a48057f7, 0x564002a8077f7, 0x126400248077f7, 0x67400d90017f7, 0x12e800250017f7,
0x109401a10057f7, 0x149400a90057f7, 0x150401aa0037f7, 0x1d14003a0057f7, 0x2a6800540017f7, 0xc80990800017f7, 0x26814d0800017f7, 0x1481294800017f7,
0x1680ad68000151c, 0x3a017408000151c, 0x3a0017408000151c, 0xc899080000151c, 0x24a49080000151c, 0x2694d080000151c, 0xc899280000151c, 0x41041280000151c,
0x24a49280000151c, 0xa8d5480000151c, 0x14929480000151c, 0x168ad680000151c, 0x2a354080000151c, 0x3a174080000151c, 0x2a354280000151c, 0xc8099080000151c,
0x248249080000151c, 0x26814d080000151c, 0xc8099280000151c, 0x410041280000151c, 0x248249280000151c, 0xa80d5480000151c, 0x148129480000151c, 0x1680ad680000151c,
0x2a0354080000151c, 0x3a0174080000151c, 0x2a0354280000151c, 0xc899000000151c, 0x2694d000000151c, 0xc899000000351c, 0x41041000000351c, 0x24a49000000351c,
0xa8d5000000551c, 0x168ad000000751c, 0x2a354000000151c, 0x2a354000000351c, 0x40546ab51c, 0x40644cb589, 0x40742eb7f7, 0x8094d2b7f8,
0x2020820b7f9, 0x10115a2b7fa, 0x10134a6b7fb, 0x4040840b7fc, 0x546800ab7fd, 0x644800cb7fd, 0x742800eb7fd, 0x94d0012b7fd,
0x20820020b7fd, 0x115a0022b7fd, 0x134a0026b7fd, 0x54680a837fd, 0x64480c837fd, 0x74280e837fd, 0x94d012837fd, 0x2082020837fd,
0x115a022837fd, 0x134a026837fd, 0x4084040837fd, 0x101001680001675, 0x404004680001675, 0x101010800001675, 0x101012800001675, 0x101014800001675,
0x101016800001675, 0x404040800001675, 0x404042800001675, 0x404044800001675, 0x404046800001675, 0x80080b675, 0x8080001675, 0x400000005c675,
0x98000003801675, 0x800000005e675, 0x200000000b0675, 0x400000000b2675, 0x800000000b4675, 0x1000000000b6675, 0x400000000160675, 0x818000003675,
0x8007808000004675, 0x200000000005e675, 0x100000000000160675, 0x400000000028004675, 0x40000000000005c675, 0x9800000000058001675, 0x80000000000005e675, 0x20000000000000b0675,
0x40000000000000b2675, 0x80000000000000b4675, 0x100000000000000b6675, 0x40000000000000160675, 0x20000000000000005e675, 0x8000000000000000b0675, 0x20000000000000000b4675, 0x40000000000000000b6675,
0x20000000000000000582675, 0x260000000000000000682675, 0x40000000000000000584675, 0x980000000000000003801675, 0x80000000000000000586675, 0x200000000000000000b00675, 0x400000000000000000b02675, 0x800000000000000000b04675,
0x1000000000000000000b06675, 0x4000000000000000001600675, 0x400000000000000000000b06675, 0x4000000000000000000000584675, 0x98000000000000000000058001675, 0x8000000000000000000000586675, 0x20000000000000000000000b00675, 0x40000000000000000000000b02675]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x80000000000000000000000b04675, 0x100000000000000000000000b06675, 0x400000000000000000000001600675, 0x800000000000000000000000582675, 0x1000000000000000000000000584675, 0x26000000000000000000000058001675, 0x2000000000000000000000000586675, 0x10000000000000000000000000b02675,
0x40000000000000000000000000b06675, 0x20000000000000000000000b0000000675, 0x40000000000000000000000b0000002675, 0x4000000000000000000000000000000580000004675, 0x8000000000000000000000000000000580000006675, 0x80000000000000000000000000000000b00000004675, 0x100000000000000000000000000000000b00000006675, 0x80000003c000000000000000001675,
0x8644fb83675, 0x4b2b0ff86676, 0x2e00000000000000006847fd, 0x15003db7fe, 0x5c000000008000027ff, 0x8a001d5d005800, 0x80e4a8400da002801, 0xe80e0c87802,
0x5214c8403c12803, 0x10001800000046e6, 0x2e02a968000016e8, 0x1000000000000000b017b80b804, 0x4e44b982805, 0x107f9565a9555c92a16806649, 0x2935a9928000016e6, 0x158c00aa2a807806,
0x95406ad807, 0x4aa355c34d808, 0x1912aa01545c86809, 0xdbb80a3d575543c8680a, 0x42082aa196555d556a9e46cc80a, 0x1000ea3e42cc80b, 0x2a005d4a80580c, 0x101da7d52a81c5080d,
0x4065aa796a800480e, 0x23d276c50015480f, 0x6ec0d50c8aa5810, 0x320012546686811, 0x2a000a555e90000812, 0x203808f6800433d, 0xa52152c80007813, 0x21e240001c2c814,
0x757674c87815, 0x19000b92d816, 0x115546c83817, 0x2174de3fe41c818, 0x9d42a592534954819, 0x76546a8581a, 0x3ae7524ee12dfbc81b, 0xa855bae3551fb6f2c81c,
0x150ab74ceaa3cef2c81d, 0x150ab74cf23cef2c818, 0x1531b74cf23cef2c818, 0x36007324ba08281e, 0x4a005d34bd80281f, 0x93fa682820, 0x5566822821, 0x101d2a83822822,
0x4295db5451bd823, 0x6d23d71aa942a7dbd557c824, 0x1b0e9591d6a94ed825, 0x406ae815d003c200826, 0x10400135f82102827, 0x80174d7f3ba102828, 0x3be1aa542168c15006829, 0x131e64bdf6dc5d82a,
0x263cc978edc5d828, 0x404c978edc5d828, 0x1572f4cf22a9ce5cc829, 0x655d7d4cfae353ed9dc321bd82a, 0x1d5354e70a4e280d95282b, 0x10000000000000000002406ba6e15308cd752aa2455555082c, 0x64a55d9280d40682d, 0x3a0554670a4e280d95282e,
0x5e01ca4b2a80582f, 0x404c97b5c5d824, 0x80992f0c5d824, 0x2001ea07eacc825, 0x40064a7d3267400828, 0x80000000000000000078d539c293a4eb602caacc82a, 0x1d0baaa00aa0f44aec82c, 0x4b3eca567764c23d0ab4edc21eabaec82c,
0x10000000000000000000b5af4cee17d353fad4ee5959b0c82c, 0x10000000000e015407ac830, 0x190ab2025403ce831, 0x11ab21ba9555fd04acac832, 0x192a654e4b4a9521b8554230833, 0x74cedd338de18282c, 0x77c2759078f4202edaec833, 0x554ab2936bdbe99d7e46bfea2dace832,
0x42d30cb2694ee523834, 0xb4a16985f5ce9298cee55423835, 0x554ab2936bdbe99d7d6bfea2dace832, 0x3be5aa89298eaaba3835, 0x475906a9000210836, 0x46ac86dfd348400ce837, 0x229b5edf4ce37f94d52832, 0x2000000000000000000486aa3384cee12a8a02caacc82e,
0x45509f95e5bfa69096fcaeaabaa1838, 0x1d241610b85839, 0x4cedd338de18282a, 0x100c2ca98cca037a782c, 0x22aa6572df3b348400ce82e, 0x20000000000000000005382ad949cffca4eb60842caacc832, 0x4cee7d325e182832, 0x4cedd325e18281e,
0x99c9325e18281e, 0x4a005d326740082a, 0x5a2a8c0ebf4ce39d0e8d5282a, 0x40fd02007b2006832, 0x98f325e1a80828, 0x98eefa64cbd5c3ea3e82a, 0xf8e5674a3dd0aeec9ba2e82834, 0x103f49783bb20062bc,
0x85db7555ca855df6429591574337b02e0, 0x9897325e18282a, 0x801fba3757c9574a006834, 0x36005e8be900014c838, 0x15951baaa4e54aef6aa61bf0f3eacc83a, 0x800c954b2a80583b, 0x2b2b36eaab950abbdab8521e70cc834, 0x204a4b240f0cc83c,
0x800ca5612a80583d, 0x1001d27753e900014c838, 0x40000000000066801800040e8283e, 0x47398f325e18281e, 0x1000ea2f44ac828, 0x54156ab5c0caab7505aa382a, 0x2ae05cd562a9ce5cc834, 0x9d42a592534ea5819,
0x8d7d7cee520ba9da191d400838, 0x1d35f3b55dd05d4ed5319c2a014c83a, 0x94ed5775552af215a98ce157505aa383a, 0x2aa9554abc83e64ad5aa95fd0838, 0x101325e182819, 0x20264808281e, 0x1503c1281824, 0x2ae07cdf952a0b82c,
0x10a9409bf03837, 0x8032420074a4206838, 0x7479333bea6550a67fd3a283a, 0x9d46993f2670383e, 0xa40090c8768483f, 0x2007d55867547684840, 0x10645b81c15002841, 0x9e68400ca9002842,
0x203ad50800001843, 0xcaeccaabb964aa1f236402844, 0x42d654254a80f3a0062be, 0x574ceee55549f2199d2aa6405410822, 0x22e8f1557565cdd4caa10ea9b3a2822, 0xcaa554203aa64004844, 0x408f15565565e54caa16a8773a2822, 0x7de4a07cfe936a9494a2844,
0x25b806aaaaab6b2baabab6a9494a2844, 0x408f3a81d3484ee04822, 0x203228400e45002844, 0x402f42e8173a006845, 0x401f2100b141ad6846, 0x27e6f51e71ccbcd219f52bc4847, 0x1001084ad03c210042d2, 0x8f3a81d3484ee04822,
0x2002dc0ba50847, 0x1007d55aecea82c0848, 0x10986d00b61755042a6f2d777849, 0x13a81d324ee04822, 0x820009afce087849, 0x405a7642016129450684a, 0xc9bc9574aad06ad5d50a9450684b, 0x332617d2aaa406baa1500284c,
0x64de4cfa55548356aea854a2fc1b84b, 0x3e60092ad5b32954609d54084c, 0x149daddb494aca7b5bb17e392ab846, 0x13a8d324ee041cc, 0x98f2ca82683084a, 0xbbd86c14bf82597b592d84c, 0x43af0fbabf8fcb256ab84c, 0x263f4aaff2928184a,
0x101324ee04849, 0x1fdf084aa55f0c4ab84a, 0x29fd0cc9f53d0c4ab84c, 0x29fd0cc9f533c4ab84d, 0x876001d5628684e, 0x13802aa9d5d57731a56dcba9594b84f, 0x4abe7992d704ab84d, 0x4abe7992d07ab84c,
0x5e001955c05ab84d, 0x130fe94c9f1f854ab84e, 0x9467992d505ab84f, 0x9467992d07ab84f, 0x130bc3a63bb57f07c630850, 0xbe8004db851, 0x8dd214c807852, 0x467992d7014ab853,
0xabc96ba6352aff944ab84a, 0x57dfaba552aff9414ab84a, 0x2bef0992d074ab84a, 0x15973f525d01933d854, 0x2be4b992d074ab854, 0x2be7992d074ab822, 0x2bfa18784a, 0x6e469516546b84c,
0x261f04c9f1f854ab84e, 0x467992d074ab822, 0x13906d8fca9535ab84e, 0xb42c9281853, 0x1901857d4fa9535ab84e, 0x3271a150a956ab854, 0x4a5084a8377a76a3855, 0x1080010c84f086856,
0x24a4a39030c84f0a450857, 0x13cb432b20254f086858, 0x74d009d484f086859, 0x5d439399d4ecec326aeb628774250857, 0x3727992d07ab84e, 0xf9c007597855, 0xee986d253fab6e7b5bb142fe392ab846, 0x465b0994add081ab846]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0x1084ad03c210042af, 0x40099531b8490a4502d2, 0x64250eea840f3aa1500284b, 0xb80f0a942a55680c25002857, 0x130caaa90846a199d50a84a508554250858, 0xfb86902ca900285a, 0x130caaa90ccaf9667542a1f7d9086425054c, 0x4261a5413c333aa1500284b,
0x8f7995f2ccd9a8542d5908642501cc, 0x4655994add081ab1cc, 0x4655994ad681ab1cc, 0x4655994ad07ab1cc, 0xbe9ffd54760e15ab2d2, 0x5c03a84f900154c, 0x1d02f43ca807846, 0x8035595558555555628684f,
0x2fb323338fdf7caf5ab2d2, 0x46dc8d476244ab84f, 0x4655992d505ab2d2, 0x546293721282ab822, 0x467992d07ab2d2, 0xa4f605f0d2a0b84f, 0x6754a152a80f3a9002858, 0x407854a152ab42e425002857,
0x5754a152ab42e425002857, 0x2baa67954b55c1642150802858, 0x107e85d007a900285b, 0x56552ba96ba82cea41324e845, 0x8f19f556e52baaadab85c4ae85c, 0x64b65375a0b85d, 0x2a72e63d500390940bc876532cf, 0x2a610d2ad715566667542a6ab9cb6531cc,
0x2e3007d3eeaae8072cf, 0x54c2189715566667542a16ab9cb653844, 0x3a1959559d5685cea5c0e59bb84b, 0x8343b2b2ad2802800cb13e, 0x15955d95954a860b3a977c9aaa39bb13e, 0x2bafa1992e753b81b844, 0xaebec9d4c973ad8c59e1cc, 0x400794b568a12845,
0x2a100fa73b950a80784b, 0x15014b8ab2aa3357950aa81c1284b, 0x2bafa1992e75681b1cc, 0x80a5c55d52ab9b86594b412844, 0x2bafa1992e7507b1cc, 0xaddfaac7bb845, 0x49f535432bb84b, 0x2eab64b9bc01573cb857,
0xbaaaa99e64be925956cb85e, 0xb54c092f2e7861085f, 0x3afa1992d507b1cc, 0x1d2802e485e, 0x47a1992d507b85f, 0x467992d507b860, 0x86cb217a04aa53861, 0x8cf325ce01b844,
0x8cf325a01b857, 0x1d484031bd861, 0x80993e07c862, 0x1198fd2807863, 0x212c800ad30864, 0x66c6abb42a135423865, 0x3edb555755d3acc866, 0x410d5465d00baab2867,
0x2ad97a8cba7e5056555b2aaa72868, 0xca42a5978a7ce805869, 0x11f3a0005aaec86a, 0x105ed42eef9548f32b207aaec86b, 0x5ed43b2795908f32aaa05aaaaaac86b, 0x179643284004ce86c, 0x6cc7beaa4caaac86b, 0x541f9f80cdad42186d,
0x1054fddcc6777fdef84f6ab5486e, 0x2003e403aaec86f, 0x4a01a8f552805870, 0x203976aaa4caaac871, 0x976aaa4caaac866, 0x10aaaa4caaac866, 0x2aaa4caaac872, 0x201d4b2aaa87c0810e873,
0x1b3e4ed6757d73e75db0ac874, 0x11e4bd6aa4caaac86b, 0x1f15a630dab7c4c8786e, 0x801fbbaa72a4d0e875, 0x15504ee659eda9541379d7b6bcce876, 0x15504ee7eaba9541379d7b4abcce876, 0xa96555d55f026eaaac877, 0x116e67c9da955dcd4f3f24aaaaac878,
0x5ccfb570dcd72b724aaaaac878, 0x11e497eaa4caaac86b, 0x23c912aa4caaac86b, 0x104392755c1576a3acc871, 0x6c9793b52aface75db0ac876, 0x6497b5752afaceb3caaac878, 0x4912aa4caaac86b, 0x2086aa3e80576a3acc878,
0xbc87482a0c9543879, 0x190e6eab3aa109b95c6a170e87a, 0x10c837b0487b, 0x190e6eab3aa09b94d46a170e87a, 0x200d545aaaa84f08687c, 0xda89070b2a3448487d, 0x13565b12aa4caaac87a, 0x3eb292dcfd3f2abeadb142aa6aaaac87d,
0x2600b568628287e, 0x20d01a47280aeaac87f, 0x200d545aaaa840f0e880, 0x12556f12aa4caaac879, 0x1356f12aa4caaac879, 0x2a07c8b95500587a, 0x200e45aaaa843d086881, 0x11d472f242ab63aaac87d,
0x14b983995509f65a2aaaaaac882, 0x1005ab43146c883, 0x4aaa78555542719c0aaaaac884, 0x255525edd554a719c0aaaaac884, 0x20ef12aa4caaac885, 0x170b2aaaa10de4e4aaaaac886, 0x20b6af577546686887, 0x8ea3545b40094c888,
0x44aac8155900003128, 0x16acdabc964496e7c26e3e84aaace64f, 0x20d6f12aa4caaac64f, 0x5baf36382000652, 0x5ba992d82000653, 0x56f12aa4caaac64f, 0x2f12aa4caaac879, 0x12ca85931546a6a703a6aaea1acac87d,
0x12ca8d31546a6a703a6aaea1acac87d, 0x1325ad12aa4caaac87d, 0x19b0192805885, 0x8c6a919c6a87887, 0x101c827595d0805889, 0x3205821ece80588a, 0x2648912aa4caaac64f, 0x9e5ea5f4b400d0e87d,
0x2a9f0b99646eeae719a751aeaac88b, 0x640b6af76654668688c, 0x81ad5eaa54610e850c88d, 0x4c0112aa4caaac88b, 0x974aa5355b0d75d5ce495fc1c88e, 0x4ba92bad86baeae724afea3cc88f, 0x4b2a95aba86baeae724afea3cc890, 0x800f2546a2a8004891,
0xa8aa35154e4805892, 0x12e75e09f4af34d90c893, 0x1705827d06686894, 0x32a55505452a9a9daa6e535b55d51ec895, 0x4b2a91544a9a9daa6e535b55d3acc895, 0x2a73aae020182896, 0xca9556642a38d4d6d5929adcacabeec88e, 0xf9e1575eadca9b940aa390c897,
0xaca5542f6933aca9acf66d3acdcaec893, 0x203bbf8f505775f4be14990c894, 0x4600821ea80f0e898, 0x15002eb4fa04899, 0x40312aa4caaac88e, 0x823a8b7506a6e535b55d3acc893, 0x5ce0bb75986895, 0x176a946552cf96407accac89a,
0x170036403cce89b, 0xa89557a4b680589c, 0xb54a32a967cb3b205accac89d, 0x336afefbb32f528dc7763dd042ce123, 0x17f7dd91d4a371c9dcdee824cacac123, 0x116a0402d5400089e, 0x40d283baaaf480050e89f, 0x96542ba8b535b54dca6a6caaac8a0,
0x45e95f2a500008a1, 0xc800a15928058a2, 0x825542a6a1ddd64a0153eacc8a3, 0x2241553aaa857537292bb553eacc8a4, 0x155bd5780078a5, 0x1551ae01d5418a6, 0x96545a8b535b54dca6a6caaac893, 0x153f06101d4a308a0,
0x1d2aa9e5cd77568267aefaaacc8a7, 0x2b4cbe5270ac940b90c8a8, 0x74aaa79718fdd676419dfb591cacac8a9, 0xefca554eaab308d64a05aaacac8aa, 0x1b594aa9d55661d759d93e84aaacac8ab, 0x3b6b2a5553aaacc67eb253e84aaacac8ac, 0xb95652aa795994657e86cce8ad, 0x112aa4caaac866,
0x2173a424954dca6b6aba1c879, 0xbe9c9e15552b564ea6caaac893, 0x42bd2564e1d38018ae, 0x22c1eaa4caaac879, 0xa9bceea3411d6a3893, 0x10543a157750685df68af, 0x4012aa4caaac86b, 0x17f705f293bdac9640390c8b0,
0x2ea1aa255dc94bc6ab258b1, 0x41eaa4caaac8a9, 0x8000000000180a92ba15d5c78b2, 0x2aa4caaac872, 0x1317e55642086a4caaac8b3, 0x19f79dd528ed90ea82242ce8b4, 0x1d4eee9afee55a086a4caaac8b4, 0x23564b2a1ad4ba728b5,
0x4724a006dd0048b6, 0x7dc11ed96ea44848b7, 0x170450db65b6658f61cec8b8, 0xbb553ab3a6d9ff5732c7f55cacc8b9, 0x5aa9d59d3072a6ae1682a66caaac8b9, 0x1ddd326e417586a4caaac8b4, 0x5e9f399646b2aff2304acaaac8ba, 0x4532be417586a4caaac8ba,
0x4084995b57a0058bb, 0x219d2cae4a75d5928c212108bc, 0x8a651c17586a4caaac8ba, 0x8a71c17586a4caaac890, 0x1dd1aaa978aa4caaac8ba, 0x53bba60e54d5c206a4caaac8bd, 0x29ddd3072ba178aa4caaac8b8, 0x5205b4352c8078bd,
0x52aa7572986cdd55dd405aaec8be, 0x83410f6740b90c8bf, 0x4aaf92a9f5655740b90c8c0, 0xa4532946ad78aa4caaac8c1, 0x5c6eea3458aaea3ec8c2, 0x29ddd0b2ad0f8aa33caaac8c3, 0x8a71c171aa4caaac890, 0x96955072aa3725266caaac8c3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x8aee3550aeaa3725266caaac8c3, 0xa81f56a38c4, 0x2ee3550aeaa3770d266caaac8c5, 0x25806a3d54a7f6858c6, 0x5209b50676a377baa4fd4708c6, 0x2f928f2971aa4caaac8c5, 0x5ec0eab4204278c7, 0x4728f2971aa4caaac8c8,
0x5532d597bd56bad4b2a728c9, 0xda9cc2a35353b5d6a7ccac8c9, 0x9954ab500b32b28ca, 0xcc8b2aab2af900090e8cb, 0x2116542ab239b5d573d401aacac8cc, 0x2a1355754000f0e8cd, 0xa5d2aa509d4d4e182a4caaac8c9, 0x8255b2b52c8070c8ce,
0x44aabd25955403ce8cf, 0x438254ee30a9654343c8d0, 0xcc8bb32a0125405ce8d1, 0x272daa955ea9696404eaae8d2, 0xa5d2aa51d4d4e182a4caaac8d3, 0x150d6be072265ee76bb56cfc8d4, 0xad64aaa5359bb93a665a7693f69bbcc8d4, 0x20ba554a1f973ab9e54aa66caaac8d4,
0x8254726159754a80a1c8d5, 0x4174aa9427753b9e54aa66caaac8d6, 0x2e9928f6771aa4caaac8d3, 0x2f928f6771aa4caaac8d3, 0x2bd28ea53aeac85461094c8d6, 0xba554ab775370abb56a7caaac8d7, 0x8e55529acdab8565d54dc2a05db52c8d8, 0xbb54aab5552875d54dc2a184accac8d8,
0x229554a6b376b3b59553753545cacac8d9, 0x5ad7aa94275370ab9dd6a66caaac8d7, 0xbb54abe15529d4ed4dd42184accac8d8, 0x2d6bd54ab7753750bb5e7caaac8d9, 0x11caaa5359f72cbae9401b4c8da, 0xbb54aab5552acdd54dd42184accac8d8, 0x5f2509c17682a4caaac8d7, 0x2e5555295f54dd42e04caaac8d8,
0x5f2509c171aa4caaac8d7, 0x2ed52abd54a3b57592bd8d7accac8db, 0x2ed52abd54a3bb592b9c7b7accac8db, 0x2ad52abd54a3b5b92bd8d7accac8dc, 0x2e13ea748556674d2858dd, 0x474c8400007548de, 0x87c8bb2aa0005eae8df, 0x5f251c171aa4caaac8c5,
0x3fa12ff8e9246c8d3, 0x555e99b75f7f968f6a1acac8d7, 0x176a94752cf964505accac89a, 0x5daa51d4b377f25b18e4aaacac89a, 0x8e51c17682a4caaac89a, 0xb8251c171aa4caaac8d7, 0x8e51c171aa4caaac89a, 0xa9f9aa0254a308c8,
0x2e957184eae76e95423aaac8db, 0x2352e55571addd64ae163aaac8e0, 0x96d521aa42b2eba53b95741b0cc8e1, 0x210b94705babbdd8021c8e2, 0x940955521d7553728d5ddeeb5cc8e1, 0x23dd2d09c171aa4caaac8e0, 0xe8a972aab8d6eeb2570b53eacc8e1, 0x1718f2b6aced7407cce8e2,
0x5d2d09c171aa4caaac8e0, 0xa9f9f766b8255d5cc8e1, 0x5d60eec800078e3, 0x47d9572ca46a159d975124ecac8e4, 0x5d2d1c171aa4caaac8e0, 0x11401cea650008e5, 0x5ed1c171aa4caaac8c5, 0x4fd60db252308e0,
0x8b1c171aa4caaac8c5, 0x1553b02a0254708e6, 0x16bdc9d94d72aaee00aefcacc8e7, 0x16ea9cd946a00dd28e8, 0x21a955ee650a8f55403aaeac8e9, 0xa5c676650d54d2124caaac8e7, 0x4e54ab5557383a57f5d9f508ea, 0x23a5c6eaa508d55c12a4caaac8eb,
0x112aab6af576403cce8ec, 0xa5c6f2508d55ca0aa4caaac8ea, 0x9c72aa5e4a15975d00a1c8eb, 0x3e02aa47590078ed, 0x1501e9e46fad0018ee, 0x109a94755bd51aa985ddd54dc7086ccac8ef, 0x5c01aa8b590078f0, 0x1d00e116f418f1,
0x11caaa535552875d54dc502dccac8ef, 0x229554af250ab9daac00cce8f2, 0x202aa475901e108f3, 0xa5c6f2508d5560aa4caaac8ea, 0x412a39319cbad943c3c8f4, 0x17ca5c66aa7318555ca30e2acaaac8d1, 0x360b548ea0038d2, 0xca5c66aa7318555ca30e2acaaac8d1,
0x1340392c3250018f5, 0x5c72aa94d554a3b755371e89b7accac8f6, 0xb83b5d553518f7a3d7681cce8f7, 0xa5c6f250d5560aa4caaac8d1, 0x1f04936149c4848f6, 0x5c7e51c71aa4caaac8d1, 0x15047501aa38f7, 0x8a132ae1f5560bb4fd4238f8,
0x54502bb43555bcdd5276aa3cc8f9, 0x8e51c71aa4caaac89a, 0x85ca328c26acbae96e08a1c8d1, 0xeb5561a800078fa, 0x21728cabfaaa7bbaa9bd800cac8fb, 0x11caaf571846aa6ee95423aaac8d1, 0xe807f316c2b28fc, 0x25555ab8c23553774aa7caaac8d1,
0x2085ca328f554b3975590043c8fd, 0x2e51957f554bb75537789b7ecac8fd, 0xa5d3630d5560aa4caaac32a, 0xb851c71aa4caaac8d1, 0x8b1c71aa4caaac89a, 0xc84a6d1c71aaf7c8c5, 0xc84ed05c71aaea13acc8c5, 0x20642768e38b35755d3acc8c5,
0x5ecb756b65a7732aa38f9, 0x2d5502c84b71cf2a93b55d5cc8fd, 0x2ad55029b85a7eaad7baa975642308fe, 0x11c71aa4caaac89a, 0x17a4950a858c5, 0x2e9f5d8c6a84a38fd, 0x56e0a64015b878ff, 0xa52a6e14dc71aa4caaac890,
0x4e6e1dc71aa4caaac890, 0x2377326e4171aa4caaac64f, 0x46ee1dc71aa4caaac894, 0x9654aaa1355733a54dd5dc205aecc8b4, 0x14b98bf33210d6ea2acaaac8b8, 0xbcdcba5551aea5400dd08ba, 0x52e615c71aa4caaac88b, 0x17f9549d55d4fabaeba124ae4aaaaaac88f,
0x52e1dc71aa4caaac88b, 0x8209aac01d283c88e, 0x969550aeaa924aa66caaac88f, 0x554f7d57c2ea60657f5d9f50890, 0x4b2aaa9deead24aa66caaac894, 0x5235c71aa4caaac88b, 0x119d20c807897, 0x1532db459283828ba,
0x9400d50c8e9028c3, 0x16ea9cd946a3501aa328d7, 0x11c3c8a77793953a4caec900, 0x832a93ea36404901, 0x2a5552bb99c15513a57b55d3acc902, 0x11de5d6ad4323a44eae903, 0x1569f9aac9d2aaaa77a1aac1caae904, 0x295d550c856d4006905,
0x129bb54aabaeba3535951ac80f5950906, 0x2f5578555cce0aa9b801caaac906, 0x555e155733b5554c4bc1caaac904, 0x555e973382aa274ae6caaac902, 0x5c0460004eae904, 0x89f31c6f2af7a095641aaaaac907, 0x33a1ec000b952908, 0xd99d2aa3974985f7543084aaacac909,
0xbd2e905541ea4caaac907, 0x40aeacb5557e400290a, 0x4aabaaaf3f3ea35316753a4caacc900, 0x22d54ef508527124caec90b, 0x44aa834323a44caae90c, 0x56ee2555679016ea7aee90d, 0x11c52aaefcfc8e4252ea5aaaaae90d, 0x65e955382aa274aa66caaac900,
0xa40c71aa4caaac900, 0x92a19f3ba9c6a368d5ccbe64acaaac90e, 0x126eca5902a4a3906aace90f, 0x2494a597e97ba59b906aace910, 0x977aad155a06a4caaac90e, 0x3ee15d99551db6a159d9b9024aaacac90f, 0xb9b3a0005cce910, 0x9c1471aa4caaac90f,
0x11da8abaeaaaa17e82aaaaac911, 0x802a585554be1494c912, 0x2f2f60c9c52f8407cce913, 0x12cb2a7f99756b4ecaa66aaaaac894, 0x6cb2cac87cd65d55206a4caaac878, 0x407c8400007552914, 0x337600001aaace915, 0x10dac95572b21e4a05aaacac916,
0x2ff7a0e552519403cce917, 0x41275c71aa4caaac918, 0x2ff63e5642519403cce919, 0x410af2f1aa4caaac894, 0x15ac9556ee58564a07caaac919, 0x5d2b20dcd4d19403cce91a, 0x8215c71aa4caaac894, 0x815c71aa4caaac88b,
0x49d24aa1a8e67680591b, 0x3eb2e70bba967ef4df6fa5c91c, 0x22ecae6a71adfb52f757d3ccac90b, 0x2ed14ee634bdc946500cce91d, 0xfba8a957a8f7380591e, 0x412476d1aa4caaac90b, 0x2ab7a18007918, 0x218a7731a5ee4a328a6cce91f,
0x4c5ab95cd4e35b5d5a5eeafa390c91c, 0x1f7500b3c94d285920, 0x822c71aa4caaac894, 0x82c71aa4caaac88b, 0x2e07b38a38b35755d5cc894, 0x22817cf7753872abb55d3acc8d1, 0x2e05d0ae38b35755d3acc8c6, 0x54503e9f2aa265a76ab2aa328c7,
0x55b2016aaeaa5364a0fcec8d1, 0x2ad5503b9a76aaad7baa975642308f8, 0x2e009c51c59adaefcacc894, 0x55c016a6bd0aeb57c8c7, 0x471aa4caaac88b, 0x1041b0aae2555576a13acc871, 0x20b7c9d5768aa373b55d3acc894, 0x5aab7b2a0394ba5df68c7,
0x11aa4caaac866, 0x19326e55a0846a4caaac871, 0x1b25d655a086a4caaac871, 0x1b275d4686a4caaac871, 0x193246ad78aa4caaac894, 0x2eaf0ac92506dc278b3, 0x139356592ea4ec278b9, 0x1b275d41ea4caaac894]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x3255755aedba9ae4aa6e93b7ecac8c7, 0x3615d4686a4caaac871, 0x83a1568042a38c7, 0x20d96aeead938aaea51cac8d1, 0x3615d5a06a4caaac8b9, 0x153783a1500ec2a38d1, 0x3615d41ea4caaac871, 0x37669df953b7b9095d57c8cc,
0x1b326e55a06a4caaac8cc, 0x11da8aab2ea2ecaa7aaaaac8d6, 0x1275d5416a4caaac878, 0x36b25553cac84afb3b205aaacac8f8, 0x1275d41ea4caaac8cc, 0x9d555faaeead904aa66caaac8a3, 0x3215d55206a4caaac878, 0x3215d5a06a4caaac88f,
0x3215d41ea4caaac8a3, 0x800000000003ac95a952c9c3357555aaec8b9, 0x215d41ea4caaac8b9, 0xaadc10592f6cb08cc, 0x100000309acba04a0d828fe, 0x1734a90c80190b, 0x80000140000066bd0aa56564a0ab8290e, 0x2000005000006aa935ebdaa5764a10ab8290e,
0x1000006aa935ebdac9be677542af6ba590e, 0x7c1cebda38405aaaaaac90f, 0x217072a0005aaacac911, 0x81dd0dad9c9436b36e93904aaaaaac919, 0x3ed1aa97f64ab04a03aaacc91c, 0x5fa3950fec9437b7653904acaaac921, 0x36e949fb41ee505922, 0x3ba1dad9ca8436b273653904acaaac919,
0x7c001aa407d0921, 0x24821fd0eaf755201aaaaaac923, 0x4b267f742bd00b4c924, 0x24821f776ad6755201aaaaaac923, 0x1f68e4bfb255a64a01aaaacc91c, 0x4dcc2b806a4caaac90e, 0x17b552e9dcdc19d37550a86421919, 0x2abfea0bad9b92d928591c,
0x1568d55d54a06c94f552922, 0x64c2b806a4caaac919, 0x6c2b806a4caaac871, 0xa9bbcd82034d5d2391c, 0x1480ac10f55203eae923, 0x5cc2b806a4caaac8b8, 0x4c2b806a4caaac8b8, 0x42b806a4caaac871,
0x54f66cde034d5d23925, 0x2e62d41ea4caaac8a3, 0x267e806a4caaac8c1, 0x4c5806a4caaac8b8, 0x27e806a4caaac8ae, 0x191cd08018c9, 0x7c5684bfe0058e7, 0x1d6a4c58018ea,
0x1300b276c4810c8ee, 0x458406a4caaac902, 0x45806a4caaac879, 0xaa9ecab82034d5d23926, 0x25b750eddd45126aea157c927, 0xba876ee48935f5eaac927, 0x2a655756cfba834d6c2aa1928, 0xba9aee48935f5eaac927,
0xa9aee48935f5eaac929, 0x1506e48935f5eaac929, 0x42b69d756564203caaac92a, 0xacf5b42ea76a6ee7977041caaac92b, 0x2005c940390c92c, 0x567ada1753b53769eb82e6caaac92d, 0x567ada1753b53773fb82e6caaac92a, 0x567ada1753b5376fb82e6caaac92a,
0x17072a0005aaacac92b, 0x32266c27aaea427202ce92d, 0xadc19b09eaa76eee73904ecac92e, 0x43bb806a4caaac927, 0x86ae3acbeb7cb3577accac8ab, 0x2abbf6d952420aed52192f, 0xcafbc8666f55647294201acce930, 0x46b806a4caaac8ab,
0xb806a4caaac871, 0x2e3541ea4caaac8a3, 0x5c0e806a4caaac8c1, 0x567ada1b3755376fb82e6caaac8c2, 0xac792bb466e6eab2d14ae2accac907, 0xac79b09eaa76eee739024ecac929, 0x16af541ea4caaac32a, 0x21f541ea4caaac32a,
0x43e806a4caaac8c2, 0x10199d0a6b6bba114ae2accac907, 0x5c1c8055ba13124ecac929, 0x46ac8400003d292a, 0x576a10deaac86a639d09ec8a4acaaac929, 0x81806a4caaac907, 0x2d553b9bb52ae1f4af732a5929, 0x806a4caaac8a9,
0x128000000003d56ecd4f1ac22d5c7929, 0x2005dd993e86cce92e, 0x2ae341ea4caaac92f, 0x36341ea4caaac931, 0x191321801932, 0x1791c65801933, 0x1555125975276aa1ec934, 0x2000002aa24b126aeaa1ec934,
0x41c1ea4caaac935, 0x20000000001d4eaaed0d962d5d54a30936, 0x20000000001d42a6b6d0d962d5d54a30929, 0x20000000001df61d47126aeaa3cc929, 0x200001d56e6f91962d5d4b08cc, 0x800aa4caaac8cc, 0x4a000000000f55bd7376e9acc862d5c7929, 0x95652aa7959946593e86cce8ad,
0x1724d7c1ea4caaac929, 0x15b32fdc001936, 0x2e498c1ea4caaac937, 0x2e58c1ea4caaac938, 0x2700f6b5c280c939, 0x8f0a4eba9000431c, 0x2e341ea4caaac31c, 0x2341ea4caaac93a,
0x10000000001b21ccf8ca52dc2793b, 0x10000000000ea6ccf8ca52dc2793c, 0x40000000003529fb667c652ea5dc2793d, 0x4016a4caaac93d, 0x2a159d55d5f592c075493e, 0x8000000000750a9b855ee54d65610aeaeba35493e, 0x94000000000350bb98dee54f56116aeba35493e, 0x8f7ad3caa46639d9970a6caaac93f,
0x325a98cc1aa4caaac917, 0x2f731b8cd5f4a116ae1aacac8ee, 0x12a86a39dececde8d266aacac91f, 0x1682f43ca864070e937, 0x95b6a39dececc8293b4daacac91f, 0x12a8a5557a8f7380591e, 0x148aabaaaf51eff205aaace93e, 0xac949a85cc690c942c8c5955093f,
0x7ced350b9a8ee37f936462acaae91e, 0x23954351ccedb124aaacac93f, 0x325b8cc1aa4caaac8ee, 0x325a4c1aa4caaac8ee, 0x3e65e9caba820955eca3917, 0x2aa153728656d5d41126aeaabaa1938, 0x107e97b2a19fd9050e93e, 0x325a41ea4caaac8ee,
0x5552fae1d0d05fc5938, 0x8000000001daaa1555318656d5610aeaeaf54938, 0x2d55351c6e61893574dccac91f, 0x100000000006aa1555318656d6c138aaeb21754938, 0x2d55351c6e2893574dccac91f, 0x25a41ea4caaac91f, 0x8f09cef67664f75d266aaaaac938, 0x470db3270564201aaaaaac93e,
0x16b6521b664e0ac8407d093f, 0x5e5219de64e0ac8532b3fe953d0940, 0x1487f2e139dececca4dd266caaac938, 0x2b1940ba593e86cce93e, 0x42a4a16a4caaac938, 0x400bb2a19fd9050e93f, 0x42a41ea4caaac940, 0x100000a397b33c9fdbdb7e382941,
0xa41ea4caaac942, 0x209ea1801943, 0x9abde3975ffa1c944, 0x20000000001d4d93a8652dc27945, 0x10000000000ea6c9c72ebdc3c946, 0x8000000000bf7c8d472ebdc3c946, 0x13b7b52ec9840be6b6151ec947, 0x13b71c6aa18935b5d51ec947,
0x2760554209757e13ec948, 0x329d0aca6c2006949, 0x149d85664361508156a394a, 0x13b0a8203926ca394b, 0x3213575064c2ae0dabf4d5d42a32941, 0x213755043e3fb977aaa394c, 0x293b71c6a38935755d51ec941, 0x100ea4caaac941,
0x520f51666d57403cce946, 0x542b257751c956e1e85947, 0x2b617c1ea4caaac86b, 0x54d6a0e944977aaa3939, 0x54341ea4caaac875, 0xd98c0948cea5946, 0x41ea4caaac94c, 0x2a4caaac925,
0x1132a006401aaacac948, 0xc8955036403cce94d, 0x55d5db2a6aeaa50974aaa5caaac94e, 0x55d5db2a6b6a61974aaa5caaac94e, 0x3231e6c27aa9d927202ce92d, 0x55d5db2af6a61974aaa5caaac94e, 0x55d5db2af6a61975e4caaac8b0, 0x56ddb2af6a61975e4caaac8b0,
0xcfa5618018b1, 0x36b33aab73591473b205aaacac930, 0xad872af6a61975e4caaac8b0, 0x2a15010654a394e, 0x2aae51f49080194f, 0x2b61ca854c31e4caaac8b0, 0x2a6aa1cbada9f96774aaa5aaaaac950, 0x15750e6ed4c32964caaac950,
0x5cf494277569421951, 0x15750e6ed4c31e4caaac950, 0x546a859e5a294b5d0952, 0x15b0e6ed4c31e4caaac950, 0x1557bb1c282c83952, 0x2b61c954c31e4caaac8b0, 0x9546e982950, 0x200009000005aa94d9b972846982953,
0x8000000005aabdd8eb72846982954, 0x26b6b22ec8f926c5955, 0x9a50d9d2ccfe86cce956, 0x2016b3b2d791657c957, 0x435500740fe84aaacac958, 0x1080e4b5d9284d406959, 0x14ac9872b3a630949374dccac956, 0x14ac9872b3a6308d374dccac957,
0x2b761dab812eec83c95a, 0x1798c61e8595b, 0x366dececcc9a8d2a5aacac95c, 0x2e0265731a5ee4a32924cce95d, 0x809adbb9abe5df4d7e6f76d4a62acaae95d, 0x108c0977f57fe84aaacac95e, 0x2b61ca4c390e4caaac957, 0x800000000497226416c508295d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x4555d5570cc87ab2593e86cce95e, 0x2b61ca4c31e4caaac8b0, 0x40000000000385645db7956badef2b25956, 0xad872af6aa08d3755d5cc957, 0x1503056a395e, 0xad87376aa08d3755d3acc951, 0x200000f2ad8737ea08d3755d3acc951, 0x546a15a8e6654c6c953,
0x36b619655411a64eaac957, 0x1f9174dddd41498b655ac917, 0x15916565dd4211a6eaa15ac95f, 0x2ab66dececccb8d2a5aacac95c, 0x14ad873aeea108d374dccac954, 0xdac8bb2eea0fe8b655ac917, 0xd97bb2a19fd9050ac937, 0x2b61ca451e4caaac937,
0xac7557a5bffe7042aaacac951, 0x5542aea1fadac9af94de6f25aaaaac954, 0xaa855d537eb6b26be7044aaaaac957, 0x5542aea1e9ada966f5d32aa5caaac957, 0xeb576656a91dad965ef7457aaacac8dc, 0x1365555e92da07cce95a, 0x2d5695d439575752cbdee83aaaaac8dc, 0x15be95556a9b1ffbc9df5a3aaacac95a,
0xb800b3a05aaacac95c, 0x74ba599d754bacdfcec9df5a3aaacac95a, 0xaa855d43f5b59319eca6e6e5aaaaac954, 0x5a15750e54d6d4b27024caaac8dc, 0x215750e54d7cc720e4caaac8dc, 0x1728caab5529edd5656401aaacac957, 0x8c1b2585565646500cce95a, 0x8498cd54b6b36f26eb3ea500caaac95a,
0x215750e54d7cc61e4caaac8dc, 0x19d757a8426397d08a4caaac8a7, 0x1912aa792e6554a39d04ce95a, 0xbbf8caab5529edd567401aaacac957, 0x200e3025406eae95f, 0x2347600001acce960, 0xbbf8de55529edd564ec01acaaac957, 0x212633552dacc9bc9b9dface86acaaac957,
0x215750e55fcc61e4caaac8a7, 0x1005a86d1561c8dc, 0x194ac9555a6bef19403aace91a, 0x44aa8343238ca5caae957, 0x7ed64aaad3590cd6d6765affb25aaaaac95a, 0x15b0e55fcc61e4caaac8a7, 0x2ab32eaa1c9cdab6dd2555d5d5cc916, 0x406aa8721928ca38395a,
0x54fed43939b529619daefcacc8f4, 0x13f5750e4e6d4a1e4caaac8f4, 0x14b554ee6349adcccacd97ca5aaaaaac916, 0x16aab4c6935b55995fd08a4caaac916, 0x13f5b0e4e6d4a1e4caaac8f4, 0x1009f550af8f35fcacc916, 0x15b0e6fcc61e4caaac8a7, 0x554b61ca9baa8d02baa591d,
0x153f5b0e56654a1a6ebaab091d, 0xaa855d4bf276082c8395a, 0x2d3f5b0e75554a3924caaac91e, 0x2d3f5b0e75554a1e4caaac91e, 0x27eb61ca4c61e4caaac8f8, 0xa95fe08391e, 0x2b61ca4c61e4caaac8a7, 0x32155540001ce95a,
0xaa86df21e5c83961, 0x95542b6182610b6d2763aaac8fb, 0x7d6c39498024caaac8fb, 0x56c39498024caaac8a7, 0xda84e573590946abb205aaaaaac8b0, 0x1365555ea3d54a05acaae930, 0x1f5b0e6ed4a3a8a4caaac8b0, 0xa9a03ef83962,
0x1f5b0e6ed4a58a4caaac954, 0x3eb61c954a58a4caaac91d, 0x3eb61c954a1e4caaac8f4, 0x2b61c954a1e4caaac916, 0x56cfa0e0bec83953, 0x1550abaabe4bb2b3e647953, 0x1f5b0e6ed478a4caaac963, 0x3eb61cdda8064caaac963,
0x7d6c392a8064caaac8fb, 0x56c392a8064caaac916, 0x13dfd42aa18b63aaac963, 0xce9c690db29eda02964, 0x5a095542b69b975f75b55b682aaacac965, 0x1555be42a807966, 0x23c6ea1ebfaaeaafc8326aaaaaac872, 0x1f5b0e6fca1e4caaac872,
0x2798d42aa18b63aaac965, 0x1550a9b3ba555147f33ab0967, 0x3eb61ca4a1e4caaac872, 0x2001d405aac8f8, 0x98624fe61982967, 0x56c39528064caaac955, 0x1142b61c9d84aa1866e53ec968, 0xa8ffa134dd4d55d3ec969,
0x56c3948064caaac868, 0x3ea6ca4a1e4caaac8a7, 0x47e008cb501aa3916, 0x2a6ca4a1e4caaac8a7, 0x1557bb1c04c83916, 0x2d0315fbb2a19fd0d0e937, 0x1f5d065230f3f5eaac938, 0x54d948064caaac8a7,
0x93ed6801938, 0x6ffc1b50a9beccac574dccac93f, 0x6eced064cea5940, 0xd83b37ad2e9215cc955, 0xfad9776a59958a4caaac958, 0x86adb7cee5676674ecd6a5cacac968, 0x10d5b714ee567667ecdcaaa3cacac968, 0x1f5b2caa59958a4caaac93f,
0x42b059d925cc968, 0x9556665555a6a68cb207aace91a, 0xfad96af6a597a8a4caaac8b0, 0x14e9554eaa91d676401aaae96a, 0xa654aabb6aae5facecfce86aaaae8ad, 0x9655feb6ebf7b59d96a9b83caaac96b, 0x532d53cb543680596c, 0x14ca95567d547f776b3b207aaaae96d,
0x1952aa9d555b776b3b207aaaae96d, 0x29d2aa9e54a596403ce96e, 0x532a5550a9cab4bfef36aa082ce96f, 0x655fea72adb57b59d96a8a5caaac96d, 0x194e955642ea52cb36a02ace96f, 0x9655feb60dabdacecb54dcb25caaac89d, 0x1b367400b95296b, 0x225556aae505554a07aaaae96d,
0x219d556a91d64a3344aae96f, 0x29933aa854e55b6555531ffac851caae96d, 0x64c1f53906d42aaa636ac83caaac96d, 0x55ef3f5b48eb277209944aaaae96f, 0x1f5b2d5ed4b218a4caaac89d, 0x1f5b2eed4b218a4caaac89d, 0xad837a4bd5da6eaa1acc8b0, 0x10fd6dd77b2a5973a9b83caaac8aa,
0x3eb65954b218a4caaac89d, 0x57ffeca97b9d0ab2a58aa, 0xfad83654bbcd5da5caaac8aa, 0x3eb65954a58a4caaac8aa, 0x215ad40cbda4215cc8ac, 0x3eb65954a1e4caaac8ad, 0x112ab320fd855664eedf75215d5cc8f4, 0x1f5b2caad7a8a4caaac8b0,
0x150ad2ea31f495d5cc8f4, 0xb5de54d547f6b6ea3b0d55d5cc91d, 0xb5de54d547f7eea3b0d55d5cc93f, 0x3eb65955a18a4caaac8b0, 0x114aabbf3f2373b5d3d2ea5aaaaae954, 0x237506caa392ea8a4caaac958, 0x3eb6595478a4caaac8aa, 0x17b5d842fd8aa5cc958,
0x7d6cb2a8064caaac8fb, 0x9c836ba6e599359d0cc0ce958, 0x5f76928c2006959, 0xb8189bdd6cfe84aaacac96d, 0xdfadbaec26e593d9866e1ccac96f, 0x3eb6e2a4b218a4caaac96f, 0x100000000003d02a372846982970, 0x3eb65a4b218a4caaac89d,
0x3eb65a5a18a4caaac8b0, 0x3eb65a478a4caaac965, 0x228000000007aa5d5d76372c93f2e765cc96f, 0x15032ea1556e9c63aaac971, 0x1f5b2d25925e4caaac96f, 0x1f5b2d2d25e4caaac865, 0x450000000016554bd82a372846982971, 0x11400000000595526aaebb1b9434ee421972,
0x450000000016554bd8a372846982971, 0x800000000b78dd5d76fae596962aaaaaac92f, 0x3eb65a4b20e4caaac872, 0x56dd670a4b2ae9f55d3acc89d, 0x3eb65a5a0e4caaac865, 0x7d6cb48064caaac872, 0x40000000000080189d, 0x10f5b06caa18f3755d3acc8ad,
0x56cb48064caaac868, 0x20000f1366359d0fd98a2accac8ad, 0x5fc7a821bd93b93e84aaacac8b0, 0xa852a8064caaac8b0, 0x23944c9abadd8eba10068f4, 0x42b82993570aaa86ba16cf845acce92f, 0xa8548064caaac8a7, 0x10aac9554766a59fa9401aaacac91a,
0x7cf436a8064caaac92f, 0x40000164954680193e, 0x1bf3d06caa590c3374dccac91a, 0x1bf3d06caa5905374dccac91a, 0x3204a977e9ba1c964, 0x1bf3d06caa50d374dccac91a, 0xdfcb8e5eca7b0dcb26eaba1c965, 0xdfcb8e5ecaa3b24b26eaba1c969,
0x7fcb2a8064caaac91a, 0x7cb2a8064caaac969, 0x980f99faa7971, 0x150dbecc6b3a1498662accac8ad, 0x206516cdd656ee66c2fb2aa3aaacac972, 0x100000000002d572bcedd9bacaddccd85cb262aaacac972, 0x56ede76ecc6a50a4dcb262accac8ad, 0x2ed0956080010e972,
0x2d5dd55582b240f0e973, 0x5a9935d5516cf5dc1918b3a70e974, 0x81945b95956cd85caaa3aaacac975, 0xf892a8064caaac8ad, 0x892a8064caaac8ad, 0xe80b146c974, 0x8000000005ab9f4a4b414c6c975, 0x800003b0caa8e07146c976,
0x800003b0ea8e30c30cd61c977, 0xc8652ab3f200952978, 0xfc8d42beb001979, 0x2000000001eaf7eabeaa13d503c275297a, 0x3fe5a5a0e4caaac865, 0x800000000068752942d04dd4a3977, 0x7fcb48064caaac872, 0x207006aac976,
0x134aa50a8007978, 0x11aa555cb6bb3bd2cc954dcaaa3accac979, 0x12ab96b6aeb7629ae85603aaec97a, 0x55cb1badd8a6bae50afca5aaaaac97a, 0x8489b3bd6cafca3aaacac96d, 0x46ea736bb3f372857fee3aaaaaac97a, 0x46ea736bb3f37285fddae3acaaac97a, 0x41d9555029207cce97b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x5d6c548064caaac979, 0x100068000003532d9277a599b0cacdf4197a, 0x36a553194699580197c, 0x412aaaea98ca3bd31ccafca5cce97d, 0x5fc548064caaac96d, 0xb8348064caaac979, 0x8948064caaac872, 0x33aaa49d4dca308c64caaac97a,
0x3ef2e255a18a4caaac97a, 0xac755009dbbdb9bd327ecac97d, 0x32ef2e25478a4caaac97d, 0x3ef2e25478a4caaac97a, 0xceaaa6c276a63daa5caaac97e, 0x7de5c4a8064caaac97f, 0x2eb06cfb21de403aaacac980, 0x4bf557749754054aaa5caaac981,
0x97eaaee19d4054aaa5caaac981, 0x7fdc4a8064caaac981, 0x7dc4a8064caaac982, 0x200000000016d2b95ca74bcfc3983, 0x100000000006ab6ef2495cb4bcfc3983, 0x11fee36f8064caaac951, 0x56dd228064caaac984, 0x32a3dc0de7f2a5985,
0x7dc68064caaac31c, 0x159d4aacab80dfca95f6983, 0x32ea6aa3d478a4caaac884, 0x65d4d547a8064caaac97e, 0x65d4e47a8064caaac986, 0x5d4e47a8064caaac986, 0x17552dbd4d7002987, 0x119aaaaee7d44e83caaac988,
0xca9af7df55a35543ab0989, 0x1557bd4d0128398a, 0x9976e6dcaaf72294a5caae98b, 0x7d4d554b32afaa69794a5caaac98b, 0x3ea6aaf05478a4caaac988, 0x14aaa767d44e83eaac989, 0x6d54d5553a756b4ecaaa5caaac8d8, 0xaa86d433437ec8390d,
0x27efbfeeef2af72294a5caae98c, 0x1d00e13f4198d, 0x3ea6aa3d478a4caaac884, 0x195073eab1d5b33ab08d8, 0x5e55d47ab6faba15aa5caaac989, 0x1553a8e4c2af2aa55274a5ccac98e, 0x7d4d554b32afaa691f4a5caaac98b, 0xfa9aaa966546ab1d64a5caaac98b,
0x1bf535552855f54c32302dccac8ef, 0x116a04002d5400258, 0x7d4d552e0a8064caaac258, 0x92a0b9787989, 0x7d4d55e0a8064caaac98e, 0xfa9aaa942a3558eb3b25caaac98b, 0xc89555827d5d00598f, 0x7d4d5523a83024caaac258,
0x7d4d5523a8064caaac258, 0x1b5579f93b3bd51773aaa5caaac8ef, 0x7d4d547a8064caaac954, 0x3ea723d478a4caaac913, 0xc800a1590c20697a, 0x6c03ac8b5500597e, 0xaaa8400003555298b, 0xa419281820000335,
0x7d4e47a8064caaac8fb, 0x2286a87bd50354398e, 0x54e47a8064caaac0f4, 0x15751557d45a8a4aaaaac8d6, 0x32b607d45924caaac8fb, 0x55d40fa8064caaac880, 0x5a19cd54fd53750b9ddcaa7caaac88e, 0x1f9350676a6b7a8a4caaac32a,
0x3eaea3d45a8a4caaac32a, 0x2aea3d45a8a4caaac32a, 0x10414aa80075288e, 0x4aaa5792855ced64606accac8aa, 0x190ceaab92acdd5564355500cce8d9, 0x8d4d545573b55cee924caaac8d9, 0x2aea3d45924caaac32a, 0x55d47a8064caaac880,
0x56c7a8064caaac8d6, 0x429916641b964dd41c8d9, 0x13a554102cd5508e2, 0x10b8d57e7d414b26ea3acc8fb, 0x5c6aa3050ae4ce7930, 0x272aa29d414b26eaa1acc930, 0x7c7a8064caaac8d9, 0x1b2675c78a4caaac92f,
0x1551675da2825caaac930, 0x2eaa2ceb8064caaac956, 0xaad8554fb7a8edd73332b2969, 0x15593b391acd80dfca95f6982, 0x640022a9c502986, 0x55d40c78a4caaac969, 0x556dd5d54f500b32b28ca, 0xaac9d9c8d664cf0b936a95f6982,
0x100024000f0538d4b32dd756ad2e2aaaaaac983, 0x21ee937b2006990, 0x5a12adab154e289d0991, 0x11dcedd46a7e6ea63b75d751422acaaac983, 0xaba818064caaac983, 0xda818064caaac930, 0x32f52cc6aabaa31825caaac877, 0xa967aeaaba71864caaac877,
0xad8118064caaac956, 0x263093f9dc84cea5992, 0x56c0c78a4caaac92f, 0x15593b391a84cf0b936a95f6963, 0xb4a12c8c5006969, 0x155373b93194cab0b8e76a6e15f552963, 0xad818064caaac92f, 0xab9c04650cdc2a5963,
0xf8118064caaac877, 0xa803e4ea5982, 0xf818064caaac963, 0x104a8f1561c992, 0x94951c827d5d005993, 0x9468064caaac31c, 0x3a0dcfcb7b656421909, 0x825555c965fab238ca3aaaaaac994,
0x1d2bfee4b3eaeea6ea17a865aaaaac995, 0x11abaa6e57924caaac995, 0x11abaa6e2f924caaac996, 0x235754dc2a0e4caaac995, 0x235754dc2164caaac995, 0x235754dc164caaac995, 0x3224ed55208e4aaaaac88c, 0xa890a8064caaac88c,
0x1b557730732aa17a8a2acaaac88d, 0x1b5577317e6554218a2acaaac88d, 0x1000000000016042948018d1, 0x1019d5155460002cacac1a7, 0x545fa8064caaac1a7, 0x2bb29dced74213066b1ccc881, 0x36aaf3e7573b5371973aaa5caaac886, 0x21daae98aae76a6e32caaa5caaac886,
0xa983a98024caaac881, 0x65541b849d8aaa3cc886, 0xa84a8064caaac88c, 0x1b5b733faaf818a2acaaac8aa, 0xb83a8064caaac8b0, 0x47fa8064caaac8aa, 0x86a8064caaac88c, 0x2950099d95d5f026aaace8ad,
0xd8518064caaac8aa, 0xd838064caaac8be, 0x1008064caaac8e9, 0x153d9506500eca38ef, 0x128e9025238f2, 0x74f50a8026ea55ac905, 0x654f2a8064eaac906, 0x74f2a80264eaac905,
0x21b0021485906, 0x82d52bd52a9c502909, 0x8dec90a8064caaac90a, 0xa6c90a8064caaac95f, 0x6c90a8064caaac98c, 0x1d08130c3a5993, 0x195b375740a76a3aac995, 0x258d4d5e6dcbaa6eae0c86aaaaaac980,
0x66dec4a8064caaac980, 0x8dec4a8064caaac996, 0xa6c4a8064caaac995, 0x6c4a8064caaac997, 0x5e55ca33a807651cac998, 0x83743d29207caaaac999, 0x45bdf2a559cba93a01aaaaaac99a, 0x20557e95672ebaa9d39383aaaaac99b,
0x100108a3d53c20499c, 0x3b3a595c94ebab33a3086aaaaac8bc, 0x212656d5acaa54668699d, 0x41854ce164caaac99b, 0x2d3854d60e4caaac8bc, 0x5a70a98024caaac994, 0x830a98024caaac994, 0x206ecb47a00599b,
0x1483f43d0aeaaa8403aaaac99d, 0x66c1a9d3a1000099e, 0x830a8064caaac994, 0x20355fd73de56542704caaac99c, 0x2955fd9165e5742483caaac99c, 0x9f64af77aa6ea10c6ba62aaacac8bc, 0x27b39286d654dd4218662aaacac8bc, 0x27b39286d654dd4218662accac8bc,
0x81a8064caaac882, 0x57cf53700210175528bc, 0xa8064caaac88c, 0x100000000001ecb57dc15a6ea57c92e, 0x4000000001e5b39ab8a370f6098299c, 0x6c55318064caaac92e, 0x6c9318064caaac99c, 0x40000000000a7afb98f04dd4a3977,
0x87d5d18d55ed41e4aaaaac99d, 0x6c5528064caaac905, 0x3aba92854a0964caaac92e, 0x6c928064caaac905, 0x4198ca1e4caaac92e, 0x83318064caaac8ad, 0x200214fadf9d68692e, 0x807d2acfd575542b161aaaac931,
0x5a2aeac8436ad45ae86accc93a, 0x13ece4b5b76ff8325caaac92e, 0x107d506c22804204931, 0x8328064caaac8ef, 0x17dd3df5da18aea57c905, 0x21d6aafeaa547680592e, 0x216c2900003977, 0xac070b479280598c,
0x2d54caeb4faa92aebc9c800ce98c, 0x8518064caaac6d6, 0x2fba78dda18aea57c6d7, 0x838064caaac6d7, 0x5f4e49478b657c6d8, 0x46192a4a173e965238ad, 0x80002400001efbf24fb8026ea15cc6d8, 0x100004800003df7c0fb8026ea15cc8ad,
0x2fbf228dda18b6157c8ef, 0x8064caaac8ad, 0x65c58b7729554230905, 0x5ab7aae000392e, 0xa6c90818a4caaac905, 0x4aaae2a9f80e4caaac98c, 0x3e9b90aa46aa77b25390c62ecac92d, 0x7dd55c55080e4caaac91a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x466b61b9f80e4caaac92d, 0x7d36954b6f6677cf33262cacac945, 0x412ead52bd4a9c502948, 0x81f57571d84ec25e4caaac945, 0x8255557a4006ce948, 0x11fa5556a968e07eaae951, 0x7dd55c9080e4caaac91a, 0x1d2c2000c92d,
0x151af200497f, 0x7ed5c9080e4caaac91a, 0x20d6ae54b3b72090c98c, 0x231d556a96e804eaae99c, 0x49dd0a6da00299d, 0x102954acecc7b900eaaac99f, 0xb972baae4bd983a423aaac9a0, 0x642ae4bd80e4caaac9a0,
0x5e56cee49930769fefcec9a1, 0xc855c9080e4caaac9a0, 0x836353b37449ef2b3219a2, 0x1b39ab9b2a78979d1aec9a3, 0x200000b57d753b91564a5712fa5c9a4, 0xa55c9080e4caaac91a, 0x64e755c781826f5e9a5, 0x44bba9b9da9ab6aaa0a8c94baaaec9a6,
0xabaceda940d53829a7, 0x956c9080e4caaac9a6, 0x74b683fa59a8, 0x7dcb77d70bb94ecc6539900acaaac9a9, 0x108ba14ac8003529aa, 0x7499fdd5d0de98dfc0390c9ab, 0x2039819568000acae331, 0x11a5397a7d5a597504a01caec9ac,
0xc86c9080e4caaac331, 0x55ececdd495d25fe4379d57c9a0, 0xa6c9080e4caaac95f, 0x3be6e24c033b0faaec8bc, 0x114f65d549120a54d6a39a0, 0xa82b6aeaaad2aff96e6daa5aaec9a9, 0xa82b6aeaaa6aaff946aed5d55aaec9a9, 0x15056d6d554955694eea5559550daaec9a9,
0x10c9080e4caaac9a9, 0x33aaa749f9806caaac9ac, 0x741542f0f3aaa59ad, 0x4aaa79f80e4caaac9ac, 0xa98a72d61c9ae, 0x9554f080e4caaac9af, 0x2020000000002c3f5f8644a9829b0, 0xcae976555721d66405acaae9b1,
0x15d0abd2aa50d66405aaaaaac90f, 0x52a79f80e4caaac9b1, 0x2001a140094c9b2, 0x41c60004acae9b3, 0x321b9dab8d4ddaa79e4aa5caaac9b4, 0x11ba9cdd4761dafe2aaaaaac9b5, 0x655ee7eea337391406acaaac9b6, 0x2eb57c954b2004aaaaaac9b7,
0xa54f080e4caaac8ca, 0xb4f080e4caaac879, 0x64caae68dc90a76553e9b4, 0x10ad43839b5, 0x36feae69f98066ea55ac9b6, 0x64e755c78066f5e9b7, 0x3252ca808ff2a59b8, 0x1577795734668497dd7c9b9,
0x954d7080e4aaaaac9ba, 0x2aab95eec98ee1e7419bb, 0x12a83080e4caaac9b6, 0x8ad532cfcc1da6ea57c9ba, 0x4535ab5406a9829bb, 0x1287080e4caaac9ba, 0x1000000004000004040000000005827f611c4a9829bc, 0xa419f80e4caaac9bd,
0x10155bb3a555919ddeee54f5cb7201550c9be, 0xa933af4b566ea152dc9ce4aaaaac957, 0xa41ea810e4caaac957, 0xa4185a518a4caaac9be, 0x148308118a4caaac905, 0x96543c60839be, 0x431b2a559cba8d47a01aaaaaac9bf, 0x85ddd0e80059c0,
0x218d7352ace5d7d65601aaaaaac9c1, 0x6c1caecaaeccbae9a8601acaaac9bf, 0x14830810e4caaac905, 0x2a6e92ca874f0e6f3aa3957, 0x2a3554e0004eae8cd, 0x2a2a8654f216c8d45ae86acaac9bf, 0xcf9b99fa669433f53eaac9bf, 0x10155ba6bb84ceb3772a6eebb0a2acacc9c2,
0x56001267d20002109c3, 0xc8418491e4caaac9bf, 0xbc03081ecac5049c2, 0x8a5d2d865bebb2b2b144aaaec9c2, 0x80e0d1432004aaaaaac9c4, 0x452e96c32df5d95958f47aaaec9c2, 0x1d0553a7421acec803549c5, 0x4154e9d09f567647a055909c5,
0x19083080e4caaac9c2, 0x10c8122dc3239c6, 0xabc73bafb8566dd63f506aaaaaac9c7, 0x10aee190ac8003529c8, 0x82639dd7dc2b36eba59d3506aaaaaac9c7, 0x1554ca8654e96ad40baae86acaac9c9, 0xa4308491e4caaac9bf, 0x14861080e4caaac900,
0x2000016486448019c7, 0x1903b7821ec8079529c9, 0x2176f9dd18656562899529c9, 0x5ececdcd2faba63918e554a6b1aacc9c9, 0x10000000036dd4ecc6aa195df729aa855afaec9ca, 0x1483080e4caaac82d, 0x15795b552eeaaff94fea153b553aaec905, 0x8d952acfd564d65601acaaac994,
0x401741eda564c0bb7aaae2aaaaaac9c1, 0x40b07a900010cc1a3, 0x1161080e4caaac900, 0x812dd07a900010cc994, 0x1025a6750f7d4272ca72090cc9c1, 0x4096a954377b55d5505bce2caacc9c2, 0x98a75083d0069c5, 0x4096a54377b55d550ee5390a2caacc9c1,
0x200a91dded57555bfae5390a2caaaac9c2, 0x10b080e4caaac8b8, 0x400000000000e1393ca4150ab82900, 0x200000000005cbc8d42ea794cdf9554ed43905, 0x80000000000af3e350badeca66fcaaa6eab2b50905, 0x22d54eaa07cce3f7b50ceaefcacc9a9, 0x22d54eaa07cce32dfbceaefcacc9a9, 0x52a07cb2924caaac9a9,
0xeb57eb32d30db642a729ba, 0x4000000000051ba9abe658c73755d3acc905, 0x52a07c7924caaac905, 0x4aaa07cb1a4caaac9a9, 0x134a000000000f571ba47611c4a98619b0, 0x2000000008000009a50000000007aa9fa9a97611c4a98619b1, 0x4aaa56f80e4caaac9b0, 0x1052aa15754dfae9402eaae9c2,
0x21faba9f7d4e11be2aaaaaac9c9, 0x255572ff40564caaac9c9, 0x255572ff4164caaac9c9, 0x4aaae5f80e4caaac9c9, 0xaaad4fa6ca8079ca, 0x955546bb5955d15554a7caaac9cb, 0x3211567c50029cc, 0x2a5553aaa8f6d7cec207eaaac8da,
0x2f4cb5f2ab2a07acaaac9cd, 0x4aaa07c3564caaac8da, 0x95540f80e4caaac8da, 0xb43fb54df86ec02aaaaaac9a9, 0xab55e9552a6d665c02aaaaaac90f, 0xa540f80e4caaac90f, 0x4aaae247924caaac9a9, 0x4d0aa4a1ed069ac,
0x4aaa1b47924caaac9bc, 0x12e87aa839c2, 0x15695dc28019cb, 0x7d4d65a3d92f97d64caaac9cd, 0x25551e3fd64caaac9ba, 0x4aaa3c7924caaac9ba, 0xb8cfd272cd2a9829cd, 0x200000000000000000000b631ce980af3b219ce,
0xb9555c773b3d34b3755d9f509ce, 0x2aa7552fdbe98900acaaac9cf, 0x4aaafe580e4caaac9b0, 0xfaba9f43a7e07c6acaaac9cf, 0x9555c6380e4caaac9d0, 0xaa9f8efa2fc95d9f509d1, 0x47614caac95a8405aaacac9d2, 0x9555c480e4caaac91a,
0x20a5542aea9b1e81142eaae9a9, 0x4aaa1b7c124caaac9b0, 0x95543680e4caaac9b0, 0x9554780e4caaac8da, 0x3eaea1b47924caaac886, 0xdfc9abac72a630af755d3ec954, 0xb54134aa9572b2aba07aaaaae9af, 0x3eaea3c7922acaaac9bc,
0xdfc9abac72a60ef755d3ec954, 0x3eaea3c7924caaac9bc, 0x7d5d43680e4caaac886, 0x10000000007dfc9abac66ea63c53755d3ec954, 0x14c82673552855e5654207aaaaae9af, 0x7d5d4780e4caaac880, 0x209ea002886, 0x37a67551dc392e5acc954,
0x6ed6742a3583c6c9af, 0x7ed4780e4caaac9b0, 0x46ea3c7924caaac905, 0x3aea6a92bca98104acaaac923, 0x8dd45a80e4caaac8c2, 0x8dd4780e4caaac905, 0x13eeaaa654c05fd3acc923, 0x10eef74a3d0346c99c,
0xa54780e4caaac8ca, 0x4ba955036403cce923, 0x4e9557b53b509d7cc3ca8425aacac99f, 0x3ea6b65f80e4caaac7d4, 0x159080725d642199f, 0x15553b51de5407755593acc9a3, 0x4fd60d26d2309a4, 0x105e4e859b0,
0x1280000000003c50bb9d94aa5d2a9829b1, 0x8b2b953b2b2aa0003aeae651, 0x16832e1000744aaaaae9ba, 0x102542b2b2a13000744aaaaae651, 0x10076b2af5093be37909a565aaaaaac651, 0x7d4d6c480e4caaac651, 0x54a274392ea57c910, 0x54a7f98066ea157c9a3,
0x100000000003aaae8bbe390c9759d7c9ba, 0x896bfabb996e665642abfa0d9bceabcaec957, 0xfa9a8180e4caaac957, 0x2af7eea91f98066ea157c9ba, 0x65ed20f25d64219bc, 0x8000000000070190a5229829ce, 0x6cdded4a080e4caaac9bc, 0x1775373b319ca349759d1ec9cf,
0x119a8180e4caaac9bc, 0x1908ab3e58079d0, 0x7c15509abd4c2aba0049d2, 0x1594aa8d4553e403cce9d3, 0xa8295502a6403caae9d4, 0x3eeb65f80e4caaac7d4, 0x41a985455d977180cd829c9, 0x2a90eaa8e415c85203eae9d2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x118e15575aefa9fa954d5db3264acaac9c9, 0xf9aaba8efa63473f5eaac9c9, 0xf8aa1350cc2e7a0049d2, 0x321095643c60839d3, 0x4a03917210059d5, 0x44aa8e45c8407eae9d6, 0x44f9aab96f2a63c53f5eaac9d7, 0x12aaaea98cafaebf2fb20a1aacac97c,
0x376a7eaa15f75937ca45377accac97c, 0xf8abaa6b6930bade8c054eca39d8, 0x7dd6c480e4caaac651, 0x4aa0fb7827d4, 0x4e55551faea77d9b161aacac97c, 0x956c480e4caaac651, 0x2abab6e6705c0e8e6ea57c91a, 0x1f3557327d4c033f5eaac91a,
0x92ad25e398297c, 0x5207421f8b33aa39a6, 0x3e6aae648cc033f5eaac91a, 0xbd9cab9bca9de54c05755d51ec9c9, 0x12a8180e4caaac8da, 0x37eaa6ea24c033755d51ec91a, 0x8dec2a80e4caaac9a2, 0x66dec480e4caaac331,
0x8dec480e4caaac331, 0x100000000005d9f42a0b9a1cc6c91a, 0xa6c480e4caaac651, 0x64216d43564caaac649, 0x66dc2da80e4caaac649, 0x4040002aac95f, 0x8dc2f80e4caaac649, 0x55ceeb953f587cd5aaec980,
0x4c6eeb9e47a5b9cdb425cc996, 0x8dc7a80e4caaac8c1, 0x810b68ea948018c2, 0x830b0f67533b3e5859a1, 0x11b8180e4caaac331, 0x2bb25fa80a6ebb23905, 0x148180e4caaac651, 0x1b301e4a838da,
0xa40121529ca06905, 0x986d0e80c8390e, 0x8ec0aba80e4aaaaac879, 0x100000000000e04e5efc4aeaaa9829a2, 0x7d6c0da80e4caaac879, 0x8a1d507c20048d6, 0x7d45da80e4caaac1a7, 0x8c5da80e4caaac1a7,
0x1182a80e4caaac1a7, 0x177773757e94692ea13acc879, 0x10616771fecb32e348521879, 0x118480e4caaac1a7, 0x11742a7f98066ea157c871, 0x17d55791c67e252a6ea553d2879, 0x2e1b3fd4c033755d51ec871, 0xd86e4dd30a79daefcec879,
0xa9eaabb801926ca38bc, 0x4535a97402e9828c1, 0xd9d2aa0356cd52922, 0x9764d2bf8019a1, 0x742acc9e10049a2, 0x9ddc3332b2165e83529ab, 0x10580e4caaac651, 0x20000000009082ea9e8c1999950ed2a64caae871,
0x49551321e6806879, 0x3e2a800b5d0152, 0x9a132d5579a06aecc152, 0x54d42f80e4caaac871, 0x190c89283879, 0x5c2f80e4caaac152, 0x2a285ba98b9537383695d5d976649, 0x36a28054c5ca9bfc836a55d5d97d0649,
0x36a28054c5ca9bfc8eaa55d5d97d0649, 0x1f1402a3767e46555154a30957, 0xead812125c32329b6, 0x2aaa26401c8069bc, 0x4ab2081e4049bd, 0xb8180e4caaac331, 0x45f80e4caaac957, 0x8480e4caaac9c4,
0x400000000161be37cda0e6ea157c9c9, 0x80e4caaac8a9, 0x40000000001caa55097aa90b3755d3acc9c9, 0x414aabd21e403cce9d6, 0x2501e87dd2807319, 0x2e1ba1f77555403ce9d7, 0xaac8cb6a5e8777d90059d9, 0x84aae07cda6f6556403ce9da,
0x2f65a8ea7024caaac249, 0x2af659e7024caaac9d9, 0x3272ea6a0be49a6f5e9da, 0x2af659e0e4caaac9d9, 0x3e7cdc8460f5219da, 0x54259e0e4caaac9db, 0xa84b00a4caaac9c9, 0x84b00a4caaac9dc,
0x1939d5597f2a126f5e9dd, 0x52aa75552867732b604caae9d6, 0x809fc2a6f846ab7337b615fcacc9de, 0xab542aee65bf5d3cbc8c535fcacc9de, 0x5a0bf732f5d3cbcc8174baccac9df, 0x54d42a960e4caaac9df, 0x1b31e48059e0, 0x3a042ea90009e1,
0x642b67df74e8079e2, 0x2776aaa59ea9d401caae9d6, 0x5c1ed1d4a05aaacac9e3, 0x2d54aaad55fcfa77eeae02caaae82f, 0x20a554999549205aaace82f, 0x2a6aa799e0e4caaac82f, 0xaae97564cb5f862aaaaaac983, 0x8295502a6403caae9d6,
0xb754b32b216a0d9529e4, 0x54d4199e0e4caaac82e, 0x5332aaa0efbaece849babdacdec983, 0x413ad59dc9c09d09e5, 0x54d429e0e4caaac82e, 0xaa9cbbb80420a7faa3983, 0x9250000000007ceaac8abf23dd1a7fa59d9, 0x55e39829e6,
0x8c32ca85b7b2aaaa05aaaaaac9e7, 0xa9ba77a15fa83a155579e8, 0x2a721fa960e4caaac983, 0xe8b146c9e7, 0x4d42a960e4caaac9e8, 0x5c2a960e4caaac9e9, 0x4d429e0e4caaac9ea, 0x5c29e0e4caaac152,
0xfafde4c328019eb, 0x4c4a960e4caaac94d, 0x45a960e4caaac834, 0x10e976043c983, 0x4001aa4035d0921, 0x2aa2c9791e4caaac8a7, 0x1537cb591e4caaac941, 0x2a624f91e4caaac9e8,
0x1486d592c2ab2aa05aaaaaac9d4, 0x8555502a47142caae9e9, 0x8c36acb65c33aa7140aaaaaac9d4, 0xa8d70b5c1553a83a4aaaaac82a, 0x1502a6f96a0e4caaac82a, 0x4e5ec8007952967, 0x54c49e0e4caaac82e, 0x4c49e0e4caaac9d4,
0x2a6f9e0e4caaac8a7, 0x5459e0e4caaac831, 0x459e0e4caaac831, 0x1932ac963f95d1a6f5e8a7, 0x128000000003d542a6eef1c8e575ad53fdf6941, 0x9fa9e966b2a70b5aa64caae941, 0x8054e4b3db9555d097cacc9d4, 0x100000000001a9a97a63555d1a76f2c818,
0xa8b50024caaac941, 0x8b50024caaac834, 0x8b00a4caaac941, 0x11926103c1c957, 0x1930ae963f95d4a826f5e9c9, 0x2102e6be19682765aac829, 0x4205cd7c2282765aac829, 0x6c2a1cc275d1a6ea55ac8a7,
0x1992c908019c9, 0x4000000000346aca80664eaac818, 0x8752aa16dd7532124a5cce829, 0x1000dd1852a3955201aaaaaac8a7, 0x25870b64caaac9d4, 0x25871e4caaac8a7, 0x258e1e4caaac9d4, 0x12875411aa8b5d90059d9,
0x151842aa15d765c04aaaaac14e, 0x2d52aaa8e45a407caae908, 0x4b00a4caaac957, 0x211c248c219d9, 0x19912b08019db, 0x44871e4caaac9dd, 0x408e11e4caaac9e8, 0x8ae7533420049ea,
0x8e11e4caaac9ec, 0x5ce439831aba79ed, 0x871e4caaac9ed, 0x29553ac9daa7733e04caae9ee, 0x100a4caaac14e, 0x128000000003d56f54f35746982908, 0x15d505557c539a13d146ce957, 0x26b62d8611e4caaac908,
0x26b678611e4caaac957, 0x8000000003d54a6e60ce554611a6eab2793b, 0x15bb3b07a0049ee, 0x20000000001d4a6ea6a9e9c234ed4239ef, 0x27e78611e4caaac93b, 0x26b2e6b606cea14a765ae957, 0x20000007a9cd9db520469829ef, 0x4000000c3aa089f59ec59f0,
0x135f3f355d4e11a64eae957, 0x4fc0211e4caaac93b, 0x4fc011e4caaac9f1, 0x106d7d4ec95142336d439f2, 0x9400014000009bf7257d46ba32ced439f3, 0x800024000001d545157461c9829f4, 0x4a0000a00000bb5f5772565d46ba32ced54219f3, 0x40000051ae9a72a708d3755d3acc9f2,
0x55d676c924249ed219f3, 0x19094a0a8529829f5, 0x5d65c24c82ba494ed2309f5, 0x1759753b28ec150b7b65cc9f6, 0x200000f75f5d355d4e11a7615cc9f5, 0x200000f71ae9b6a708d3755d3acc9f2, 0x84011e4caaac9f2, 0x5da3d2803ca029f5,
0xe9c7a558af4a94654869f5, 0x427861e4caaac95c, 0x9f9aa148054a309d7, 0x8401e4caaac95c, 0xa854f4b53d1c25439d7, 0xa94f4b53d38425439da, 0x4150a9e96a7af045d5df69f5, 0xb8cf4f3953869baaeadcec9b4,
0x4cf67c9aa8d42dc2aa39da, 0x10000006be5a9754232ced4a19f6, 0x44b8fcf3953869daefcacc9da, 0x20000007a98cf4f5758469829f6, 0x1551aaa76254955d5cc9f7, 0x4c1e1e4caaac9b4, 0x3ab65a4392ea51ec9f6, 0x2254dcc2e3ddad74d219829f8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x2489991e2acaaac9f9, 0x1025a63746d0b91b4b0cc9fa, 0x5c1611e2acaaac87d, 0x127c158399a, 0x5c1611e4caaac9f9, 0x80211e4caaac9da, 0x8021e4caaac9fb, 0x4c0f1e4caaac9fc,
0x327bab4155059fd, 0x80014909b0a2acaaac8cd, 0x10aab6b76b3f55b72ace987a671caae915, 0x6c9091e2acaaac915, 0x6dc0b1e4caaac931, 0xaa80d1ceaa39e9, 0x80158a2acaaac1a3, 0x135422aaa8003529f6,
0x8011e2acaaac1a3, 0x22c2ca7a8532f24869f9, 0x8011e4caaac29c, 0x801e4caaac931, 0x4000000000354392ba34d6a393a, 0x40000000000565f49594aae8d3b7ecc81d, 0x800000000068cd3951c69daefecc81c, 0xc98c539c362da181d,
0x2164d6cd56c5d4cccd97261bcce9da, 0x42c9abaeaa84f6e390d8337abcce9f9, 0x469f9af8f6ea73fb0661bcaae9da, 0x2e06486c928019f9, 0x1b0e6f550afd83205acaae97b, 0x2914d6cd56d76776a39907662acaae829, 0x5fc0211e4caaac81d, 0x2000000000076be29fe4234dd4aa1829,
0x12a8121ecaa19d6, 0x200000000012abe1d4e7e34dd4aa1829, 0x7c0211e4caaac81d, 0x7c011e4caaac829, 0xdcb9be9be38ffd57c97b, 0x9befbfc71ffb219da, 0x7740924bec1c9fe, 0x800000000001c4c840e9829ff,
0x200000000002f9be9aaea708d3b5d5cc97b, 0x2aa32d4016a839da, 0x20000070acace955d4e7e0654dda1a00, 0x20000000001de555f7deaea708d35fecca00, 0x11c7539f801a01, 0x1b0bac80f04eaa3a02, 0xbcaabe9aaea708d35fcacc9f4, 0x1bd57df7a81a6b57ca00,
0xb85f4db538469daefcacc81c, 0x4011e4caaac81c, 0x854292369f42a38a7, 0x80000000005982ff3849298293d, 0x1000000000072135d3ed4e11a76baa397b, 0x100000000007235d3ed4e11a76baa39f4, 0x83b556ad50000a03, 0x10200b2a04e404a04,
0x225ded5a79b50a8ed567752faeca05, 0x42abf9ae85f6a38d3755d51ec94a, 0x26d9643598f7861a05, 0xea92505546af535dd54a6402a06, 0x4194155993553a9c2a152ca86b23caeca07, 0x20ca0aacc9aa9d4e150a96543d3b2faeca07, 0x6ca4a8c55002a07, 0xaa86dcab21e3e982a08,
0x2527575230aea57ca09, 0x42aa9f9aac8ceeeaa51d8fa6eb3aa12de, 0x855530ab95caeaeae993955a84ecaa1a06, 0x21554c2aefea65757574cdaad574dd4aa1a0a, 0x4d77d5b6a5181d3f5eaac8a7, 0x5c0f1e4caaac2de, 0x1fd52ccace9c771ef9528a7, 0x7f53332b6559380594a,
0x7f54b32aaa19757c8d375d5bd28a7, 0xaaca94df555ea518d375d5bd28a7, 0x153b0a9bfb8642991f732aa197b, 0x54f555dc192f1ceca38bc, 0x40f1e4caaac8bc, 0x6c2ea7ea60d0c675f5497b, 0x40000000001c9f9babf9bfce1b066e155b5493d, 0xdcb9bd9fe70d83372adaaec9f4,
0x6e65dca0d0c675f54a0a, 0x201aaadc82a51404aaacaca0b, 0x10200b2a94801a0c, 0x10b732eb7abdc9fcd8337daacaca0b, 0x1b0ba98d4068cea352a0d, 0x42dcb9bd9f6a38d374dccac9f4, 0x100217728d56abc675f590a0b, 0x86031e4caaac93d,
0x6ce051e4caaac8be, 0x6c0b1e4caaac8be, 0x216ed4dd4aa595b7c8d37dccac8cc, 0x8051e4caaac8be, 0x157b3bbf90f3a7dc2a728cc, 0x55f55ce449662cdc2a728cc, 0x2506925218df, 0x85bd5757ffb953974c98d7dccac8e2,
0x11e4caaac8c1, 0x2a14a64ecaa0eeaa17c8e2, 0x24caaac8e2, 0x234000140000000c0e838e9, 0x2000a000009000001f4c8f2e55556521911, 0x8004800001400000552012e55556521925, 0x4000003a9aa9c91cb99995d5cc92b, 0x20000035e03e5cea81954,
0x425f9c22d553230960, 0x13575092b323d0d6556432309ab, 0x80000ea6aea124e1072ab2bb2309ab, 0x40200003a9aac91cb99995d5cc92b, 0x54b5c98470aa82a19ab, 0x40200003baac91cb99995d5cc92b, 0x14843aa839e3, 0x23b808029f4,
0x10009000048040000d5024b99995d5cc925, 0x11a00003d57532950dbfaaabb2aa3a09, 0x23400007c9a4b5b4b7d32a3aaca09, 0x8d0000035d52c82ff5556521a0b, 0x800000f34969f2e432a3aaca09, 0x20000d000001e692c72e432a3aaca09, 0x1241aaa83a0e, 0x400012000003cd2012e432a3aaca09,
0x1000000784099081a0f, 0x1000001e6b01f2e4325aaca10, 0x400000da112fa3aaa83a11, 0x4a00003cebd8743083559dd57ca12, 0x200003c9d8424b84b99995d5cca12, 0x200003dac2785ccaefcacc92b, 0x400000ac2785ccaefcacc92b, 0x10000caaac7ef,
0x1000500000480000b7f047d8fe55556521911, 0x10005000068d0000017381f972aaab2baaa1911, 0x2680802925, 0x20012000091a000002e700972aaab2baaa1911, 0x5d2b1420e5554b23092b, 0x1000900004800000d701cb999555d5cc911, 0x6542efa95b181d5995d57c92b, 0x46800003a9c695b181d5995d57c92b,
0x4000007a9cbf49619555d5cc92b, 0xecfb8a70f83aabbb230980, 0x100004800000f53804b999555d5cc92b, 0x800000f53386ff2e65565230980, 0x1000003533844b972aaabba5a09, 0xcaaac742, 0x74fd2ad5287ddbf63aaac8e1, 0x3a7e905210326b63aaac8e1,
0x3a7e91210326b63aaac8e1, 0x3a7e9090326b63aaac8e1, 0x3a7e909036b63aaac8e1, 0x745957c256a87911, 0xe9fa55aa63095be5daac92b, 0xe9fa55ae3095be79aaac980, 0x74fd224206d40aaac980, 0xaa4062d40aaaca09,
0x3a7e9054a103a760daaca0b, 0x2a951d211f63aaaca10, 0x2a92d211f63aaaca11, 0x3a11a7d4c612b542599b0a12, 0x3a7e37054a103a6e49aaac92b, 0x552a3a423c0aaaca12, 0x14945529321d35aeafca13, 0x5525a423c0aaaca13,
0x940000000005bb455840e982a14, 0xc8542a04920dcca15, 0xa4aa0496cb1ca16, 0xaa40c23c0aaaca14, 0x467e3705461e763aaac1a7, 0x36335b1b826506d3b2ebcaca17, 0x36335b1b826a10f3b2ebcaca18, 0x3a11b8260b67fd0beca19,
0x2170091ca1a, 0x2a951c91f63aaaca09, 0xb841fa53a17, 0x552a3923c0aaaca09, 0x5525923c0aaaca09, 0xaa4063c0aaaca1b, 0x13f0ca8754a05e5faa3a1c, 0x74fc26e0a422d40aaac980,
0x232c164efd1ca1d, 0x1d3f09b9754a105f63aaaca0b, 0x2b63705c6105f63aaaca0b, 0x2b63705c611f63aaaca0b, 0x2b63705211f63aaaca0b, 0x2b631d211f63aaaca0b, 0x3a7e13705c611ee49aaac92b, 0xe9f899047bceaeafc980,
0x56c63a423c0aaac92b, 0x5c67e550407fd0dcc980, 0x40000000001a455099ca175954d4b1ca0b, 0x810315fa94801a10, 0x52002ac8403d2a12, 0x8949ad854fee30897b5d0bacc952, 0xaa9f8efa4897b5d0bacc9d1, 0x112935b0a8a90897b5d0bacca19,
0x12a96706523a1c, 0x100000000006552854fee3089772aeafca1d, 0x543be921ba53a1e, 0x4d6c4a423c0aaac93b, 0x2a12aa857c648ffd5d1ca19, 0x8351abdc2bee338377d95d1ca1f, 0x10bbcb1ca20, 0x15c9291ca21,
0x540aab92ea6ee3c8403952a22, 0x2e7a9d5ea61b8c2eb4bfacabbbeca22, 0x5cf53abd4c37185c1bfacabbbeca22, 0x8353b750cc2fa63c2153bd55d59d8, 0x11275f0a8a90897b5d0bacca22, 0x100000000006550a854571844bbceaeafca1d, 0x56c4a423c0aaac81d, 0xe9caacbaa282fb5d5d1c92b,
0x4d647377aa282fb2ebcac92b, 0x542a7a2de98e12b2a159d7, 0x332766af250c71ef5e9b7, 0x2d3591c826a308fb2ebcaca1d, 0x2d3591c82e308fb2ebcaca1d, 0x15be6e7e4211eb0dcca22, 0x4d647377aa28fb2ebcaca23, 0x4d4305211f63aaac9cf,
0x15be6e7d211eb0dcca11, 0x57ecd64725d52847bceaea9eca1d, 0xaa4d64725d52847bceaea9eca1d, 0x9a860a423c0aaaca1d, 0x9a81a423c0aaaca22, 0x3ab76555bf90ccc8ffd0dcca11, 0x19748099b0a24, 0x2354f0ab5d1ca25]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x4b6e67fbd7b0c897fd0dcca26, 0xa81a423c0aaaca11, 0x2935b0c8f64611e5dcca13, 0x149ad8647ab08ffd0bacca13, 0x556b235eac23cb1ca15, 0xb475b82a26, 0x800000000032a942a1dd2ccadeeb0afca27, 0x1000000000065528543ba59912f235d1ca27,
0x4027e153fdd2cc897fd0bacca0b, 0x2100f1ca28, 0x15aae47ab08ffd0bacca13, 0xa851c23c0aaac9dd, 0x54eb611ddb9423fca1a0b, 0x2ab5b0c96dca11fe1d1ca0b, 0x55fcd6c325b584019b0a13, 0x10000000007aa9fc23bb5847861a15,
0x3addf538f4b1ca27, 0x12ce975ba338f4b1ca29, 0x15ad864b6b08ff6dcca0b, 0x49d0a4a7395a91ca13, 0x4755ac8e42a150ae85bf6beca15, 0xca96c3e3801a2a, 0xa862423c0aaaca0b, 0x202d19eefd1ca2a,
0x12aaea875ba33a5cb1ca29, 0x12aaea875ba33dcb1ca29, 0xa82c23c0aaaca14, 0x1d6a4b1801a2b, 0x3f207ce31eb0dcca2c, 0x2a17ce31e5daaca2c, 0x4d6d20a8a3c0aaac1a7, 0x56d20a8a3c0aaac9f1,
0x153aad864138c7feaebeca19, 0x56d20b863c0aaac8e1, 0x56d20923c0aaac81d, 0x9ac8e4baa618fb2ebcac980, 0x152bcaf4ea18019f1, 0x5dd4dcf46357d303fdaacaebeca18, 0x169ac8e4bae118f7ebcac980, 0x1077c500c4ac9b9,
0x9ac8e4baa318f7ebcac8d7, 0xacefaf4e5180192b, 0x13953c318019d7, 0x1993b357697c71ef5e9f1, 0xeadd966dd74903ffa11ca18, 0x9a860923c0aaac8d7, 0x10ca975403fd5d1c92b, 0x11275591cece9946090bacc980,
0xa860923c0aaac81d, 0xaa9f9ba4897fd0bacc8d7, 0x292b741c7ffa592b, 0x98ca9275aa15980, 0xa85459d708c4bfeaebec9d1, 0x41b85433f37d37f398c1535ae9aec9d8, 0x20cebe153f9d38c4bfeaebec9d8, 0x11756ece6d5dddded65edc601caec9fc,
0x4000000027c551a8aa7265c1b82a18, 0xa9d56c2e7d708c4bfeaebec9d1, 0x15ad85cfa71897fd0bacc8d7, 0x2a1df4e312ff2a159d1, 0xa81923c0aaac8d7, 0x526ab97a4607d611c92b, 0xb96da316c1cb1c8ba, 0x2ae19549078619d1,
0x6caa0aaa4318019d8, 0x44edaae5765427b7204bacc9fc, 0x89d7550d5fba31e5bacc94a, 0x112b55cbd231eb0bacc8ba, 0x15716f69912e5dcc92b, 0x1f791f5216efd1c94a, 0xa9d7c2a7e776e99b1e5cb1c9fc, 0xa94a085233865d611ca08,
0xa8163c0aaac8ba, 0x800000000000000a90092b, 0x170802c0db94a, 0x5c2904aa3746759fc, 0x154a4036381a08, 0xe9475d82a09, 0x10ca4aee5b6fe87a11, 0x2f326e955da240a19,
0x10bc85325a240a19, 0xe94e1587a1b, 0x10b8d325a240a19, 0xafa861a7b81a1d, 0xe95467287a23, 0x42ee1974aa2a5ef1a29, 0xeb6569082840a2c, 0x42e62cc9d2f46f1a2c,
0x3a0382c0a2d, 0x85cc59921f46f1a29, 0x12a8a1940a2c, 0x85c69921def1a29, 0x10b8d3240af1a19, 0xadba8008ad3dba29, 0x3a041c2581a2e, 0x7dc92e95463146f1a2f,
0x3ee374aaef146f1a29, 0x645e955da38c0a2f, 0xb8d3240c6f1a19, 0x1d2a83940a29, 0x17512648140a30, 0x170c8412a8908c09fc, 0xb98d4840c6d29fc, 0x171a6481409fc,
0x173241a87a31, 0x542855587ad92da32, 0x400000000036dcc5bbbef6c61f793dba33, 0x36bb2b32194ba91a50a34, 0x2e62cc9d195740caba19, 0x5cc62ba4203c9dda35, 0x5cc3ba420c27daba36, 0x2e62cc9795744aba19,
0x5cc59920d744aba19, 0x4000000000000055408557f0674aa5a33, 0xbdb9b9321f70a4a6fcabba36, 0x2000000000d0b9be8aa6550bbdaa85645abba34, 0x2b22a843e170c942593abba36, 0x173d2d4caa1735b90a841abba34, 0x2e62cc992d746ba34, 0xb9875d2abdeb574a1bba36,
0x5cc59920d746ba19, 0xb4e161494a13ca34, 0xb98b3241ae81a19, 0x214ba5b3adf4a7a36, 0x5cc59920fce81a37, 0xa981993692e81a38, 0xb98b3243e81a19, 0x54dd4499377a1181a39,
0x2a6e34c9bbd3e81a39, 0x2a6e34c9b3fce81a39, 0x54dc69920fce81a37, 0x15969415791e74b23a39, 0x26aea241573e74b23a3a, 0x5dc69927ce81a37, 0x2a095f4ed8aa3a3a, 0x5c699327e81a39,
0x64dc4a9920ede81a3b, 0x326e254c936f525a38, 0xb99361d87a3b, 0x9541e6a3c, 0x4dc69926de81a38, 0xaba8a12252a3a3d, 0xb8d3243e81a37, 0xd9b8d32403fa38,
0x55295494759f81a39, 0x9b9857324f281a3e, 0x2ab26385742aa15fca7a39, 0xa5a7eb85a3f, 0x173d5ae8aa095de46ba40, 0x4000000000364dccbdd4abacaa7e55534ea41, 0x4000000000364dccbdd4ab9ea7e55534ea41, 0x64dc2994fb87742a1fb54cba42,
0xc9b98f321f7579d4fda0ba43, 0x9a549424942cba44, 0x2a94829a1bb934ea45, 0x193731cdd3ee12542555339ea46, 0x2ee1482755297bba47, 0x1937327dd213d4fcb262a43, 0xb98eba2ad96fe97bba46, 0x326e61dd213d4fcb262a40,
0xa490cb49281a41, 0x805ca9a42114d4ea43, 0x100baa07554aa1a40126ea46, 0x65450caa83c106a48, 0x5e018645ca805a49, 0x2a001d3398401d4a4a, 0x3a9686193ca99cc2114dd4a4b, 0x92005593398401d4a4c,
0x9b9bc9cccbca9a8cc21495cb42d5, 0xa81085297dc81a4d, 0x1d0ae590ccfca9b84c2114dd4a4a, 0x52929b96c6190005a4e, 0x4dcfc6b325ca52812d5, 0x4dcfcd325c92812d5, 0x9b98b325c92812d5, 0x9b98b324f2812d5,
0x159694c95537da0ba19, 0xc95a5d2ae9ee5fc6ba39, 0xb9aac01b3fa3e, 0x9b8d324f2812d5, 0x21555d14c9749dda0fa40, 0x2953b085c973b4a94a0cba42, 0xb8d324f2812d5, 0x17512648181a19,
0x85295f85a30, 0x171a6481812d5, 0xe82d4e7a19, 0x6dcd4f5778ab3a63dd5ea38, 0x5c4a99216f8582e, 0x2ba918cbeebb2a11a38, 0xb895324258582a, 0x2b225752096e4eaaa61082e,
0x3a0355ef53aaaca3d, 0xe895d482979bd5551aea40, 0x2b2254c90bee4fa182e, 0x65450caa803c16a42, 0x102001515466a450a47, 0xe932a0c27d52a81c50a4f, 0x2abb3ab2e590ca9d754aa334322cca4f, 0xdca85ab90ca9d5532a334322cca50,
0x2aabb2f72b90ca9d5654aa334320acca4f, 0xb8953242034da4f, 0x1712a648406182a, 0x1d28e28282e, 0x1759d933ae432aa0134322cca4f, 0xb89532438c6a50, 0x15d48fd5737aaa530a51, 0xb895324387a37,
0xaace9aa64be9f7a7a40, 0x1712a6480282a, 0x14ca56e76f75328d46e32bdcdfeb9ca40, 0x1d30c248a1283a4f, 0x2994adcedeea632a8dc657b94eb9ca40, 0x215956abd2b2546686a50, 0x16aa56e64d9c93b6ae557bf7b9ca40, 0xbc95ab90caaadf5e460420ecca50,
0x85592a54348140842c261, 0xb8593244846261, 0xb8d3244846261, 0x327d5914eeb677c94d, 0x2e05491576dd6c6a3a40, 0x2e118595492aacabaea50, 0x8a770834ab6792aeabaea50, 0xb8d324246a40]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x2aa170caa4807a50, 0x2ab2b3afbbdcab6f5d5551aea52, 0x3a0380a83a53, 0x55656759770fb956c3d5551aea52, 0x10beeeb8c3aef3aaca54, 0x5c699248c7ea52, 0x10ac84a390ad06a55, 0xb8d32491850f1,
0x5c200576dd4d6a70a52, 0x37a1918b6e71ecca56, 0xb8d3245850f1, 0xdb5412ce982a57, 0x2aa773597742a2ba5cec5a58, 0xe940d70c86a59, 0xb8d324b059f5, 0x171a648022d5,
0x2d0eaaada3d45c81d0a40, 0x15fb55bd55161555550f26aacaaca40, 0x944aa8e13d5655470c86a58, 0x13f554f3bd0aabdb9337a7249, 0x2ef27e9924864e7249, 0x1f0677a1550eb7ce3c2be, 0x2a96abd52a3b43c0aca40, 0xa82542064aaa6954a801504a58,
0x40587255532aaa5400ae867e8, 0x406240001c0aca5a, 0x2f27e9924864e7249, 0x1f327e57cf7e3ca5b, 0x13fd29766c33bd3ea5c, 0x19353f406bb7a957a5d, 0x5e459924864e7249, 0x85aa0ab9c36ea5a5c,
0x2309291e084204086a5d, 0x2f768a655554ad764074aeea5e, 0x9964df327e542b32377aea5e, 0xb8000a6416d90a5f, 0x17a520001e9d01a2, 0xb9fa1017421a60, 0x2f26f992264e7a5d, 0x2ba649d6d637d76a5c,
0x2a049554368004a5e, 0x360a5436fa92353529d0a5f, 0x9203b4e14805a61, 0x20a542a605f4c90e6fae37d0a62, 0x40b6fac9a43a686a63, 0x414ae55beaaa690e9a194ecca63, 0x431aca85207040a68416a64, 0x20956542904aaf040a548412ca64,
0x42cabfc14bdabbee90e952194ecca65, 0x25b829582ab2f2a690e952194ecca65, 0x40829582ab2f2a690e952194ecca65, 0x5e459921ce42e7a62, 0x100070954654a450a65, 0x82949ad8e7d54255195294ecc1a2, 0x8292bc83eaaa648fd294ecca63, 0x11d5aa7554ccecaca8d085d0a64,
0xca42ea6e64ebed64e17a66, 0x1704925732417982827, 0x1079233732417982827, 0x10a949481ca000a67, 0x83a996521d73d69fde4ecc9d0a64, 0x5e41c9922642e7a63, 0x5e459922642e7a5c, 0x15001ec9d41a63,
0x36d5056a90000a64, 0x3ef2a59d9fab865cefa6e5eaac858, 0x2f206cfd62964e1e858, 0x2f206cfd62964e7858, 0x5e40d9922964e7858, 0x7c94a40294da62, 0x2aa755f91c8ea96bbd41a66, 0xc9e766497f235f3d9f5,
0x33e35456bf8541a66, 0x1553aa9e77a150bf2eaaaad1a68, 0x2026564fd9005a69, 0x416ab55725c8674722a810ea6a, 0x5e40d992264e782f, 0xa8d50a412176858, 0x74692786e7419f5, 0xca9a8c159682aaf659d55b4ca51,
0x654d41acb5b2aef9d55b52ca68, 0x5e45992264e7249, 0x17b3ae4d7e7550523682f, 0x2af6064d7e7550523682f, 0x2265574aad5505236a51, 0x55755ec0c9927550523682f, 0x5c5c992264e782f, 0x1297e64fcaad85d27a51,
0x148614805a5b, 0x129410a4eeaa6eaadecca5c, 0x3ee5ad992264e7a51, 0x3e0cecc91333e362be, 0xb81992264e714e, 0x10a401add2be, 0x2af66e992247a782f, 0x55c0cc93abc3e792e,
0x150a155619d819de, 0x2af66e99225e782f, 0x2f66e99225e782f, 0x5de4599225e7249, 0x5c3e99225e7249, 0xab8199225e714e, 0xb8199225e714e, 0xa9d855324486249,
0x1952aa854e5c2b70cbb80782f, 0x800a9cb855a197757953553a282f, 0x2a6aa6dae955c1bb4082f, 0xa985b532448682f, 0x175000e59792e, 0xb8f5324486249, 0x170332448614e, 0x2fb03fcdf64a382f,
0xaa842b25748642a40a2f, 0x103425aa8475484a51, 0x5400a2a81c50a57, 0x52aa109d421586754769450a5d, 0x2e06648140a2f, 0x101a98ab531b84549450a5d, 0x5c55a9a8a347da68, 0x2a28424e181a6a,
0x200000000000034d08f70df94aa573c, 0x20000000000b7b516e4b9fa5de4a4b73d, 0x40010e00000000f00b942b5319c168473e, 0x40010e0000000007b8ab5319c168473d, 0xb8ab53509468473e, 0x1002ac99cc21a5d481f, 0x9a001524066ea4c, 0x1780aaac15006a5d,
0xfc921550005a6b, 0xb8ab535143584a4b, 0xb8ab5351468473e, 0x2e35b55a992e4f8a281f, 0x5c50da992e4f8473d, 0x2e35f5a992e4f8a281f, 0x16b40c4b81a43, 0x56fcec33b2a5571e7d67a39,
0x567e0af781a46, 0x5c635a9927f8a281f, 0x7d757292849281a39, 0x2a72d2ba992e4f84a4a, 0x5c55a9927f8a273e, 0x124210a41f9b8181f, 0xb8ab532468473d, 0x15b5cc825573e54dca773e,
0x9290a749281a4a, 0x43484aba4942cba4b, 0x109d24805a68, 0x1d5164805a6c, 0xb8f532468473e, 0x175f2a429d4c95674260a4b, 0x55de0d977febdd3aaca6d, 0x554054d455a92a3aaac9f7,
0x55a0aabba4a08aba1a6e, 0xa98ab5325c07973, 0xb8cd5325c079f7, 0xb8f5325c07973, 0x33aaa0e96dca16f3aac941, 0x2a59d04905654e7553aac9f7, 0xaad8d532aee553d84e7f71ca4b, 0x1531ea64802941,
0x171ea6480282a, 0x10007497d525009e5, 0x2aeaf3a9ddd55515add769f7, 0x55d5e45ddd55515add769f7, 0x96401eb7ca4b, 0x15757915df42aa2b5ba19f7, 0x2aaea78c6aa284955991ca6d, 0x115a5d59b0feb352ca6e,
0x2a2a54bab361c9352ca6f, 0x2aaf37a9d77d555b02edd352ca52, 0x555d7c577d0aadadaa9d5ca52, 0x5ad2e862567a6f, 0x17f0692807a70, 0x55d7db2efa155b5b5ba1a52, 0x4000000000003d5540fb992e164a7a36, 0x556cf165767566741551cca71,
0x15550aaadd250c9eddd451cca72, 0xaabad8a9d555d9d50ea82a309df, 0x55e543992f213d0e1832, 0x157181327c26061832, 0x336ea2a4a14b4551cc973, 0x32ad0414eeb75232a71, 0x655a78d4a6bebef2a9551acca72, 0x406aa89550f20004a73,
0x412aa1065553275548024152a74, 0x157954e8cc9d1982afb42bc, 0x157181325e60612bc, 0x555d6c54eaaaea43aa6f51ae714, 0x1505aa08027c827, 0x32a0e852957c6d53cc832, 0x2aad53aaa955472a805973, 0x157181325e0a12bc,
0x100000000000004b9922cd67714, 0x2e3026480612bc, 0x2a02ad53db9df, 0x5e4700d8fa0cf9f7, 0x157033247862a36, 0x2ae30264802a52, 0x16a9467480984a54, 0x2e30264802a72,
0x22c84009f81a74, 0x1147597a75, 0x170332468473e, 0x2a68a9bf4854c61f505bb, 0xaabaf774d46be1b997b71aefec2bc, 0x170332540d22bc, 0x2e0664a8002bc, 0x2e066480214e,
0x250c92a8052bc, 0xf85325c2852e0, 0x268412abbdebe4a75bb, 0x103325c2850f1, 0x1790f2a800d2e0, 0x103325c070f1, 0x20664808273e, 0x956c1a8582a,
0x3a0664802832, 0x206648020f1, 0x47992a2c4f94d, 0xb893254360839a5, 0x5c4992a2d279fb, 0x235842f655b7f79d81a29, 0xb8932552183a2f, 0xb8932545839a5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x1325460c839fb, 0x9927d2807a2f, 0x23cc957f7986a29, 0x8f325458394d, 0x2e0c2552acb6546b9a5, 0x46992576c839a5, 0x43992a95c83a36, 0x8732541c83a36,
0x4001e8642752875a2a3b, 0xb452ca83d0000a6d, 0x1007494003d5250531, 0x8d9494003d5250531, 0x405630a40f20a4a52cd6412a6e, 0x42dd042928b5d5bd485e1086a72, 0x132541c839fb, 0x1325458394d,
0x13400a19287204a36, 0x8001eab60642cea6e, 0x800084d7e59719a2a72, 0x2000000d48035481a76, 0x1b3254209a2a6e, 0x13254209a2a6e, 0xd80070b5ea3412a72, 0x2005cfeab64ea2a412a72,
0x224f5aa1b1362a72, 0x4f5aa1b1362a72, 0xa5e13542081a77, 0x175bb6eae954224af0a78, 0x361992be28323a79, 0x1304016a0ba7a, 0x15bb4aeae9542aa04af0a78, 0x263e86dca55f72e81a7b,
0x4bbabaaee550cdb974af0a78, 0x9eb5420762a72, 0x1294212264a3a7c, 0x156ade53abaaee52afb9764a3a7d, 0x156833ba1d57731a866dcbb253dba7e, 0x2ad04ba1d57731a866dcbb253dba7b, 0x9eb5421a2a7b, 0x156ade455d5772957dcbb21597a7d,
0x9873254203a284e, 0x12992a1958323857, 0x987325421a284e, 0x207094001ca1284567, 0x86f4e90f553ea98c37b210a84567, 0x2024a840b50002857, 0x89325421a2567, 0xb8475775286fd4bf92d84e,
0x24992ab49239fb, 0x1325421a2567, 0x49325403d84e, 0x1325403d567, 0x264a80084e, 0x13297a55774a8e5c3e94d, 0x1534816d965a955e9fb, 0x12cc97a8e46e94d,
0x5426f0190c8155bba29, 0x2599218e46e94d, 0x4932461029ea29, 0x4000000e67274abaae352c81a6e, 0x99218e46e94d, 0x116daa0ba6e, 0x13243182e844, 0x7ec1e948194d,
0x99216c5ea29, 0x139923b482ea72, 0x9923b482ea72, 0x1073246182ea78, 0x654d3246182ea79, 0x54d3246182ea79, 0x4d3246182ea79, 0x10754b40000d46a7b,
0x100750a007202546a7d, 0x1550a007202546a7d, 0x13246182e84f, 0x89324282ea3e, 0x4c62cce85a72, 0x4b324282ea78, 0x1324282e844, 0x8d4d3e02b4aa584f,
0x46e3974aba0743ea78, 0x8e532404ea78, 0x5b3e12d681a79, 0x83921121e40355250a7e, 0x367a890f2b15424d64250a7f, 0x202a48400004d461d8, 0x4c21f5680e4a10da805a80, 0x9fe532404ea81,
0x11a532404ea82, 0x2532404ea83, 0x128930a404e85f, 0x1086d687918c36a138d5dcd6422a84, 0x94dd32404e1cc, 0x128932404e1cc, 0x8932404e2cf, 0x132404e85d,
0xce8f92d85f, 0xa81edff4fad92aba3e, 0x2094212a95edcb66eab84c, 0x2eb074aaee344ab84c, 0x15826480284c, 0x179d02bda80, 0x2926dcabab3ac81a83, 0x8b327404a84,
0x77d23387a85, 0x8b3241486a86, 0x152b75765a07e7a87, 0x8b324486a77, 0x11664802a86, 0x19d35dc2a19185f52a0ba87, 0x42ee95492e81a88, 0x8ee64802a87,
0xce9aee5b79185f52a0ba89, 0x11c987d280aa0ba8a, 0x26993e307ba89, 0x675cfa14ead8db5dba8b, 0xa4532430854ba8c, 0x4532430854ba8d, 0x26fb25d5d2a81c330a8e, 0x4d324306b9a5,
0x107552c940000e44a8b, 0x5554b2504a005ea655410a8d, 0x4d32407ba83, 0x132406c862, 0xad87a8c67b7b215d0aba87, 0x13274a0283a, 0x8d3241f1c083e, 0x11a64821409fc,
0x11bdac214ea4cfa3b6ab82f, 0x2648214082f, 0x17319c0b5a3a, 0x11e648202a3a, 0x12803d0f67556286a87, 0x13241684a8d, 0x1b0c2140034d6450a8e, 0x407a040000f4501c3,
0x23d0ba0000f4501a4, 0x2182506aab274824d6421501a4, 0x26482021c6, 0x4a000e95562861ce, 0x116ee16648021e3, 0x8e6cfd280aa0b82f, 0x8005324155221ce, 0x4fc6fd241aa5384d,
0x85a149641aacadea42f086cd64250567, 0x1324155221a4, 0x132415461a4, 0x13242c51ce, 0x2648021a4, 0x203552f8011e3, 0x12675492b2d2, 0x86f4f982531,
0x36f385212949597567, 0x233048c6b56b, 0x5278c6b822, 0x107b991aad2eb84d, 0x52a050ef2e5b2cb850, 0x540b278cce0ab854, 0xea8b278c6b850, 0x13048c6b56b,
0x9ace2c6b850, 0xc840846b854, 0xfbf6e64040eb859, 0x1358046b860, 0x37be0a0aaa4ce12b9a5, 0x4e724a638dcd432b9a5, 0x9404b4610, 0x10a743493a31,
0x4e7dd09dcc832ba63ecb9a5, 0x2495c2b81a3a, 0x27dd5d3b926574c1cb9a5, 0x80000000000000001bbaba7720574c1cb9a5, 0x80000000000000001a13708142cb9a5, 0xf9bd82c6b9a5, 0xb64041dba3b, 0x7675b2055dc0a9ea87,
0x9837c2cba88, 0x9bd82c6b9a5, 0xa40476a89, 0x96b2b2e302aefee0fa8c, 0x1370146ba8c, 0x980af26aaba8f, 0x4f3182465ba90, 0x13182465ba90,
0x13181541dba91, 0x1318241dba91, 0x82b48c0852a0ba92, 0x1318246ba91, 0x7e424a805a93, 0x1d280e4a94, 0xe8e0c807a95, 0x9837c6ba96,
0x1302c6ba97, 0x23942fe1dd5dc4aba98, 0x52eef2e355dd250ba98, 0xc8334a687a99, 0x29777971aaee94eba98, 0x5ddfc05da3ba9a, 0xeec820b84a9b, 0x15977370f6ef7e5a9c,
0x2eef2e355dc0eba98, 0x2eef2e355dc6ba9d, 0x2000004a4eba5085aad996ba9e, 0x80000008d577642bb32b2ba9954ba9f, 0x114e082087aa0, 0x100000041ca6412cae81aa0, 0x4000000000000005c8005592daa1, 0x80000000000d000000dd27559d90aec95459d0ba9e,
0x2eef2e35746ba9d, 0x776415b87a9e, 0x2eef2e92746ba9c, 0x80000b3cad4d4c9742aa3a9f, 0x5dde5c0746ba9c, 0x1777f3972b7e2ba9f, 0x75dd54e5b84aa0, 0x2eefe72f46baa0,
0x5c5940d2bdbaa2, 0x5ddfc0746ba9c, 0x2ea0805d6abaa2, 0x1714924a1d552abaa3, 0x20000000000000000610f3ae0fadaa4, 0x360805dd2baa5, 0x975fc0746baa4, 0x75fc0746baa5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0x16e866cf2ba762aabaa6, 0x16fbaecaae8d5a000aa7, 0x1003f574f9684aa8, 0x195936555675248c3baa6, 0x193ca94075c3baa9, 0x1000000000000000033b2a7e075ce0baaa, 0x800000000000000000000003060b3ae0fad7cd, 0x17ca94075c3b7cd,
0xca94075c3b7ce, 0x16ca9407426b7cf, 0x235eaab49281aa3, 0x17ca9407740b7cd, 0x45ca9407426ba3e, 0x7cea01e957aa9, 0x1002e8ebb2af905a92aaa, 0xca9407426b7cd,
0x8eb590ab2057cf, 0x2002d2d56643b42aaa6aab, 0x1002556643b4aaa6aab, 0x11d556675f2a77f35557faac, 0x1593c86a132fca96742adaad, 0x2193c8d554265799bf9d92aaeaadaae, 0x7d601e957aaf, 0x44ca940746bab0,
0xca940746bab1, 0x6cb253b8563cbab2, 0x6cb253b84a4acbab3, 0x20cbf4efb4cbab4, 0x290f5564a49424abab5, 0x44a8412b4256dab6, 0x10f42b6ea73af33b324ab83a, 0xa43d2dbfca9f42152aba3e,
0x2265a494192bab7, 0x76c61d96ab64b263552abab8, 0x42f42e800173a6ab9, 0x42ea81d503c20042bb, 0x3a71d541f5b6a7363c8333a5522bb, 0x2001d184b2af264a92aba, 0x800b0b40732d2abb, 0x89d3b92cfb262bcb2bb,
0x17dd92cfb26cb2bb, 0x2fbb259f42cb2bb, 0x64a55d928d40067ce, 0xd9e12a968183a, 0x54061005a3e, 0xd9e9082a15a0ba8f, 0x268002ab2, 0x80860ab3,
0x5429e4e7616de0bab4, 0x4164e16f6abab8, 0x2340000016496adec1782abc, 0x46aa0eb575babd, 0x1056a0babe, 0x4164e16f75babd, 0xa853c9cc25e0bab4, 0x46aa0ef5bbabf,
0x82c9c2de0bab4, 0x131c96554e35d0b26f7cac0, 0x1b5905900da982ac1, 0x643fc9c064de3ac2, 0x1b590671d2a0982ac3, 0x400000001a0000006ece7c04aae5d23ac4, 0xc82c9cc1cde3ac2, 0xbc00000000000000000c82ac4,
0x3e392aac9216b4d5e394f, 0xc82c9cc25e394f, 0x3e39f75513224d5e3ac2, 0x2000000003fc72590ab22d5e3ac2, 0x13f9e4ea2826e557ca0b, 0x320b271db2f5eac0, 0xa555b3e3d6ac8d5e4c0acac5, 0x5ce7eec320eca54eae6f5acac5,
0x64164e072f5e908, 0x46392c9e4ea04eb5739cac0, 0xc82c9c0e5e3ab8, 0xc82c9c2de3ac0, 0x100000000000000f69dcaea95437287ac3, 0x100000000000000d758d754aad537287ac5, 0x1d39075eeded144bbac6, 0x1d39075eeded144eac6,
0x190a9543145dac7, 0xcb83509543144eac8, 0x20ebddbda282ac8, 0xaa9d815094d2830e8e6, 0x200000000000000676b51a84aad537281e8e6, 0x200000000000000e6e52c8520a9acdea2b8e6, 0x32fb95d52a862828e6, 0x4b27b4a94d283cac3,
0xebddbda282ac8, 0x80d5154e4805ac9, 0x85950b2a00e4000aca, 0x2b2a14eca81eb2a1015210acb, 0x10648401c29002acc, 0x202a28402c5002acd, 0x104a8aba125a282ace, 0x1d955068552e975995acf,
0x24bbfcd577ad9d9da95450c7bad0, 0x105ea1d455b3b3b52a8a182ad0, 0x495f1bea14fbaab9d754d40000ad1, 0x20e351574248082352, 0xc9f69f1aa9c357bbad1, 0x20951574248082352, 0x1d0a52485ace, 0x542825570ebe4a7ad0,
0x2a96aeea955c0c3ead2, 0x12c82952a800dad3, 0x105dbf42480850ad4, 0x207f93de9da9541c39bbad5, 0x153f93ed20aac8c369ead6, 0x6d41fc8056501fad7, 0x1b535fe402bf04fad7, 0x2a05800d4c04fabc369e245,
0x21bc0543c82b0954092f246, 0x14bda54a4b8f2fad8, 0x26050964e12a805ad9, 0x2e2b5aa57504f2a84a602ada, 0x926017a14805adb, 0x2a05bc53baa95526a4de9da95450c3fadc, 0x36fb4a947146cac3, 0x15157424802245,
0x40ea39d9d9f955de182246, 0x86fff30819192a3dcc39e352, 0x4194e854124807ad5, 0x86e9d0aac55a8aa595c49ead5, 0x2ea2b555eed36ead7, 0x86fff1ea832350cea96596eccac352, 0x15274248082246, 0x2000000000035ba4df9ba67429e352,
0x1527424802245, 0x100000726307754aae2e43e246, 0x24ebd922c5ae246, 0x2a35429b1aa9e56b23051e, 0x400000000000007a9772baa96aaa8e56ab051e, 0x3a1774949c757c92a, 0x80000000000000f52ee57552d555186ab051e, 0x80871ab9477ead5,
0x554a7b95d54b554fab5ae51e, 0x2a35452527a75aead8, 0x24f8200ad9, 0x49d7b2402ae246, 0x2000000000000001e02020b51e, 0x12ef42002610ad8, 0x32b5a806f1acada, 0x2a298cf52a7d52a965552636adae249,
0x49d092a7503aeada, 0x49d092ab03aeada, 0xc83a125400aac96c, 0x8008aa7d4a805adc, 0x4136adbdd550a96010add, 0x3add092a01faeade, 0x49d092a01faeade, 0x5642bf73ab24a5435950c835210acb,
0x1590afd9564aff7ea30ae86421a55990869, 0x83641d092a0a6aeadf, 0x806191eeccca9ca00ae0, 0xca8642550072a1900285b, 0xc83a125400ae869, 0x564bf72b2b252a5435950c83521096c, 0x93a125400ae869, 0x546a83e49096c,
0x215077554117a4ae96c, 0x2a3542a0eb72f0acb, 0x193f50775542aee07ae96c, 0x2a38cf5b7babb2ba12c2ae249, 0x93a12402ae246, 0x4a551b67d90d249, 0x1f73baca84aba0195550d7f8, 0x1274248050246,
0x2d249f59a1597869, 0x80000000000000000000601d4a801c96c, 0x24ebd920ab7cacb, 0x1001ea5407acad4, 0x4aa901010bf2e30bd92ab015acada, 0x9e8fa50003add, 0x64ab7e002a6f3aaa1b742006ade, 0x10804b4e14805adf,
0x1d6e875af017c91b, 0x24e875a02f7c91b, 0x24e875a0f7c91b, 0xc92155001ca0ac8, 0x449faececfd42ae0f4bcada, 0x47b0069efc8410003ae0, 0x9aa001d35aa8410003ae1, 0x943d0ba0034cae2,
0x2d7500ff3f0acca9555ca1241046cae3, 0x431806dec9f7675553a0121cae4, 0xd800512ef63d5d24106c134, 0x32a59d5d24106c134, 0x24eae9208f7c134, 0x24eae920f7c134, 0x4040564a1c955612a8052ac, 0x20202b254adabcba9d4255b1abc5afade,
0x49d0920f7c134, 0x9277a1480591b, 0x832003ef9eac6, 0x83502016ba4acb, 0x2350a00ea6e150, 0x10000000000ded3ea9545e82151, 0x828155f70bba9d9f955c03cbada, 0x1554d8cf4b37baa556aa9d26eade,
0x2a35552ae55552aa8004ae3, 0x75ba12407b151, 0x57c68b12baa193ec759f7c3264, 0x202f5ba1243c3264, 0x75ba1243c3264, 0x5402c4d89d373deea9540616acac3, 0xeb74248021a0, 0x93a1241e3151,
0x2aa1507754aa0fa15f264, 0x100000000000000000000b2d53986ae0d6acac3, 0x32ed1e853a3ba491ad1, 0x1700d4b6d290000348, 0x403d46a81faa006ada, 0x40806aa854ab694824a0226f, 0x80681559952ad8652a1d125486253, 0x800000000060095472e82206,
0x1907424802253, 0x42c4deea9540fa426f, 0x1792fd95409e5950c848c912c0, 0x2b2a4eca81eb2a0062bd, 0x9640bff900348, 0x152a9fe155e7d951e70d, 0x127424802206, 0xae81085538ea64245]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0xeaa52767e5173a731de246, 0x109ececfcaa3c53be264, 0x4290a51372b72a6426f, 0x2a052fbbc32b7e470c, 0x1595bf52e84a0675936eac3, 0x15dbf52e84a0675936eac3, 0x271812f8aaef2b7e4acf, 0xaa41ee02a97ad1,
0xedb9ececfcaa3c56ead3, 0x1d09ececfcaa3c56eada, 0xa9dd8eececfca52ac331deade, 0xbb5e96805adf, 0x4ec7b3b3b52a8f3fffeae4, 0xaacd8eececfca0c27d36eae5, 0x747b3b3b52a8f3fffeae5, 0xda478210a52044ceae6,
0x542abd0922452ceae7, 0x80ea93eaa8540fa4ae8, 0xa8674290aa8ba9d2cea81, 0x542fd0922452cea81, 0x964176186ad3, 0x54fd0922452cea81, 0x83d09320452ceae6, 0x83d0922452cea81,
0x5f65503d654322664a6eada, 0x83d0922456e264, 0x4a5bd092042ab55771a81, 0x55f77a127e57dc67955d1a81, 0xa83d09224a6ea81, 0x54fd09224a6eada, 0x8000000000000000fd0ba2bade, 0x2eb26bbd0d83c4acae4,
0xda478210a524c86ae5, 0x40399993eccca805a49, 0x10eea432b27856928da02ae6, 0xa9473a1240c80eae7, 0xa957a1240c80e9af, 0x150640124bcae7, 0x10b4003eaacae9, 0x10a4017e3caea,
0xeaa54ba01427aeb, 0x554056f557aec, 0x100d5a7d550a805aed, 0x8de14801c554aee, 0xa9fa1240c80e972, 0x9471432f9af, 0x54fd092241feaef, 0xa9fa124480acae4,
0xa9fa124480e972, 0x1507a124480bba81, 0x107a124480bbada, 0x8000000007b9f4a4a9541c6cae4, 0x210214a800b52aef, 0x84d5d5280003af0, 0x9dba124480e6d6, 0x3a1774086c235d54bc8e6,
0x107a124480e264, 0x3f6354aaeba5856d6, 0xdbc32a805972, 0x1d3b17754aae2da76d6, 0x1d590574255773bda7352, 0x2a3542e1865a1494aa5a49, 0x1501aa0b0ea81, 0x15004ea9547684ada,
0x10a42903c290022e1, 0x1b247819084a53d8d5cae71ba8d, 0x6d2a7655680c255002ae6, 0x84eb2b2125c01e1cc, 0x53fba125c01e1cc, 0xa57a125c01e1cc, 0x261942d0693faa0c84a49, 0x1f0b47c9d455bd50646ea49,
0xa57a12404e1cc, 0x3aa4af86ae115c17e1e6, 0x1db08d74fcaae2c7e9fb, 0x4d0aa54aae11d5a75bb, 0x4000b00000000000913a4da9f546e97ea49, 0x107a12404e1e6, 0x108b7a14805264, 0x800000122865bb,
0x3e3de9da956c082e9fb, 0x77553a7b85a8d, 0x200005a803dea5ae6, 0x3e3de9da954582e9fb, 0x3a12404e1e6, 0x1dd52a8080d9fb, 0x44aea95469830daf1, 0x7424802af2,
0x1000000004000001940ea3d55d5af3, 0x1b5bb52a800d7f8, 0x8d754aae1cec90d869, 0x400000000003fb43d2dc855239fb, 0x127d5754aae1cec4daf1, 0x8ff212ab742a7e1d4daf4, 0x7d5754aae1cec4d869, 0x11fe425519672e1d4daf1,
0x15ac9554cb3e619f099c094daf4, 0x2772413981d249, 0x11e833b6280f31daf4, 0x12d86aad59f53bccf84d66c05931daf4, 0x277243981d249, 0x75a7724481d869, 0x927724481d1a2, 0x27724481d1a2,
0x152a8080d206, 0x128be92807869, 0x16800a5550ea02a35, 0x80795543a92d4ca65, 0x3a000eca807af5, 0x4aaab2aa1a8642d0ccaf6, 0xa5574d50986af7, 0x5caabaaa3ec30ccaf6,
0x6c001a9470c86af7, 0x1094503f2aaacaab54f26aaccc98b, 0x2d24105d6d8, 0x940125281c2c98b, 0xa82e0b7d42abaaa09fc6daf8, 0x2035500aa2e4d0ccaf9, 0x80b6f955565543c842cafa, 0x2d2405d80a,
0x9542a3b4772acaf8, 0xa95437b82af9, 0x16f955755430372acafa, 0x136f9557554055acafb, 0x1936b57e0f7cafc, 0x136b57e0f7c134, 0x2a1667542aaed0372acafb, 0x8094a9775512a1cafc,
0x54172cab7e4ed42aa2b5a3c973, 0x12a85409b0acafd, 0x45cab7e4fc2aae0f72ac973, 0x8210ba97217f56a9baa572afb, 0x4000000a484afe, 0x2000000014a00000f4aac00aff, 0x169dd7e0f74c973, 0x100000003aa855ee302afb,
0x4048000059557555ee03afb, 0x273caabaaa29459771cb00, 0x4e265402cafb01, 0x201d4b2aa943c0eb01, 0xab7caabaaa28ecb2acb02, 0x16b57e0f74c973, 0x40054a749543c0eafa, 0x156f95575540d1acb00,
0x2d552842936cb59553b02, 0x2aa5552ea8521cb59553b02, 0xab7d57542aa1e791aca61, 0x93f207555b02, 0x4000000000000000e7ea56a4a7b0150beca13, 0x16b57e0f7c134, 0x40000001684973, 0x45684a78f45ea13,
0x33a1bf50a854095aca61, 0x20092a8554352940acb03, 0xceafd5ed42aa1cf5acb04, 0x19d5fabda8554055aca61, 0x1d5fabda8554055aca61, 0x3af77e550a8020bcb04, 0x55efca5001b05, 0x29ff49407ea1cb06,
0x1d0df9557554055acb07, 0x1d5f95575540255acaf8, 0x1d5fdda8554055aca61, 0x150b52d83af8, 0xb57e0f7c134, 0x2000000cb229bd2a53a61, 0x7d7e95007b07, 0x15fabda8554069acb08,
0x15fdda8554069acb03, 0x4000007ca810542aed4819eb04, 0x25000007964530ea53b08, 0x5601a59d55054f6d0adacb09, 0x100e540c98d57555c28119acb0a, 0x83d4b2a85546809acb0b, 0x16f9557555c039acafb, 0x2a3557542aa2e560bcafc,
0x428425576a6c49eb00, 0x2ae36caaea8555c2819acafc, 0x139d2ca5001b04, 0x16afc06c134, 0xfdf8555c3809bbafb, 0x40075643a807afc, 0x20d6caabaaae1c95eb03, 0x100007aa8104aaed538320bb09,
0x2abaa0c954aae1c95bbb0a, 0x7764149549287b0b, 0x152afcaabaaae1c95bbb03, 0x4000001d404cfa2bb09, 0x2142c2903b0a, 0x27fdf8555c381bbb03, 0x17afefca10a41953adbb0b, 0x8ec6795774081b0c,
0x84016355dbb0d, 0xb9c60f98d74fd25d95adbb0e, 0xfdf8555c381bbafb, 0x1014a69554a38f5eb03, 0xc94e2b85b0b, 0x52698d542ba91429eb0e, 0x203492aa85430729eb0f, 0x6c2b25590b559aaad8557edc6b54dbfb1b0,
0xdb4ab216ab3555b0aafdbaa42a90cbb1b0, 0x5542b605c7bbb10, 0x876afce9281b11, 0x255517ab7bbb12, 0x94b2bb2c85b13, 0x5a3719d3ba4984a54, 0x5abf31aaeaaeacd9e4c729eb14, 0x5a39f2aaeaaeaaaf8c2d0deb15,
0x5abf31aaeaaee992e7b9eb14, 0x876afcf03624, 0x16afcf0384b, 0x113e95007b11, 0xa56d5f8021b0, 0x56d5f802b14, 0x2d5f80284b, 0xceaa8541f85afb,
0x16fceaa854243eb15, 0x1bd5f025235feaacb16, 0x56d6fad4b700842, 0x15b7e4ed542b6b0c81ac86d, 0x4d4c9da957d67fd3eaac963, 0x15b7e4ed542b65c81ac86d, 0x56d6fad4b03624, 0x67640a8c6d5abb842]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x33aaa1f1a8cab7bb86d, 0x15973aaa15b26744e985, 0x973aa18d57ecaab2aa19e5, 0x211611c21aca, 0x973aaaf38ecc6191ae9e5, 0xe8b7080ba195b17, 0x54d5b7e75542b6484ae9e5, 0xadadf5a800624,
0x127fe75542ba06e40ac84e, 0xa9546ab8286d, 0x2b6fc9daa8574081ac84e, 0x15b7e4ed56dd74c080ac876, 0xeaa945bb8292f, 0x12a94a535219e5, 0x15b7e4ed56dd7401ac84e, 0x125b3aaa10a85d32b7bb876,
0x1253ba4ee894cfa63, 0x15b7e75542baa780bb876, 0x152a80a982a66, 0x29281464b18, 0xadadf5802624, 0x43a4ceaa85430c3abb842, 0x43a4ceaa85430c5bb84e, 0x211fcaa50ea954b254cb873,
0x2d5cbceaa843a95f7adf9bb873, 0x4fc70b275aa15a82, 0x21e4beb79548c34cb85a, 0x43b7d6d481cb84e, 0x5a39f9d550aeeda8d59bb873, 0x43b7d63b05cb13e, 0x43b7d6d05cb13e, 0x800000000d5dd2675542ae770e1abb1f0,
0x9c61121e402cd5250352, 0xa92ba140034d64501a5, 0x876fac3a01b1a5, 0xb4d3f3aaa157f551c4abb18f, 0x17a43beb194fa6db1f0, 0x17a5bebf52c4db18f, 0x876fada01b13e, 0x876fada0413e,
0x3a4cea954505ac18f, 0x43a4cea95450c4e1a5, 0x363784abaf7811f0, 0x400aabaa551dbaa6e352, 0x4002c9f0bb24e5ae, 0x2d5fceaa85452c0e1f0, 0x10edf58026d6, 0x800384aa715254e842,
0x130016a48e450084e, 0x20000000000000000016b21d3b282e30c921480e285a, 0x5ab692f164a385c, 0x5ab692f34a385c, 0x2af9b0a81b971c9c255708b2ef4e7ad, 0x40000000000000000032ec2b2f75939791b8754aae1d4c35bb79c, 0x1500ab72eb69235da6279b, 0x131c0a9255754aa73740e79c,
0x1012b72eb69235dce6279b, 0x4000d425538bef4e79c, 0x2b72eb69235dce62151, 0x546eb69235dce62151, 0xac084ab61ccf579b, 0xb56d25e0262151, 0x4aeb1caa0dd9579b, 0x20280002d64ad6b4530caa5379c,
0xb56d25e023151, 0x20000b51b8e7d5755228953f579c, 0x75be904ea157ae, 0x557fc2179d54257f5992b7af, 0x7ed47270bdcfe4257f5992b7af, 0x8521480f4a4206838, 0x10154b4002d20024f, 0x4fd4b4002e42485a,
0x42ea81d50003c24655, 0x460d52d50b4074a4206534, 0x8654b25557385857752191554242ce, 0x2034ad9bba190b8ea56e2ce, 0xaa56d25e032ce, 0xb56d25e03151, 0x4c28b50d57e37e2cf, 0xa84ab6955852e2,
0x15154355a83534, 0x749550954a482e7179b, 0xdd9aa19179c, 0x15dd255754c6aed016e79b, 0x4ff053a965caa1917af, 0x16afd5754c6aed016e2cf, 0x234b2b9fdf94aa5838, 0x5abf93f31abbc8fe743bb845,
0x8757ea52ae9d4ae6b9d9185c, 0x16afe4fcc6aed504e2cf, 0x800000e1486e300845, 0x16ada48022cf, 0x21bf05451fbacc353ae85c, 0x2b6faaea9543703e873, 0x2b6faaea954306e873, 0x5a1b453585a4e,
0x9cb50805aeea54, 0x2df55d6ea4fcd7ea79, 0x236fa8d515c37ea7d, 0x149b7e754aba93183ea7e, 0x236fa854a5295c37ea7f, 0x15b7d5754abab04ea79, 0x2b6faaea954704ea79, 0x2bf6aa9da9545551810e963,
0x15fb554ed4ab6b5380e963, 0x12a94a5345a7e, 0x191b7d5754a14d8437ea7d, 0x15b7d5754a14d8437ea7d, 0x2b6faa9da954780e963, 0xb7d42a515747e17ea7f, 0x20005800000000002adbea152dad6546f7ea7f, 0x269685d967bea15a8e,
0x15dbb5284937bea15ad2, 0x44b532f480140acad5, 0x153b7d5752bb7ff33a37ead2, 0x2b6faaea576fcefe37ea8e, 0x21da48022ac, 0x1692f39c52cf, 0x400000000000005552995255dd7f3b21534e6d6, 0x1692f3456d6,
0x8000016e11255770a6564a4b873, 0x6419285c726cb8417ad, 0x1692f7b817ad, 0x1692f784842, 0x2d25e0384e, 0x21991faaea95430cc4ea33, 0x2d24783a33, 0x4000007095437485a45,
0x210d9d42a5493a9f0ea52, 0x10ead9d42a5577906743bb873, 0x10ead9d5754aaed05c3e873, 0x5a4802873, 0x94715a4a52, 0x1d6ac25801a79, 0x2d49eacd2a006a7e, 0x136eda7f7e5d2a9b949532ea7f,
0x4db1cd2b6556a9b94a553ea7f, 0x8000001bfc9561acfd98aea534ea8e, 0x1751956af59498b6534ea8e, 0x2d498e695b4805abd, 0xc94723805ac5, 0x364b6caa18b67ea7f, 0x6c96d9543144ea7f, 0x6dcc56bc53144ea8e,
0xacadb5b6505deecc7b0ead2, 0x15d4becaa18be5eada, 0x200000000000001d76fdb2618fd4d66faa15bbae4, 0x836d95431490ead2, 0x836d9543144ead2, 0x10b405d2830acae4, 0x21bf6c84a3b644e85c, 0x16d9543144e85c,
0xb9f5333a165e85a8e, 0xa8d50a800b54ada, 0x3e3de846f2b144eaed, 0x742eaa800b54afb, 0x866f40801b03, 0x11aa1579b3b33c0754b0c, 0x1b5482aae30db8faeafae033e2aeae14c, 0x2a5f6da431490e14c,
0x10c812951e6, 0x2b2005aab6eeb0e, 0x2a5f6da43144e14c, 0x168f40801a8e, 0x29f6da43144eb0f, 0xa9210bc8f4097fcd5eb14, 0x476da43144eb14, 0x197acb0b9de85b15,
0xb4954942b3a7d2b4101d2b19, 0x4000000003c90b54cfb7936bcd7e501d2b1a, 0x65450caabc1006b1b, 0x400000000161da54d5d9553732bda6ea6ff7321aeceb1a, 0x4b005d027b206b1c, 0x138dce5b697a9fc4eb15, 0x2608c00d31801b1a, 0x7d4305c32ba633bd571cfd99fc4e638,
0x2f2a6840ae85645eb1a, 0x5454aabc1006b1d, 0x40000000000009b92b8fddd5e63d02553051beb1e, 0x5cd569e73a1b71ded99fc14eb1e, 0x10000000012e49fc8ef43f73e3782b1f, 0x271b9ce86dc619fc4e1cc, 0x271b9cb6dc619fc4e1cc, 0x271b9cb6d219fc4e638,
0x15152a14f819d0a55ba04638, 0x1f708d564779b9fb3144e638, 0x2fb205b26728d6a3ad2, 0x2e15c8ee39499fc4e1cc, 0x400000000000000007a82638, 0x1d182500194a, 0x2e6fabb1cba9219782b0e, 0x10e9a6c7206283b1e,
0x20000000000000704de08d55d42ac96c96b20, 0x542b2157751c8185df68af, 0x152940d2dcb21, 0x12c83c0ccb22, 0x4b23991a0a82929, 0x323991a0a82929, 0x800000000075011aac9feb757999db0979, 0x235573587bf6e93cc979,
0x23557359ff6e93ccb23, 0x400000000005ca4aba4ec982b23, 0x3276a0486424fabdb24, 0x92ab9787b25, 0xa6c72e6907b6e97c8b2, 0x6c72e6907b6e97c8b2, 0x80000000000391cb981dd5d2391f, 0x472e617b6e97c8b2,
0xac7bf3b26dcc91f, 0x87d1b95f6b3aab291acc929, 0x3baee15d19f6dcb2929, 0xa5dca5dbbab831939, 0x10adba5f4a0cbf839ec, 0x3baefaaba4ed831939, 0x3baefaaba4ed82929, 0xeca8d46ba4ec83939,
0x6575d46ba4ec982939, 0x11ca87ed82929, 0x11cc85eba828b2, 0x11cc81ced82939, 0x11cc85ed828b2, 0xe9542a5dec982939, 0xcdc80f64c9693c, 0x800000000000000000000f1c82f2ec9829ec]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x11c8f2ec98129ec, 0x2f7595540ec982b23, 0x11c8f2ec98293c, 0x23901ec982939, 0x20000020001a41e184e5d547f7732a76febd093c, 0x23901ed82808, 0xb66ce59746b929, 0x54aa49746b939,
0x11cba809746b929, 0x32392c2e8193c, 0xca92ba1742cb947, 0x11cc85e878b2, 0x2516f2a5d2f947, 0x23901e83c9ec, 0x29bd0dd6e537bbb2a2bb20, 0x800000000016392c2e8193c,
0x23901e8f093c, 0x74aa1551ef742cbb23, 0x23901e87808, 0x10004000004000000000000000070aba17495929, 0x4aabaaa3745c947, 0x95406eb9ec, 0x3215540ba2baf6, 0x29b3cb290caa12bb23,
0x23907e817d3, 0x4aa1553fec6c7d5, 0x4a92eab85ed61c929, 0x2397300b9865b23, 0x11cbb43b8a57d5, 0x11cbb44a87979, 0x11cbb46877d5, 0x5561d82979,
0x2390c687b23, 0x2395160a85b24, 0x400000000000000000000000963973038f08b2, 0x237371208f08b2, 0x124b0bd82b26, 0x1d50ceaeec8e5edd23b27, 0x11c8f5ba8b082b, 0x2390b60a8b0934,
0x1b0021d143ca15, 0x2391e0a8b082b, 0x2391e0a8582b, 0x2391e08782b, 0x157feeeaaaaaeebda64b2c8b2, 0x1f59505878b2, 0x1f5907878b2, 0x32e4dadaa847cc934,
0x29b1dcb8aa904c2ccb24, 0x2397048f0934, 0x742dcb8aa24c3bc93c, 0x23970487934, 0x5652aa69546bc93c, 0x7cd1c83da95970, 0x41d1c83cb295970, 0x40000000001afc9fa4aeb5aa6b5d593a,
0x11c83ca3ce970, 0x14aa9491bdb24, 0x239078b293a, 0x239078c6808, 0x14eb4212552d193c, 0x366e6728fd2bbba11970, 0x10bc12801b27, 0x2390787808,
0x15797ada14a8a18b2, 0x565aa9c2de393a, 0xf8dcd5ab0a552d18b2, 0x10f8157b4a9bd2d3093c, 0x1d95b9a87254de3970, 0xf8dcd5ab2552d18b2, 0x1729774ad2553a193c, 0x1f1b982b2552d18b2,
0xbca5aaa2dd52d193c, 0x6404ee4d30970, 0x3212677742a6916d2d1a56, 0x3e37300d52d18b2, 0x3e37300dad18b2, 0x526003b93c, 0x46e6018918b2, 0x200000000000000000000a96cbc85db8330b28,
0xa5b2f2b036f27bcb29, 0xa4e555d550f6f27bcb2a, 0x197054ec7255e93ea3beb2b, 0x152967546d014a0b2c, 0x32e0a9d8e4ba3b9fcb1b2b, 0x21742cb2c, 0x8cec72081b831b2b, 0x27639b04b831b29,
0x4ec7201a9831ac1, 0x4ec7201b831b2a, 0x5c6d5506b9a831b2b, 0x2e6b094b0806b2d, 0xa8567675472500433b2e, 0x536399059a831b2f, 0xa6c720819a831b0e, 0x2550a81491b29,
0xa6c72019a831b0e, 0x179555c7206283b2b, 0xa6c7201b831ac1, 0x13baade414b5c6cb0e, 0x6c7201b831ac1, 0x41904a02eecfb0e, 0xa676ee75493b891b28, 0x12baa9d5e3ddc6cb2a,
0x47201b831ac1, 0x15354ee954a42aaffa1b28, 0x43371aa806aaffa1b28, 0xc8d5403557fdd3b28, 0x87cdd95b2a, 0xaabe96495352a53b2b, 0x472018918b2, 0x15bd434a86ac1,
0x2000000000000000000002c72184811b2e, 0x321554ba283b2f, 0x65c03a283b30, 0x2aff00ca9fec2cb31, 0x1bf7f00ca9fec2cb31, 0x229d976dd164d1b32, 0x8e5da0b65dcb2e, 0x207aabd25b43c0acb32,
0xe8e5da1e5dcb33, 0x10a3a5b2ed15fa5bacb34, 0x11fe95a1d5512a5b35, 0x8e5da1e5dc261, 0x252a81491b2e, 0x800000000000000000000050f21095404cbcb33, 0xe94aa760d45abc7cc, 0x2397002dc261,
0x239005dc7cc, 0x47200b17cc, 0x65c003a2b8b2, 0x17505aefa122bb33, 0x472003bb33, 0x23400001e850081b34, 0x100537a555d914b7d7acb08, 0x1d1cbaa9407e714,
0x400000000000000000001a19d942cfa1b08, 0x2ee39b4805b35, 0x4000006a84a0d1cea5b36, 0x20000000000000003cfaa7472e0083b37, 0x5dc736001b37, 0x40000ea76a0b86072a35d4db38, 0x9ddc72006b38, 0x5dc72006b37,
0x7472a004b39, 0x5bbba390164db3a, 0xb777472001db3a, 0x53a392c03e29a, 0xa7472580129a, 0xa7472006a4f, 0x3a392405db1e, 0x7472001da4f,
0x2959593fccabad421fe53ea13, 0x10430654284a83b3a, 0x7472580129a, 0x7472006a13, 0x151cbaa40c6e5cf, 0x151cbaa407e8af, 0x3a0aa1551767fa59b9, 0x1000003555f4aabaaa2ec25aca4f,
0x1b1cbabc04ea4f, 0x8e5d5e346e5cf, 0x11cbabc04e866, 0x1300000003819b9, 0x11cbaa407e8af, 0x23975003ea12, 0x13000000000003529547e82a29, 0x2397005ea12,
0x400000000000004f2a55, 0xaca64124bcb28, 0x20000000000000000000f50ffab299d1fe7cb2b, 0x472000e818, 0x40bcf84e02766f3b9c834, 0x472ae001834, 0x8000000000000000000027c3273f206fabd844, 0xa4012150adb08,
0x472a00481b, 0x4732002844, 0x4000000000025fd42a3c6d9cb2b, 0x472006b2b, 0x2d77f4ece801b2f, 0xbbfeeece801b2f, 0x10000000000000000f0416abb37, 0x1d2800bcb3a,
0x1df7185740f2b3b, 0x15070acf8aaf6a912aa530b3c, 0x13f8035285b3d, 0xfefa833a3f2aa83b3e, 0x77ddf42ba3c4bb7f7, 0x2b3fbbaaba724eb211b3c, 0x42b3e9d553b1b9dc6be9eb, 0x2b3fbbaaba3c30be9eb,
0x567ddf42ba3c4e9eb, 0x1550c2efea4804293b3f, 0x77ddf42ba3c4e9eb, 0x257fdd2803a1afd, 0xbbfbbe857405cafd, 0x32ebff70c20d2dcb2f, 0x10efbbe8574782b2f, 0xefbbe85747829eb,
0x419b07829eb, 0x200001a52a8c5811afd, 0x8336001afd, 0x400dcc2faaba121aaccb2f, 0x17357005cb2f, 0x173b005cb3b, 0x4fe4094b5ceaa70b3c, 0x2e76001b3b,
0x20000000001a8d2154cfa8abb6285d5076d, 0x1516ab737f63d5d3dec55555076d, 0x11e6c5bbceb5076d, 0x80f55e109462a9c50a1076e, 0xbd8e7362dde7db9076e, 0x32d36baa4315e376f, 0x1b266c5bbcfa3076e, 0x20e6c1e77db76e,
0x5cde52aab3ae18ed2ef2675adb76f, 0x66c1e77db76d, 0x400000f010808176e, 0x542aa2f43cb76f, 0x21be86a4764fbad990, 0x499b002cb990, 0x1282590abb7692bfb991, 0x190e6e45793af3e5729eb]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x19b00a4b76d, 0x25902d40990, 0x19b006b76d, 0x3360011c5, 0x2a52a81251330, 0x6ed49080134d, 0x20000a00000000000aa52a80b2991, 0xf8e01be3c9c3,
0x80000000000012d02eda9d4c73aba634e723e, 0x1979002723e, 0x19701279f8, 0x10a417e3ca29, 0x216c92801b3f, 0x1901e3cb40, 0x19034762b41, 0xc81b727b42,
0x1903467ab4, 0x12455041cbbb3e, 0x1901e7ab4, 0x320581b41, 0x32006b42, 0x64e16f6abb43, 0x2000000000000001d67c6ba0a44ebb44, 0xc9c2de0babf,
0xaa9c2c7bb43, 0xc9c2c7bb43, 0x8404f2b44, 0x4993804b859, 0x193804b60f, 0x2095e118184d, 0x2a4ab4a7fa821b45, 0x47900c6b612,
0x2000000000000000000004ab4155578e, 0x1900c6b78f, 0xbbdae1b46, 0x10ede814ac920cfb47, 0x2bbd020a87757b48, 0x1000003764502d85a11bb49, 0xb981a87754bb49, 0x2d6c9fa503b4a,
0x1040bd903b4b, 0x10f6b67d187c0157b4c, 0x10000000000000000000780f9322f649d54bb4c, 0xb98387754bb49, 0x3b767ab5a1bb4c, 0x11a00a4a84b502b4d, 0x2a264ec6f7612d41d7555b4e, 0x4bbdd6ec801b4f,
0x259f7455dd1e33b50, 0x2b66d9da9be98e664beadb5955551b51, 0xcc805754b8f4, 0x106000b40616eb49, 0xa52152801ca0b4e, 0x56c39de9d9facc95541f0b9ddbbb4d, 0x56cdbddd3f59907ad7372bb50, 0x115ae1b51,
0x171c3dbb905b6d76bb52, 0x9a7dd39759948ed735bb50, 0x27dd39759948ed735bb50, 0x1f03dd3f59948ed735bb4d, 0x10cc80576bb4d, 0x41fdcd6289d35bb50, 0x102cc80576b8f4, 0x228035285b50,
0x41004102b52, 0x100000000000001f7654a5b2d04ce93b53, 0xcc80576ba04, 0x1bbd94a44e94195d3b4d, 0x400000000000007ddeca65744e96415d0bb54, 0x12cf2ba28f7affbb54, 0x17db980f54abb55, 0x17db980f56bb55,
0x174a9a4b5dcb231fceb56, 0x2000000000000015e07bbb952551bbb57, 0x800000d7f9f40ac5f555992bb58, 0x2000003420cdeeddccdad98a4cce9f0, 0x3e1f2b875cdcc55d140ceb59, 0xd816b9ec34a002b5a, 0x552d2a4a1357d39b09aaae86aace914, 0x7c3e57d5b37396aaae86aaceb5a,
0x5fe4cc80b6b8f4, 0x3e4cc80b6b958, 0x24cc80b6b958, 0x2000000619594b8652ee8dc27b55, 0xa4fa0a7f55d4b67d0ec9ecdb4c5d2b58, 0x36a2e65a0fb1bb5b, 0x20000000000e413568e5429182b5c, 0x6d45cc80b6bb58,
0x1f37d9c97db4c611aeb5b, 0x545cc80b6b914, 0x47cc80b6b914, 0xcc80b6b958, 0x13d4399003b612, 0x250199003b8f4, 0x37b6afdb5ac5fd29fb9f0, 0x200000000000000003d902d91ff2a53a04,
0x4000000000000001e5ff5aacdeeddccca9ec961ceb55, 0x4339cfbb761347eb2a10b7fb, 0x4339cfbb761347faa10b7fb, 0x4339cfbb7611ffaa10bb55, 0x10c8037b04b57, 0x10fe42dddbb991ffaa10bb0d, 0x20599003b612, 0x199003b612,
0x1d37701cebbc878f4, 0x200000b63f3a7643d6a0b914, 0x203901661b958, 0x20390162b914, 0x2039007b914, 0x40000015ee5402a87692f958, 0x2000000ae35b0fee43d23b9f0, 0x190123b9f0,
0x1000000000000001eef90dbf6ebb0d, 0x10791e00bb0d, 0x2000000000000006a5293b25b9644cbb19, 0x42062bc590801b53, 0x1079007bb0d, 0x3a97ea6423c0fbb19, 0x40802efabc840e982b58, 0x4e005fb9913a57fbb59,
0x19000fbb19, 0x40079007bb58, 0x4000000002820081a6427f982b59, 0x19007bb58, 0x1000000000000a283746b866420a6ebb5a, 0x1141f61f53213fe47b5b, 0x459187848e4203debb5c, 0x800000000778c3c12fa527f982b5d,
0x19187848e4203debb5c, 0x7e653760fd9182b5d, 0x20009200000200068c3cd68e427f982b5d, 0x2791803875e42043cfbb5e, 0x4eb0971aab743321f4df82b5f, 0x19181eadf7e43321f4df82b5f, 0x4eb00d50239cb3b487, 0x3230f091c84073b487,
0x10400bd93b19, 0x102004ba990801b5c, 0x3230f091c8406b487, 0x3a90c81cae50bb5d, 0xa450c8314e93b5e, 0xa4be5b782b5f, 0x13941dd93b60, 0x429d0a4a24675d932b60,
0x299df5abd4e2bb61, 0x1d51dca415d54ffa982b62, 0xea8ee520aeaa7cf3fbb09, 0x1180411c7210fb3fbb09, 0xb842bf3bb12, 0x23008238e42093fbb09, 0x23008238e4207fb9f0, 0x46010471c8406b9f0,
0x102011aa94801b09, 0x102010ba94801b5c, 0x4601071c8400ebb5d, 0x4601071c8406b9f0, 0x10400c10cc84086bb5d, 0x460071c8406b487, 0x6c203da4908019f0, 0x84008e3908019f0,
0x878718e42781ebb59, 0x87848e42787bb59, 0x100328e42787b23c, 0x10038e42787b23c, 0x42010ba99080176d, 0x41000412b59, 0x200a31c8406b76d, 0x20071c8406b23c,
0x11c8406b23c, 0x152a800ab487, 0xa6ca9005b5a, 0x11c806bb5d, 0x3aae015ba2bb5e, 0xf8b19c3c0bb60, 0x8b19c3c0ba4d, 0xe8410dc3a40bad0,
0x646aae1ea7755281b23, 0x17a9414155281b60, 0x119c3c0ba4d, 0x219432eea0237cebad0, 0x1528b7254a03b23, 0xdea82eb2ee102a6577f5b60, 0x100001baa39d597750d32577f91b61, 0x6f6d6eb2ee10a615d6eb60,
0x119c07bad0, 0x82b1e804ba92, 0x2b1e804ba92, 0x80a00000000000000a0000004a40492bb60, 0x1d2c33aa79cc2dbb61, 0xe811e8052bb61, 0x1000000000000000343216d3bb62, 0x20000000000000000c146abb63,
0x4a485203f0feb64, 0x5ea79c6abb65, 0x40000000000000000781bb66, 0x8000000000000000000000270ceac8d5b7feb67, 0x54b320921bf38b0bb68, 0x8ce19775969e6bbb68, 0x4000000001e5934c796deab982b69, 0x20000000004dbce63ca56f6ccea53b6a,
0xcc99672e9054eea96afb6b, 0x66ca73f2aea4eea676afb6c, 0x11e81c1b876, 0x22a4255d0b5e4e7b61, 0x8f42c4bbad6, 0x11e801bb876, 0x11e804b876, 0x8000000356540ebb67,
0x4000000000d28000001523546bb67, 0x1d3f4c8f66ae67aebb68, 0x8000000001248d4c791f6ccea53b6a, 0x5f400f4cfb6d, 0x232de9fa654aa53754eeaafb6b, 0x3a190c8f67665cacbb68, 0x459bd0295907b6e, 0xb82d0a402aa9eb6f,
0x7432191ececc1acbb68, 0x5bb7a14ca5654152ecfb70, 0x19b02deb71, 0x85bd0a41aa53b72, 0xe8643204ecc1acbb68, 0xaf6f43219094ec9eb6b, 0x16ede8643295dbbd52ecfb70, 0xede8643364d9ffef9eb73]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x13e864320ecc0bcbb74, 0x743219027665ecbb75, 0x80000000001e4ddea4336db3b3b52ec9eb76, 0x3a0de814ac814cfb77, 0xe8643204ecc3cbb74, 0x377a14ca54616eda9bbb12, 0x8000000000e5de9fc8647861b75, 0x4dbd3f4c8faea67aa9eb6f,
0x74321907665cacbb68, 0x940000000000000000e864320ecc7bb68, 0x1d0a652d936edebb12, 0xb874007a53b6f, 0x3b7a197b905eccbbb6b, 0x1484ba1052a5dd4e9b9bbb73, 0xb86092954a6fb74, 0x1d0cbdca5b26dd3bb12,
0x3a197b90b26dd3bb6b, 0x5bef0fdcc9cfa5eca3b73, 0x4678e5fcbb6b, 0x169ef40c865664a6fb73, 0x16f8f40fdeaa9aca51b76, 0x8c0a5fcbb12, 0xd8c950212a13dbb6b, 0x118114b3bb76,
0xdb450eea9427b78, 0x10f1830cb3bb78, 0x1180bc82a04b0bbb79, 0x21c2ff671a5a7b7a, 0xb837b6f2f7326bea55d55991fbb7b, 0x10f1814b3bb78, 0x11814b3bb76, 0x17d2c296b553a53b7b,
0xe8d0c864ee5593b50ccdeb7b, 0x20630a0820bb7b, 0x230a0820b567, 0xb41d0cbdce833261f1fbb7b, 0x5f40906455952bb7c, 0x83d0c867653326f952b76d, 0x24de87ee7ee5dcdc2a52afb7d, 0x2302820b567,
0x4b2692bb1f98276d, 0x12c9a48a37933eecfb73, 0x24f83f674cfb7b, 0x5fc0d2956463cbb7d, 0x8000000000000004bf93a4cc9532611eccbb7d, 0x230280b567, 0x17e865c606dd64b68, 0x47f2a5c72d5481b72,
0x80000579e752e3926dfc2b72, 0x7fe432e1432ebb7d, 0x23002bb68, 0x98fd3ebc8bb67ceba87, 0x47e9f5e65bb67ceba87, 0x2a1c01a12bb72, 0x8fd0b8e65bb67ceba87, 0x11fa171cc9367ceba87,
0x870da5f4084672bb7d, 0x4aa2c94d2db7e, 0x80523926cf2bb7d, 0x2600000000381b7e, 0x1009724d81ba87, 0x2012e4181ba87, 0x2ea5d6805b7d, 0x43974aaa1297bbaf6,
0x153f932c6ea0433b2a2b84f, 0xb8dd4043d3ba4d, 0x25b820c181ba4d, 0x2a5d4a805af6, 0x4020c181ba4d, 0x21cbaa55ff346ba87, 0x10e53f7f5ff4946ba87, 0x40218181ba87,
0x4020281ba87, 0x5608281bb7f, 0x2faf224ca5abb80, 0x1285c722c7abb80, 0xa942feb226525b81, 0x250b8e4581bb80, 0x4f583dc5cbb81, 0x941d9dbf5d59d4cae0cbb82,
0x1bb50853a35212bb83, 0x1583dc5cb8b2, 0x865d57f5d3fc2cbb81, 0x230ca7efea2e45cbb10, 0x4a094ed4ab60645cbb81, 0x6eca14e8dbf0fbbb82, 0x1509aa10e484b84, 0x36ea2429d0bddaa91b85,
0x2b0145cb8b2, 0x12ef55754aae344db81f, 0x21755754aae344db81f, 0x560281b81f, 0x20281b84f, 0xb43c6ba8d, 0x102c6bb10, 0x820a554015b87b20,
0x40000000000000000000608a7f7eabe12bddaed95d5c2b9307fc, 0x8e5afbded4ed745930feceb7fc, 0x2a69fa55f4505502b20, 0x4792cc22bf4b76a65b94bb33, 0x32014a5ed4ed745930feceb7fc, 0x190bda9d92537eceb7fc, 0x6e64301ef26b5990bb33, 0x64b1baa85fda97b537ebfbb33,
0x9424d2e0bb45, 0x3217b53b24a6fd2b7fc, 0x850b275aa15b33, 0x54a15d3846a6fd2bb7e, 0x3217b53b1a6fd2b7fc, 0x13f800352db7e, 0x200000000006efaaec2d04c352db81, 0x42954aaed756ffcbd95b82,
0x29553daeaa5aad3f2bb83, 0x1553daeaa5aa725f2b9eb, 0x11dcfd2afa2819ce5352b82, 0x6c2ea559007675cd52b83, 0x642f6a7634cb2b5bd, 0x12407d3b6cc, 0x10a5400b6e76cd, 0x852ad5dae9765a92eb7fc,
0x1500a941adab9eb, 0x258ed4f6ba0a54c91ab7fc, 0xa554f6ba0a54c93b7fc, 0x6cd6a0bb81, 0x642f6a7634c7b5bd, 0xbfef7755ec225de0b7fc, 0xad642f6f634c7bb55, 0x4debb761786dda1bb82,
0xa555755ec2254da1bb82, 0x3b72baa08f7affb7f9, 0x20803b5bd, 0x3b27b72baa08ffd51fb7f9, 0x5ca7b6a6350cc97747f2aa327fc, 0x2e53db71abdcc97747f2aa327fc, 0x4c9598160b7f9, 0x4c959805b7f9,
0x4c95806b76f, 0x9876efeb2d04c7b7f9, 0x4c97804b7f9, 0x877a1795791a6d6e7fc, 0x16adcba77baa3794cbd6a385c, 0x8000000007ad67b7a17957949bb4d6a3a04, 0x2a082b5801abd, 0xafcb35801b0f,
0x992003b76f, 0x4949203b788, 0x494807b7f9, 0x92003b7f9, 0x9c6689d5890b7fb, 0xe83d58106ba04, 0xe83d5806ba04, 0x2950b755ee414da1bb1a,
0x85d5806bb1b, 0x1d581a0bb1f, 0x1d5806ba04, 0x8f729a00bb1b, 0x8f58161bb1b, 0x8f5806b7fb, 0x1581a0bb1f, 0x172806bb1a,
0x15806bb4c, 0x22de87674164b54, 0x16ebcdbe5c4801b55, 0x2b6cbaa8765647db3d0fcbeb82, 0x202a0021bb82, 0x5431a876574fb3d0fcbeb6c, 0x2a0021bb6c, 0x1057830a1ba7e,
0x1b3c80e1bb65, 0x13c80e1bb54, 0x1780e1b1a5, 0x200000000000000ed5015eef6bba7d, 0x200a1b7fc, 0x20a0083ba7d, 0x2ebb2bf23bcdcfd9ba5c4e1cc, 0x179098f42f3729054de0b1cc,
0xaa410d6fea7afaa9577ba7e, 0x17909742f3729054de0b1cc, 0x1749742f3729054de0b1cc, 0x5ddb7bb7372548cea585c, 0x171e01c0bade, 0x171e003b1cc, 0x5ea6a98e7ee765545bb85c, 0x10dee563956eca85a7e,
0x10ded2db4bbf87ade, 0x20a003b85c, 0x2003ba7e, 0x8000000001667fb1bab8c69c829db, 0x200000000000000026a0d8dd5c63e44eade, 0x200000000000000026a0d8dec63e44eade, 0x1501ecb83b15, 0x476875c50d6a3ade,
0xae8ea75801b54, 0x4c67bb4772083b65, 0x15698b736f7ead2dd23b6b, 0x471dbd8c50d6a3963, 0x76c6af7f6afeb20d4357caf3, 0x75aaf6957f5906b2b57caf3, 0x377ba57f942c6cb6b, 0x11ec6eafea3e56a37f8,
0x476bd8c50d6a37f8, 0x1dd5d8d7248f56a70963, 0x2628ee7e541d6a3963, 0x6f74a6942c6c9db, 0x4c5b1dec8582af3, 0x17b370aa965b2b2d0eca3b7c, 0x272d1d9e5450d6a329c, 0x800001a13b19d6ecab2d04d6a3af1,
0x20000034c51d9e5450d6a329c, 0x200000000000000000001a196d9541c96869, 0x41b3e94d07861af3, 0x8000000000000000000f0417948eef6541c96869, 0x8ed08c50d6a329c, 0xa6f410801869, 0x4000000000000024077e6d741a3330, 0x11db33ea0ef4f330,
0x476cc8c50de3330, 0x417b1a551c1abc612, 0x8ed08c50de3330, 0x1000000000000005664121e46c740, 0x2970e4ed406baec86741, 0x2000000000000489d5f18ddb2d04c3f743, 0x4000000000000912f9b1bb450c3f743, 0x10000000000000047b1bb450da4743]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0xb6c928017bd, 0x14a803c4cabf, 0x27cdca8ba95247b7c, 0x11ec6118a182743, 0x11da118a182330, 0x21ba64b7671920982b82, 0x205755427840326cb85, 0x57757c25086da0982b86,
0x1154b3c982b87, 0xe8e64a10e182b86, 0x272d450801b88, 0x152ad40801b89, 0xbe64a10e18275d, 0x9fc952a52fa9d5ef3cc761, 0x13f93f3bad856d569828cd, 0x5d7e4ab76f6bad04ec5950,
0x5c3215552d9c1856cde709c9, 0xdb64a10e182835, 0x11e4a10e18275d, 0xfeada10e182151, 0x37befb0b6982835, 0x4b67d2a800587d, 0x756d0fa421828cd, 0xeada11c21828cd,
0xeada10e1828cd, 0x966e6dc0555766f950, 0x11da10e182950, 0x8005b73608069c9, 0x954b20e4eccb29, 0x450e84bfe005b48, 0x178c00f555b4c, 0xb8209e8d6e003b86,
0xbeb8da11473cb8a, 0xbeb9e11473cb8b, 0x80000000005a855905eca5382b8c, 0x10ea63bdddbb8ba49cb8d, 0x85b94d211465cb8d, 0xc84d8dc3144e14c, 0x4edc2f01b99c77aaa51b8e, 0x36ee07693e8afb0eb8e,
0x2eba3ce48b652dcad2, 0x84b8d52115e314c, 0x85b8d52115e314c, 0x85b9d2115e3872, 0x74292f6b146c87f, 0x3209208a282917, 0x321208a3182937, 0x321208a282917,
0x2bab329538c2b1492cad2, 0x21208a1282b8d, 0x21208a282ad2, 0xa8d098eb144bbb8d, 0x5434db6b144bbb8d, 0x32fb02d5a995915cd, 0x205e62ddcaaa6fbb5cd, 0x98798eb144bbb8f,
0x10098eb144bbb62, 0x115a282b8d, 0x131c0470bbb90, 0x20956a181b91, 0xab4bbe381b92, 0x10098eb06bbb93, 0x12756432509254aeceba39, 0x1009e8a106bba39,
0x1680f4081b94, 0xf803d6955251b95, 0x1009e8506bba39, 0x1778006a4fb96, 0xd8d52014a64a3b97, 0x2124aa6ea54b2a149bbb98, 0x224ab250ea54b2a49bbb98, 0x27592801eb99,
0x3a5f2a9ea4fb9a, 0x21ab250d7d4b2a49bbb9b, 0x892a8453951cb20bb9c, 0x86accedfc99e7541bb838, 0x40000000000005d9772ea6a7d9dd53dbb9d, 0x57cb05596964a3b9e, 0x10098d5185bb838, 0x54de41f99c3eb9b,
0x20130106bb838, 0x12a9bc8131c3bbb9e, 0x12a9b8931c3bbb9f, 0x54ddfc71c3bbb9f, 0x1907501aa5ba0, 0x4ec0ddecacb5d47b32a1b51bba1, 0x1165599590d47b32b2a2bba1, 0xaec837905ba2,
0xa9b9471c3bbb9e, 0x9a43d22bb9f, 0x9b8b1c3bb2e2, 0x13011c3bbb80, 0x130106bb5cd, 0x851825054bb6e7b9e, 0xfaab4b7aae95fb2ddbba1, 0xdb80bd905ba3,
0x13b97f8929936597ba4, 0x1b681425901ba5, 0x40555b3b767727d9bd0abba6, 0x118c00f92dba7, 0xa9a6b69bd3fbbef6423f592db20, 0x1730114b2bb20, 0x5a6016992dba6, 0x3638d414ee42b2e392dba8,
0x3638d414ee42b2e4babba9, 0x55ca04292e865f520baa, 0x55d603e94992dbab, 0x20000020000006c4ac92b15c2abba9, 0x8f7301147bbaa, 0x17301147bbab, 0x540adcbab7dbac, 0xa815a7d61bbad,
0xa8158eb7abbac, 0x80b980ed6abbae, 0x99e1d6807baf, 0x40476bb0, 0x83c879544abbb1, 0x20ee60201bbb1, 0x3648787e4d92abbb2, 0x20c2b63effa44abbb3,
0x364856c75fa44abbb4, 0x17301f02bba8, 0x2e60201bb92, 0x8000008000000000000000019217492bbb4, 0x293c8d554265799bf9d92aaeaadbb5, 0x980eac0ebaac, 0x980eac6b2bb, 0xeaa899184bb5,
0x2000002b42cd081bb6, 0x114007597bb7, 0x102001590f206bb8, 0xa677640d50aabbb9, 0x2043809552bbba, 0x854d0ace83d002bbb, 0x402d5432753f7000bbc, 0x407c84075000152bbd,
0x474c840750004bbe, 0x11432aabbbf, 0x13816a2cbbc0, 0x400000000280c00f802bc1, 0xe9471401a900bc2, 0x864fb283bc3, 0xa8645bb05bc4, 0x9545006abbc5,
0xba57c00f51ebc6, 0x414c9402d2000bc7, 0x29504203a82bc8, 0x1000000000000005a409014dbc9, 0x8a7d287bca, 0x4e7e4f5cb125982808, 0xa847df005bcb, 0x9d2aa0356cd550922,
0xaae8011cea34bcc, 0x557541c1352154bcd, 0x8542a7a4171c6e35bce, 0x42abaaaa02b6ce0fbcd, 0x554ee4d0eea182bce, 0x3eeaea046af4fa1bce, 0x400000000000006fbaba9e2d54ef5d4dbcf, 0x9d2aa0f074d52bd0,
0x7edd64051ce0fbce, 0x1552b801ce0fbcf, 0x400000000000004c8016d1edbbd1, 0xaa95c0f24e7922, 0x10e854305a68630bd2, 0x1552b801ce7bd1, 0x2aa5700382bd3, 0x14834f801bd4,
0x2a97003940ba3, 0x170304dbbd5, 0x150652487bd6, 0x4ed6764930114ef0bd7, 0x826f2ca820182bd8, 0x775a00e4caccbd9, 0x5229255065a95bda, 0x2eff65baa7dd4bb2594dccbdb,
0xeeb472ea6a4994dccbdc, 0x9ad9cea342a32bdd, 0x2a9702062850bdb, 0x3a94ed835065a95bde, 0x1d593b096c1aca66ceb50bde, 0x8000000000000001fab772db35e9db77bdbdf, 0x10000000000000003f56ee5b6696d2ee17bdbdf, 0x13b59d96d831ea4ef0931,
0x13b593b9041764e77ccbde, 0x276b3b2db0514ef0931, 0x3ab2d7bb4315e3b14, 0x2a970062850bde, 0x1487aa004bdf, 0x85de4d301e7be0, 0x154b87a04850be1, 0x3abb32bf5010cef09dc,
0x3abb32bf050cef09dc, 0x2a970c02850152, 0x9fc952a52fad5f65cc9dc, 0x151bb9aa03850996, 0x100531ba3738549f72aa42a3ccbe1, 0x11f2afaee3975d73fad525552dccbe2, 0x2a3771bdc0d2fe3cc8b8, 0x1928c632be2,
0x4ceaba569e82565be3, 0xa8ddc0b81a5c2cc8b8, 0xa8ddc0b82dc2cc9bf, 0x2596e83e56729bf, 0x2a37702038508b8, 0x36ab332d7773f84dfdf6996, 0x4ed5de652ba4b43f97cc9f2, 0x7417b456dbe4,
0x9dabbccb74143f97cc996, 0x13b577996e828677cc996, 0x2a9702038508b8, 0x268f20029c4, 0x276bb32db070cef0be4, 0x1528dce0e182be5, 0x15dd7003850761, 0x2a97003850761,
0x2299d574afd006bde, 0x55576470470ce7be6, 0x542b2da41a0fbe7, 0x3a1740801be8, 0x75557647070ce0fbe9, 0x4ed64ee47070ce0fbea, 0x8a7d2fbeb, 0x4ed67647024e0fbe9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x741d5382f5146e0fbec, 0x13b5d99d538f51a0fbe7, 0xadbc5a982bed, 0x154b9e0482be0, 0x20822be7, 0x13b5d9926417bcce0fbee, 0x11bced7665aad9d03a671ffbef, 0x11bced5de554db66a1afbab552354b3e,
0x276aef324923d04e0fb3e, 0x276aef3248bd04e0fbef, 0x1481014c13fbf0, 0x4000000000000007924825fcbbf1, 0x1d4a5ec0801bf2, 0x13b5779924c719a7949ebf3, 0x13b5779924c719a794fbf4, 0x276aef32498e334e0fbf4,
0x276aef32492334e0fb3e, 0x276aef3248b34e0fb3e, 0x2bb3248d24ce0fbef, 0x2a19700382b3e, 0x2bb3248d2ce0fbf4, 0x9d43255bced8d52a2bffbf5, 0x13b5959927c1cbce0fbf5, 0x276b2b32480cbce0fbf5,
0x800000b4972a002bf6, 0x276b2b32484bce0fbf5, 0x276bb324c8f04e0fbee, 0x4ed65664901ce0fbee, 0x2e50346602bf6, 0x29069000bf7, 0x526ac942ce0fbf8, 0x148101c13fbf9,
0x292c190759fd2fbfa, 0xb9dacecb564f40e73e0bcbfb, 0x154b83707829f5, 0x2557175a1267d2cbbfb, 0x1d6a40982bfc, 0x1729e49c6e00bfd, 0x276a596e98ca0a954ce0a9cbfe, 0x9dacecb74c65052a67f19acbff,
0x5cfe4ee5ba6b0ed4aa67d509ac808, 0x276b3b249a81a954ce0bc808, 0x2a970601982808, 0x4b295240f609ebf5, 0x85a00bbf4cbfb, 0x2a970602829f5, 0x2671aa0f53eceadbfa, 0x552e29217a7dbfe,
0x154b801e419cbff, 0x3f258d41ea7d2adc00, 0xaa5c5242c5dbfe, 0x13f903aa9093f9592fbff, 0x4fe765baa90bf9d29ebff, 0x154b8a48582bfe, 0x4b200bb76ebff, 0x21968c60f53ecefc01,
0x9fce87ea90b3accefc02, 0x96566806c03, 0x154a8a0982c04, 0xaa5c342c4eae8, 0x154b868582ae8, 0x200e45aaaa8403d0ebee, 0x20dd1b9ee49d1432ad6ec02, 0x2a970c00a82bf4,
0x2a970c0282152, 0x13f9d96ea80267d2fbf4, 0x3bad5ba9c753b85c05, 0x2a9700382152, 0x17bbf07dca9d4175c761, 0x4325254e1ca97e1cae8, 0x52a3054ebd50c4eba3, 0x52a31faa4555c82bd3,
0x212656d5eab40616ebe0, 0x11bb85c2bab332a3d5564214c01, 0x8000000000000001a2806c02, 0x8ddc2f77ab2151eaaae61b7c01, 0x52af7a9400f086c06, 0xaa43a8d55c82761, 0x1548751aa182761, 0x7564b200e71eccba3,
0x85add2ef649d595cbd3, 0x4fe42b20a8d314e7c05, 0x1548751a382761, 0x1000000000000000b504aac0c05, 0x27f2f6b20a8b243fc06, 0x7461734ba9c07597c07, 0x2bf4a86d48004c08, 0x494aa6d4aa91ac8790d4cc09,
0xaa4bd5004c4ec07, 0x3bad1cba9a9241b0bdc, 0x15487500c4ebdc, 0x2a90ea0182761, 0x4ed64b2f700ecb0b14, 0x12d8126fbdc, 0x4ed64b2f700ec5c07, 0x1496746e003c07,
0x2a9160182b14, 0x10dc32adc09, 0x125361c0a, 0x29282c6e00c0b, 0x154d8b290ffe5562cc0c, 0x100000000000000000001e6aaeacde8e54d294b46cc0d, 0x8000000000000000000016a1593bcd2949d4d22cc0c, 0x4ab21569f054c6cc0c,
0x4000000d4305acc9ba1c0e, 0x10b464a83c0f, 0xa64a016907812da, 0x2035574f9001c10, 0x295e9baaadfabd965556c0c11, 0x3aab670965406546bc12, 0x43ab52b54281c13, 0x2095e40ed46bc14,
0x16cecacdbc84f6a4bfbc15, 0x95e40ed46bc14, 0x943b32a17642ebc15, 0x92f0d54b3bc16, 0x10323c89905c17, 0x3e309555406546bc12, 0x95e43546bc11, 0x5e43546bc12,
0xbc4801ff55c14, 0x800000352d770df64e6c15, 0x5aa96d8c24fa0c15, 0x2487820c17, 0x8214b4f3a0c18, 0x17a49480e9d004c19, 0x8076b401f42000c1a, 0x8000000000000000000001e095680647cb,
0x74e1680be100c1b, 0xcd98f3b85c1b, 0x2108f40801c1c, 0x826b56a8003c1d, 0x9ad5aa0d5685c1e, 0x10800bd95c1f, 0x52777d80d4a9cc20, 0x55f3a73a805c21,
0x755204a5215c22, 0x200000000000000000002a55a3d20d821c23, 0x565e75e802c24, 0x10000000d000000001c5548001c25, 0x9bdaa000f6ec26, 0x10d32f480140acc27, 0x29557a400a56acc28, 0x4382d5029c0155d6ec29,
0x4282955000b55d6acc2a, 0xab9c0152aafc2b, 0x124003bcc2c, 0x1381255481c2d, 0x200b0bbc2e, 0x1682c0c2f, 0x20062c30, 0x56c01addc31,
0x8c161adc32, 0x5fe28c03e6c33, 0x5c17396f4e6552c34, 0x26796c82d29ce692c34, 0x267556c82d29a66c33, 0x4ceaad905a0266c33, 0x3235155b62b942e92c34, 0x2679154eeeb15266c34,
0x299154eeeb15266c34, 0x299154fab15266c34, 0x4f62a86b15266c35, 0x295515aad529266c36, 0x5aa2a86b15266c34, 0x822a86b15266c35, 0x404b4c36, 0x822a8d15266c37,
0xd9c3404a0fc38, 0x67dc063929c84c39, 0x134650066fc3a, 0xd9d8d001c3b, 0xe802d4fa1c3b, 0x1fb7c8b9d2e43ccc3c, 0xa85e0003aa106c3d, 0x6edcf2555cecd86f59b0a25,
0x9db5aab97899595a25, 0x1d185eaa5eda825959b0c3e, 0x7744a80a8259595c3e, 0x200009000000c342c83c3f, 0xa920f57986c40, 0x1dd12a39974899595c41, 0x7744a808a59595c3e, 0x5fddc7046ab0543d2c42,
0x2fee10e865597543d2c42, 0x4ae10e865597543d2c42, 0x4ae10e8657297564a3c42, 0x2e28741ab94bab2597c43, 0x26ffae08235582babae0c44, 0x4ca70e86b297564a3c42, 0x8cf5d283c44, 0xb80e984e7b9143c45,
0xb85e3d24d60843c45, 0xb84b63d25a0843c45, 0xb840e984eafea0843c45, 0xb80e984eafea0843c45, 0xa9a150aaa875002c46, 0xb54e3dc47, 0x1000004dba965a194abfab47666c48, 0xb80e984eafea083c45,
0x9af6a83c48, 0x14b46d1dc49, 0x2501d2501c4a, 0x16a9c0c4b, 0x2a2802c4c, 0x7ca05fb2fc4d, 0x1bb01c2d01c4e, 0x54ba1741a93c4f,
0xa8d2c0ea5c4f, 0x2ef2078efc5cc50, 0x754a0ac943035ec51, 0x37bf7a559286063c52, 0x2100116ee1c53, 0xe816117a1c54, 0x7640bc33f283c55, 0x1d2800266c56,
0x741c6f1cc6cc57, 0x84346495645cc58, 0xa5a07ebdc59, 0x84b0a14857449cc5a, 0x84346fb05cc57, 0x4248b2eaf60eca821c58, 0x84b0ba168449cc5b, 0x8437d5e02cc58]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x2000002425a5ba68449cc5b, 0x213cbfe93543acc5c, 0x10868de02cc52, 0x4095742ff737aabaab2cc57, 0x421f64b9743acc58, 0x8412ef2c3acc57, 0x9e5c3a80a414dc58, 0xdedeccabc86a77b91ca8427c5b,
0x84902ef90c5cc5b, 0x211410406cc5c, 0x84902ef2c5cc5b, 0x8412ef2c5cc57, 0x10942c2449cc5a, 0x841ef2c5c972, 0x1083de02cc52, 0x1bd9d1eb6724fa1c57,
0x80000075d9930bab635704dc323c5a, 0x2ebb3206b67242cc8b8, 0x2ebb3206b67246c99f, 0x8413e7246cc57, 0xb87c05f485c5a, 0xde9bcb74ad4a95d61cc5b, 0x175d90d3bf9246cc5d, 0x409486464807c5e,
0x2b00dd2ddbab4f5f6c5f, 0x85a42bdd5593b75683f2cc5f, 0x8521e7246cc5d, 0x1080e7246cc57, 0x3aa71554aa63aa9547c90a, 0x1937675e08006c5f, 0x82dc27732ea2abbcc95495d4aeec60, 0x403f574f246cc61,
0xa5546a980002c62, 0x5c32107fac376152, 0x109cc0c3246c152, 0x109c143246c152, 0x13b2a757a92492c90a, 0xbbd9db2ab3d2eb5cc996, 0x1d5692a71e8fbf50c997, 0x109c07246c152,
0x1080d246c996, 0x109c07b05cc63, 0x1080db05cc64, 0x2101a02cc65, 0x212800ca66c66, 0xf9940990ca7c67, 0x2114a0064bc68, 0x1f3001655c69,
0xf980d90ca7c67, 0x1324ee2802c6a, 0x1d514040e4bc6b, 0x8406c8655f6c6c, 0x1080d90caa5c6c, 0x1080d90ca7c67, 0x213800a52bc6d, 0x109c0748ca7c6e,
0xea9c072ca7c6b, 0xd9dcb803905c6f, 0xea80d2ca7c6b, 0x1f3280304a4bc6f, 0x1080d2ca7c67, 0x7665417585481c6e, 0x19b4c8d1a465bc6f, 0xfc980a3481c70,
0xf98b03b9718156b, 0x12f7ccea0c869b905c64, 0xf99c503b948156b, 0x268140c64, 0xf99c07b948156b, 0x766541714b481c71, 0x1df33a94db718d5b2fa88, 0x4361b548c61eb61c72,
0x43d4ab1401baa6c73, 0x1952ccbc9ed6aa6f2aa2debc8ea19218a, 0x1f3380e348118a, 0x3732a48b1a465b56b, 0xc830794821c71, 0x1d9951c68d23d7bc6f, 0x21380e348156b, 0x1d28e28140c6f,
0x400000400000000000000029e640272c92bc74, 0x109cb1a581c75, 0x86db2a10114672bc76, 0xf99c20a36f81c77, 0xf99c0a36f81a88, 0xf99fc052f7adcef9fc, 0x436d95085ac65bc76, 0x1f33814658118a,
0xa5cd2ad9fc, 0x55def006aba88, 0x6cee6421e5c6fd1fcecbc77, 0x213814658118a, 0x21380e58156b, 0x1094f00e5bc74, 0x1094d01c7e1c77, 0x764180e37b5bc78,
0x10a4352581c79, 0x21480a581c79, 0x2101a58156b, 0x10ad248606b43, 0x4320c723b96c7bc16, 0x1080eace065b43, 0x10000000000000000f4a80abc79, 0xec861f005c7a,
0x21011ce065b43, 0x12526c7b, 0x21011a06c7c, 0x2101a06c7d, 0x8d1c7bc7e, 0x25bb58421a8264f9ac818, 0x212ce85cdaadc690acc7f, 0x3aba104269ba9d56761c245,
0x210300c39e245, 0x108182e44e6d7, 0x210300c4e818, 0x1000000000783a357a71dcaa51975, 0x3b214682ee7bd975, 0x76c1dac3534b98509f3, 0x37b21468e4ebd9f3, 0x10dc03adbe4,
0x800000000000003b362863e43a9cc80, 0x210305c82b31, 0x420601829f3, 0x420602083c81, 0x108d70046dc82, 0x1081b4146dc83, 0x21030046dc83, 0x21296a0083c84,
0xd96437ea0f7dc65557cc85, 0x211d2a0083c85, 0x211ea0083c51, 0x42060083c5c, 0x10818f167c53, 0x845c83df05c84, 0x927bab61c86, 0x847686d0d6c87,
0x3aad5948d47077cbc88, 0x1535fcd60cd8ebe140c88, 0x108186d0d6c84, 0x5dfcd60cd8ebe140c87, 0x3e60769f5fb2c0c89, 0x1081863bf05c8a, 0xab9490c65b8c0c8b, 0x8479293a771c0c76,
0x215921fa9de5e75c72, 0x21030c7604c72, 0x10a4b0da04c76, 0x21030da04849, 0x21031e04c84, 0x42062801c87, 0x108d5142615bc8c, 0x84aaaa72b3840aa6c46,
0x5b32ba006dc12fc8d, 0x210300d72c8e, 0x1708af00d5c8f, 0x1d29bd4055a655f2fc90, 0x170af5a01c0c8d, 0x212c9f94155a6ed550adc91, 0xacfc034b81c92, 0x10964553c846f5f4cefc93,
0x2e10300d5c8f, 0x210300d5c8e, 0x3214872003c91, 0x3211da01c0c89, 0x6420601c0c93, 0xaea9aa021184c94, 0x21b1201c0c95, 0x211da01c0c89,
0x42060c1140c8d, 0x4094a46a2ac500c96, 0x102001596807c97, 0x3614801c29084c98, 0xac4c946168006313, 0x42060c140313, 0x420601c0629, 0x210614807c46,
0x211727000c74, 0x420c2003c46, 0x42067000c66, 0xe973695dabd633bc68, 0x4206003c74, 0x1d90c2004c88, 0x75dc32e56da46682c8d, 0x878521a8410d3dbcbf3,
0x108b50e8020fbf3, 0x108b50e802791a, 0x1000000000000001fa1022c0bf3, 0x108b50e807c8d, 0x108f0e83c0c91, 0x10a52022bc93, 0x108f0e807c96, 0x85f4a69451c6ca02,
0x1087e807a00, 0x6f6f7dd3603982835, 0x108d181a7c99, 0x108781a78ca, 0x210f005c9a, 0x1080e4a47e1c77, 0x2101c04675c9b, 0x14df8257e37d7c9c,
0x21001c675c8e, 0x420038c056b, 0x4200240b63, 0x200000000000003420001bc8e, 0x83203effc9c, 0x15064124bcc9d, 0xdec8ab7932f82e71fbcc9e, 0x37b229271b47632cc9f,
0x6f645d2c9cf77997b9cca0, 0x2331d251ca1, 0x37b204f4182e71eccca0, 0xaec03bcca2, 0x178ca63dfa89557cca3, 0x211e00b82b3e, 0x211e0382bef, 0x2100143f729,
0x37b676590dbc24c6c835, 0x42002828cd, 0x42000e1af1, 0x4202802b85, 0x420004c6d, 0x5dc49eac0a553c9f, 0xbb8931c04aa5c9f, 0x177000a6353ca3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0xbb8b1c04a7c9f, 0x80000061a1745cca4, 0x17700404a7ca5, 0xe94550124bca6, 0x1d28e2802ca7, 0x67764075383a1ca8, 0x74a2ab4514a55ca9, 0xbbb839004a7caa,
0xbbb83070ca36cab, 0xbbb830514a354cac, 0xbbb830514a36cac, 0x21aa6786fbbaaccad, 0xbbb83024a36cab, 0xbc9d94b07d40830cac, 0x33bb22b82d1ca55cae, 0xbbb83024a7c3e,
0x56550471bba5552a5cae, 0x2f3b2b2a0b823d14a7cac, 0x2f3b2b2a08e3d14a7cac, 0x3a925ef054ba1cae, 0x2f3b2b2a08ef14a7cac, 0x2f3b3aa08ef14a7cac, 0x3b2e03ec83caf, 0x2f3b3a28ef14a7cac,
0x159d959793ab4514a7ca9, 0xa4a1e5787cb0, 0x19d9597938ef14a7ca9, 0xaaecac6b8df42a9d1cccb1, 0xbb9450514a7ca9, 0xaeadeaaf7d25642ab0cac, 0x2aaba5147fb2d427cac, 0x75dca28f2ca7cad,
0xebb945024a7ca8, 0xbb945024a7cad, 0x8efc2547d0caf, 0x19d94a5a933d4a3d0cb1, 0xbb8950054ba309fb, 0xe8b140fa1cb1, 0xbb89024ba309fb, 0xbb89024af0cb2,
0x10a6652fd9065d4aa51cb3, 0xa8149e8e0bf81cb4, 0x2abb2948e065b3fcb5, 0x10000000000000005d06eaaf08be51fcbc68, 0x5a16411faabcb6, 0x17569df3a51fcbcb7, 0x10000000000000005d94a65e1065d2cbc68, 0x11a5430f956542cbcb8,
0xcecdf8dc708fa5d2cbcb9, 0x19d9bf1b8e1065d2cbcb9, 0x1199c29146bcba, 0x1282953396dd4dda0a9fcbcbb, 0x80000000010000005955d04aae0845f2ebfcbcbb, 0x665fe55532d25d2ebfcbcbc, 0x800000000000000000003a079f3ae10ffcbd, 0xbb890294b20bcbd,
0xbb890294a4bcbd, 0xbb89024a4bc68, 0xcaa95ca77f3096c1932ebcfcb5, 0x2ee241f6f4a7cb5, 0x2ea10654c73a51ffcb9, 0x800000674148e17bf55d2ebfbccbb, 0x5dc4838d74a7cbb, 0x5dc4839f4a7cb5,
0x2ef20541aefc5cc50, 0xbb89024a7c50, 0xbb80174a7cad, 0x1770004a7cb2, 0xa41e9481cbb, 0xe941903d8d40cbc, 0xe94bbaefdb0ca173bcbe, 0x547f9599d04396a6ca12cbcbf,
0xbb8d0c2da81c5c, 0xbb8d03da81cbe, 0x54d6eb570b9806cbf, 0x54deec1948e9040cc0, 0x15241f9806cc1, 0x3e00ab9ec193cc2, 0xa7c172153421cc3, 0x20cb802ae7bf5cfcc4,
0x83f41aeca80692cc5, 0x3aefa05363bf1b81c8a, 0x13a854901ea6cc4, 0x5dc6a474f81c8a, 0x2f2af1cfad4cb8c0cc0, 0xae8784ea18f4c0cc5, 0xaecfbcb723950c7a7e1cc6, 0x12e9bb7566c7a1f40cc7,
0x2003a7ec972a02cc8, 0x4105aa0d516086cc9, 0x5dc68f4f81c8a, 0x82753770eaff5d32ca40cbe, 0x9d4de4d9516540819a5, 0x275371aaff5f2f8183e, 0x4ea6ee1c3f5f2f819a5, 0x4ea6e343f5f2f8183e,
0x2a6e343f5f2f8183e, 0x1527c50806cbe, 0x25f9dd9274d42fa1f40cc0, 0x1f959d9243d7d3ca40cc0, 0x2a6fb2487ae1f81cc0, 0xa9b8cb0c61f81cc6, 0x2a6f760c85d7a40cc7, 0xa7c0be159c21cc8,
0xa9b8d0c61f8183e, 0x54dca487e3f81cc0, 0xa9b9490c2f81c90, 0xa9b8d0c2f8183e, 0x920000900000000000000003c02cb7f5, 0x9ab9490c2f81c5c, 0x135729218500c5c, 0x43243c83c8b,
0x13e94b04a6850cc0, 0x564ee654550c04e7cc6, 0x9ab9490c04e790a, 0x135729218082a25, 0x13572921802a25, 0x124a0156412aaba25, 0x13a8b500bbc8c0c41, 0x4e350a5477dcbc8c0c5c,
0x4e350a54f3dcbc8c0cc0, 0x9c6a14a9e0cbc8c0cc0, 0x103d240cc6, 0xaa8b503bc8c0c5c, 0x4e359902e56c2adcc0, 0xaa8b503f8c0cc7, 0x2000000000000000000009d546a0e1f412aabcc8, 0xe84ad7806cca,
0x27516f0f27635b2fcc8, 0xa5560bc07aabccb, 0xa8b5049d8c0cc8, 0xa8b504e8c0ccc, 0x47b26928e4c2b2dccd, 0x14a9c553c38c0ccd, 0x1538aa0128c0c41, 0x1300000000000000000806ccd,
0x17b840692fcce, 0x108d5d3fbb84e5e550afccf, 0x1538aa028c0c41, 0x100d23bccf, 0x1d02076f81cd0, 0x32a1355a61ac9e1fcd1, 0x19590a94aad3f3fc61fcd2, 0x1516a01c0cd1,
0x542a4aa99cc65146bcd2, 0x2175b35552639e5c6bcd3, 0x2a6b297c6693d8ca0fcd4, 0x4ea51d5ca9165c6bcd3, 0x4ea51d41dafc6bcd3, 0x4ea51d46afc6bcd3, 0x274f804081cd5, 0x27eea51d5ce5d928c70bcd6,
0x4caa51d5ce15d90a8550bcd7, 0x2a92a55563294fe550bcd8, 0x100000000002400002c9908001781, 0x835154616802452cd9, 0x41a8d5154616802452cda, 0x2ff2c86d48004cdb, 0x10de3bd36de9bd5e54a26546cdc, 0x23d2742c5504cdd,
0x250ca8657556c3a191ea8e2855cd544cde, 0x13d499b0aa647a00c24cdf, 0x800162ca8657556c3a191ea8e2855cd544cde, 0x4000716543aeeaa721d0c8f55f4a2855cd544cde, 0x200038b2a1dd55390e8647aaf2a515755cd5452ce0, 0x80000795771aa965eaeabba2855dd424ce1, 0x4ea51d473fac6bcd7, 0x150020cd81ce1,
0x42ea51d473bec6bcd6, 0x5dc29dd2ce1481ce2, 0x3a670cb6f5c24e1abce3, 0x155370a952b7bdb484290abce4, 0x2a69737fce5, 0x9d4a3a8e7244abcd6, 0x9d4a3a8e7246bcd6, 0x9d4a3a8d246bcd3,
0xa67401632bcd6, 0x168d7fd1faabcd7, 0xdfdab5a12530fcbce3, 0x36a0073bf737fce4, 0x1b5003bbfb9decfce6, 0x54a3a8d246bce7, 0x42caaf9280a086ce8, 0x2a696436a5ea003ce9,
0x754d642aaa1731eabca83209424cea, 0x4d2eeaac9dbebc9b9bd5f4baaa094252ceb, 0x27eeab640ea06452cec, 0x2a1dd55930acf9b98f55f4baaa094252cdf, 0x554a3aac2c4abcdf, 0xaa94750144abcdf, 0xbaa64955cd94a7f2adbbcea, 0x3325925d5470971deced,
0xaa94750146bced, 0x74237093ecaa15cee, 0x3a152a54d3ecaa2bcee, 0x9d5af535e56bb26fcef, 0x4ea024f2765d2fcf0, 0x9d4b2f50144abcee, 0x13a94750144abcd3, 0xa94750144abce3,
0xa94750146bce6, 0x1b5000cd81cee, 0xdcfce819ea6ae5d2adcf1, 0x3aeaa7141ba5592aabcf2, 0x3aeaa0596b6550eadcf3, 0x11c9ddd204937372acceaabcf4, 0xcdc9ddd204b7372acceaabcf4, 0x3aeaa7140892acceaabcf3,
0x24941c2b81cf4, 0xebaa8b501520abcf2, 0x10555dd2a39d2a6ea537fcf3, 0x75d545a82744abcf1, 0x3aeaa724d2d6ca0aabcc0, 0x11aa9ddea68526f277adcf3, 0x11aa9ddea6856f277adc5c, 0x75d545a9a244abc5c,
0xebaa8b50144abcc0, 0x3b6a2d4f2cec6bcc0, 0x76d45a82744abcc7, 0x832ee12a14a0fcdf, 0x3a04030f81cf1, 0x92e12d681cf2, 0x25353bbd4d0eb42fcf3, 0x8327612a14a0fcf5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x124a1656b81cf6, 0x814acaf7f7fca7cf7, 0x76d45a9a244abc5c, 0xeda8b50144abcf8, 0x9d4049ca5d2aabcf0, 0x9d45a9a244abcf3, 0x13a8b50144abcd3, 0x1b516a7fb4ec4abcc0,
0x2370a4a02ce4, 0x36a2d4d0b744abcc0, 0x8000000000000000e33a75e77760aabcf0, 0x8d72e928a55cf9, 0x36a2d4d3744abcc7, 0x1b516a7fbec4ab62f, 0x1902950ecfe57de4a2dcfa, 0x16c9ddfa8767e373737bb37adcfb,
0x2d2dfa9f77f65de4a2dcfc, 0x10316b2bbab23b3b4abcfd, 0x32593bbf539cfd26e6f7661abcfb, 0x6d45a9a1244abcc0, 0x1000000000000007fda9a33ed9b8f7762abcf0, 0x119f5d4cebb213b6cdcfb, 0x119f5d4ce1373f3b6cdcfb, 0x32b63254dc2379bb37aabcfb,
0x6d45a9a244abc5c, 0xba964fea74f97c360adcc7, 0x80000000000000014c9c67399b7760aabcf0, 0x104e33eeebd4c360adcfd, 0x545a9a244abcc7, 0x2338ded32b3760adcf0, 0x461beae84dc7661dcf3, 0x6d45a8d244ab62f,
0xcad8c9775ddd9bb37aabcc0, 0x32b632d74bbb37aabcc0, 0xa8b50144ab62f, 0x8cf2d0069bbcc0, 0xbedc24c381cd3, 0xfcbba7c33f24a09bbb13, 0x19f9770932d64a0fce7, 0xeb65dc24f5235bcefcf0,
0x764b2ee9534c75dbb2fbbcf3, 0x6d45a9a246bcf0, 0x545a9a246bb13, 0xa8b50146b62f, 0x376001da9ffece7, 0xd9b3a5e8d502cf3, 0x4104ba0d516902cf5, 0x4c7b543680a902cf8,
0x22d2aaf94809502cfb, 0x2159df551bb9bd4fab32a55082cfc, 0x1001ed593ab641a902cfd, 0x89552ac9d5532f516902cfe, 0x1552ac9d5532f516902cfe, 0x2000d21557c94054a40e132, 0x101b22554aaf55480a902cff, 0x554ae0ab920b43b132,
0x65aa796a8004cfc, 0x405552ae55552aa8004ae3, 0x2d72aaa954350c07bcff, 0x554a3ab920b43b132, 0x554a3ab92343b132, 0x12eece9742e404d00, 0x12c06265453921332a06d01, 0x81a168765453921332a902277,
0x261e5453921332a9082277, 0x202c945928720004668, 0x155032aa50e4099d4b424668, 0x805950b2a000e400669, 0xb4050412ca803d000d01, 0x2265576564f209ba1995487424669, 0x25977d373f5d37adaceaccaa43abb20d01, 0xaca9554a3aa6414a0d02,
0x4a0eec803d20d03, 0xc9332aa50e4099d4b424668, 0xadcd4a3abaa820895bd01, 0xa94753402b668, 0xb5dfe46aaa6f5755550cca95432aba4d01, 0x5d20c81c1502d04, 0x1001dd0a7407e9290266c, 0x408556655556aad374a52a9a466c,
0xb5dfd546aae3d5755550cca95432abb2066c, 0x5545a9ad04b66c, 0x1955d3757caddeb7a1995487424669, 0x99e16800ca902d01, 0x400f0c9439024a902555, 0x2042abb21ce834a902556, 0x20d250e411e9732a902d01, 0x2195cc72e3d5b59d59952a874320669,
0x10b2aa0401e42d01, 0x545a9ad04b556, 0xa8b53402b669, 0x175025d459fb5359bb66c, 0x54a3a811ea7bd05, 0x172aaa94750c07bced, 0xa9475023c1bd05, 0x124aa0c80c504d06,
0x403c96baab3a70ee9546d07, 0x1006484001c2902d08, 0x5c16b5cb239355cdab9eceaeca85644226, 0xa8b5023c1b226, 0x5d43a803b5359e66c, 0xa8b503c1bb33, 0x4902e11ee894cfcc0, 0x2d516a000bcff,
0x11f2a14d54004d05, 0x11abad5080014b8, 0x1516a000b4bb, 0x4ea05be8f292fd07, 0x152cbd4d1326fcef, 0x8ea77702ab2045d09, 0x2ea597a9a103f0dd0a, 0x2ea597a9a03f0dcef,
0x2aeb656a9a1242fcf0, 0x42ea51d4df2c2fd0a, 0x326ae3fad8c25144dd0b, 0x1752db54d124eadd0c, 0x19b0151b80dd0d, 0x2ea5b6a9a100eadcf0, 0x5d4a3a9a03f0dcef, 0x20000079065dc27cb9dd2fcf0,
0x1000003545a8d2495d0c, 0x5d45a9a10617dd0e, 0x173d0692fd0f, 0x32ad0efdd32b26add10, 0x2e102190dd11, 0x32b630ecf5c15937577dd12, 0x2ea2d4d13617dcef, 0x5d45a9a0617dcef,
0xe8b4cfd12, 0x36a2d46924efd13, 0x1b7db97d7bd4dd14, 0xa8eb7702ab205d15, 0xca965ea7fe86a17dd16, 0x20c810eeee890ccadd17, 0x98fd287250000d18, 0x152cbd4d09ea17dd16,
0x2757578d4d7b02617dd17, 0xaaa65cafaa4aaaca890ccfd19, 0x7d44aaa8dcee50dd1a, 0x42caaf92a8006d1b, 0x202c91caaea8b504d1c, 0x32a555d7d535567d4a7cfd1d, 0x12495525665554a17733cfd1e, 0xa8d4f955254de55a177cfd1f,
0x80ac94392c8f5747acc84d20, 0xd80715436805d21, 0x3e3e941ed504d22, 0x742ece8003d00d23, 0x21e54b23d53667d4b637dd1d, 0x1000acaecaa805d24, 0x15dd56cee806bbaa000d25, 0x1d0ea84100da002d26,
0x402ea81d503c2000d27, 0x40724a006dd004d28, 0x2a597a9a10617dd17, 0xfca96db61a8bbaa0ccdd19, 0xca96daa6bda9dc6f0dd19, 0x55453fd3b5256654b5574e9cd29, 0x4002eacaa879084d2a, 0x64aa17d5379b916665526d2b,
0x54a3a9a10617dd19, 0x13bcc806dd6523bd2a9cd1e, 0x1550554abaa4acca92f6a633d29, 0x3e90640ed504d2c, 0x7675fbf26a35953bd53f45cfd2d, 0x156bd4d09ea17dd14, 0xa8d4e9955256655a177cfd16, 0xea806ab72d1f,
0x401ed654eedc0f26d2c, 0x4a5ca9cd66d654ec299026ba4d2e, 0x2ad7a9a10617dd14, 0x24cb82000d2f, 0x153cb546ac9eb80dd30, 0x1550555276a6cca96aaee0cd29, 0x545a9a10617dd0e, 0x12432add16,
0x1956bd4df07add31, 0x2eb0aa54777907a9cd32, 0xbaded52a6babddd44dd33, 0xda96daa4abf9427ddd34, 0xda96daa4abbb5742add34, 0x1952db549570d742add33, 0x400000196a7a86a6ea52efd34, 0x32a2d4d7901eadd35,
0x19d0b2a9cd36, 0x40000000027c0b4d371dd4a55d37, 0x1180b554a55d38, 0x545a9a0617dd35, 0x2a2d41d924efd39, 0x5d4600bb76ed3a, 0x14aaecd9cde905dd46bfcbacd3b, 0xa55766c6b36aea295dd46bfcbacd3b,
0x19516a6bd81fcbed3b, 0x200d545aaaa84f086d3c, 0x54b2f53420c24d17, 0x55af53420c24d3c, 0x200b568060cd3d, 0x10d52bec9da9ac10616ed3e, 0x4b5996aacabba9a475864afd3f, 0x2a55ea9a179424cfb,
0xab95554aebf2eadd52ba7c5d3e, 0x54a3a9a179424cfb, 0xaaab5553aa6aaca96b6e0cd19, 0x545a9a179424cfb, 0x2aaa09d85dd49599502dcd29, 0x566ce76775256654eeed3bacd3f, 0xa8b53420c24cfb, 0x1528e791bc85b773acd0e,
0x82955029c0155d6acc29, 0x1005a8b25a0cd3b, 0x545a9ae3424d00, 0x3b6a0832afd292750aaafd0e, 0xb9291476a83d3f, 0x54b2f5340c24d40, 0x400000a96daa14081d41, 0xa9475340c24d41,
0x1956cbb84cb965d2bcd42, 0x6d5af5340c24d42, 0x55af5340c24d40, 0x1000001280007a9aad0a04a55705, 0x200000250000f516552a6cb8f50ef705, 0x2480000079280081d43, 0xa8b5340c24705, 0xaa556356842aaab3ad7734cd44]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x4000000000000000000000065aaf576b8555ad76acd45, 0x55af50760c24d1e, 0x55b207f65f56549d0aaaafd45, 0x11b4052cafd46, 0x9a5d28ead1bba9a9fef5d4b25aafa63, 0x152cbd4bb903f0db7b, 0x152cbd4bb903f5d47, 0x2a71546924efd0c,
0x25d28ead1bba9a9fef5d4b25aafd48, 0x2ad7a8d0617d95b, 0x55af51a0c2495b, 0x138ca0e12ca0fb7b, 0x65aaf52c85e923b536ed14, 0x2ea777bfccea95fb536ac66c, 0x55af503c2466c, 0xdf8242a503d14,
0xa9ae08036afd2e, 0x54a3ab861ea4320d45, 0xa94750760c24d45, 0xa8b50760c24d30, 0x13957b542c97423f0dd47, 0xa94751a0c24d13, 0xa8b51a0c24d30, 0x20001ea9bb54a93a4c81d45,
0x124124ac2cd47, 0xe9556aaa557aaccc8074d48, 0x45a5a0017216ed49, 0x40b5415aa564807d4a, 0x36ad59518d4ec6eaf084efb536acd4b, 0xa947503c24d13, 0x108bd95d45, 0x153cb54b0964efd4b,
0x1341e591d4c, 0xa8b503c24d4d, 0x156bd4d7b26c4d4e, 0x156bd4d7b0c26ed4f, 0x7ec17e0bcd50, 0x150eddd55523b969cd51, 0x429501ba61bd49cd52, 0x15552bd554aaaf56805336,
0x2ad7a9af61844d4f, 0x16cda5def57b83d51, 0x1096437512af7fb557cd53, 0xb5dce73971ba9aeeb277fb93b9cc83, 0x155082aa05d4c986918, 0x4e35b74a9af6f73db97c918, 0x84aaa1ba8959dd5fb93ccc83, 0xca6caaaa597ab5c3480dd54,
0x2a597a9af60c4918, 0x2ad7a9af60c4918, 0x40000000000000006a4dbaaa8597cd17, 0x80000000000000000fabcb6a5d4e, 0x268cea71dd85afea3d55, 0x55af50761844887, 0x2ad7a8950ac9ba81d4f, 0x10b8d437512a5937fb557cd53,
0x4b2d532acfbc9f54d66fd4d4fdebd215, 0x32a597a97ead3737ffd80d, 0x172522806a47, 0xab5ea5fa964dfc4a5f, 0x55af1aa63959bbd5caf4, 0x85c6a4a8959d955fb93ccc83, 0xbab7fd652a955d09cd4f, 0xba9dffd652a993b9cd4f,
0x55af50760c4a5f, 0x7554cb2945557caf4, 0x2a1d94b261b5569cc83, 0x54e3e8559d3d1e, 0x1256083c93d51, 0x8959d9549ac9646baa6e138dd6d466ed53, 0x1d770674e4168082d55, 0xfbab5eaaa591aebbbd9d2b6a7aa6acd53,
0x2ad7a83f7844d53, 0x54255e318b5995d56, 0x2492a05593d5b5949cd57, 0xd9c14aa87d58, 0x151f92ae5eb53ad1d59, 0x546a1d54e71564c3e0dd57, 0x55ab55066844d57, 0x15342ea058b2e1b595cd5a,
0x4c78418e415995d5b, 0x2d7b92f9f07d5c, 0x19dd07a9595d7535799b13ad4cd5d, 0x10ab20e57bb327d0dd0d5e, 0x156bd419baa7dd5d, 0x653655556bd5ae19b480dd5f, 0x1d29ae1002d60, 0x6774af7352aacaeba9ea44920d61,
0xab5ebe9d3427dd5c, 0x156bd7c53427d74f, 0x2ad7a833427d74f, 0x55af5066844887, 0x20001a17195a0e5c1fb97c717, 0x655a1e48525d5a, 0x17b8469287d5c, 0x1556ad541ad9e7dd5d,
0xe82aa9bb2a195fb93b9cd5e, 0x80056574790ad6d61, 0x156ad541f9e7dd5d, 0x156bd41f9e7dd5e, 0x119c120ca85915c5, 0x9e43aaa05e8140acd62, 0x2f6bbb20aaaa9d7764a595bf19acd63, 0x15559d92eaaaa9d7764a59557f2acd63,
0x2ad7a83f3c4d53, 0x5d45a8efaefaab2b25bdd63, 0x2ad28dd56348527ea3d64, 0xbad81708ee3501d65, 0x754d56fcfaa770eb8d564bdd52, 0x11df55d6fcfaa5370eb8d564bdd52, 0x10ba8b5374d46ab3e7dd52, 0x217516a6e9a8d567c4d63,
0x159b50eaa6153ee84afe5d64, 0x4352aa9d554aaab5080fd0d65, 0x156ad55691a7dd66, 0x159b50eaa6153ebbeaac90d64, 0x5aaa5555aa9555ea003d67, 0x2ad5aa831a7dd57, 0x219655a975183201dd68, 0x2195555a97507201dd69,
0x109dc8eea7708c720ccfb9cd6a, 0x2ad7a831a7d74f, 0xacda8755375df556f471d52, 0x2d4aabd25b43c0acd64, 0x55af506344887, 0x100003831a8d51323d52, 0x1b2c2554081d63, 0x1756ad54d29fe0dd68,
0x42e3f7099707a761d69, 0x1756bd4d29e7dc43, 0x80001c1faa80b5aa15cef, 0x10b9c9534a69daaecdc8ff, 0x24bdd4d28dd421597c8f, 0x2ead7a9a53c4d6a, 0x42e3f72a819b167d6b, 0x8402984f3bd57d6c,
0x2ead7a9a107e5918, 0x199390c266c793bd5cd3c, 0xbab43e5d47bb595cd6d, 0x26aad7a9a07e5d3c, 0x854c63ba9b36efb3b5597d6e, 0x2ead7a9a07e5918, 0x5d5af5340c4d69, 0x655a1f20525d6b,
0x2a0b08d403d6d, 0x2706d4600d6e, 0x15d2aaa840c1506d6f, 0x155552aaa840c11642d70, 0x8ae55552aaad57647489d0d71, 0xaaab56aa6aae96356dd70, 0x1556ad54d5096be5d72, 0xcab5ea69be92556dd73,
0x1552aaad54aaaf502c0ed74, 0x2e55552aabd4c149326aed74, 0x32701555d75, 0xad5552b275b5b319ea4321c9aed76, 0x15aaab56aa69be96359591d76, 0x2085595b47516902d77, 0x552aae55552cbd5c22a52d2ecf8, 0x2ad572aaa9555ea003cfd,
0x2ad572aaa9656aaf2a49552d19ecf3, 0x64a050cecafcf8, 0x15aaa9656aafb3b3a90ccddbca9e132, 0x10c32a129e411e9732a9082a6f, 0x1554aaacfc8e54c6b2b6b2199548640ac277, 0x8e51555608006a6f, 0x12ae9554eaaa951ea81e6ecf3, 0x4aaaa773aaaaf6752195f69e277,
0x555ab555eb9e815fb19e277, 0xaab56aa694b5f6f277, 0x1556ad54d296be5ae0, 0x87292a001724ecf3, 0x4c3aabd23a8b244ecfe, 0x15993b97f2aa9d767499557569accfe, 0xa8752aa001724acd42, 0x170412ca80003d72,
0x102aa254002c0acd76, 0x1034aa495400074cd76, 0x8e955d375553b9adc6a70ece932aa52acd77, 0x8ad09403aa003d78, 0x29509baaa9dcd6e3595b0ece932aa52accf3, 0x4ae6ad5aaaf674995f69e664, 0xab56aa694b5f6f277, 0x156ad54d296be5277,
0x156ad54d29fe0d4c0, 0x156ad54d29fe5664, 0x3a12b254eb74aa70ae0, 0x156bd4d296be5cf3, 0x156bd4d29fe5cfe, 0x2ad7a9a53c4d0e, 0x9a2b52619682d68, 0xa8655554aad54c6e35f58ab0d65,
0xcab56aa6cd9a356dd73, 0x29b2caa552ea6c84a2accedd77, 0xcab5ea6cd9a356dd79, 0x156bd4d1ebe5cf3, 0xaaab56aab18e5ae52edd7a, 0xa87aebd401d7b, 0x2aad5aaac607e0dd65, 0x1f556a55dcc6ad55955d66,
0x2a9b2aaab75e554d5f542aa12a820dd7c, 0x2aad5aa9a07e0dd3c, 0x2ad5aa9a07e0dd3c, 0x2ad7a9a07e0d74f, 0xa824aa9b362deaaecdcd35, 0x2ad7a9a07e574f, 0x55af5340c4cf3, 0x85d43ad9436306a15d35,
0x2ead7a809fe0dc43, 0x80000000000000000069a1051fb41555d3c, 0x274aa827500850d40, 0x2ead5aa809fe5b54, 0x2e0000050b6c81d57, 0x543d86cbd555d5e, 0xcca7dc6ea5de86755955d65, 0x2ead7a809fe5a82,
0x2ead5aa81fe5d65, 0x3618c2d9bb0d4ab21810, 0x2ead7a80b7e5810, 0xba9ea1eedb3b6a5d69, 0x4290543dae85d555d73, 0x1756bd40ffd7d69, 0x2ead7a81fe5810, 0x84bb308c5597918]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x1951aab6a1eafdc87d77, 0x4aaaa5557a9a6524850d7c, 0x156ad5404ffd50d4c0, 0x102caaaa5557aae4aa48280e, 0x412aaa5557aae4aa482b2e, 0xcab5eb60d9d8d59591c43, 0x156ad5404ffd554c0, 0x14b46d6c43,
0x15d2aaa84c5006ced, 0x2ad5aa809fe54c0, 0xcab52ea5de8d59d1b54, 0x2ad7a809fe5a82, 0x6540954fbb1caa5d5d, 0xcab56aae2dd8fd55686, 0x32ad026a19ba8a1bf7c7e9, 0x156ad540ffd7686,
0x10140001e540a479bbf481a5e, 0xab5ea35e5fd780d, 0x156bd4683fd780d, 0x156bd40ffd780d, 0x6540954fbb2c2b26095b, 0x40001e540a4fbb1cba60a5f, 0x2ad7a81fe580d, 0x800039c654a96714a0f810,
0x20000e1482c284d65, 0x9c7ee952ef4fb377cd69, 0x55af503c4887, 0x2000000001671d2a6bf82b27ea3d69, 0x64d2a8191bcaa5d7d, 0x217516a6945bfd7d7d, 0x42ea2d4d28b7e5d7d, 0x2ea2d4d28b7e5d7e,
0x2126bcbb427723d7f, 0x217527d542eaa47e5d80, 0x42ea2d4d29fe58ff, 0x2ea2d4d29fe5d6a, 0xfc86a55535fc5bb557cd7f, 0x1f90d4aaa6945bb557cd80, 0x1f950aea3592a76afe53cc8, 0x27516a6bf8b7e5cc8,
0x4ea2d4d28b7e5cc8, 0x6dd615bb5535fc5bb557cd00, 0x40000000026d64a5bb5534df56eb76aa3d37, 0x1b5372854aaa6945bb557cd00, 0x2a2d4d28b7e5d00, 0xeb5f6aa6594b261b557cd37, 0xcab42a55534a5b5db557cc83, 0xcab42a55535fc3db557cd37,
0x154cad52b154e2a40acd53, 0x5cb2a97d5d5359b3e8554326aed69, 0x9d4f95534afd5fd7277, 0x13a9f2aa695e1fd7277, 0x9ad32a86a484d1d7d, 0x2753e554d2bc3e5d7e, 0x1953061553675f6cc36a5d7f, 0x4ea1d54d2bc3e5c83,
0x13a9f2aa694ffd7277, 0x2aab1cea954276aae0d7f, 0x76c34aa9b3aa555fb5574cd7f, 0x4ea1d54d29fe5277, 0x1d1eaea695e1f53cc664, 0x19534eea6954aa61b557cd37, 0x4ea2d4d29fe5d7f, 0x5ed5494b476a5d80,
0x1b5534af5db557cd81, 0x1930d2aa6943db557cd81, 0x2a2d4d29fe5cfe, 0x2a9991a9cd6655f2a56dd46753cd53, 0x273e86554d1821b5593cd53, 0x657fc1957f6bb9a96a6eba11d59, 0x32bfe09bab857aee9d775590dcd59, 0x4ea7caa9a0c3e5d53,
0x42d4a54a3bd53cd66, 0x65428554a91821b5593cd6a, 0x9d43aa9a0c3e5c83, 0x1b3e875458cad597d6a, 0x3af2184e9d82a1d33dd7d, 0x4ea7caa9a07e5d53, 0x10a5502131caa5d59, 0x27536d55c77950d6c4d7e,
0x3a2cab42b8ea9597934, 0x2750eaa689bfd7d7e, 0x4ea1d54d03fd7911, 0xd8b952c3a11d7e, 0x1bb01c2d1d81, 0xe96117a1d82, 0x815bb50230d542b211d7e, 0x9d43aa9a07e5277,
0x2753f54d03fd7c83, 0x4ea7bba9a31ed20d7d, 0x46bbaa7e6ebb94219d91d7e, 0x100000000000000ff21bbaeab43aa6f2d775552dcd83, 0x4ea7ea9a07e5c83, 0x825bf5929ecedb767d53, 0x55a5bf592bd84edb76a5d7d, 0x104b63929e56c3aaf6d1d7e,
0x655a15b9750ec76d57b54dcd7d, 0x138c2b72ea68c7bb5b4cd7d, 0x80000000000000028da48a96dd7e, 0x2694ab2054b2f6ff30d83, 0x4000000000000039ab9753756765ed4c6e10d83, 0x9a579b3777642abf30d84, 0x100000000000000e71aefcba9baa6fb27b553ccd83, 0x9d45a9a107e5d83,
0x23301d251d84, 0x9d45a9a07e5c83, 0xfda8b503e381d7d, 0x7ed43aab891ec4d83, 0x2a1d54d03fd7d66, 0x543aa9a07e5d85, 0x3616fd554a11bab5523d86, 0x200000352a6faaa94231d523d86,
0x545a9a07e574f, 0x138d7574584bbbd91cd86, 0xb5415aa562a81c52d87, 0x1b0c2a928003d88, 0x2d1432b3af55486a6002d89, 0x403f52a193a2accd8a, 0x2ad6865552b555bb50d4e55a0b654150d8b, 0x52aa90d6ed4faa6aab636a96654150d8b,
0x153e55408479fd7226, 0xa9f2aa78cffdb2d35, 0x54fd5b166cd3fdd1d8c, 0x153e5540479fd7226, 0x153e55404ffd7d35, 0x5aaabb2af53f5521a5a92ed8c, 0x2d549e5566dce7654321d52ceed48, 0x2a7caa809fe5d48,
0x543aa809fe5d80, 0x153e554079fd7226, 0x11a0000f22eaeca9e51caa5d8b, 0x4e35d5d9552ca5bdaacdec7e9, 0x153e5540ffd77e9, 0x54f9d16a5d35, 0x2a7caa81fe5d66, 0x2757c855277591aa5d8b,
0xb5415aa53eb76a1aecb45287e, 0x2f2f0c03d412d8c, 0x46aa1d54079fd762d, 0x4ea1d54079fd7226, 0x4ea1d540ffd7226, 0x9d43aa81fe5226, 0x543aa80f3e5277, 0x3f6a6daab8672dc462d,
0x543aa81fe5277, 0x400012aaf0bdb866768562d, 0x2a7ea809fe562d, 0x545a809fe5686, 0x271842eea59499b557c7e9, 0x20000d5785dec51ef6787e, 0x1d12f6b218cc1b0cbfdc911, 0x2f6b2057649552dca82,
0x80003ed9f5527abd869d33dd48, 0x9cfab2bab218ccb7b557cd48, 0x2a7ea81fe57e9, 0x40001f4102a5f19836f6b26087e, 0x80003cab4b7eb25f198f77e0a5f, 0x1f56dafa8bf6ab0d53, 0x40001e55abab7eaaa5f1996f6b6087e, 0x1d020e152c3a60a5f,
0x76d45a81fe587e, 0x9d45a81fe5226, 0x20000037ed45aaa9437c81c83, 0x4000006fdabffd554be52ca91c83, 0x49000002b45aaa9437c81d83, 0x545a81fe5226, 0x80003c8baba07781277, 0x2753f54d28f2b77e9,
0x8000003df69552d80d, 0x2753f54d29eb77e9, 0x3ea6854fb990a9cc83, 0x118c0f92dd83, 0x4ea2d4d29eb7d85, 0x128036afd86, 0x800002d642a9296dd8b, 0x9d4fd5013d2062d,
0x4000037d544a92196dd8b, 0x2900c2d1d8d, 0x19568552a6fb8aa192aa9cd8e, 0x9d45a9a53c462d, 0x3ea694fb3793cc83, 0x11b9292cdd85, 0x545a9a53c4c83, 0xcfce8499d5a7b53ccfe,
0x54fd5340c4cfe, 0x545a9a12e44d0e, 0x545a9a106b7cfb, 0xa9a0e550c52a9cd0e, 0xcab42a0751c12a9cd8b, 0x275786fa81bd50a9cd6c, 0xa545a95be044d8b, 0x432b3c94552dd8e,
0x545a9a06b7cf3, 0x8ec1e96dcfb, 0x104a0bd581d6c, 0xa8b5340c474f, 0xa8b50116c4d8f, 0xa8b5013c4d1a, 0x545a8d06f5d0c, 0xa8b51a0c4d30,
0x545a81eb7cf3, 0xa8b503c4226, 0x554077d2c152db33, 0x153f54df2c50add39, 0x2a7ea9a51452dd39, 0x4d0849e972950fd4b, 0x2a7ea9a51450fd4d, 0x5556328e355ccd8b,
0x214a8aaa695ad7aacd90, 0x2a7ea9a51457d39, 0x1b19fa005d91, 0x54fd5011457b33, 0x9c6a105197a4f18a, 0x4e350849e97a52bc18a, 0x54fd501142f18a, 0x42e350e84d28aa197cc65,
0x3af2184f96ba14dcf0, 0x8d54f08767ae9d5d597cc65, 0xa9faa02281b33, 0x4ea05f960ddbcc65, 0x4ea2d4d28a96fcc8, 0x9d45a9a5142fc65, 0x37a2ffbc06a4fd0a, 0x2a2d4d28a96fd00]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x545a9aa1142fd31, 0xa54a3a9a5144dd0b, 0x545a9a5142fc83, 0xa8b501142f810, 0x9d464a9a51457934, 0xdca9c21225427c83, 0x11aa8b534a281934, 0x1f5912aaa59dd6dc83,
0x13a8b534a281c83, 0x27516a02281d00, 0x7d4d3183a1597d0b, 0x44a427b31add64a3d10, 0x11f7ea1d98c15559d6dd10, 0x400000a596fd43b318b25ccd0b, 0x1516a02281d0b, 0x150bae2806d10,
0x11aa9faa695efd0add31, 0x52fd48e905d33, 0x8c1d5375554e795d09ed39, 0xe9aaa9ef6bf52ff85d5a, 0x8d54ab77534ab72fe5b1ed6b, 0x8d54fd534af7eccfd6b, 0x11aa9faa695efd0fd39, 0x54d56d52424a54e0d92,
0x200000000000003c6a356ea9baaab97995b1fac6, 0x5416bd95252b4e0d93, 0x11aa9faa695ef2cadd94, 0x11aa9faa695ef6add31, 0x3eaaa55bba9bb2b72fe56ed31, 0x4d556c571406a4fd95, 0x15355b5effc252a54e0d92, 0x11aa9faa695ef2cfac6,
0x11aa9faa695ef6fd31, 0x75d60933985cdb61d39, 0xb5415aa562a9c502d6b, 0x803554aaab552a800632b, 0x8078aa715746c337, 0x5554aa7d579795fa1591fd92, 0xfaaa95547aaf3b205655c6a71d93, 0x23553f54d2bc11cfd92,
0x29552abd54aa7154e2a42cd93, 0x23553f54d2bc1cfac6, 0x8d4edd5375555259350dbcd1c, 0x23553f54d2bc5fd1c, 0x3a52546b6d4ed1d31, 0x151aa6b60d7b5f06d22, 0x2753f54d2ba411cfd22, 0xaceaa832aa9095554ebf27d25,
0x2753f54d2bc11cfd1d, 0x13a9faa695e5ccfd22, 0x2753f54d2bc1cfac6, 0x9c11bdfba372cbbdf9cd1d, 0x2753f54d2bc5fd1c, 0x2753f54d28fb0fd1d, 0x193ba9bfc8fc72a0ce5554ac9bacf4c0, 0x64eea6ff3ea0caafbcc6a55590adbacf4c0,
0xca9eeea02083d25, 0x2753f54d28f5f4c0, 0x6d75656565eaa91aea98d43aa46705, 0x82d52bd52a9c502d31, 0x4ea7ea9a5090f705, 0x3f276ead846fea5999db7537e9, 0x8d543aabceeb9bb8e6f71f132, 0x4ea7ea9a504f132,
0x100000000000000059b015183d4c0, 0xab54b2f52c86593e644ce5c5, 0x2d52cd954b3e59d92d66542ce5c5, 0x414aac9d2e29643ceeeecce624, 0x8259932a95cfcb3b2d5bd959d7532ce5c5, 0xb8259b2a967cb23f6541d0e624, 0x412cc9fba8cdcfdfe765ab65597775359e5c5, 0x1795d95579cef4fd64c65c84a0ce624,
0x40000008644c1bc, 0x190016aa656a9000025b, 0x10ba9615f7956af2cf1be, 0x10ba8b534ab57eccf1be, 0x55525a5f238d435c5, 0x13a8b534ab57eccf1be, 0x27516a6956af2cf1be, 0x27516a6956af6f1be,
0x27516a695ef6f1be, 0x2000001ad4c5c5, 0x23552a7d4d29e742a33336, 0x171aa9536aa697bf52a33624, 0x200b5016a0c705, 0x23552a7d4d29e5aa33336, 0x2aa242d2aeea4a549c624, 0x2752a7d4d29e5aa33336,
0x400000000000007ca857f52a755546b9969c624, 0x4ea2d4d2bc1cf336, 0x4ea2d4d2bc5f1be, 0x9d45a9a504f624, 0xa8d955f7495526397b9c87c, 0xa8d955f7943b597aac89f, 0x4ea7caa9a5783387c, 0x19b3975ecd2b450e9c8cb,
0x214a824ef4a0eedac8ff, 0x541baea8d692a4170c65, 0x3f2a53abba92a52c73cc8, 0x2752addd4dd92c73cc8, 0x4ea55ea9a578338d4, 0x19514abaadd52a9576417096e, 0x2753f54d2bf47396e, 0x4ea7ea9a578338d4,
0x2753e554d2bc7d8ff, 0xc855900eae9e90296e, 0xac0973b6e76bae4a42aacaacac6, 0x2f2ca94afabae48dc2aacaeac6, 0x1f952ae554d23287ee258, 0x155684c6e95bd7aaccc8, 0x4ea55caa9a57848d0, 0x94332b2b93f574f489d0d02,
0x42155593a9d4f5e55754e54e81908f6, 0x945555827d5d005d17, 0x255593a9df5cdd5754e54e81908f6, 0x4ea7caaac65784d1d, 0x4ea7caa9a57848d0, 0x131a92e3b908ff, 0x4ea7ea9a5784c8f, 0x275b3554d2bc1edcc8,
0x12aaa957c32639b28ab24aaacd1c, 0x15d4aa840c52412d1d, 0x4ea50d54d2bf473a22, 0x9d4a1aa9a57833336, 0xca8bb5532f6552593cb9ca22, 0x6d54d2328677aacae0, 0x655afb5532f643f93ccca22, 0x24aa82aa6954aa6b4bb9ccc8,
0x9d43aa9a5784336, 0xacab542720ad048d0, 0x9d45a9a57841be, 0x138cbbaa69552a194bb9c336, 0x3f3f2dd5b0eb954b332d5708cb, 0x9d4ab95534a0138cb, 0x7e4edd5b0eb954b332d5707e9, 0x9d4f95534a013336,
0x9d4f77534a037e9, 0x1b7d75525f547299b55d99d5fd87c, 0x4ea7ea9a506d87c, 0x9d4abd534a03258, 0x3610aaacfca9d4f5e55754e548d90668, 0x9d4fd534a03258, 0x15550eaa6ce8fc3bd336, 0x13a8b534a013336,
0xfa8136e7907e9, 0xca8055490f9e54189f, 0x13a8b534a031be, 0x150996db55d7d4d62d, 0x4ea7ea80bc1ed62d, 0x9d4fd501783362d, 0x150ee13d5a55257f9c5a1, 0xa8779552521f5f93f9c890,
0xca9ac1d52521f5b593f9c890, 0x21aa1ef5765434ad438cb, 0x4ea7caa961544e8d0, 0xcab4177524fd2fb6b2a348d4, 0x9d4fd50178462d, 0x9d4fd50106d87c, 0x5564aaad95527755499531cbc8d4, 0x32d5938d5b2aa59d54aa19531cbc8d4,
0x138d5b2aa59c13f95359ac8d4, 0xeb49552ceaa19bf550c9ac8d9, 0x138d5b2aa59d4aaa19550c9ac8d9, 0x14ec83eaa2dacaa5e50c5901, 0x8aefaaea93caaeb7425973afdf902, 0x8aefaaea93caaebc36596afdf902, 0x54172aaa9555ea00390d, 0x5fb3af0400d90c9b6,
0x76d4f9550104f132, 0x9d4f9550104f8d4, 0x1d682d76c7fd1aac8d9, 0x320addad3b366413902, 0x159d92daaa9de6d6552f2cac34a22, 0xab55c66aaa9db595dd69b7f434901, 0x526aaa9db9557724d53e76f590901, 0x2aaa959b955339ca521b7eae903,
0xeda9f2aa020332a, 0x13a9f2aa02038d4, 0x13a9faa0203258, 0x1000003a806a7592f62d, 0x196abd43a92d6ac87c, 0x86eda8b55b55c653fbcf8d9, 0x3b6a2d40416fb9bf686, 0x76d43aa808d2cf686,
0x75d54a9f558755215faace80e, 0x4aaaa5557a875244e8d9, 0x75d543aa808d6f80e, 0x41006aeca869028d9, 0x4ae6a5550fa9dcadecaa424aee8d9, 0x74dcd466aa1f53b953caa42a2aee901, 0x76d43aa808d6f132, 0x1db196ed54b387f262c624,
0x405ed5494b5aab0686, 0x1db50eaa0203132, 0x2750eaa020332a, 0x200000000000001f45cba9635120bc624, 0x800003daf70ce0f80e, 0x4e37cba9670ce0bc810, 0x27516a0203810, 0x13187ed547386bf20bc8d4,
0x273187ed546a87f20bc8d8, 0x1bd287fd45b87f20bc8d9, 0x4e630ffa8087f20bc8d8, 0x6d64a97b552a76552597b9c8d9, 0x6d64afb5534af5f97cc8d9, 0xdac95f6aa02f5f97cc8d9, 0x10000000000060550c86a90828fb, 0x8200d528e9028fb,
0x2d285a314f50c8e902901, 0x860f6c8b55005308, 0x150eaa02031ab, 0xa8655543b33630ee8522ecac32a, 0xda8b519e03232a, 0xa803eebd41335, 0x80752c2a02036e0, 0x1b516a020332a,
0x1516a02036e0, 0x138ca91aef22cebfbc86c, 0xc8455555b57a005875, 0x11da9f2aa7333aed07894, 0x14a9495368b9, 0xe9bd24a7ed3ba14d8c6, 0x36a7caad874484894, 0x2a6b6a8d741e7c8d8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0xca9adab2aa67084ecae3d5932c8d9, 0x6d4f955b082848f9, 0x17a4c7536901, 0x1b0736aeee0bfe8790d, 0x36a7caae80cb78d0, 0xa43549e55756e4d8432b, 0x29b53e5575ca7d8432b, 0x5dcecd546ad3b5d72cea42aacaac0e7,
0x36a7caa8e7448490d, 0xaa554eaa356ca85554e28d0c912, 0x521ab75cdd565566e84988, 0x36a7caaaf4484894, 0x6d4f955582848f9, 0x2ab2766aa357a5cec0f5480f, 0x8a001d53c204a22, 0x1b53e556e6c2d58a08dd,
0x36a7caad8c2d58a0556, 0x6d4f9551944840e7, 0x6d4f9551c48432b, 0x36a7caa8c34b78ae, 0x6d4f955186840e7, 0x36a7caa83cb78ae, 0x6d4f95507840e7, 0x400000000000000d520f7ac655368d0,
0x24bd86ab1ecc8d9, 0xc9c8cf6bebb61ad4c67c8dd, 0x8f9568f54aaae2dc72d625, 0x36a7ea83cb7625, 0x19573974d6d61233ecc881, 0x426a354a9a18391ecc8d0, 0xda9eeea61008a080f, 0x400000000000007ca9bdaef48cb9555949c8a5,
0x6d4fd51c48480f, 0x6d4fd5078480f, 0x6f46a0b08bd1cc88f, 0x497039db015368d0, 0x2a7caaac48778dd, 0xa8d9554843a15999955978f6, 0x54f95500978ae, 0x13980a34818dd,
0x74d554f1bfebb2ab2a1767d3, 0x155697428018f6, 0x2ad1caaac245d8f9, 0x552aa7551ab4dd6dd5e28d0c903, 0x55a39555e800668, 0xe9c9f41773aab3a14d894, 0xc9be9aa9f43f6e75567421903, 0xa9f2aa380032b,
0xa9f2aa0030f4, 0x32aa6756b80b91ecc556, 0x10140001e54d6b6e91f421a81620, 0x20000020000035e197b5959d4ed4aa5557c668, 0xa9faa0281277, 0x6432c8fc61b192abf49eb9c620, 0x3209be9c83538c0ab0e668, 0x2a7ead80f7215,
0x155682f7631b2153ecc620, 0x54fd5b006215, 0x74e4e1d7753f6e4a6e55936620, 0xa9faa003556, 0xab4a1be381620, 0xbd7e957625, 0x150a19bb2cc99f4a1f0c668, 0x1687554f291864b365084ce7d3,
0x76d43aa813cf50e7, 0xeda8755020d50e7, 0x32a6b06af972a49c668, 0x1db50eaa0403132, 0x1b50eaa04037d3, 0x6e4c39523ecc881, 0xd8cb76aa635e53b232c894, 0x1b50eaa003894,
0x150eaa0038ae, 0x94048aab3b2b552c80048d8, 0x12809275eddf54d54b2192a96d2537e9caacc867, 0x40493a177d5355bb90ca4b697f37e9b9ccc809, 0x36005494069d000867, 0x65cd52c2a552ba7cfd508cf, 0x20245559d95aa96401d068d8, 0x87a5434b40094c31f,
0x400000005921b9da9aaddc865205d420e9b9ccc809, 0x40000244810c8e4, 0x238091554b2b5529c2a00e08f0, 0x13b5355bb1d4697d4b34809, 0x3a2e7c948ab21958cf, 0x1f5aaaecd855543200e8d4c0ed, 0xeaba8b503a01531f, 0x76d45a9aba015668,
0xeda8b503a015668, 0x55aee7eeb7670a9848cb735500ed, 0xeda8b5020d50e7, 0x7d4d60e4ecc0ed, 0x2f2bf6a51fa42b3bb36f2a172c123, 0x134d552fc8dd2e1ecc31f, 0x86fb7eaab9751d65caa33cdecc668, 0x1db516a04030e7,
0x1b516a0403123, 0x20ce86f839d2f132, 0x27516a040331f, 0x1516a0403123, 0xac940597132, 0x8ca9592b5de4591fbc668, 0x8cd607ecc74f, 0x800000028d54a4ca55237d3,
0xe8b7d928ef64e351ecc7e9, 0x3ad6a5453097a15c809, 0x1db1aae5d4f0d817cc831, 0x1db516a0030e7, 0x27516a003809, 0x1516a003668, 0x2000172add55390e8647aaeaaa515755cd542527d3, 0x941bb22a6740795002139,
0x20000735dcc32aeaf23d575590ea95755cd542520ef, 0x27ae87461950c8d66f4192ec25213b, 0x19b9f2ecaabaea9ded5d67367659, 0x400000ddcd5de6d41d57559085f4c366aa119fb0ef, 0x55baaee76f2af6b5957d2dba82eb612fb13b, 0x26aeaa556c3a197abe9209425266c, 0x9abbcf97755d56576dfd4d672119fb0ef, 0x10e40052ceb273,
0x9aecf976555d7576dfd4d6736e30b0ef, 0x2000383ababbaaa721d0c8f55f4a2855cd545266c, 0x4000735743aaa721d0c8f55f4a2855cd5425266c, 0x2008210a556c2d5ea8e25cd54527d3, 0x20003a92ad0a9c8655ee47aaeaaaa1d52855cd54215266c, 0x2000592ad0a9c8655ee47aaeaaaa1d52855cd54215266c, 0x20b57665403aa0037d3, 0x556de65ce50001d5414831,
0x9ababb2aab6bb2a91ea8e2655421527d3, 0x82096541aa003868, 0x9aaa99555395d9548f55d5554228565542152139, 0x1f0c2a2c800037d3, 0x20001a1de57655d7c7aaeaaaa1d52855cd542152139, 0x2b6f32e72800e535541466c, 0x1525754aaab6bb2a97a8e507554215233a, 0x29094c9400b5002655,
0x8e7cbb2aaa6538554d67364b139, 0x426a80d5d52b13b, 0x2706dc2001fd, 0xafcbb2aaa653855d67364b139, 0x827501aa51fe, 0x15f832aaa65855d67364b33a, 0x49054dd5670dac6b656, 0x11c87baaa67bb2bacc60cb65c,
0x11cf975dd54cb0abacc64b65c, 0x86fbb60d95d663d2cb66c, 0xafcbbaaa65855d67364b7d3, 0x1056a0037d3, 0x8e7c195572ed855d67364b139, 0xa42a12c9a86914a55659, 0x8dc2a150c9ac2a9681831, 0x11cf832aae5855d67364b139,
0x15f832aae5855d67364b33a, 0x19bfb03754b4a55831, 0x8e4fd573dd95d6736e1b86c, 0x11cf83aae5855d67364b139, 0x15f83aae5855d67364b33a, 0x29097755cb0abaf40b65c, 0x2370a856665c750cb5424b66c, 0x4659dedb6d4a5d56cecb87e,
0x239f0755c1b0abaca4b139, 0x239f0755cb0abaca4b66c, 0x2bf0755c1b0abaca4b139, 0x2bf0755cb0abaca4b139, 0x4e0d965736ee133a, 0xafcbbb60d965263776b656, 0x57e0eab961504c64b659, 0x6c6d4a8f61968165c,
0x29097755c1b0aca5425565c, 0x1241011217d3b66c, 0x3eb2e9c39768ca0f87e, 0x57e0eab961504a4b139, 0x57e6ab961504a4b65c, 0x2d16a00388f, 0xa4d54aeafe018a4, 0x4e6d41d5934aba854ba55d558a8,
0x292b4326a9757f2878cf, 0xcda83aa1aba854ba55d52b8a8, 0x1f07547b0abacc64b8d8, 0x7565ee5504c11cb8f0, 0xa4add597ba965637b52b8f9, 0x1495bab2f750aca4c64b8f9, 0x151d4e03903, 0x3e0ea8f61504c64b8f9,
0x322d494da9cc5b90d, 0x1f356414abacc64b911, 0x33e73ac8234c60cb912, 0x7c1d5021504c64b659, 0x19f07547b0abacaa2b8a8, 0x8e4309242ba4d8d8, 0xacbcea03913, 0x2390c27dfaa61b2f915,
0x4273e50912af6791d, 0x12415b82e18493920, 0x33e0ea8f61504a4b8a8, 0x40000000000000007a9291c0ea12b920, 0x2000002000000000008000079542a1dd5934ababfbf86552930, 0x2000000000000000000000e12159280647c3, 0x12a8543bab2fb0abad424b930, 0x3e0ea8f61504a4b8a8,
0x2b3e6ac82915452b930, 0x7c1d5021504a4b139, 0x6472ac942a14a55939, 0x3e6a8f61504c64b93f, 0x7cd5021504c64b911, 0x24940dd49d53f7d3b953, 0x326fac8ab6fd53f2ecb95a, 0x5ed41fab41aa12b964,
0x3e6a8f61504a4b93f, 0x2b3e6ac8291544b930, 0x7cd5021504a4b65c, 0x151d6602930, 0x1075f6383953, 0x7cd502114a4b95a, 0x9cfa67564c77b52aa83258, 0x134b21b52f528e902965,
0x7cd5021124b258, 0x3e6a8f61504a793f, 0x17486f2bc965, 0xa42085c1750a96ce3c1fd, 0x5210755c1b0abce3c1fd, 0x3e6ab836150a71fd, 0x3e6a8f6150a796a, 0x9d5dbe1054a0f96e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0xf9c759007987, 0x293f9770555b714a0f988, 0x3e6a9aa1504a7988, 0x7cd5021504a765c, 0x86e6bae39d5c12a72ef761, 0x55b2d58285d5dce07cad99e, 0x2af7d0dbd9eca3abb876756d42b50fac128, 0x1bff7ab8ea150a553128,
0x1bff7ab8ea150a55128, 0x400000000000007a5aa7b252182334, 0x5aae15908ab205336, 0x10c85742b2a90aaaacabce7761, 0x37e6ab8ea150a7128, 0x156b42b53eecbc761, 0x20000000000001f29b2efad8d657755fd67d6521cad5ed, 0x40000000000000fb2effcaebabb7f55d7656a535ed,
0xeffe8d5cb0a9a9e935ed, 0x20000000000000001610214d887, 0xffbd5c750ab9e71be, 0xadc014cbc5ed, 0x102159680799e, 0x100007fb2eb55c34bd4e79b3, 0x3e6ab8ea150a71be, 0xa8ecdfb35dbd2bc9b4,
0x4064132d95d46b27be9d669e9cf, 0x1f355cb0ab9e79cf, 0x3e6ab96150a71fd, 0x10c855aeeb20aaacaabce150d5f2, 0x8dcef77ab2151eaaae61b79cf, 0x2190ab75641550abce51c5f2, 0x4321525641550abce51c9cf, 0x3ebf4a800f4849eb,
0x37e0ea9aa150a75f2, 0x37e6a9aa150a7128, 0x3e5164a6e7592aa8f55a7ea4244e5, 0x1f06554d5d550a71ab, 0x1f0754d5d550a2d4e5, 0x6cb6e76eeb22aea9f44ac761, 0x1f0754d5d550a71ab, 0x100007fb1aa4aadbabce74e5,
0x41b2d7caa84b50a845f2, 0x15895502a45aeaa4a08bb, 0x22555720e65545aeaa4a09cf, 0x3e6a9aa150a7128, 0x80003fd8f72a35caeaad4eee11be, 0x200000000000003feca1d775265555575ba2d4e5, 0x3e0ea81d550a71ab, 0x52737508a12a644e5,
0x19b4deb8a709536e5f2, 0x7c1d502150a71ab, 0xfbfd55431aabce3c4e5, 0x7cd502150a7128, 0x7cd5021127128, 0x3e99d5794baaccab4c6e1b1ab, 0x6fd332aae0baecadca71ab, 0x85dd02ab24811fd,
0x37eadd573ddec82f2ee1b258, 0x6fd32eeae0baec974ae1b258, 0xdfa65dd5c175d904ae1b258, 0x6fd33aae0baecadca7258, 0x437e53b956954a5d2ececb4e5, 0x86fd42772b60bafb825772cb5f2, 0x86fca772ad2a94ba53b2cb86c, 0x852a0085543bd958a8,
0xdf832aae0baecadca71ab, 0x157776800cb32b, 0xdf83aae0baecadca71ab, 0x5f743aa0e2416e258, 0xf83aae0baecadca71ab, 0x8525dd1dd666646e5d2f5f2, 0xf83aae3aecadca71ab, 0xb9564a3e414ab20656,
0x4568a60b9ea7d5df5f29008f9, 0x100000000090000000000706ecad8028f9, 0x86a75280f08493f, 0xf9aae3aecadca796a, 0x2ab2aa4aaf9210aa0c9eb, 0x5c01cbe4aaf94a86a4e, 0x401cbe4aaab94a86a4e, 0xe942ceab2aa4a8c99908a6a54,
0x1f355c75d904a796a, 0x4321528556450cab4a7a63, 0x86fcbbba2aeeb4aa5a69, 0x412ca8075764bd0292a71, 0x8000000000000000000786eae81e6ac6, 0xdf832aa6aec974a7ae1, 0x1bf06554d5d904a7aee, 0x6fd4b3aa6aec974a7b2e,
0xdfa96754d5d904a7b54, 0x42fd0ba05b7b, 0xdf9ef56455d24aa5912, 0xdf83aa6aec974a7a69, 0x1bf0754d5d904a75f2, 0xd84bb2ab36b5d3704aa5912, 0xf9fba0574dcba53b2fa69, 0x400000000000000054e5d95db0daa9bcca4a0ad8a4,
0xfd84bb2ab36b5d3704a78a4, 0x11e5dd6455d24aa5912, 0xfa6754d5d904a7912, 0x1fb0a84ee556455d3704a78a4, 0x3629dbbac986ba6381ae1, 0xeae8ba022bb2e, 0x1f0754d5d904a71fd, 0x272329564a15f704a78a4,
0x1bf52954d5d904a7912, 0x3e65ac93e381a63, 0xacaa81904ba1a69, 0xdfbfd65415d24aa2bae1, 0x4293ccb8109b825d5cb54, 0x1bf354d5d904a7912, 0xfd942ae39154281ae1, 0x1f354d5d904a7a69,
0x1bf355cbd904a7b54, 0x33212a5649f1ca0fb7b, 0x432150a9564a597704a0fbad, 0x1492559280b0be0, 0x124a90bc66381bf4, 0x37e6a81d904a7bfa, 0x410a74852a9d2adc00, 0x1f355cbd904a7b54,
0x3e6a81d904a7a69, 0x37ead95570acda955a7aea2b0ef, 0xdfa966555ca352adca70ef, 0xdfa96755ca352adca70ef, 0x6fd4b3aad7b550ab4aa2b659, 0x6fd4b2b2ad0abfadca7831, 0xdfa96755c752adca70ef, 0x1bf52ceab8ea504a7b54,
0x1bf4ceab8ea504a7c01, 0x7ede5c6feae3dcbd85cca92c06, 0x37e92ab8ea504a7a54, 0x2e28d4281c08, 0x10a5329b91afbadcba1c3c, 0x5c2a15508d636eaca66c65, 0xdfa6754d52adca7831, 0x214a6656ff0d27c3c,
0xdfa6754d52ab4a4b659, 0xdfa6754d52ab4a7659, 0x170a85543aebd7fb50d4ae1bc65, 0x1bf4cea9aa504a7659, 0x10a8642ad52865ed5a5d2fc01, 0x37e92a9aa504a78a4, 0x84e7ca772ad2add825d2cb4e5, 0x1bf56caaa4aa504a4b4e5,
0x1bf56caab8ea504a786c, 0x10a5476eea92afbadca7a54, 0x1bf56eab8ea504a7b54, 0xcaae81aa2bbad, 0x43212a5641b7ca0fc01, 0xdfab7556352adca7c65, 0xdfab6554d52adca73da, 0x1d5d0022bc83,
0xdfab754d52adca7831, 0x67ed6d64c676a6ea6e6b2a9d042a152a54, 0x1bf56caaac6a504a4ba54, 0x2190952b22fd833a0fc65, 0x10c8542772ab22addb54a3cc8f, 0x33f6b6b2633b5375379750ce8422afba71, 0x1bf56caa9aa504a73da, 0x10153e159280644e5,
0x1bf56ea9aa504a4b4de, 0x1bf56ea9aa504a73da, 0x5a29644954a74de, 0x2955daaaaa83704a75f2, 0x1bf5254d52adca7659, 0xae807e2b831, 0x2190a852aaaa10addb54a4b915, 0x37ea4a9aa504a75f2,
0x37e6a9aa504a75f2, 0xf82aaaaedb5295dcaa5659, 0xfab55555ca352adcaa5659, 0xfbc2ba27ecba7b2f6f3, 0x1f5a85744add827b2f6f3, 0x116c25428186c, 0xfa96755c752adca70ef, 0xfbe6427ecba7b2f659,
0xfad43a71d6d5c1bb3b2f6f3, 0xfab755c752adca70ef, 0x1fb285642e3adabb54a71ab, 0x1f56eab8ea504a70ef, 0x6c259d559b5abcbadcaa51ab, 0x6c25dd59b91afbadcaa51ab, 0xfd856652b22fd8277f659, 0xfd8542b3ab22afbadcaa51ab,
0xfd8543bab22adabadca76f3, 0x6c0eac8c1da2b87e, 0x1995ad7dcb29d2bc8a4, 0x1fb0a856756455b5704a0f1ab, 0x1fb0a856756455b5704a7912, 0x36d2eac825a2b915, 0x1276ee540a94b29592bc96a, 0x7ec253b9559156d5daa556f915,
0xdb459280596a, 0x1fb0a87756455b5704a0f1ab, 0x1f56ea9aa504a70ef, 0xbaca12be3811ab, 0x292ac6e0001fd, 0x3e6a9aa504a70ef, 0x5e426ac83c6933da, 0x1483b61ca852aa5dd35f6,
0x6fcd502504a75f6, 0x2b66785cb50a554a93659, 0x7c1d502504a7659, 0x13b298014e536f3, 0x105bf678642a9d2ad912, 0x10fbfd5c3d0c8552936f3, 0x19b01aa53915, 0x2e0290a83988,
0x7cd502504a75f6, 0x37e6a9aa14aa53659, 0x7de4bd4aa565c, 0x32329564a150b3a7431f, 0x37e6a9aa14aa531f, 0x292afd564bd4a75f2, 0x8000000000000005d590a95fd5a15d294a66659, 0x852a095256e7a06f3,
0x1527cba0939, 0x3e6a9aa14a70ef, 0x7cd50214a75f2, 0x214ab742ca9b85595c5f6, 0x400000000304caae56bdb946a4d82659, 0x2b764caeb4053cc6f3, 0x56ec0ac8415d30d9270a2b, 0x1000000000bfb2b755c75d314e7a2b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x290a87755cbd3054e7a2b, 0x429025dd72fba30a54, 0x1bf0755cb3d678b7, 0x292943261ddd6b93cca69, 0x200000000000000ea1df42a842acfdda71, 0x1fb2b6555c75b5054e7ae1, 0x1f572b575a15f094e3c935, 0x152cc8249bba31afecaee,
0x1fb0ab755c75b5054e7659, 0x1f0755cb3d67659, 0x10410eca08f528b7, 0x43cd3acab4f2a04935, 0x21370a96565409b9aac19d1c8b7, 0x3be90aaac6314e7a2b, 0x3be92aac6314e78b1, 0x3e0eab96127659,
0x1015a2aa7caa91ac8790d4c888, 0x15d7019283828b1, 0x87aea73fb6aeb2b253c927fd50888, 0x6fc1d502127888, 0x7c1d50212781d, 0x85a397241211cc8b1, 0x10a5473e3745d5d1cc8b7, 0x2a109ab22afad2a5c8e8,
0x128f3365ad6ae91acc94c, 0x15bb0f6aaad3bdaf41a2b, 0x7cd5021278e8, 0xe8108096f37e1a71, 0x3ad28448c1fbf2fa71, 0x8dc2a159d571d41c0b14, 0x426e150965c6507f630fb54, 0x426e150eeab8ea36c0b14,
0x273eadd571d403b14, 0x84e31b9292fb54, 0x10a94ba17955af9f61fbd3, 0x85542a1dd571d43840bfa, 0x37eadd571d403bfa, 0x37eadd572c03659, 0x10c854b6f2003c37, 0x3a04ef7451b826e92cbc8f,
0x75642a1d9559141c840a71, 0x84dc2a1dd591543840a71, 0x273eadd535403a71, 0x124ad036b8c0cc8, 0x95abbfa3486574cbb54, 0x150c8aa36c0cc9, 0x21550a87432ef50e157fcc9, 0x37eadd535403a71,
0x6fd5baa0403659, 0xdf83aa0403659, 0x56eca10950a776d888, 0x56d65dd3dc28c0a71, 0xf83aa0403659, 0x4929655541183f61f888, 0x52150d8cd50757f888, 0x1485437ea041c0888,
0xf9aa04031ab, 0x4e46f612a14a55888, 0x367ea9aa114aa61ba63, 0x27f3ef2aa55f999196e553f5a74, 0x367ea9aa14aa61ba63, 0x109bba791af8e55375ca74, 0x367ea9aa14aa6431f, 0x4257d5d1aa14ea1ba63,
0x1d020748c12adbd3, 0xae9b943baa35a85ee537cbbfa, 0x40000000000000006835706e6e92cbc06, 0x10cfbeaeea8d6a14a6a1bcc9, 0x8fc16a823002cd9, 0x367ea9aa14ae431f, 0x1f57f7996dcccd95ee57f2bcc9, 0x27aafef2aa55f99968e553f2b273,
0xfdfbeaeea8d6a14aa61b273, 0x8b21d953ad7ceba5592bc781, 0x98af2abb2a75af8e5592bc781, 0xfdfbeaeea8d6a14aa64273, 0x2a57d5d1aa14ea1b8a4, 0x27ea9aa14ae4273, 0x4cfefabbaa35af8e556bc31f, 0xa94a10912d7c31f,
0x10cfbeaeea8d6a14b238a4, 0x2aaa0b7c83a63, 0x4c0000001000cc9, 0x27ea9aa14a7781, 0x45a9aa14a7888, 0x10cfbe8565740fb6a648a4, 0x29f7d0ea9aa0cea64334, 0x80000000000000f0c95dc3aa35aea8937bc336,
0x27ea9aa12e41be, 0x200000000000003c2d002a3defec273, 0x2000000001869728c2ea391a5437fa1c334, 0x80000000058dca1ba8d6d9d7fd569c336, 0x1000000000b1b943751c8dabfd57c334, 0x148d51d92a15f7d57c7cf, 0x2192e87546b516d4f23334, 0x864add3d974c153cafec64f,
0x200000000000003d764ad7751ddda84aa6b91acc5b8, 0xaec95baa3787aa791ec5b8, 0xaec9400592dc64f, 0x2192e87546b53d4f23334, 0xacacec875dd46aa35029557c5b8, 0x2483f41f9d2e8057cf, 0xeadc3aa357283aaeb1acc7cf, 0x864aeebaeea353a8aaaa993cc5b8,
0x2192eaeea8d6a0cf23334, 0x27ea9aa127334, 0x24aa862d555421538641d0e5b8, 0x45a9aa12e41be, 0x1005d1e900010cc1e8, 0x9e4b977d56e6d60b0cc5b8, 0x45a9aa1275b8, 0x292eaeea8d2e14a4b7cf,
0x2a632aaed6410ad6abc8b0, 0x14fbeaeea8d2e14a77cf, 0x100000001a35eaa566d22ca4b8b0, 0x6d7aa995bbb5d93e838b8, 0x8e46eea995bbf286a5df28f2, 0x8d7ab7eb36929f54aa58b8, 0x109af4b3a14fe954abc935, 0x87e1534021f83998,
0x42e35bbadbced87f4cbe954abc935, 0xa9b2135bbaa74319c6554abc9cf, 0xa4bab7ea34be925533dc8b8, 0x149756fd46970a5533dc8b8, 0x149756fd46970a573dc8b8, 0x8b50214a78b8, 0x53efa15955395c85eb7a78a4, 0xa7df43aa33c843eb7a78a4,
0x17593be56764159f28f2, 0x525d0aaaab89054e7935, 0x149743aafa97f054e78f2, 0x14fbe87546973d4e78a4, 0x29f7d0ea8d2e0ce78a4, 0x14977fd4693bd4e78f2, 0x292effa8d2154e78f2, 0x8b50212788d,
0x116a0403123, 0x9cf9aa69555b76e1b1ab, 0x4e7d5baaedb2bdcae1b8a4, 0x2152a875647d38255376b90d, 0x42aa129555f5a314a2ab911, 0x6fd5baafa1b2bdcae1b8a4, 0xdfab75461b2bdcae1b8a4, 0x1bf56ea8c360dcae1b90d,
0x26842ca181934, 0x11d8f54d2bdca4b8a4, 0x1bf0754d2aaa54aa61b139, 0x492859cba5d2aab1ab, 0x23b1ea9a514ae1b139, 0x23b1ea9a24ae1b139, 0x23b1ea9a24a4b139, 0xdbc84f7aa5d86cb71aeb8a4,
0x290adbeea96a314a4b8a4, 0x200000000000000000000b2e8303befcb935, 0x129401f2e39cf, 0x4763d5014a4b8a4, 0x15517757cb663504aa2b920, 0x100000000000000d0aa84c7babef31bdca4ba2b, 0x2155097757de6314aa2b920, 0x42aa131eeaf823504a2aba63,
0x200000000000001a155098f757de6314a4b911, 0x2d1ea9a514a4b911, 0x2d1ea9a24a4b139, 0x33aa131eea96714a4b920, 0x5a3d5014a4b8a4, 0x290adbdfa9a6314a4b920, 0x42a52dfa9e314aa64a2b, 0x2193c6e39eb8937fa63,
0x42aa131dfa9a6314a4ba2b, 0x2d7a9a514a4b920, 0x1d029595efafca795a, 0xa42b6f7ea69dbfca33ba2b, 0x10aa84c77ea1edbfca0fa63, 0x2d7a9a24a4b920, 0x5212dfa96714a0fa2b, 0x10c84b7ea1edbed4a4bae8,
0x2bea5da4a95f3bb00, 0xfd84b7eb21af92575fb14, 0x1fb096fd64350e575adb14, 0x2a59950dfa96a1ca4bb14, 0x5af5014a4ba2b, 0xa43e3d55975d4b2957bbae8, 0x5af50124bb14, 0x134278ec3821bda,
0xbc80a59285bdd, 0x215854001bee, 0xfabccaeae83d189d2cbc35, 0x1fb0aeaeea9e3124bc35, 0x7c1d50124b90d, 0x2000000000005372877543b2aa964ae1bc35, 0x219f7058d4eabd2fcd9, 0x10cfbeaeea9a63124bcda,
0x5e5dc212639681cdb, 0x14fbeaeea9a63124bcda, 0x27ea9a1a4bcda, 0x4fd50124b3b3, 0xa9467f0290d, 0x8b50124bcdb, 0x8642a14a9a6314a3ccdc, 0x200000000003da1092faea5283cdd,
0x37ea4a9ae0ca7cde, 0x9fc84a9595d99dab3a0fcdf, 0x23b7a9a24a7cdc, 0x199550952a698d5ab3a17c65, 0x665542634a8766314a3cc65, 0x33aa13d74a9a6314a3cc65, 0x332a5f7d3c82ebb292ebfbcc0e, 0x1995509ebeea9e11ca0bccde,
0x151aa0070cdf, 0x3a534ef6074ca9cce0, 0x2d004ec95474942cce7, 0xee95492800070d7, 0x56546fa9537080005ce8, 0xa4aa9537d58433aeb2aa7aea3a4a14ecce9, 0x402e51a8aa1b8d403d6cea, 0xee94bb3a1edd004ceb,
0x2d1ea9a24ae4ce0, 0x8000000000000030957842f273b72aa736a3c84a14ecce9, 0x983d283c2104cec, 0x100115434a86900cf0, 0x200000900000000580b0bc9cedcaa9cdfb6664a14eccf3, 0x40043a309554614a862fd, 0x2d1ea9a24a7811, 0x2d7a9a24a7920]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x3a1d1caa94b1ca6a4a63, 0x3a1d1caa94b1ca66a63, 0x7540ea80df6c65, 0x810000000000000300a77bd1bbaddfb9e42a2ebfc215, 0x3a1d1ea94b1ca7215, 0x3a1d1ea8f1ca7215, 0x43af500b0e277, 0x10477f6dd086a5d2ad2fd,
0x21d7a8f1ca7215, 0x43af5014a72fd, 0xfbace92a5fd7b0d4a7811, 0x3eea5b74a87a10d4a78a4, 0x4aa15b74a872a10d4a7912, 0x20000020000035e11d3ae9481954, 0x20000079a148f21cea81a0f, 0x2928007b30a5e,
0x3f615b74a96a11ca3c8a4, 0x5215b74a96a11ca3c8a4, 0x5af5014a78a4, 0x7d561481308e5d2bc912, 0x7d5ca1481308e5d5c912, 0x7d5ca14a8da11ca3c912, 0x42729b0933825d72ca63, 0x8b5014a7a63,
0x197750fbd563aa84150fec01, 0x43af50127277, 0x4a519d4ab3c943bd2fd, 0x64b2195547ab2aba184aaccc1c9, 0x3a595aa8c2d1671c9, 0x25dc9d855d642eafb611f94c0ec33d, 0x3a597a87630d2733d, 0x3ad7a87630d2733d,
0x400000000000007ca9bdaef48cb0e9eab9c8c0, 0x1d6bd4bf6338a78eb, 0x25d7974b237757bd08dcaa61deb9c8b5, 0x3ad7a876338a71c9, 0x3ad7a87631671c9, 0x2a749453efdd33d, 0x40fd95d642eae70fca675ec89a, 0x3f65b7a872a10cce3c8a5,
0x3ad7a86d1670e0, 0xcf9c1c94c34d1c9, 0x3ad7a8f1670e0, 0x2528ceba119d554266aabd88b, 0x408642a4a9e114e3c88c, 0x2d7a8f16788c, 0x197750f8f5563aa84157e8a5, 0x964f72ae71d952953d0e8b4,
0x3f615b7a80aa954ce3c8a5, 0x15bf951dcaaa437eab2766a7794c890, 0x4ba5b2ac8dd642eafe7076494c8b4, 0x94d2ce83d0028b5, 0x75af50122d890, 0xb8e409342dd9c7736a6ea555790674e930c8b4, 0x75af50127128, 0x152dda5e3b552a64810,
0x5aa61d52160809d0e8b4, 0x10013c001d64008b7, 0x40055a9950016ad068e4, 0x8702552155470940841068eb, 0x80d56b400d5a0008fd, 0x10951aa655e555ffcab6f2fee3d0ac659, 0x74002aca803d68b4, 0x4faa97ca8555eb2a0bddd2c920,
0x2d1caa9435236659, 0x924aa8cfbaaa4caeccbc81d, 0x5ab55005236659, 0x5af5005236659, 0x20dd0cfacaaccc8c2050c81d, 0x2582da75d68d6400920, 0x2d549b95d646aab0acabc943aa11c81d, 0x5af500527659,
0x5af5012781d, 0x42d69da8c07550fc8e8, 0x8eff25afbae52a53924, 0x23bf8994ec8394c, 0x84d6eef7aa32a6d4a671bfc924, 0x4325d6a9e0cce3c88b, 0x13b51816a132924, 0x2b6bd7b5900ec8394c,
0x525d6a9e0cce3c1c9, 0xd9b9742ba93daaaad630e88b, 0x17b372e8575271bd4e32c88b, 0x3605d04fa500394c, 0xd8a7501127538, 0xd8b501127538, 0x8b50112788b, 0x84dca4a8da1054e3c336,
0x152977fd4782ae15ec5b8, 0x1502a77aa31f52d5509dd878, 0x5f6b777b955d705ddde73aec8f2, 0x8b50127336, 0xc94d28a68c05b8, 0x99cf72a7684377bbcaab5f9, 0x21370a84ee54ed0860abbcaab62b, 0x233acbdde4a7f2f882,
0x2190a84ce7928433fbff62b, 0x8642a14a9e0ce5662b, 0x149c6a7928433fcef8f2, 0x10c8542953c19c062b, 0x92505bd4a12aab8f2, 0x148542953c19c062b, 0x426e1509dea83e425694c, 0xc8c67500b6809,
0xa4a35fa86f764b57f94c, 0x118cea003630, 0x1192a00362b, 0x10aa84a952ac19c0630, 0x8a53c9547e194c, 0xccaa84a953c19c0630, 0x4324864d3d0174f94c, 0xa4633597ef4ee4b57f993,
0xccaa84c6953c240630, 0x14cc95afe1a757f94c, 0x2abab3252aa89d929c0882, 0x116a003630, 0x4326334f066d5f882, 0x4000000000316e02083993, 0x45ba960d42f9b3, 0x864c669e0c4f882,
0x864c668026d5fa0f, 0x400000000005a006a2a, 0xa42d0d42f534, 0x149477020542f845, 0x10c98cd0044f845, 0x9472ba82c5f882, 0x43251dcf02f6fa50, 0x10000000000000005a49014da99,
0x10c98cd004fa50, 0x10c98cd004c96aee, 0x128726459b0b54, 0x4273eafff631dddcfadb50c01, 0x100d1b86542c94c0e, 0x8dcc7a0863ccb75085b, 0x2137319a00982c01, 0x219319a00982aee,
0x10b5c14b421a8230249, 0x85a32a5e4ca8230ae4, 0x2e30f932ad979e3, 0x219319a0083249, 0x95d521bbfd829e3, 0x219319a003a50, 0x200000000000000129192fbe0e7635fae4, 0x250066fc01,
0x864c78026d5f741, 0x21608a1a821a0f, 0x45b9e0d42fc34, 0x75dae3d42fc37, 0xccaa84b700542fc8f, 0x10c98f0044f741, 0x10a3506d6282c8f, 0x21936860098276f,
0x20ea08a282cdc, 0x21931e00982531, 0x21931e008376f, 0x2190a526eebda0ca0e, 0x21931e00376f, 0x20000000000000001483014da0e, 0xcaa82b700da4a50, 0xc98f01e4a50,
0x15a820b5146caee, 0x19550560a2861cdd, 0xc98f004fcde, 0x275161b818230ce2, 0x1931e003ce2, 0x1498f58e0982b04, 0x5bbf73b2f76805c07, 0x12cea861daece61ecfce9,
0x54332aa187635504c3ae1ce9, 0xfd8547768a0982c07, 0x16efdc9456805ce9, 0x250c06adcea, 0x2931e020982c07, 0xa45b967784cf3, 0x9bc158ca03cfd, 0x2931e02182941,
0x1498f58482bd8, 0x1498f0c798285b, 0x3f6f6bb6562822e0, 0xa84532baa65619828aa, 0x7eca3bb656198229a, 0x2931e0098229a, 0x4a6954a695c37c8aa, 0x2931e180826f3,
0x12bb437b8285b, 0x2931e01822e0, 0x98f585816f3, 0x845bb5c0c2f8aa, 0x108b76b81818aa, 0x131e02819b3, 0x15bd5056e009829e3, 0x98f58e03a0f,
0x98f5806a7f, 0xdea82b7682982204, 0x5415bb5c1a4207, 0x9472b83c5f882, 0x131e0203207, 0x800000000000000d41586ed77861882, 0x74a04a9b85d9589d, 0x131e003204,
0x80000000000000000000185d5ad0470da423c, 0x1f905e640801882, 0x15b4358e18223c, 0x42eaf58227cdae1942, 0x4eaf58227cdae1942, 0x80000000000000000000186de0ac25e39e3, 0x158f58e0982942, 0x85d4482f51c3f9e3,
0x4ea2417ebdae19e3, 0x10d965017863a37, 0x158f58e1829e3, 0x46ea5aa813fcceee1a45, 0x23752e417b3fcceee1a45, 0x14a9720bd9fe6d75ca56, 0x366b094bd000af9, 0x23b2d42509fe6f4faf9,
0x4763d627cc3fa45, 0x8ec7ac4f982a45, 0x8f58e0982a45, 0x54d418f6551ce0fa56, 0x14a8904155ae1af9, 0x1535063d975e7d2fa56, 0x15357947b2ebcfa1a56, 0x8f58e182af9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x2723dae75507464246, 0xabc2a2807249, 0x427252dae790414f26f, 0x86c786f04c3f246, 0x10d8f0de098226f, 0x86c786f0c3f531, 0x66426aa979d0a8540c71aac845, 0x10d8f0de182845,
0xef9469553f538ded59e1a5, 0x11aa6febc157f51c2e6e76359e1f3, 0x2a6facd94157f51ce6e76359e1f3, 0x92924952b86a642bd, 0x2a6facd94157f51d2e76359e1f3, 0x47252c37826d5f1f3, 0x4723c37826d5f29a, 0x563c37826d5f29a,
0x4d59792d82aa156aad5c149e29a, 0x2038f6b80a02bd, 0xfac927b1bad47fa55e1a0, 0x1f59296d73aa83a54f1a0, 0x8e4a586f04c3f1a0, 0x8e4786f04c3f1f3, 0xac786f04c3f1f3, 0x2ad9d00aefa7e246,
0x1f59b0b6375a83a5ae29a, 0x113beb23dae755043ae29a, 0x2277d647b5ceaa08700f1, 0x158f0de09820f1, 0x1df28d2aa7ea06ad5f1a5, 0x742e80473e1555726f, 0xaaab53a17f1556be15529ac29a, 0xaca586f0c3f1a5,
0x2aa18b2355284b7aaa7e9e29a, 0xac786f0c3f2c0, 0x4aafb7822e1, 0x1dd550a80b82531, 0x159f1953260deb2e15ae6d7, 0x159f1953260debe15ae6d7, 0x229fe84bed4808270c, 0x1594b0de182531,
0xeaa85494b827e9, 0x1f1666d4aa49c6ae83d, 0x55416f1cc86d, 0xe85d00aed5230874, 0x2aaa287425ebe191cc26f, 0x158f0de18226f, 0x27568edeb2551c3f845, 0xada198b504c3f874,
0x13a7edc08018af, 0x271fb996cba096f8bb, 0xada1a4904c3f264, 0xadb2b49209828bb, 0x4e350c857dd643b9850286, 0x15b434920982286, 0x158f4920982312, 0xacd1986593b8562b,
0xac7a493e8262b, 0x158f49218262b, 0x15b430104c3f1f3, 0x2b6860209821f3, 0x200000000000000600001adbf995872551c3f264, 0x2b1e0209820f1, 0x158f010c3f1f3, 0x2b1e02182264,
0x6d2e750865f26f, 0xd8f0104c3f286, 0x8f0104c3f286, 0x5dde0b5ceaa08702d5, 0x11e0209822d5, 0x229acd37ee78082312, 0x1b56bf4e7ee3550a84b6bab23caf62b, 0x5471eaaf6a0615db1e7f8,
0x80db2f4aaaca81e0865, 0x4b2bb52ffc74aaae8350520308, 0x4786f0c3f26f, 0x94b010c3f29a, 0xab9c96b555a7ff2bd, 0x2e7904d60ab4c5f2bd, 0x4780b5c3f2bd, 0x8f010c3f1f3,
0x94b016b8226f, 0x1296021822c0, 0x4786f6b82206, 0x4c615d50252cea5308, 0xd8f016b8230c, 0x9ce719ac569890312, 0x8f016b82206, 0x1d3523556a6d9ae30c,
0x101c7aa854b48423e, 0x11e0218223e, 0x8f58482264, 0x94b06a98229e, 0x10dc32a8530c, 0x450e84bed006312, 0x94b06b8214c, 0x8f06a98250a,
0x9e106b825cf, 0x83200bb941d955ee, 0x8f06b825cf, 0x1011b894c9e1062b, 0x94b0c798229e, 0x12961808262b, 0x129601826d7, 0x37f2182b65da173d,
0x54f7fd2a0067e9, 0x11e180827f8, 0x11e018273d, 0x129602037e9, 0x8f0168583d, 0x43240c4d865, 0x11e020386d, 0x129600386e,
0x11e1802866, 0x11e003870, 0x8261da160809d0e872, 0x416890b5f5bf3ea864a9d0e874, 0x201a9200f40aad0626a, 0x800000000030aa8215b0eccdcaa9547aa192eeeccac26b, 0x12ae85e46aaaa1bd2aa64fbc26b, 0x20866caaa9592bc582,
0x15d0b75552d0a41359ac874, 0xb9d7d25001877, 0xae85e46b2ab97a554c3bc26b, 0xae85e46b2ab97a554c3f874, 0x152ca9654a03a75aad0689d, 0xab57de54a01aa75aad0689d, 0xafbeacca557abb32beaf66d5950c820ce89d, 0x8024ae954206b546b2a9028a5,
0x577e646b2a93919db54c39ac26a, 0x12ac955421f9551aaaaeda5f54b23b69e72d, 0xae9e46b2ab97a554c3bc26a, 0xae9e46b2ab97a554c3f26a, 0x5f4a61aa8630a4136e26b, 0x3ae0866caaa9592f72d, 0x104b2a01595481c2472e, 0x65cea13b55a8d5554d461d0a533af72e,
0xeaab8fa14a671872, 0x109e46b2ab97a554c3f26a, 0x9e46b2ab97a554c3f26a, 0xbac65282148526b, 0x3af19baa850a41359e72e, 0x9e47aab97a554c3f26a, 0x9e47aab97a55c3f874, 0x402a26557772a4891,
0x9e47aab97b5c3f874, 0xcffa8e554a38e6775f87c, 0x7fd47aab9486a61775f87c, 0xe9aa5547aa69919a8521795ac152, 0x326a3f51ea95e775d5e421794bc26a, 0x554d47ea3d52bcbece61794f26a, 0x6d552aa3d53b5b99d50a42e3c898, 0x12540ee42aa1d33209254c89d,
0x86fade986d654e5ee66cd429d52ceac89d, 0xb647aab97b54ce0f152, 0x1b0a965e480010c1a0, 0x83425aa8475246c26a, 0x25854d0d5d68d6400898, 0x647aab97b54ce0f152, 0x2aa5558d544aaa8dcd66a0c1a0, 0x647aab97b5ce0f1a0,
0x647aab97b5c3f874, 0xa8a9514127e87c, 0x42e4ab9928006309, 0x4000664ab9928006333, 0x57aab97826d5f338, 0xa802664aa7992800672d, 0xaf54af2f04c3f72d, 0xa574ee5eed5642bb72aba74a561b2ac0f4,
0x295592a9d5642a7240e92ac898, 0x377321577bd51cceca864212cee0f4, 0x2753986cdd54c2d950a426c1f1, 0xaf5572f04c3f0f4, 0x323dd54c23aaa8e5a6152, 0x929241f261f1, 0x323800e47080014c26a, 0x16b5a957ac8540021d4c338,
0xaf5572f0c3f1a0, 0x1568a0982337, 0x9e46eead4cab5d664582, 0x32d55b9e46eead3f9ddd6572d, 0x40dcf237757f9f39ddd760875, 0xb86928c1d002898, 0x21dad0a4a7252114106130, 0x11dc2a529c94845949494c130,
0x96f3c8ddd5a0a9ddd6526f, 0x9478ab2aea6eaef325a742c276, 0x2bd2bd476aba3597f2d543a5d2c2d9, 0x3a54b6e46eead4cadcd56514c, 0x647aa1bdaeb6f14c, 0x8f3372aa91564a6a775ad26f, 0x4d28529476eeaff3e1494c2d9, 0x4aaa09d5aab36eeae7f9494e371c130,
0xc8f5437b5c3f130, 0x2d4aacac98fd6f6d4aaaa9d416ac14c, 0x191ea86f0c3f14c, 0x983615d680526f, 0x6c3aad15aeb6f2d9, 0x194c9b772908dde65a1, 0x84a6e15b792800372d, 0x4af06c3aa59246e6d55bc5a1,
0xaf5437b5c3f130, 0x2d34b395a12a8f44ac2d9, 0x22f765f2900005a1, 0x100342b3b25ee847c7, 0x2fa593aaa6f5756764575508424874, 0x2025950d0ac94b484868, 0x15ea86f0c3f130, 0xfb66c2abb254aa5742514c,
0x129dcaa95f996acdbabfcb9c25502875, 0x2d0aaa5555e555ab36eafee6e709544cce875, 0x1b4b6c24ad4323a4dd0e89d, 0x25cbd572f04c3bc875, 0x400b2bb23a41dd68a5, 0x82a85d5ef0cbca53e6a9950bb8b7, 0x11e2aa400c1568bb, 0x361b424ad4323a4dd0e14f,
0x1509e43ea7599db04c4bb15c, 0x20abe7f237bdcbca525dd950e4c1, 0x25cbd572f04c3f14f, 0xcbd572f04c3f14f, 0x11d572f04c3f0f4, 0x11d572f0c3f15c, 0x176a95eba1579b79797189d0eeec1a0, 0x5a1aa86f0c3f1a0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x5a3a86f0c3f1a5, 0x23a86f0c3f130, 0x2b2a60e1fd27eaac25b, 0x5654c6054d32f54a87025b, 0x754c637aae5e0985023c, 0x8080ab5eaa91855764650c89d025b, 0x800c82f528e902338, 0x12aaa5543eaeff2a50c849d025b,
0x2d97aae5e09821a5, 0x810ab421568000723c, 0x15d53b858cde67d42552ca975b322cc23c, 0x197aae5e098214f, 0x43554c0cbab5a1c23c, 0x963aae5e098225b, 0x23aae5e09820f4, 0x99c618bb01ae14f,
0x4691d4af2371542ae4bc, 0x4691d572371542ae4bc, 0x4b1d572f0c4e4c0, 0xa89550c9daca9e52ae328a149741501c3, 0x2eaa19d595aaa55c65143bbb3a0acc1c3, 0xb67664caaa95ea95434b4524c1, 0x963aae47a1824c1, 0x963aae5e1825f5,
0x23aae5e1820f4, 0xaa982ae955353b654aa7ed1e624, 0x1b5549d757de5efc32197fae7e5, 0xcaaa6436d006412803, 0xfb43550c7a182531, 0x7f42568f246c7e5, 0x12c3550c7a182154, 0x12c3550de182154,
0x98367b738054bd, 0x12c750de1824c1, 0x290a694be6caac531, 0x4750de182624, 0x655e1aa8b704da0c664, 0x32af1d43ab86d6ac803, 0x2baf1caa8a10a41359e80d, 0x327d0d545b86d59ac86b,
0x193bd355453b86d59ac2bd, 0x6430d545b86d59ac2bd, 0x6431d45b86d59ac664, 0xeaacb52ae06d52a9536e803, 0x57540caaaec0aa580d, 0x2e7d4c940568586b, 0x5bab6eb20555de7704dc7872, 0x9b6eb3e1aab85704dc1e872,
0x4b1d45b86d59ac875, 0xfb656aba154aaa9569bb14c, 0xfb656aa2b54aaa9569bb14c, 0x136654e1aa9c5704c4bb72e, 0xa80eaaec122b891, 0x6430d545b86d59e2bd, 0x6431d45b86d59e664, 0x253af54ea38e77bb72e,
0x4b0d545b86d59e14c, 0x4b1d45b86d59e2bd, 0x1552d86aabb0b92f5ac664, 0xdca54f2aabb38521f49ac282, 0x961aa8b70c39e14c, 0x963a8b70c39e245, 0x42ad5414aad56bc282, 0x2686aa2dd4aaa956bc282,
0x1000000000000012686aa29dd4aaad6f2bd, 0x4e2a54054aaa9535bc72e, 0x5c07540552ad3d6803, 0x4a905d451abaa552a64803, 0x2682ea29dd4aaa95359e72e, 0x2e03aa1fcaa0ff9e803, 0x23a8b70c39e2bd, 0x961aa8b704c4e664,
0x55546caaaeca6485072e, 0x5641555765370c2ae803, 0x554c1b0caab64a6485081d, 0x961aa8b70c4e14c, 0x150a3b016a83664, 0x2a1462806686, 0x963a8b70c4e245, 0x5e1aaac170c4e0f4,
0x6cce6aa8a770c2ae335, 0x21aa8b70c4e0f4, 0x1496eabb3ba895ae335, 0x23a8b70c4e2bd, 0x80000000000000003552fbd54d5e11b4ea5335, 0xaaa65a72d801531, 0xaaa64f52d801803, 0x6526aa8a7704c5d335,
0x12c35516e182154, 0x435516e1820f4, 0x47516e182335, 0x1d92c100c4ac717, 0x12c75010c4e245, 0x200000006a4add576953e822d9, 0x1f7066f55537abab3b33257550842428a, 0x250556ddc1bd5d5372ccaeada9e528a,
0x475010c4e1bc, 0x56ed5292a0325d, 0x1f1da8b080128a, 0x23a94d0d2629d, 0x86aa02182152, 0x8ea0218229d, 0x150957bddc7f593ac2bd, 0x555da1aa8b1cec5315,
0x55425254c65ae642aa13624, 0x9215b54a9f55635b26466ec, 0x4003aa9555aa54a68066ed, 0x2aaed95aaae5239821a5, 0x555da1aaae5239821a5, 0x554130d557291544e25b, 0x2aaba5b5aa8b50545d29e, 0x55574a2aa8b50545d2e0,
0x1932431277beb7cc33d, 0xa42aaed51acaa94e11545d1c3, 0x2aaed53caa95e524824bc, 0x2aaed53caaae524824bc, 0x2aaed57aaae524821a5, 0x15525aaab7bba5aa1c25b, 0x215d5af557a5264162e0, 0x4002ba9557a526824501c2,
0x55752aaf4a7c3e0194ecc1bb, 0x4002b2a9557a5268064bc, 0x7c1801c4800433f, 0xaa861aaae524821a5, 0x1147501aa31bb, 0xadb43555824821bb, 0x151c3555824821a5, 0x43b39047505482a325b,
0x15553b2dad5449ab941553ae297, 0x15bb29da555ad3570aaa702e0, 0x15294c35516482297, 0xfb9c35516482297, 0x212c856de4bed00629e, 0x127d661aa8b244e14c, 0x2aaa0dad55af518c5d2e0, 0x93ed53caa8b26c51c3,
0x127daa7955164821c3, 0x7c32b3af0402d4842f7, 0x57555665556a951caabed4842f7, 0x127daaf551648214c, 0x5a9bb9b4bb555a1ba5aa1c1c3, 0xfb43551648214c, 0x12c35516482154, 0x32129a634df95ac1a5,
0x32765306dafb24a701bb, 0x800000000000032815553b2baa5d4a5b947eaa701c3, 0x1058275954a8c204297, 0x10d754ab68005d02e0, 0x4000000000000195541d57573aaa5d44bb957c6a702e0, 0x15503ae78012f7, 0x800000000000034a8776ae756ba893572a82a701bb, 0x100000000000006950eed5ce0ba893572a82a701bb,
0xb4375939482ead7ab8593aac0e7, 0x2aa6fb7ab5a77b2ad93b9c309, 0xaaa9bcc175126afb2ad93b9c309, 0x100000000000006950eed5a0ba893572a82a700e7, 0x12c75164820e7, 0x800255557a46c80614f, 0x2d7555824821ba, 0x43555824821bb,
0x4355164820f4, 0x4755824821a7, 0x475164820f4, 0x4e3aac244e309, 0x56ec3dac0769c315, 0x9c7558482315, 0x4755848233d, 0x109d43500c4e1a5,
0x10dfeda2b41c4ac31c, 0x9c7500c4e1a5, 0x98aa37b034750309, 0x40000000000001b432d9e5ead6a9b95453b9c25b, 0x800000000000036865b38ead6a9b95453b9c297, 0x9e5ea01821c3, 0x138ea01821c9, 0x87726aad54d9802f3aac25b,
0x820bab4021597297, 0x47500c4e1bc, 0x4a3c559b775353f8f2a12bfdc2b5, 0xbaf4ad3f91e8ad907429550c2e0, 0x1074ad351daacdbbacec826e91bebcf9c2e0, 0x65ea01822e0, 0x8ea018233f, 0x5c5aaac124e7346,
0x82aac1246c346, 0x46aac1244ac2bd, 0x554ecaaef55f9f9d895cc4bc, 0xceaa9d9545572f9f9d895cc4bc, 0x46aac1246c2bd, 0x168552eced4b2d593c2fd, 0x556d570c6c2fd, 0x32648649f9baa45cc4bc,
0xaac170c6c2fd, 0x2aa61bbd56f35728a1c4c0, 0xaac1246c2bd, 0xa8b70c6c346, 0x6ce950554cea54bc, 0xa8b2426c4c0, 0xa8b2473c545, 0xab85246c4bc,
0x94a01e4eaac5f5, 0xa8b246c624, 0x1123b58ca0369e, 0x100aac70c3bc6ec, 0x100aac70c6c6ec, 0x100aac246c2bd, 0x15d0a76d4e8d5cd5664582, 0x8000000002bd2a2b45ca826ed,
0x3a169478ab2aea6ea6a72d3a7bc72d, 0x4af7a80b5d660c72d, 0x946a80b5d660c582, 0x7c1551aa82bb72a6bdd586cc60ec, 0xb9d2a001f24ac72d, 0x128d5010d660c0ec, 0x944a9ae4d655ddd4d7babe9d55b0ebc276, 0x8000000000000081dcacd46eead6ea4de60c276,
0x80000000000001e5b95986ad6aaaa4de60c276, 0x13c35010d660c0ec, 0x1000000000330ea281e543f276, 0x2015010da0c0ec, 0x2015010c6c25d, 0x2702f647a85d004312, 0x521eb48e480010c32a, 0x9561a8354c6c4c0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x200000000000002b78cd5e6bbaeadd3f77d95d52faacc0e0, 0x1f2edd6caea7f5e995efe53ac312, 0x4ab57a835c6c0e0, 0x9561a835c6c312, 0x12ac3500c6c32a, 0x9e1a8354c6c4c0, 0x4f57a835c6c25b, 0xad877b66bd38e545cc2b5,
0x15152bae2cc6ddd3e309, 0xaad9d36ea6b04c7252fcaac309, 0x455aa9baaeea71856774253b9c4e9, 0x9e1a835c6c2b5, 0x13c3500c6c2b5, 0x5a1b5792aedb377b33ef3cc153, 0x201500c6c0ed, 0x105500c6c153,
0xaac70c6c2d9, 0xa8f146c2fd, 0x1500c6c276, 0x2a0182309, 0x1500ac170c3f312, 0x2a01582e182312, 0x2a015824824e9, 0x20558248250a,
0x228e0268351e, 0x204716482582, 0xa5e3d80159c, 0x15824825fe, 0x20516e182206, 0x12d4707248229f, 0x12d471648229f, 0x5250e92fb2a85650,
0x20516482650, 0x11648230c, 0x4000000000000000000000096821929a1825cf, 0x4d3dc9a405dc6ed, 0x2a01348e18272e, 0x1500acb782761, 0x13c75848277b, 0x10000000000000000531546915a1827c7,
0x102ac757827d0, 0x102acb7827d1, 0x151cb584827e5, 0x12cb584827c7, 0x2a015848272e, 0x205584826ec, 0x8273aea000376b, 0x46958e18276b,
0x4b58e18276b, 0x263acb78280e, 0x12565bc3f717, 0x84ac7578234d, 0xac75782717, 0x10958e18280e, 0x158e1822d9, 0x158482264,
0x10901578234d, 0xa84e5f8351d9826d9, 0x15482a5285a1825cf, 0x96a380ab4c3f6d9, 0x96a380abc3f6d9, 0x12d470157827d2, 0xac977496aa8d55e42780f, 0x212be92c0946b2d6e813,
0x4257d2584128d65ce4813, 0x74d495a0dd2381d, 0x151cb015782813, 0x12cb01578280f, 0x42525e083813, 0x12d7560218282b, 0x664ab9928006333, 0x4d0aa4bed00634c,
0x25d8ce6ae081821b36e34f, 0x5564c73a083f30424e0f1, 0x80002e541d9494d30436a34ca, 0x40aab8fdfc6af2e49842f49e286, 0x255d91d5642a381e9640e26f, 0x96a386f0c3f130, 0x12d470de1820f1, 0x155d3a8e02182130,
0x964d25b26ba170eecf1c6, 0x1ff7fb737f246, 0x2a76a023acd7fc36526f, 0x2a13a8e02182130, 0x2a3a8e02182130, 0x25a8e021820f1, 0x9f2b010da4130, 0x2538d20218218f,
0x253960218218f, 0x25960218226f, 0x12ad4301578227c, 0x12ac7015782286, 0x15727c7180129a, 0xa5e2eb8329e, 0x7fca16af333, 0x2558e02182286,
0x4a020218231c, 0x235921808234c, 0x80000000000000020c301578234f, 0x10000000000000024d9494d04e464c1, 0x40000000000000010280abc3f4c7, 0x80000000000000020501569824ca, 0x8000000000000002050157824ca, 0x1497ca00654b,
0x80000000000000020c3010da40ec, 0x10000000000000004186021820ec, 0x13c7010c3f130, 0x278e021820ec, 0x225ed545518c4ef85a4130, 0x205015782130, 0x40a02182130, 0x2696180821f3,
0xa8e02182296, 0x13960218218f, 0x96021821f3, 0x8e021822c0, 0x2120218223e, 0x2021822d5, 0x2596018234f, 0x20100dc74c1,
0x2558e01824c7, 0x278e01824ca, 0x40a01825a1, 0x201825ac, 0x5ea0322e4a1e5cf, 0x75ebbfab97aa5a3c62b, 0x3600c10542c08208422c6aa, 0x80cb866e09554795d95495ad04246d7,
0xebd567f572f50a3c23c, 0xb9d43d25016d9, 0x3eab39d94aa94ca9c70c, 0x148c36aab39ea86a9779c70c, 0x4b555959f5553b70dfc96ee6a0c70d, 0xac06a84e9005714, 0x224b55d59f5553b7086656d339ba9c73d, 0x2001655755f2090c761,
0x3200994c9e4007ae, 0x224f5d59f5553b51eaaac892aec761, 0x25aaacacfaaa9db86ed6561d3579c70d, 0x425b5d59f5553b3ddd9ac3a619c0e0, 0x3e1c82552e57656e5caa992b5420c6d7, 0x75eab3fab97b5a3c0e0, 0xebd567f572f123c0e0, 0x2b2d55d04aa16a90aa80626a,
0x940acaac65506b62b, 0xebd567f572f50a723c, 0x7556ab3fa399730cbd2e1b6d7, 0x2a5b5d59fd34cddab996d263b2ce, 0xebd567f5729705272ce, 0x100b4c9d4eec09d66d7, 0x100332f2c864846d8, 0x15481361b70c,
0x20046b32b2b3b9792a9f4cae6a1b70d, 0x400cdaccacfe9dfcbfa9f4d66a1b70d, 0xebd567f572971272ce, 0xebd567f572f1270e0, 0x1d7afa5732750a3c23c, 0x1d7afa572f50a3c23c, 0x1d7afa572f123c2ce, 0x2f1eaaaac2750a770d,
0xebd7f7572f50a770d, 0x1d001847a500373d, 0x117baa55b92540a503a4761, 0x1d7aa9f572f1270e0, 0x3af553eac71270e0, 0x3af55eac712770d, 0x74daa38b750a3c761, 0xcb5556412aa9ebb2b212895027d2,
0x8757c2b3af3b3f2750a3c0ec, 0xee94d2800f4007d2, 0x20f24205a824504268, 0x45028b25954c800037e8, 0x8000003817f8, 0x20577ea5aaa03055421483a480f, 0xa5cd2a80005814, 0x8141596aa6406092d007e8,
0x1f99d04aa57a94ea6f6aa1d5b0ca2c818, 0xeabf77f7c2750a3c0ec, 0x1d57eefac2750a3c0ec, 0x75ea3ac750a3c0ec, 0x201691eacaa80f0c23c, 0x42564aa90aaa3842b24841066aa, 0x168fc29eaaab33be76a6e61d535210c6aa, 0x2d0429eaaab33be76a6e61d535210c6aa,
0x10a9491b80005761, 0x2123b1f823751d5555565aeba3d51c955818, 0x5efc18dcbd000281d, 0x109d7b0411b972bb3a108144c82b, 0x81eea4823caac800210c842, 0x46aaaaab3be76a6e61d590e6a0c6aa, 0x80b74a0806d01d0424a, 0x2e0f132d07689914a2c818,
0x80e841042d4ba1081d0424a, 0x40aedf045d5a9742148656f51fc24a, 0x815d610403d0849914a2c266, 0x20572c12aee9d565674215198656f51fc24a, 0x407258250e83694a19122c82b, 0x54eaab3bfaa73e6190ee0c1a7, 0x2017211eacc83c2424a, 0x75ea3ac27123c1a7,
0x2016aa191aa9baa8120bc266, 0x107492900d52002654, 0x6fc609542d6425fac77f654, 0x1b09f82d1d555665a01816aa, 0x83ca6943da5000844, 0x202d084100da100284c, 0x20e4203844c80685b, 0x1b0468eaaaaab2b210aacdfac277f868,
0x37e30525e956425fac77f872, 0x75ea3ac7123c0ec, 0x5a3a97b6032ce, 0xac9eea03874, 0x1f73a9cfd6db124b875, 0x2016991aa98c0573eb878, 0x2035439d79006ee1b878, 0x3a1ed9b9c1fae71883,
0x32f7aaba0954f559d68e60de73884, 0x65d6ba09543a35d591d8cc6607a6a351887, 0x203a08403c1002889, 0x41c90974aa16d0aa87400890, 0x105bf412abde8d75675ed3e61482e6a4896, 0x2057b052aa553d5656742155f30b5de73884, 0x3af5591cac271271a7, 0x400611caaeaa8605b883]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x814df4926884, 0x9c05e873aaaaf25a3b887, 0xa419542d6425fac77f896, 0x640052c8648489a, 0x96d655675e4c6e3b57163b89c, 0x2016aa193a9bc81e1b89d, 0x207e8f4ab2f261731faf526a1b139, 0xacfc12a9fabba10aa8065fe,
0x6c2a695774e1d590855411d6a1b859, 0x200e4eb2bab3e61559bf1d6a1b859, 0x4a7b8c046b896, 0x200d6aaaabab2f26199bf1d26a1b139, 0x520d25e956425fac77f859, 0xacfc100f43e6ef53852ad8a0, 0x10e124210a42d64210028a3, 0x1b0ae82553c3ab210c8068a5,
0x10b95902f4d0816848ab, 0x10ae820eb323993f377ae5c5ad8ac, 0xd854d02759991c9f9bbd4fe777f8ac, 0x2b0204eb333af276a6ef51566a48a0, 0x3af5591cac71270e0, 0x7436dac1e7139, 0xfb9d7efd6db124b1a7, 0x1538efcbdb1263b89c,
0x3af5f4ac71271a7, 0x75ea3ac71270e0, 0x9b54758e1c01a7, 0xebd4758e031a7, 0xe9d95c70107c70d, 0x1590421f258189c, 0x7daa3ac707c70d, 0x179f5b2c967124b0f1,
0x55ceaab901124b0f1, 0x7dcea3ac71270f1, 0x20000000000000000001f6a3b95aa8d59020f152, 0x541d1ca0f6acb1a0, 0x7daa3ac7127152, 0x376537acb97f7743a14fc1a0, 0xfb8b0520f639, 0xa94632cd8421706e3c875,
0x37670e5ca10bb74229c1a0, 0x94ea3ac7123c1a0, 0x291d4b0bb742d335, 0x96a1aac7123c0ec, 0x96a3ac7123c875, 0x4000000000000f5b08c23d25542cb8a0, 0x10000000000003d6cb2e1eeb552e1b296, 0x2000000000000001a534be9706ab8a0,
0x94d732370ebbb5a2ab8ac, 0x800000000000000694c3972cbea9b875a2ab8a0, 0x258c1c22b818ac, 0x1021c9542912e1b8ad, 0x1000000000000000604397ff709b8977ab8ae, 0x800000000000000a75b2cb94217124b296, 0x5640cecfb864b3fe2ab739, 0x94ea3ac71270f1,
0x1bf5b6ac217124b1a0, 0x96a3ac171271a0, 0x3f7fed5ad53ad37f296, 0x200009000000000003a24be1b29d82b74e, 0x200009000000000026754d92bcbdbaa875a4b74e, 0xae9dffb5611ab5a4b74e, 0x96a3ac71270e0, 0xfaa56c0e5810f1,
0x19338c3016ac00f1, 0x12d4758e030f1, 0x80000000e1ad4a1db5c9a895995d9d041a7, 0x4000000071aaa10edae4d47ab5995d9d04241a7, 0x40000000ff693389575cb8959959dd044e9, 0x4729a69046ac802750, 0x1000000b0007793570c9a8f6f666565675b3a0c750, 0x40000000701eeec2aa6a3dbd55995959d020c1a7,
0x80128554d47aafaaa1d59d020c1a7, 0x80000001fed261eaf6155727556656775b3a44e9, 0x5aa0602641a0c76b, 0x7dd63ac2707c1a7, 0x7dd63ac707c4e9, 0x83eec82c250520750, 0x475064f0945052089c, 0x40000000000000000000015d548aab990b8324ed312,
0x9563ac707c8a0, 0x1300000008068ae, 0x42eeeb4000fa48b7, 0x103f75b6504013a452c, 0x8e00255d2080325008bb, 0x1009d950d4a08d594c95ba48c0, 0x8001abfbc8cdd55990c942b3a48c4, 0x805d4a4c5000651b,
0x1d4c84c50024121a9, 0x400fd027b20006332, 0x100527655b6504013a4351, 0x40fd027b20006519, 0xec8327b208006332, 0x7de463ae642e1083332, 0x490000000003400002cdd6ed4de4ec708576764b3a52351, 0x7de463ae642e083332,
0xfbc8c75842e0834bf, 0x80000000000000000001fde463ae642e0c2332, 0x200009000000000000000f2f2f33aca8e4216c84252519, 0x207e937b208006325, 0x2006ec837b208006325, 0x454829a1515c2a28004339, 0x800000000000000000005de5d26a3d57d55990c9666425233b, 0x200000000004800003c5928001519,
0x804ec82afb208006325, 0x4002d42af04d08b2022c9, 0xfbad435842e030ee, 0xbdd43c4812c9, 0xfbad4358e030ee, 0x1503bb23c2f53d200314, 0x1008000000001a0000166ebab2776fab2b610aee842b3a52314, 0x8a001d504003c24325,
0x1141a175aae5140192a424247, 0x32001555401c806332, 0x47000aaae5144c832500339, 0x94aea19d664e08c2247, 0x800024000000000d00000b377d852b61085b32b3a52314, 0x94aea19d664e0c2247, 0x2a49293f48956cb314, 0x800006aeac8495cc9daad2eab312,
0x956a1ae64e0c2247, 0x20012010000000003400002e42b3a14a8e4216c84252312, 0x10000000000000000000385526af5b5555990cb421b932312, 0x956a1ae64e03247, 0x12ad43584e03247, 0x12ad4358e03339, 0x5ca937057e614ba1b342, 0x4000000000d00000b9256541c284350,
0x1f7909ba87aaa10c965ec252350, 0x4a937057e6114f61b350, 0x12ac758e033e0, 0x4000000000068000059baa94dd423a825554120e4, 0xcbad84c775555597309dcaaaee40e4, 0x1b5559abd46ab2e611c6ee1b1a9, 0x152415fb707adfeb351, 0x36a0abd573270467b1a9,
0x87772e153512b33a04c495, 0x6d4157aae64e08c20ea, 0xda82af5584e08c20ea, 0xda82af5584e0c20e4, 0x6c5574aac2170aa71a0, 0x7c157aac27127152, 0xf82af5584e030ee, 0x1f0543584e030ee,
0x4ec2a80b55d4650b0ee, 0x43a3b2aaac270467b0ee, 0xd8aaf5584e08c20ea, 0xd8aaf5584e0c20e4, 0x9eaf5584e0c20ee, 0x6c557aac271270ee, 0xd8aaf5584e03152, 0x9eaf5584e03152,
0x13d43584e031a0, 0xd8a1aac27067b0e4, 0xa92b7555f9fa746eaa0ab1a0, 0x255285642c284521a7, 0xd8a1aac27124b0e4, 0x1b1435584e00b1a0, 0x13c35584e00b152, 0x2aad568a00b1a0,
0x40a8f230d51a9, 0x55251dab4632c0bb1a9, 0x102ad5684a00b245, 0x36b33a129726c247, 0xaa6efc33ba12a449c314, 0x102ad5684a03245, 0x2e3730f125d4d314, 0x2481ea13955740b4c351,
0x95a0ab4252c2c495, 0x1020ab4252c2c4b7, 0xc8efc6a3bd5f046f660c4bb, 0x40a318aa991f74a092d004be, 0x154c8757d747aa13b77182f372a44bf, 0x6429306ee165e9c4e9, 0xec8ecdea3bd5f046fa0c4bb, 0x95a29a50a4d4e9,
0x124334045519, 0x1020ab42507c4b7, 0x320285645281610024bb, 0x4177bb2999d72565665af6aef6a52051a, 0x197955993a9babde8e52f372a1b1e2, 0x96449a534551b, 0x95a0ab425074551d, 0x40a1bb96cce9eaaaa68496b4a0520,
0x815ed2aa9559d3d55566742f6aef6a54a051a, 0x82096ceb72ab32a3537b575ab554b2a451a, 0x95a0a8ec25345520, 0x95a0ab425345520, 0x2a3530162b52c, 0x12b415684a03539, 0x20415684a03245, 0x2045684a034b7,
0x830c371dd2754a, 0x6555f775f55a29a5c721ab557, 0x2002c297ca532657c, 0xd8000ac817b205ce, 0x9a058569080562a, 0x15a64a018424aa87816be, 0xecbdead0956faf21ab243, 0x4104b7f2b7ab32afaa61577b554b2a451d,
0x81532b7bb2afaa65777182a59595b557, 0x557d3afaaaaa14bca532a46bf, 0x195bdd957d56bb8e52a5957ab51d, 0xecbdead0fbac6f21ab243, 0x9d435904aa03557, 0x4005854af94a4a06ca, 0x3b2355a12ac6e5ab243, 0x7402afad26e31f6cb,
0x20bb378253f566564215000121, 0x4a002cce80614585, 0x37212a14aa8556403d15aab202254, 0x7646ab42558c0ab254, 0x7646ab425340ab257, 0x7646ab425342b22d, 0x3b239d5a12ad25ab25f, 0xdcaa9c175012a52e5,
0x1003f75b65053a4520, 0x402d2f59500261b64d, 0x19b7974a7caac9e55b614eac820242, 0x401aa4035d00006d7, 0x10e0549402c100642701, 0x10016e8403d0002702, 0x925d283f2bb663592dad2619d7ab20a, 0x24974a0cbecf98d5a2a4c325ab20a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x1d91aad0fbad25ab20a, 0x3b2355a12ad25ab20a, 0x2057d78253f566564215000242, 0x225544aa8000752243, 0x156aaca9b20b143ec152243, 0x197d3c8253d55566567ccae1ea17ab24d, 0x32e1c8253d55566567ccae1ea17ab24d, 0x7646ab425581ab20a,
0x271d4e15b4c5ad24d, 0x7646ab42506ab20a, 0x740b5196a4d96cb51cfe254, 0x47e02aaad67cecc270aba8af66e257, 0x1d0203aacadca9372026e25a, 0x80391aaac86cedd476f6b6bd55d6e254, 0xaaaac95aa0dfdd4bbd99125a, 0x4005a5b624216e25f,
0x159591ab630fb96aa4e254, 0x7646ab425067b254, 0x7646ab43ee00b257, 0xec8d5684a00b22d, 0xddac3534045254, 0xba8d59007257, 0xdd8d59284a0325a, 0x6c721ab9c251a0ab25f,
0x946ab42506ab20a, 0x128d5684a00b22d, 0x4000000000000000000048e5ac9425342b25a, 0x40000007e1baecec942725f, 0x100000000048000000ed64a131afc0ad25f, 0x8e5ac9425161ab25a, 0x1928c630225f, 0xb80e8a2522b286,
0x20159284a00b25a, 0xabb80ab84e63c52d7, 0x1080ab42506ab2d7, 0x100ab42506ab20a, 0x21015684a00b2d7, 0x2015684a00b2d7, 0x1953a5f564afe130322c33a, 0x2b908d64a5099ab22c135,
0x741564a1509be6135, 0x741564a129be6135, 0x55423595957b3c8257b1fc25f, 0x3f2a97d592bbc849776fc25f, 0x33f2a97d592bf849d6fc25f, 0x833aa4124d33a, 0xe82ac94251664bb, 0x7572b3f2b2af7aab608c260c13d,
0xe82ac94253451be, 0xaa846b2b2aba7904a194c351, 0x524954762924ed538, 0x1953a5f564afe12c61c25f, 0x8e655656e5556ede084a0c351, 0x1d0559284a0325f, 0x96083a867fec79914a92495, 0x74155a129be6135,
0xe82ab42516620a, 0x200d4a05ec9210024bb, 0x200009601aaacacfeebba9e653b212ec539, 0xe82ab425345135, 0x1d055684a031be, 0x100ab425345135, 0x2015684a031be, 0x205684a0320a,
0x426433ade4b245, 0x2900ba7cce8061425f, 0x8f3fcaec86e6edd33fa729b2ab2e5, 0xaca8c33619bbff3063b1bb4b7, 0x3ba59483601296b81538, 0x360652ea5540bd4aa422842c1, 0x56572b2b9bbd30e9cfc61b4b7, 0xac86b2b9bbd30e9cfc61b539,
0x1bd28250ea56945684a92539, 0x40432a1d4c94f08143202252, 0x953253d5555564ea6fe50c9664a92539, 0x37a5042d4ad014a92539, 0x742964a29be3b54a, 0x74264a29be3b54a, 0x15c9401d2ab553, 0x74bb094097bb56a,
0xe84c945342b54a, 0x425cfe7583b581, 0x100287d42195f0b5216e583, 0xe84b45342b5d0, 0x55432ea137b75f0b496bb69c, 0x10006928c325006bd, 0x4264be72c3b1f0, 0x365f99970a9aedbcaec942aa16e6be,
0x560b0504928b216e6bf, 0x21d548f254327bd696566aa16e2cc, 0x1d0968a00b104, 0x364cae4ba6054b4b216, 0x6c0ae4ba6d2a81b216, 0x1b26d325d302adf4b2cc, 0x150a92a64352, 0x102c94558c2b54a,
0x10000000000000000000007bb4ce964af2147ab557, 0x102c945583b1f0, 0x1d27c21d216, 0x15717aa4e92ff0ad2cc, 0x19b1aa50354a, 0x4583ab053f327672a5aa1525ae, 0xab952659d0aceda9bdab9dd6efda5525ae, 0x429d646555d08cbb27aa742a1520e4,
0x1b1565725f90a8dc0fab0e4, 0x3605725d369cc7ab0e4, 0xd932b90011bb1a7, 0x9b2eb90011bb468, 0x205928a00b0e4, 0x102b45583b1a7, 0x1b6fcb99d5d66ddcfccef0cbe9e25a, 0x6dbf2e675759b77308a10fe9e25a,
0xc85b45685468, 0x20568a00b0e4, 0x20568a03104, 0x523f546b25a, 0x800002c707cee92855232d7, 0x2383657b97544ab3f5, 0x4706caf72844ab3f5, 0xe804a1f7581ab3f5,
0xa477b80b468, 0xa5c1781ab4e2, 0x361b5b5de2b581, 0x1d009425581ab1f0, 0x4000000000000000000002a5c4844ab583, 0x41e461badc3db5ae, 0x3a2fcee925235d0, 0x74707f6dd7dd27e96d2d7,
0x417eb7e006b2fa6eb0a8bba56655, 0x1000ddd5eb5f55d5ed5f66c7ab6be, 0x7471e1f7581ab2d7, 0xe80a1f7581ab3f5, 0x741e47761548aa0b5ae, 0x1d01425581ab1f0, 0x980000000000100026be, 0x831e1f7581ab2d7,
0x10021f7581ab2d7, 0x6c95baca169a860b3f5, 0x200425581ab1f0, 0x2bb3a87746b2d7, 0x20045581ab6bf, 0x20045583b6c0, 0xbc05e1ab6c1, 0x5eef680ab6cb,
0xbc5680ab701, 0x838afa0429e703, 0x1002e970542cb70d, 0x1b1b40edf6c9f9e739, 0x1b256ee4fb5cdc29bb739, 0x21ba50eb4a3f9bb741, 0x418f74b9fc2cb703, 0x80174b9fc2cb703,
0x1002e97142cb703, 0x1002f7142cb70d, 0x400002dad283764abb81741, 0x831ee97146b788, 0x1002e97146b703, 0x1002f7146b70d, 0x8040954b766f788, 0x10000000000161de4fc3208654cea578a,
0x2005ee00b788, 0x2005de00b6cb, 0x4008a00b7a5, 0x200000000005000000000f01a5c24844d7ab, 0x74074b7648521c7ad, 0x1002e975d81703, 0x56a0f3ed7c1, 0x1002f75d817c2,
0x80d2ef0e45c7c3, 0x2005ee28170d, 0x10fa473cba817c2, 0x80d2e0bec5c7ab, 0x2b575bec5c7c2, 0xad402cad7c6, 0x80de0bec5c7ab, 0x9e70bed3817c2,
0x101a5c0645c7c2, 0x4008a2817ab, 0xbcd2e25e5219c7c2, 0x836aa95c02e9c7c3, 0x20349f5a6afa0cdc7c8, 0x154923b837c9, 0x2ddb950c8652a757d52ecf7ca, 0x1000000000002edeaec865a5359fb3ca9c7cb,
0x8312e1294d413cad7ca, 0x20de69708eab293e9c7cb, 0x8f7a05b337291aaabc1f3, 0x20ecf709472eb1aaaf1f3, 0x11ece92e4727aabc7fb, 0x41dc8ee128e5c0aaf80d, 0x6e416aa40e92f813, 0x8312e129d413cad1c6,
0x20db257094eafa6f1f3, 0x8312e1294d417ad2cf, 0x8056e150adcf4135, 0x8312e129d417ad1c6, 0x41829712a7297a9c2cf, 0x196aa94751cb837ca, 0x8312e12ac17ad135, 0x215a6970852eebb4d1c6,
0x15aa95c152bb832cf, 0x816e1295c17ad1c6, 0x215a6972e8a697a9c7cb, 0x15aa95c13cb8380d, 0x3e7e8532124af841, 0x816e12ac17ad865, 0x11b6a900087e, 0x1736f40a5665a4af89c,
0x20dad705665a4af89d, 0x816e295c17ad1c6, 0x8314ae2ac17ad8a6, 0x8312e2ac17ad8bb, 0x816e2ac17ad7cb, 0x27e6abdd2a5865, 0x8314ae1295c7ad1f3, 0x20c71b84a577d7b4af7c8,
0x20c63b84a53576eccf8c0, 0x20c90b84a53576eccf8c4, 0x8312e1295c5aad7fb, 0xb80b29545d938c6, 0x8312e1295c7ad135, 0x8312e295c7ad1f0, 0x8314ae2ac7ad1f3, 0x210c71b8a397d7b6f7ca]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x20c71b8a397d7b6f7ca, 0x8312e2ac7ad7fb, 0x4228a37156fa16f8a6, 0x816e295c66ad8bb, 0x1b9d4a52a0838c4, 0x128250a42152e838cb, 0xeac0014cf8d2, 0x816e295c7ad1c6,
0x4000000000000001c28a37156fa16f8a6, 0x816e2ac7ad1c6, 0x836aa95c05b9c7c3, 0x170601e9577cb, 0x25077ae1c81539bd5555780a, 0x10625c52b81d8a6, 0x10625c5581d8bb, 0x15aa95c155b832cf,
0x137284dc22954dccea580d, 0x102dc5581d2cf, 0x418a5714aefa6f80d, 0x8314ae295dc4f8d3, 0x8314ae2adc4f1f3, 0x418c7714aee4ccf8c0, 0x41897094aefae51f135, 0x1736f40c856752a0cbc7c8,
0x418c7714aefa2cf135, 0x418c7714aefae3f7c8, 0xbe801ea4f8d4, 0x15d528555430a540552203, 0x418c7714aefa6f203, 0x4189714aefa2cf135, 0x4189714aefa6f135, 0x8312e295dc4f1f0,
0x210b50c21203, 0x41897156fa6f28b, 0x8312e2adc4f7c8, 0x5d2b6b5c252b8cb07ca, 0x106295c52bb83483, 0x8a3d02951aa37ca, 0x8312e295df457fb, 0x10625c52bb831f0,
0x1003aa946cb83483, 0x1340aa1494a380d, 0xbbe5a935546e6fa5aac81c, 0x10625c55b831f0, 0x102dc55b83483, 0x40000000000000245b2a52d5c8281c, 0x102dc55862cf, 0x13b46b75080181c,
0x10652c55b838a6, 0x1d0817b838a7, 0x419e1156eb7f8bb, 0x190dd248bb2e5d7f8c0, 0x320fce3156eb7f8c0, 0x3258f156eb7f8c0, 0x2e15b23156fa6f8d3, 0x418f156eb7f246,
0x1396eaa18018d5, 0x64b3c22adc4f8d9, 0x8316c22adc4f8db, 0x25c9e114aefa6f135, 0x4a19702baa9c352cf8c6, 0xb8ef7af693fac616f845, 0x419e1156fa6f135, 0x833c22adc4f28b,
0x989b1cbc82a977dd56f706, 0x64b1afcbce9554aefa16bc845, 0x3258ab156fa6f845, 0x418ab156fa6f1f3, 0x13defacb56e6752cf330, 0x831e2adc4f246, 0x20cf6b7aa3dcc2cc330, 0x64b1b422adf45462,
0xb5f3a58017c8, 0x64b3c22adf4589c, 0x40554299ff58cb08bb, 0x1283bd70e7c379bd5555780a, 0x831b42295df4545f, 0x831b422adf4545f, 0x833c22adf45135, 0x12850a4215292a3462,
0x106368455b837ca, 0x10678455b8328b, 0x8a751aa5330, 0x4af1922a832a155577ca, 0x1341e590180a, 0x4585ab96816404318, 0x44eac9ffd9cdafcacd55402318, 0x64b15631adf451a3,
0x64b1562adf451a3, 0x24abf811765df4529c, 0x5c3015be4eaac318, 0x5cd7822adf4529c, 0x831562adf451a3, 0x837bac55b831f3, 0x1062ac55b831f3, 0x4af1e2adf45135,
0x2306a758011a3, 0x4af1a9fd21f198229c, 0x1063c55b831f0, 0x6740a922adf4b01f3, 0x82a9c62adf4b01f3, 0xe8b51aa5246, 0x1342a90c80129c, 0x855e6f5652a083318,
0x829a2adf4b01f3, 0x100000000000000000001cdf7095652a098630318, 0x10022adf4b050c, 0xe8215245f18360f, 0x20854556aafeb8360f, 0x1053455b870743, 0x200455b870318, 0x32e38545590ee7692f50c,
0x940a922adf4550c, 0x230c2a2e80179e, 0x10552455b8350c, 0x1053455b8360f, 0x200455b837ca, 0x20045586759, 0xeb8c32453ba837fb, 0x13d72d83bfa8ee5aaac80b,
0x19d78d4992aa9ef4b0835, 0x13196ce71cbfaa9c7af50845, 0x1296c6a71cbfaa85c72af50845, 0x1487ced59dd54d882, 0x2578d4992aa9ef4b0835, 0x235b8d6d6b2551c61cc845, 0x106351564aaa0870845, 0x200a51aba634a811fa4b0cc893,
0x4a971a8ab237591e1089c, 0x1063515652a0870821, 0x3a056d3ee76a8389c, 0x131955c7cbcbaaa45aae80b, 0x2632ab9d2197f554c835080b, 0x36b571852a66c0aaac8a6, 0x4af1a932555074b07c3, 0x95e35264aaa08707c3,
0x1d0ace28380b, 0x95e352652a08707c3, 0x5dd320b75682a5835, 0x106352652a0870845, 0x1f176ef561292f89c, 0x33af1a8ab2950742a37fb, 0x118c32453ba838a6, 0x263287f5952a85a10ef8bb,
0x94a0fff048c0, 0x674b6353faca5665ce135f8c4, 0x1d02a94a55aba6f8c6, 0x33af1a8ab295074257fb, 0x1295aa7f51645f74f8c4, 0x33af1a8ab29507458c4, 0x675e3515652a0838cb, 0xf8c0b59078d3,
0x94b6353facfda9ce154f89c, 0x2579ce3990ac8a16f8d9, 0x94b6353facfda9ce16f89c, 0x17f78d52194a9ef42a345f, 0x9a9a7bf0b54aee1d5372f882, 0xdbf96ce4aee7ce6f8bb, 0x4af1a8ab295074257fb, 0xf9c07590789c,
0x4af1a8ab29507458c4, 0x95e3515652a0838cb, 0x1063515652a083821, 0x3a056d3e956a838cc, 0x9a6ab6316194a9a6f8d9, 0x2fe30d2192aa9a13bf8d9, 0x17f18690cfdaa4a6f8d9, 0x265b9c90b2af692f8db,
0x9afbce1bcfdaa4a16f8dc, 0x545573dbe4d9bbdd2f8e2, 0xbfbce1bcfdaa4a16f8e4, 0x9afad4e90cfdaa4a6f8db, 0x2578d4994aa67458db, 0x4c6f1a932950742545f, 0x4c6f1a93295074545f, 0x4af1a932950745135,
0x17f79c93dac844cf45f, 0x200000000000000006e791521992954763e5c0, 0xbfbce90cfdaa467f45f, 0x2a9b76a94327e937fb, 0x95e352652a083135, 0x21480c15245f, 0x106352652a0837c3, 0x100bdeb6979f9b48522c,
0x84940a86f3f2e0322c, 0x10635265a0835c0, 0x4a1665217b50b2a70462, 0x2aa58d554dd211bb21c7fb, 0x20c6a48a0837fb, 0x20b5dc6ee304a1d92b82858, 0x20b5eca1b6fad77d7acc882, 0x80000000000000000003cb3af199737ea070858,
0x4af5a9437553867882, 0x33a3d19b3fe0838a6, 0x33af19b3fe0838a6, 0x800000000000be54bb25505ce78bb, 0x118c0f92858c4, 0xba5407a4858cb, 0x19d1e8ccb9b79504f8bb, 0x800000000003e54bb25505ce78db,
0x32eea105be9b212f8dc, 0x9bbb96c665cdbecc84f8e2, 0x1294012ed48e5, 0x9fd6c66979d4e8a16bc8e6, 0x26faf19b2d05a58e2, 0x4df5e3365a0838e2, 0x675e3365a083858, 0x3e3d1ca94a950c6c8a6,
0xcdbc0392858bb, 0x2fadddd54d8dc, 0x10000000000000000000794a5b29737ea0708d7, 0x95e3365a083858, 0x1000000000000000000079643e09737ea0708d7, 0x190803f264218e2, 0x2000050990cbdcdd32b2254c3bc8e6, 0x1063365a0838d7,
0x2e3d0457c95ba18e6, 0x4a03c23952be4008e7, 0x81ca5d5b9952e8e400316, 0x25977558ccb7d9b2741200, 0x3a5a9bbeb211c316, 0x1f778ccb7d9b38f41200, 0x11b8348c6d77dd3cc8e9, 0xbc831766c9dd3cc8ec]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x2918dba954d8ed, 0x40000000007daa8d4e56a639570a8fddc52ac460, 0x40000000005afa8d4e56a639570a8fddc52ac460, 0x20c668a083200, 0x1f70a148b7535adecc460, 0x129e5a8a083712, 0x4a3d092e7b51a5713, 0x17f18690cfda9a6f827,
0x947a3e52a083713, 0x4a559f29505ab0827, 0x4af78329505a5830, 0x252ddeaea64aab326fff880, 0x252ddeaea652b326fff880, 0x4af1f29505a5830, 0x95e3e52a083713, 0x95e3e5a083880,
0x106715652a083821, 0x3a0dc290564ae4ecc89d, 0x4605c99fb5908f08d9, 0x10672652a0870845, 0x84c13abb8ffdd756b6bc198, 0x8c0527341f9e8d4, 0x8f4061299c1fad1c6, 0x11837a19b7990ac841ff8e4,
0x3326085ed3ff7bfab6bc8e9, 0x119742e1bcfdac856f8ee, 0x419c992aaca5a5198, 0x233d85c37990ac8456f8e4, 0x4605c996de81f8ef, 0xcd821776bcfabac856f21a, 0x419c994aca5a5198, 0x8339329505a5198,
0x200000000007dc827bfbf48a7692f1c6, 0x10672652a083198, 0x1063e52a083198, 0x1063e5a083198, 0x54142a55b55d4ed431c6, 0x674e0ab8521a, 0x2b3a6dd85288, 0xa41955610b8529a,
0x32d5d9b3d85ca93aab3a1305c4, 0x20c78a0831c6, 0x10551565a087029a, 0x20aa2a8a087029a, 0x940832a1285ff460, 0x8410a8ba95907462, 0xf8fdc2ae8015c0, 0x20aa2a8a08350c,
0x200000000000000000001c9d093ad04eca35c4, 0x1f703b2918e7ee564301f3, 0x7d4fa131954639043d0316, 0x92f1b8c639054a51713, 0x9413eb4cca976e4047c3, 0x20a4a8a08701f3, 0x1281254504b6316, 0xfb95e582aab6a7990caf5ad,
0xfb9757c7505556d470ef5ad, 0x25024a8a08321a, 0x20a4a8a08350c, 0x1d17ce9054eea64ecc5ad, 0x13efb8675405413cc5c4, 0x206a8a083288, 0x2a9082ad59dd54d5ad, 0x2502682a0870220,
0x20a682a08705ad, 0x250268a08705c4, 0x20a68a0870713, 0xfad4d1bcd8b6e1bff7c3, 0x20000000000000007a9b87d2bd14ce0f7fb, 0x1281341504b6483, 0x25023582a08376d, 0x2502682a083483,
0x20a682a08376d, 0xbf81a59d017fb, 0x20a68a083813, 0x250682a0870712, 0x40082a0870821, 0x4008a0870318, 0x2000000000035ce4a47594982713, 0x40001200000000007fad64dbf48a7692f823,
0x250682a083712, 0x9f8ab3e03e98241d, 0x3e0182a08341d, 0x5231b46776713, 0x40082a083713, 0x4008a083288, 0x3ee77b65450bd0318, 0x7dc0a9fd450bd0318,
0xfb81515450bd0316, 0x1f7c8495928d27d95318, 0x1f702a2a8a070273, 0x1f702a48a503029a, 0xfb954005c32dc316, 0x3261d5468085713, 0x2502682a070788, 0x20a682a0705ad,
0x1f73d856df208dc6bc79e, 0x11e4ea758017c3, 0x940ac6285ff460, 0x13df55bbf4f51a7821, 0x21502a7182a03462, 0x129d6a482a0379e, 0x2502a7182a03318, 0x7dd29254504f21a,
0x9eba4284504f823, 0x54905f385ff827, 0x542554a92285ff460, 0x7dd20ba9282f827, 0x940e09f767642d20828, 0x10f92e9d6755764750520828, 0x43aa8e4215c8422f46c205, 0x7dd295484504f205,
0x1f1caedf29551b8521a, 0x200000000000000be97734d590ba12cf, 0x2502a482a0321a, 0x4f5f25505ce0f460, 0x20a682a0345f, 0x210054e7460, 0x129de718a035ad, 0x40000014736a1d2d69a82729,
0x4000000f3ee052d69a8276d, 0x80000019facf8708a03729, 0x129de48a034cc, 0x250a718a03273, 0x1f70a48a03205, 0x4cf3f55bbc7052eb5cc29a, 0x250a148a0322c, 0x250a48a0322c,
0x25068a0329a, 0x33a30c2b6f929da5cea5308, 0x4008a03308, 0x9404aaaf40cc318, 0x2a6faf1854aae42cc5ad, 0x2000000002cc67731922aa554c2cc713, 0x94f2350295043cc5ad, 0x40000000000c000000684713,
0x1318f6a0656dd326dcc729, 0x159d6dda813ba95543cc4e1, 0x7dceb5027704c2cc729, 0x98c6ae63502d03cc79e, 0x2b3ad2a813ba95543cc4e1, 0x33a7731a81686dcc4e1, 0x98cee63502d03cc4e1, 0x98cf23502d03cc5ad,
0x94f23502d03cc4cc, 0x16a8d1d801729, 0x94c69531b61e5d2379e, 0x253d74b8cbb4bdcdc323823, 0x4a971854aac6cc823, 0xabeeb8dd4056b82827, 0x4a55531a86a955459b0828, 0x23dd4c69531922aa8dd4c2cc5c5,
0x98da6350295501cc5c5, 0x98da635029503cc4e1, 0x2bb2970f2a9497c827, 0x400001f5aa076506ce7830, 0x54c6f1a814aa947cc835, 0x54c6575072ca8d7c83b, 0xa98cda3502375380cc841, 0xa98de350295501cc835,
0x20c80bd801841, 0x98de350295501cc835, 0x98de35029503cc845, 0x95e35029503cc823, 0x22b8064828be, 0x94b263502d03cc828, 0x200000abb255706b86f7c827, 0x98de3502d03cc5ad,
0x54237a813baa45cc713, 0x95e3502d03cc827, 0x2579c20ed54dd7c828, 0x95e3509503cc8c9, 0x4c6f1a86abc2cc346, 0x98de350d501cc8d4, 0x98de350d03cc8d7, 0x4af1a86abc2cc346,
0x95e350d501cc828, 0x12bc15df5d76d7c703, 0x54af05749645cc8d9, 0x95e350d03cc703, 0x2a7ae04bb0f2e7cc8d7, 0x98c10854aa9e42cc8d9, 0x98c10854aab4c2cc8d9, 0x940a814aab4c2cc220,
0x1718c0f69848d9, 0x2a52ca8540b5eaf7c8db, 0x54c608540b5eaf7c8db, 0x4a7ae08540b5eaf7c8dc, 0x940a814aabc2cc220, 0x4041cc8e4, 0x2498c0854aadc3cc318, 0x1318210a95302cc318,
0x12815029503cc220, 0x13181502d043cc318, 0x13181502d03cc5c4, 0x1281502d03cc713, 0x128150950c2cc743, 0x128150d0c2cc76d, 0x1281509503cc220, 0x98c103dd75041cc788,
0x128150d03cc70d, 0x200000000007920a65ec6982713, 0x8000000000018c30cc852a098630788, 0x128502d0c2cc8d7, 0x7dc7a70d0c2cc8e6, 0x94aa528d40068e9, 0x413ad5ece803d08e9, 0x2005829553ab5542100dd0133,
0x36005480e9d0179, 0x640caad55085b25342cc133, 0x94da70950c2cc343, 0x2003d1876657da10221e, 0x95e70950c2cc21e, 0x12850950c2cc232, 0x95e70d0c2cc343, 0x12850d0c2cc232,
0x12850d03cc57d, 0x5d5201a952ad57f, 0x8000027ae303d5fa34bc703, 0xa4a04ac8e35ac8e6, 0xfba84dcc6bf2b4a86f7c4cc, 0x7dd52635f95a555ef7c4cc, 0x7dd5635f95a555ef7c27c, 0x52d018d5fa369c4cc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x98cc763276fd55fa37c706, 0xfbbc6a75a555ef7c27c, 0x9ebafbd40b4de7a37c83b, 0x1f7525540a54de7a37c83b, 0x1f778d4eb4a86f7c83b, 0x1d71bd6d6f752a0838e6, 0xa4b251d8156a838ec, 0x4f5d526354eedfaabc4ac8ec,
0x2ea92aa52950414a9c8ed, 0x248e0d8018ee, 0x9ebaa4c6a2ea555ef7c5c5, 0x9ebaac6a2ea555ef7c27c, 0x9eb9b46ddd4a86f7c5c5, 0x1d71d9553bad6a838e6, 0x249ebaa4aa9dd4a826f7c8ec, 0x13d778d45d4a86f7c27c,
0x13d75498d7c34a86f7c5c5, 0x13d7368d537e950c6c8ec, 0x27aed31a814a86f7c4e1, 0x27aef1a814a86f7c27c, 0x2a16a5be77c4e1, 0x3eef1a814a86f7c5c5, 0xfbbc6b5b54aaef49ac703, 0x4f5d40a527752a81c83b,
0x54c615b1a832ba95547c8d4, 0x27aef1a81686f7c703, 0x3eef1a81686f7c5c5, 0x32eaff12950de38ed, 0x1b5555807d55fa79c8ef, 0x40000000000000f6aaa00ab8ef2f69c8f0, 0x200000000000007b555583dfa87a34bc8ef, 0x21578d6b4a86f4bc706,
0x21578d6b686f4bc8ef, 0x7d55636fda554f2f7c8ed, 0x263558d40a555ef7c8ed, 0x26378d40a555ef7c8ed, 0x4fd4596950de38f0, 0x4c6f1a814a86f7c706, 0x2a0615838ed, 0x4000015764a03b86f7c8f3,
0x4c6f1a81686f7c703, 0x54ed5e39508150417c8f3, 0x4af1a81686f7c5c5, 0x94ba10a955b8360f, 0x27ae0842a5572f4bc8f3, 0x27ae082b5aa6f4bc8f5, 0x4f5c0a814a86f7c8dc, 0x98c0a814a86f7c8db,
0x98c0a81686f7c8f0, 0x40000000000000005d0817c828f5, 0x36a12ac86542055aa6f4bc8f7, 0x940a814a86f7c743, 0x940a81686f7c743, 0x523d480034d8f7, 0x4f5c0854a9a5cc32f8f8, 0x4af1a9c3a9dcda0c346,
0x27aef1a814aae46c8f8, 0x13f51bd415556fe79c220, 0x26378d4eb4aae46c220, 0x4c6f1a814aae46c346, 0x13d71ad49d6b54c3958fa, 0x52a52a8b3a542abc8fc, 0x12a864c6a29c6a95f7cdc828, 0x11dc01e5918fc,
0x134c65bf556ced8d52a6fac828, 0x2700148109c902, 0x2698cb7eaad9db1aa54d1c907, 0x27aef1a9d6950c6c8fa, 0x1d71bd6fd2956a838e6, 0x2698cb7eaad9db1aa545ac908, 0x269eba86fd56c74aaa545ac41d, 0x9eba86fd56c74aaa55e0c41d,
0x13d77faa814aabc6c41d, 0x138550894811c908, 0x75d4d5553f4a5552af5bc908, 0x27aef1a814aabc6c27c, 0x4f5de3502950c6c27c, 0x2631ad49d6b54c39541d, 0x4c6f1a9d6950c6c220, 0x10ecfd4607b4957462,
0x9a7ea37b52956a9861462, 0x11a9aa94a5552a9d2ad7d0, 0x98d563502950c6c706, 0x98de3502950c6c346, 0x41d28210a955c8260f, 0x131815029504c6c318, 0xeb8c0f51b8539a, 0x1d319742b596556a7772f706,
0x21e8d5a034d46c7d0, 0x10654a5953525553b85835, 0x9eb81502950c6c205, 0x13181502950c6c205, 0x4c6f1a9d6d0c6c220, 0x4f5de3502d0c6c220, 0x95426e60d75528527c, 0x9faaade725d54ad53729e2cf,
0x98de3502d0c6c220, 0x13181502d0c6c205, 0x1d087b9822cf, 0x947a3502950c6c318, 0x94a054b74c27339a, 0x4aa1571aaa840ab547c39a, 0x2a12ab8d6c74ab547c135, 0x95e3502950c6c135,
0x95e3502d0c6c21a, 0x41d28210ad5c82220, 0x1d50956423fa55aa67d2f318, 0x8000fd50956423fa55ae7d2f318, 0x1281502d0c6c318, 0x100000000003da69565ec6982346, 0x521e086990801348, 0x8000000000e07b5d7de4252dc2739a,
0x4af3816ae46c45f, 0x11a1e09f410801480, 0x20aafe7b814ab5ce36483, 0x20aa53dc3f4ab5ce36483, 0x95e702950c6c135, 0x95e702d0c6c135, 0x400018000000000018fca993f6adcc32f206, 0x128502d0c6c206,
0x12850d0c6c21a, 0x47970b7ec04a721e, 0x9410b52d054a7232, 0x128502d07c232, 0x11403bc343, 0x95e7485582c45f, 0x947ae14850b2c483, 0x16b9d4277b46bc485,
0x5a6b55d0ad92ecef488, 0x95e748507c483, 0x95e70d07c485, 0x12850d07c50a, 0x4a36ba52d0c965ad, 0xec81a52b5c4, 0x94f74a5a1825c5, 0x9461a52d0c9650b,
0x128c34a5a182462, 0x942a52d0c9650b, 0x12854a5a18250b, 0x924b54b3b5ad, 0x4a35a93ad0c7b5c5, 0x400002c65b1927187a797260f, 0x12c94fd49d6b54c39562d, 0x1296fd49db1b54c399162d,
0x248240b703, 0x94b7ea4ed8daa7a795706, 0x250a05a18227c, 0x94352d05642b616, 0x128c34a47603712, 0x128c34a5a03712, 0x12854a5a03616, 0x98c6f53ac052d743,
0x250a05a03232, 0x250a90a18221a, 0x4a16fc2adcb627c, 0x942a42adcb650b, 0x128548504b6743, 0x56423c2fa4af767, 0x250a90a083767, 0x25785efc2ac0ff76d,
0x946b21ecfbf7d5cf27b0, 0x5432297ded15a2, 0x4a3d0ba42ac0ff7b0, 0x947e5bf9377c7f7b1, 0x14f8ca5913f7e3f27b2, 0x4a36ba42ac0ff5a2, 0x251e85c321765fcaa376d, 0x128f42f7e1774fcaa33f5,
0x946d748558163f5, 0x12bc2f7e15a7ff5ae, 0x25785f43db4cd622d, 0x25785d215a7ff22d, 0x251b5efc285ff5ae, 0xbb4501680ab76d, 0x4a36ba4285ff5ae, 0xaccc8a5057b1,
0x946d74850b657d, 0x128f4f7f292ac0ff7b2, 0x3ab53f709e77d5d523821, 0x4a005908f206823, 0x29127eaad5665dcd2aa0a84827, 0x251e9efc12ac0ff27c, 0xa85e1f867b2, 0x4a3d3a42ac0ff27c,
0x8fc2a28033b7b0, 0x9461a42ac0ff27c, 0x251e8d6c0da66ff5a2, 0x4a30f74285ff821, 0x9461a4285ff5a2, 0x407ebd5666556aa2845ae, 0x104aa5acaaacabaaac9bcafea93aadd05ae, 0x9472b48558165ae,
0x128c3485581627c, 0x128c34850b63f5, 0x150bc08657d, 0x947a74855865a2, 0x1002556643b4aaa65ae, 0x200dd0f674e536405ae, 0x947a7bf0a0320b, 0x128f4e90a03241,
0x25186904a035ae, 0x11f85554c574b4f2662b, 0x2518690a03241, 0x4af3a42ac7b63f5, 0x95e748558e33f5, 0x17141a450b, 0x95e74855863f5, 0x252d83e7b2b4dc7645f,
0x4af3df850b65ae, 0x95e7bf0a035ae, 0x12bce90a0322d, 0x1d9d3f0cb6473b24d, 0x1285bf0a0362b, 0x250a90a0321a, 0x100000000000000163d3aeec927bb51dfaab241, 0x4a3d3d81adcb6241,
0x4a3d3d9e55816616, 0x947a7b0358161a2, 0x2000000000000002c7a75d2927bb5d74aab241, 0x8f4f7a197adec3b241, 0x40000000000000058f46aab3b2035d74ad27c, 0x2393ac9409df2a3616, 0x4ad30f28aa96d70d, 0x4a3d3d9e514320d712]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x4a3d3d9e558627c, 0x947a7b035861a2, 0x4af3d9e5586241, 0x95e7b035865a2, 0x4a3d3d9e5166743, 0x55205ab6bea0b767, 0xa94173657b0, 0x947a7b3ca0327c,
0x3a993b5ee0b712, 0x947a7b032c6616, 0x128d6565be921d5597743, 0x128f4f6060831a2, 0x128f4f606031ce, 0xaa40b56d460b20b, 0x1d292d3d5d74f616, 0x64b7fba5b0db552af6d6,
0x4af3d9e506d743, 0x95e7b3ca0327c, 0x12bcf6060831a2, 0xf9c35929fa5b37ea36d6, 0x12bcf606031ce, 0x1285b0358627c, 0x255dd925bea34cb20b, 0x250b6060320b,
0x95e70d5861a7, 0x94d59991273, 0x12bce1a030e4, 0x12850d06d1a7, 0x250a1a031a7, 0x152c8029322c, 0x95e081ac77c232, 0x12bc103582c2ce,
0x4af04b482b77c5a2, 0x257843e96826f7c6d6, 0x12afeac0a5a1d5957739, 0x251e83e96826f4bc462, 0x25783e96826f90bc5a2, 0x25783e96826f4bc462, 0x25783e96826f7c5a2, 0x4af07c2826f7c651,
0x95e0f850417c6d6, 0x4134280c739, 0x15294163684c63743, 0x4af047686f4bc462, 0x4c635896b5eca35f1, 0x4af047686f7c135, 0x7cdfa5003462, 0x5416e13d75535d1adada9cee86426aacc14c,
0x95e08186f7c14c, 0x12bc103017c232, 0x8f4bab696854ebc5a2, 0x95e0f82507c5f1, 0x95e0f8507c5a2, 0x12bc10307c485, 0x4af087d2d0de3651, 0x95e10fa5a023651,
0xe87496a820b6d6, 0x95e0fa5a023232, 0x95e0fa5a03232, 0x257fa93ad0de0b651, 0x80000000000002000006a9675a0a816bf, 0x12bc11da035c5, 0x12bc21f0a18260f, 0x95e10f855b8328b,
0x12bc21f0a08362d, 0x1082d43b651, 0x95e10f8558628b, 0x84f2a05a6ea675765fa, 0x12bc21f04a0a15fa, 0x13002f640bdd2706, 0x12bc21f0a0a1706, 0x12bc21f0a0345f,
0x12bc1f0a08360f, 0x82432501f4b3ae6eb0a8bba56655, 0x95e0f85586655, 0x2a5925a7aa776737, 0x15995925a7aa356b738, 0x101a11e941fa92743, 0x12bc1f0a0a1768, 0x12bc1f0a03232,
0xe96d7835ae, 0x8203c23d2c86d00821, 0x4078472b3b27d92a640827, 0x4af04f2ade5a170d, 0x95e09e55b8a170d, 0x12bc1035b8a11f0, 0x8000000000000002d00828, 0x257820608a182d,
0x200000b07e35ddcbd8a92be833, 0x106484001c2902248, 0x81c9999b95bb91acaa52d9901a1, 0x4f7ddd68000583b, 0x8d5552b403ca000845, 0x1757753aacd9ecaa6419fb4ecabb537, 0x10392ab3372b7723595484159901c1, 0x25782060831a2,
0x95e09e5583611cd, 0x2000000000000000c75acecb655ee195550f322, 0x201aa400c150062b8, 0x33aa01caaccd9eca81686442db, 0x49d01e5567d7656554fb250032c, 0x96006667d76565fb250032c, 0x95e09e559611cd, 0x12bc10359611cd,
0x806aaab32ea7aee2ec942ab2e51f0, 0x25782060a11cd, 0x2578206031cd, 0x129e1f0a08231ce, 0x65c3a0051f0, 0x25296f2d4aa95c6c231, 0x128ff0a08231ce, 0x128ff0a083231,
0x128f035b823241, 0x102dab952c9e4002ce, 0x251e06082317a, 0x251e060831a2, 0x1d0580c220, 0x94f0f8558628b, 0x947bc8513a1322, 0x129e1f04a502132c,
0x94f0f85052f32c, 0x129e1f0a0a1322, 0x129e1f0a0332c, 0x152c82918241d, 0x1281f0307c445, 0x947f8558e328b, 0x128ff04a02a1322, 0x410ca85646769860b45f,
0x128ff0a0231ce, 0x128ff0a03322, 0x128f0358e3241, 0x1294b3ca02327c, 0x2519a0602328b, 0x251e0602317a, 0x251e06031ce, 0x129e0307c241,
0x95e1e5685308d, 0x128685681c0e4, 0x12868507c27c, 0x2500107c437, 0x95eb2855863f5, 0x12bd650a0308d, 0x12892855860e4, 0x251250a0321a,
0x1289095860e4, 0x259021203232, 0x251212030e4, 0x4a002031a7, 0x22d4fc3e46c232, 0x86a9f85582c245, 0x10d5303582c29a, 0x100000000003c6d7a9fc9a8398231c,
0x814d46aeaaf6f7ff2a10ac842cc339, 0x1015a3ea80b5d02f8, 0x27a85d54fc10a86f69c133, 0x10af86d420db75d72f8, 0x27a85d54fc1286f69c339, 0x400000000001a18642914d653e0, 0x2000000000079ea1b59959d92b54c59c3f5, 0x4b2d505b25346c45f,
0x13d436a7e7570a87657c133, 0x27a86d4fc1286f69c133, 0x4c3687424d6514c, 0x2d76865424d65339, 0x4a62d4d2cfaaa53f5, 0x4f2da9f8250c6c133, 0x2000000000078c5a9fc9a83982483, 0x26f30dac854154dc29c4c0,
0x42eeb7400ed44cd, 0x6c90da9f82150c59c1b9, 0x84ebcbaaec9aabccce9ca83be34accc179, 0x81bebaa5ee42b3949216ccc179, 0x6c90da9f8250c59c179, 0x830da9f8250c59c179, 0x830da9f8250c6c179, 0x4fa6ca8071b9,
0x81da9f8250c6c1c2, 0x200000000002d46a85234ce7320, 0x279e54fecb0c6c33e, 0x13072a6f3a4b54c6c3f5, 0x24d8e54de74904c59c457, 0x4f55a9bc82504c6c0f3, 0x4f7a9bc82504c6c30e, 0x4f7a9f82504c6c4c0,
0x4f7a9f8250c6c133, 0x41654fecb0c6c33e, 0x831ca9bc8504c59c4cd, 0x835a9bc82504c6c0f3, 0x86a9bc82504c6c0f3, 0x10a5ad50bce86f9c179, 0x86a9f82504c6c30e, 0x86a9f8250c6c4c0,
0x260ad654312e7cc4cd, 0x153f5ad6472436a3cc4d0, 0x155556a84d540044b8, 0x80000000000a596aad4fe5c314d61c3e0, 0x8db776a7fe12436a2dc31c, 0x262d6557461cdc3c3e0, 0x2aab0d3067eaac4cd, 0x81da9f850c6c31c,
0x15b91abab9a964b25346c133, 0x86a9bc8504c6c0f3, 0x10c80037b4133, 0x7764a2ff9c1f3, 0x555336f7b5bb77ca4274208, 0x32f7237bda954d5f66774350c135, 0x10c23957b59d5359b0e81c08d, 0x86a9f8504c6c08d,
0x86a9f850c6c08d, 0x81da9f8507c0f3, 0x7418cd6a0decc135, 0x890c74a964176198, 0x86a9bc8507c198, 0x86a9f8507c198, 0x32b251a8da31decc208, 0xa98a72d61c23a,
0x1d3ef64aa0e9cb9c1f3, 0x8cdd6b52dc1f3, 0x2aae1019b023a, 0x3a72357b49ecccbe9faadc3c245, 0x10d53030c6c08d, 0x10d530307c198, 0x150796806208, 0x2000000000002570ea964234e42c245]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x800000284b273827b636253, 0x473acae842d0b2c245, 0x2030307c198, 0x1030fd96182245, 0x55af77b2b3a10f9e541253, 0x1030fa64a182253, 0x800000000000ebfb95ed77426982288, 0x100000000003c6ad7bf3fd3b5d34dc7288,
0x1030fa5a182288, 0x23716e52fda86ce33b29a, 0x4000000000c1400ad80502e1, 0x1503ca85521919cecaa422aacabb2e1, 0xacb55420720d55230e, 0x15032b9a952192cecaa422aacabb23d, 0x154cb5caaaa55578407aaaae19f, 0x5aad592bd523d40fd502df,
0x54a9b7fd39d0a2cebb19f, 0x2a0b8d42a0c9d4a00023d, 0x56001540fd502df, 0x2026543ece803d02e1, 0x192a81da83275d92c805023d, 0x2061f04a18219f, 0xbac36a7fb6e952842723d, 0x2352a43fa732244bb23b,
0x4a00d0c8e902253, 0x1b953b86d666547aaf96feae21c, 0x2061f0a18219f, 0x101fd9618221c, 0x203f0a18221c, 0xc84046b21d, 0x116ef326e9546b23b, 0x115a280223d,
0x2061f0a083245, 0x1030f851231d29a, 0x1030f85123629a, 0x1030f850b62df, 0x2e033a06cef2e1, 0x200001727ad7283764db812f3, 0x2000016350ca559bb26dc2cb2f3, 0x2061f0a032f3,
0x101bc8504b623b, 0x1125d92edef63b1d21a, 0x101bc850b621a, 0x203790a083200, 0x40000000000000000003c60f4de6d41aa3523b, 0x203790a0321a, 0x203f0a0321a, 0xbfa86fb6f204272fbb1c1,
0x23717b6e24272fbb175, 0x10a829550eaa93aea546b2a90501a1, 0x4603b6e24272fbb175, 0x2a5b0cb7d25aa1911a1, 0x4fd7e9f0c2011c1, 0x454aaa95eaaa53aacb46b2a10623b, 0x654afbd0cb9ea925ddb23b, 0x40606182175,
0x80000000000000000000f7165f521f05473b23b, 0x400000000000000000001d0552cdbe5aea3b1d259, 0x203030b623b, 0x1019e5046d259, 0x2033ca083259, 0xa4352ac0d81265, 0x406060831a1, 0x11fd9d65675a64aab811c1,
0x7c6e902fe779bf5d51c6, 0x2033ca031c1, 0x40606031a1, 0x80437f2507c1c6, 0x103f06307c0ec, 0x12c38250b2c21e, 0x15294d2dc241, 0x20108253092c259,
0x20108250b2c259, 0x14aae96b0d65069c14f, 0x10086ce507c14f, 0x10086cb0b2c1c6, 0x10086cb07c1c6, 0x201082507c14f, 0x3363eb75a92a811be, 0x20108507c0ec,
0x2008507c0ec, 0x12c0b0b2c14f, 0x20050b2c1c6, 0x124152ac6083259, 0x12c0e507c25d, 0x10c94d06427274, 0x2002507c2e1, 0x12c0b07c14f,
0x1024d07c0ee, 0x5542abab21a857eed79d791c14e, 0x152765407d041ec, 0x20052c2c0ea, 0x200507c0ea, 0x4b0f29297e36104, 0x96978251236104, 0x9697825127104,
0x12d2f04a0314e, 0x258704a031ec, 0x965697051f2, 0xd8978250b621e, 0x1037825127104, 0x1136f04a0326f, 0x206f04a0314e, 0xd81e5250b621e,
0x1b03ca4a03274, 0x100000000003920b661d427281, 0x2008251236130, 0x200825127104, 0x360704a03130, 0x224904a031c6, 0x40104a031c6, 0x1b07a4a0320a,
0x2e37318d125d6b21e, 0x12c0e512721e, 0x20000000000480000000001c90c3b31be7128, 0x20025127128, 0x2581ca030f1, 0x4004a030f1, 0x4291fbc320cba11c6, 0x2060312720a,
0x40c060326f, 0x2008a1127274, 0xa4350bc3481281, 0x200851270ec, 0x2aa4ccec872e124b104, 0x42379d91d94fcd2effb18a, 0x963cd12718a, 0x800000000014337e0a341f2274,
0x292754e99716fa129a, 0x12c039122d296, 0x12c03912713b, 0x12c0b1270e0, 0x1024d1270ee, 0x2000000000000000000003fc599585cfcdbb5999113b, 0x20051270ec, 0x400a030ea,
0x4ba5dd31da098610ee, 0xaa852bf4801104, 0x2ba73f81b29ba1150, 0xbe93ba52801152, 0x6c27bdd3014fa1150, 0x965641d31f40986118a, 0x9d66540b24fa11bf, 0x46b693030ce3c1f8,
0x15559d2e9fa5a0986120a, 0x20000000000000001631b8202a1861259, 0x118dc13030ce3c20a, 0x400000000005812bbc81a0bc259, 0x11fdf99e50ce3c296, 0xb543a10a098229a, 0x1d3b697c76bd44ac2df, 0x276a92e9f850ce3c2f8,
0x6d2eabba7e99286797c30d, 0x3e3f49f8250ce3c30e, 0x253b6cee9af5a09861311, 0x9daa6774f56d0c6c31c, 0x13b54cee9e870ce3c326, 0x9ada42b2a95d1d982e9f0c179, 0x941029ada42a6ea675d1d86e9f0c08d, 0x9cb8de774f57250cd0c08d,
0x3e3f499e50ce3c08d, 0x2a3f49f8250ce3c0e6, 0x23f49f8250ce3c169, 0x80000000000003a3fcacdba6f561e46c179, 0x11d5d6546f21bd5abdb5e46c179, 0xca8ff74f4f90ce3c179, 0x2a3f499e50ce3c0e6, 0x2142bad38cd6b29b2c135,
0x23f499e50ce3c135, 0xaca7693014e3c169, 0x3e0df99e50ce3c1c2, 0x151643e0041e8, 0x7c1499e50ce3c1c2, 0x41499e50ce3c169, 0x5ed017a11e9, 0x6c5bd5030ce3c1f3,
0x400000000000000a65b5501209861239, 0xda875030ce3c239, 0xf875030ce3c276, 0x8e6c55030ce3c151, 0x1b7d1bced96d304e3c1eb, 0x8c649e50ce3c0e6, 0x2eba7b396d0ce3c1eb, 0x47209e50ce3c205,
0x4649e50ce3c0e6, 0x2b3b238e91cfa1135, 0x65f4a38e3cfa1135, 0x459e50ce3c0e6, 0x36fbaeb6930304cfa1169, 0xe961017a11eb, 0x647b205, 0x1b7dd7f4981b54cfa1169,
0x23f581867d6b150, 0x1fd06fcc6d9554cea5169, 0x47eb030ce4b150, 0x82b030ce4b169, 0x459e50ce718a, 0x7cbf303145c239, 0x10000000000000027d2a1f1c0412f28e, 0x7c6398ed14a3c14f,
0x7c6399e5123c08d, 0x7c499e5123c08d, 0x7c59e5123c1c2, 0x459e5123c239, 0x7cb09e513a1241, 0x10000000000000026d52a1f1c0416b25d, 0x3f6a6f8ed1416b25d, 0x1f1afc768a5d6b0e0,
0x1f37c768a5d6b0e0, 0x7c59e513a11e8, 0x3f6a59ca528adb3b25d, 0x7c6909e5127150, 0x7cb09e5127150, 0xf8b790315a0b21e, 0x171c04aa2b241, 0x1d54a8674a528aa1552eb25d,
0x92a137b5fc24aadabeb26f, 0x7c59e51271c2, 0x745806a5d6b1e8, 0x32fbba00dd59321e, 0x4957be404a4b26f, 0x7f4580e5d6b1e8, 0x1f1c02c29328b, 0x323c768a5b7b28e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x5f7667436c82820296, 0x20000000011a0000000000fab36eef361919c82820296, 0x56109e51293298, 0x852375d9df1cd1deb302, 0x21b00e902304, 0x56109e5127298, 0x5609e5127298, 0x200000005d93d9554ee955bb302,
0x459e512725d, 0x2000000000026c69fa5a0982231, 0x81bf3014e62c30d, 0x80000000000702190c84698230e, 0x3a6f98ed0ce7231, 0x6d5ebbe3801232, 0x33a7f8ed7a82326, 0x3a2cf56d0ce7335,
0x74598ed0ce721c, 0x1289d5030ce719f, 0x7468ed0ce719f, 0x157ff9acc1cd6514c, 0x1f3a93b2098dad93aac130, 0x1031da6c7a599d684cac1f3, 0x849e50ce7130, 0x4955bf303145c0f3,
0x1f5aaef8ed145c14c, 0x87c3a0051f3, 0x8399e5123c08d, 0x296aa9764f6515a0b223, 0x2ab5ff0e802ab231, 0x44f99e5127150, 0x3eb55df1c04a4b1b9, 0x965403c60b223,
0x8399e5127231, 0x849e51271c2, 0x543f98e3ce0bc249, 0x3f66f98e3ce3c259, 0x7ecdf3014e3c26f, 0x86d47a7f7e950c6c2df, 0x5c0755477080f54319, 0x65c351bb852724e3c203,
0x17934abcfd2d0ce3c2df, 0x3eb5798f250ce3c2df, 0x52aba5698e3ce7326, 0x56198f250ce3c339, 0x42ae7e800feaac33e, 0x36a617adfa4121b0347, 0x40000017ea6fcce155d61b01e6, 0x8305bb2edfc855fc2aa83222,
0x1f7bcfd3250ce3c1ff, 0x3ef798f250ce3c222, 0x1000000000000003b405016d225, 0x4dede5aa00bd4e7225, 0x7c698f250ce3c225, 0x2e71d64ed5270309ccc2df, 0xaaa9acde7e968677cc34d, 0x1b51c7a76a938f50dcc34e,
0x17bcfd3250ce3c1ff, 0x2f798f250ce3c222, 0x234fd3250ce3c1ff, 0x4b2a1d692098229a, 0x4698f250ce3c1ff, 0x101d309d2a083200, 0x98f250ce3c203, 0x4699e50ce3c1ff,
0x84eddaaa9bc9a75202caec222, 0x200751cba085016a, 0x755a9196432004cacac19b, 0x99e50ce3c16a, 0xaae8131c04a3c19b, 0xfcac3301ca3c19b, 0x4d6098ed145c19e, 0x864b2002decc1bd,
0x4699e5123c1ff, 0xfa6dea6004209, 0xba8d1c04a3c222, 0x7552b200d1ecc225, 0x99e5123c239, 0x4327d31d2a0832ce, 0x64d2198ed0ce52b2cf, 0x64d2198ed0ce4b2cf,
0x856b0d23b322, 0x3a06c239bcb64fcb331, 0xa965611a3982335, 0x366f98e6b0ce4b331, 0xe856b0c3cb322, 0x6c598e6b0ce0cb322, 0x64c598ed0ce4b2cf, 0xc98b3030ce4b322,
0x7ed216025d6b335, 0x2101652b339, 0x7ed60853224a4b34d, 0x169fa00534e, 0x29695e57b2514f6135d, 0x4698f2512728e, 0x1d28026635d, 0x740a5a12a96cb374,
0x3ab2599bb50e96c63b69cfcb3b1, 0x27f99e5120f302, 0x27f99e5127150, 0x4699e51271ff, 0x329bb498ed0ce4b223, 0x1bfd1f9b82d0ce4b288, 0x337e5498ed0ce4b223, 0x98f25127288,
0x99e50ce7302, 0x2171accdda9ac9054a4b245, 0xeaba8c0316ca36320, 0x5ce69b508d5481322, 0x2ea6f98af14a4b245, 0x99e5127245, 0xa8d934fbea8f50520f302, 0x64cdd5030ce66302,
0x6565d5030cea5320, 0x9fc8493570dc3deafff331, 0x4f09e50ce7150, 0x5d5429954a64ab73bf5dc331, 0x3e305bda9a4af335, 0xbaa9f837729928277a661c5, 0x954279e50ce661c5, 0x43629e50ce66318,
0x5629e50ce66331, 0x54279e50ce661c5, 0x4279e50ce66335, 0x479e50ce61634d, 0x43629e50ce36318, 0x10aa87776c70844adecc3b1, 0x54279e50ce363b1, 0x4279e50ce36318,
0x10000014ceaba57e824ea53c9, 0x479e50ce36318, 0x479e50ce66331, 0x1f0c01ea1534d, 0x4aa12d4f286b09df3c9, 0x54279e50ce71c5, 0x4279e50ce7335, 0xbeaceccabdd9e4015bf3b1,
0x479e50ce7150, 0x14aa9bc3e3b532bb2f18a, 0x6468ed145c097, 0x479e5127097, 0x2a7eafd5014e61618a, 0x54d6cf501661618a, 0x54d6cf50166618a, 0xfa9a8950166618a,
0xfba895016661ff, 0x20000079952a426c8543bd97c1c5, 0x412ade8427d4c84070e203, 0x15bb5bdd5b73bba52a5d04230ac1ee, 0x6de509e5120f1ee, 0x6de29e5120f1ee, 0x5e29e5120f1ee, 0x10000243ca9657426c943bd97c0e6,
0x1952cae84d92b5ce350c0e6, 0x8309e5120f1c5, 0x819e5120f203, 0x2086dcab27b2a414274299, 0x5e509e5127299, 0x5e29e51271ee, 0x2b7531eb4cb9286e155b6310, 0x8309e51270e6,
0x819e512718a, 0x9e5127096, 0x219401c5, 0xbc51da1c0203, 0xa8f1e4a0325d, 0x21bea5774b0b4a08100299, 0x8afa96805810021b, 0x13df541df54ccacf9dd8fc08a92140,
0x9a07296a5280730f, 0xaac53ca0317a, 0xbf836a8071ee, 0x4ab33a9b15f3f2e7efa0310, 0x5479d25166310, 0x5479e5166310, 0xa8f3ca0317a, 0x400000000000000028f224ca1ab25d,
0x56556463f86318, 0x173ef674a50ea614e, 0x479e516614e, 0x4000000000000001f431c0520ab25d, 0x479e50b6296, 0x8f3ca0325d, 0xeb9bc0161f296, 0x211c0416b318,
0x9808ed0ea6331, 0x5f5ef536806335, 0x8309e5166054, 0x819e5166054, 0x94f1c0522b0e6, 0x932b21432c2ad2f3, 0x1033ca0318a, 0x36f0c768a776ab152,
0x179e51662f3, 0xa9abc7608061ab331, 0x279e5161623b, 0x24f82516351ec, 0x27f8251661ec, 0xe9201faa623b, 0x9e5166331, 0x11e4a0335c,
0x42f3ca032f3, 0x1274083c11ab369, 0x1d571ca5d3de96cb3b1, 0x4ff04ae003b1, 0x26a94da9f8d5481322, 0x26a07cff4e4754813b5, 0x4ff04a031ec, 0xe812bbb870ee52f3,
0x13ca031c1, 0x40b25162c1ec, 0x37604aced2f3, 0x560cf65162c27c, 0x96e51c1bc322, 0x561365162c27c, 0x5420e728b3fc18f, 0x865a0a9f406e2c310,
0x841ce5162c18f, 0x20a94d046d322, 0xa94953b800bc3b1, 0x2a1d1536f162c3b5, 0x841a5162c18f, 0xfbd736127c, 0xeca41e6a813b5, 0x179133613c9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x41a5162c18f, 0x25162c1ec, 0xfa6c01ea64261, 0xb80d6507c3ca, 0x81a5069c3ca, 0x81a507c097, 0x1dd0e39257412a9c282, 0x742baad51805d282,
0x92ab6dbc3d3, 0x4d02504a9c274, 0x4d025069c282, 0x4d02507c18f, 0x1770502ca73e0, 0x5e304630b294cad3f2, 0x54d69e640ea533f5, 0x2504a9c247,
0x25069c247, 0x2507c18f, 0x124a0f6b81274, 0x40000000000000001643b49ee6a1b2e1, 0xd841a5482d3f2, 0xd841a506d41f, 0x1000000000000000b2e02cdbfa9f26420, 0xac1a5482d1ab,
0xac1a506d29d, 0x1b0834a030e3, 0xac2c65487163, 0x15858ca03164, 0xac1a5487163, 0x15834a03163, 0xca40171aeb1a9, 0xd81a51261d1ab,
0xd81a54822d1e1, 0xd81a5122d1ab, 0x15494a38061e1, 0x7c68b7f06e66258, 0x100000b70146512a53f2, 0x100e5122d1ab, 0x100e506d258, 0x1b034a030e3,
0x2028ca031a7, 0x201ca0322d9, 0x201ca030e3, 0x56a16329ba7164, 0xac61e512661a0, 0x1699c6e0adb8bdd222d, 0x9a3465126622d, 0x9a1e512661a0,
0x4aba1f3653543097, 0x4a196129740ed0e4, 0x2a1e51269215c, 0xa41ce1f716617a, 0x1ddd2490fbe9e614e, 0xfbca90aad18a, 0x2a1e51266097, 0x8634651266054,
0x234651266054, 0x21e512660e4, 0x9fb8ec70c0aa3b14e, 0x21e516615c, 0x251266128, 0xb96ed780617a, 0x251661a0, 0x54a6bc2caa51ab,
0x1d043c86ad35f596b1ec, 0x2346506d207, 0x468ca01322d, 0x468ca031a7, 0x43ca031a7, 0x200000000000000143bbb250e6c1bfbacecaab207, 0x2506d22d, 0x834a0131ec,
0x834a03163, 0x4a030f1, 0x4eaf3031262c163, 0xe941d31d2a08318f, 0x2af3031262c097, 0x1951fee981adcce3c18f, 0x56f3031262c163, 0x14b405b061eb,
0x2f79b471262c19e, 0x179b471262c054, 0x6c0e98ed0ce3c19e, 0x839b470ce62c1ec, 0x839b471262c0f3, 0x32a3b5dd30304ce3c14f, 0x449b470ce62c14f, 0x37e1bb4db63ce71f8,
0x96543a02a08320a, 0x400000000000003a4b2a1d01506d20a, 0x9b470ce62c14f, 0x7c3769b42ca3c1ec, 0x9b471262c1ec, 0x1073031262c08d, 0x433030ce62c0f3, 0x2f3030ce62c054,
0x13030ce62c097, 0x13031262c0f3, 0xc9e1030ce62c14f, 0xc8c1030ce62c163, 0xa85417ea0516a, 0x8c1030ce62c14f, 0x20a7e378d7fec0a3c163, 0x41030ce62c054,
0x82a8ed0ce3c0e4, 0x400162a656ef1d2a0314f, 0xfb8d51c0a66151, 0x2000000000000079ad5aa0d506d163, 0x1030ce62c054, 0x8fb0314e2c097, 0x400162a656e5b1da08314c, 0x1031262c054,
0x8ed0ce4b097, 0x424768a5d6b0e0, 0x1140e660f3, 0x492acd3f4e3b14c, 0x1031266054, 0x8ed05660e0, 0x451da1c014c, 0x8ed1660e0,
0xbc10316614f, 0x4103166151, 0x450316614c, 0x103166152, 0x112af050ceb2115c, 0x2a937dd3030ce0a9c163, 0x2f798ed0ce0ad163, 0x1798ed0ce0ad163,
0xa5a028955bd18f, 0x4ab798ed0ce70ee, 0x4f798ed0ce70ee, 0x1798ed0ce2d198, 0x1798e950ce0f163, 0x14b41ee18219f, 0xbcc76ae4e702c, 0x1798ed0ce702c,
0x2b5b38ed0ce70ee, 0x15b38ed0ce70ee, 0x1b38ed0ce715c, 0x21550010ceaa70163, 0x4dd42a58d2e314cea516a, 0x2a08ed0ce70ee, 0x5e08ed0ce714f, 0x42a5d4a5e314cea5163,
0x26f267d93a80b7cc198, 0x208ed0ce7151, 0x817698e3cea1c15c, 0x6c698ed0ce7198, 0x5c7569f815052719e, 0x5c75698f5052719e, 0x40003dc75698f50ce719e, 0x8398ed0ce708d,
0x4698e9504ce7130, 0x4698e950ce7130, 0x4698ed0ce7130, 0x2a072004169, 0x5545579a1e7179, 0x98ed0ce702c, 0x100003aa820d512a508d, 0x5628ed0ce7198,
0x800000000000003775aae503504cea1c075, 0x32d5596950cea1c075, 0x478ed0ce7075, 0x6437596950cea508d, 0x3ea7e52810b8e675976130, 0x228ed0ce708d, 0x8e950ce70ee, 0x8ed0ce702c,
0x740a4cd185255d55075, 0x81498f514a1553075, 0x96a0771521508d, 0x848ed12708d, 0x1498f514a1553097, 0x1f5001aa153097, 0x8ed127075, 0x11da0308d,
0x8f50ce70e0, 0x1030ce702c, 0x8f51270e0, 0x6cc0d645d265250e3, 0x10312702c, 0x11ea03075, 0x20603075, 0x2000000000000000000000e5494a0cb08d,
0x8082bd62d096, 0x101512660e3, 0x92d12660e4, 0x1d01e4a830ee, 0x101051266096, 0x10512660e4, 0x11266054, 0x1166054,
0x10151270e0, 0x1010505270e3, 0x10105127096, 0x105127096, 0x112702c, 0x20302c, 0x2101655054, 0x1b301693075,
0x1301666096, 0x7dd52010eed760e0, 0x3eed2e810e4ecc0e0, 0x36a0ace74124ecc0e3, 0x2b6a2ce74124ecc0e4, 0x5414e7560ba4d0ea, 0x17bf2a99ce740cee93bd0ec, 0x36b6b39ce8a14e3c0ec,
0x6d459ce8a0cce3c0e4, 0x8000039d2a35b9493820ec, 0x10098f14ce70ec, 0xaec8930604ce32c0f1, 0x57404dc12ebf2c128, 0x80000352154fd4694ce3c130, 0xaec89300cce32c0f1, 0x15d01300cce32c128,
0x157701300cce3c130, 0x2000000776aa53046924ecc135, 0x4000000ce49046924ecc135, 0x1b701300cce3c130, 0x10bc3300cce32c135, 0x10bc3300cce3c14c, 0x2101300cce32c135, 0x2101300cce3c14c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x1bf5bcc6927d73b14f, 0x5c1ea64fcb150, 0x100547b7015c236151, 0xa9abc893f3c735addcab152, 0xaec89300cce360f1, 0x10000000001c1405dd7dd23dc2714f, 0x15d01300cce360f1, 0x15d01300cce7128,
0x87592986dc1ee71edb14f, 0x473fd29adc1ea675f3b14f, 0x2101300cce714f, 0x210146c161, 0xbaa800924accc163, 0x20000000000f51b2a630182164, 0x1b035300cce32c16a, 0xad87791a3982175,
0x1b07300cce32c0e4, 0x400001f5aad0271cce7130, 0x201300cce32c130, 0x5d54a903f24861135, 0x4e54581f9242cc135, 0x201300cce3c135, 0x81fc7b7015c23614c, 0x56c3aa5277c83151,
0x1501d300cce7128, 0x201300cce36130, 0x201300cce70ec, 0x158a1d01d61c128, 0x1b0353014e360e0, 0x55c5bb9802abfd014c, 0x1b073014e360e0, 0x15b5e85dcc7f38432a4d0e4,
0x200000e63bb854dc990946f2aaa09c0ea, 0x2013014e360e4, 0x533aaea385cfd25c37c0ea, 0x96d43a99e2d4b50ea, 0xceac9cbc2e7ece9419d1c14c, 0xac98395292572163, 0x100000198e414a478216a, 0xfe8e0c87175,
0x2013014e70e4, 0x10000b5d07e6b4b76643230ea, 0x1083f300d23c0ea, 0xab89f300d23c0f1, 0x2ed24aa365552314c, 0xd89f300d23c0f1, 0x103f300d23c0f1, 0xf8a3d4a3c163,
0x201300d23c135, 0x103f300d20f16a, 0x1083f300d270ea, 0x2286d4dca308f654a7179, 0x1b07082a15a0b18f, 0x103f300d270f1, 0x210130605236179, 0x2101300d236198,
0x2101300d2714f, 0x20130605236179, 0x201300d236130, 0x201300d270ec, 0x81f99661e0f130, 0xdb83b50820a52a0b14f, 0xdb83f301670ea, 0x81f99a1e0f16a,
0xec86f0516a, 0xd89f30167130, 0x103f30167054, 0xd839f8a12360f1, 0x1b0730612360e0, 0x2ef5eafc3367281179, 0x1b07306127179, 0x1b0730167198,
0x2013016719e, 0x2e0fd56456946d19f, 0x6dc1f84569526619f, 0x226d5564569416d1a0, 0x6c4da84569526e31a1, 0x3626d66450299b61a0, 0x6c4da845099b2c1a0, 0xad976a11476552eecad1a1,
0x3626d422b4a933cf19f, 0xd89b508a1232c19f, 0x3200d40811a0, 0x8581391e62c1a1, 0x6dc949527611a2, 0x6d6c2a85b2a04f611a4, 0xd81a84569a62c1a7, 0xd8581391e361b9,
0x2ea04ed740a95f61bf, 0x1b03508a30e32c1c1, 0x1f712a17d842affbc1c2, 0xd859aa50761c5, 0x1b03508a1232c0f1, 0x81aad8e60e612c19f, 0x40002cb23dcd83630c26731c1, 0x1b0350a12612c19f,
0xd81a853075f61c1, 0x1b0350a1232c0e0, 0x103550260e62c1c5, 0xd859aa0ae61c6, 0xd81a845d1a62c1cd, 0x6c0d57455396e2c1ce, 0x1b03508a1262c0f1, 0x6ec92ab42a16351a7,
0x130b02a024d1ce, 0x175b91d5e5cf2aa920bc1da, 0x6dc6a85d1a62c1da, 0x1b53c3376d50fe62c1de, 0x36a7866ee4aa0a62c1de, 0xd81a85d1a62c1cd, 0x6c4fad8eae0231c1a7, 0xd859ab60261da,
0x1b0350a1262c19f, 0x1b0350a60e3c1a7, 0xd859aa06d1de, 0xd81a85d1a29c1e6, 0x6ec94b42a0d51e8, 0x128ab6ea1564d3f57ac1e9, 0x2ae718555bf6142b601eb, 0xd8c0a85d1a3c1e9,
0x2102d40811eb, 0xb5e1742d1ec, 0x6dc3d8551eea0d1f7, 0x4a57ba81f2ea1c1f8, 0x16849035c21fe, 0x1b0350a1229c1e6, 0x2f6e0fc1f7530350fac0ea, 0xbfbcb56dd41f7530bea1c135,
0xd89b50a123c0ea, 0x1b03502a123c135, 0x175924ed49912150fac1ec, 0xfbcb7654f7571d2a530ec, 0x1b0350a123c0e0, 0x2003094002c212c0ec, 0x1b035011a62c135, 0x3762542dd71952661ae,
0xddc81501a62c1cd, 0xdd89501a62c1e9, 0x1b03501a62c1ec, 0x892ab817d0aa51f8, 0x6e4fd1e29c1ff, 0xdd895081a0a9c1bf, 0x1b571a5cebc21969c200, 0xdd895081a29c1bf,
0xdba895081a3c1e6, 0xdd895081a3c1bf, 0xdd89501a3c1bf, 0x200000000002edcc7299553b93d4fbab5201c2, 0x7c15590fba0a86c1e6, 0x800000000003048647486c200, 0x1b03501a0bc1c2, 0x1b03501a3c1be,
0x868fee0261f8, 0x401abb23a4dd61fb, 0x14d85565643029d2c1ff, 0x1080485575543549456201, 0x1083b5081a612c1ff, 0x12c69dad557573b238ff661b1201, 0x9405552800e02202, 0x2057b0acab552a3aaeacab9842e649ad54203,
0xb963c555555595737570c8fe467f76612c206, 0x255515e0f6b9400208, 0x200d6aab2b366ebb6bf12e612c206, 0x1b2e82553c3ab210c80620a, 0x40af65951a62aaacacab9842e720952d54203, 0x566742e8a320b, 0x2057b04698ab2aab2b210aac80221a, 0xb9634c5555555957375537b3cdcad6431d203,
0x102432a16470c800421c, 0x86cb9e74698ab2aab2b210aac80221e, 0x1977e8d315555556566d4ded76418a3220, 0x1971eca825552c3ab210c806222, 0xba418dcbd0002223, 0x426ef23d56aa541d642100211c, 0x8644d8000a954225, 0x21b2ef95052a3aaacacab9842e6352a954226,
0x40bfe15904aa5ea40806228, 0x108d508342612c201, 0x108d5081a612c1ff, 0x10d5081a612c1ff, 0x10a8d1d557432870552201, 0x204a6c2ab2b2195a54ec203, 0x10d50811a62c135, 0x86a847bc262c206,
0x203e96e542777b7abbe46e66229, 0x4b05a765795df775d570bfab46eae6622d, 0x3f251ba935555559597577575d48373f61231, 0x172c698ab2aab2b36a6f6ba9958a3239, 0x2efd1a76575555995975537575d49ebee3231, 0x5e6964ed757d5f2abaa617182f372a4239, 0x2f0296d5542b2eaa6eaeaf73c62c1e9, 0x17b2aaa8d31767567cc21bb558e621e,
0x5dfa34ed6aab2b2b2eaa76ef655047e6231, 0x2e3a8d3156656567cdd5dce6ed66e4d3a3521e, 0x2e58d3b5aaacacacbaa9babb9cdda8ece7a3521e, 0x8a6e15d5d046e5ea817400239, 0x10d908565411ba8eaaaaaa390aa9b98776ed2f5202, 0x815cb052a3aaaaaacacbabbabb987566ed2f5202, 0x1977ca825552c3ab210c806222, 0x9bbc8f55aa952c3ab210c80611c,
0x4365df2a0a5475555559597b757730e9ed2f511c, 0x3ef215904aa5ea9408d00202, 0x10d50834262c11c, 0x45006ae8f061e9, 0x3a3486d54edbe046631c203, 0x76dc5535276121e, 0x201691eaca8f06222, 0xa64b251a9472aa772d750b46631c228,
0x5c0cd24500079d4ec229, 0x4b4b64b508cfc6ab0e54ec22d, 0x957c0ecbe1b2161bdc231, 0x4163a85bb2baaea942199059d2bdc239, 0x20bb5b1825551d75a0c80623a, 0x212ad950a451e5412134a2c23c, 0x10d4aeae825551d754290c8410623e, 0x7ec0a52daccddbc9bd9cf4a3b9d5dc23e,
0x86a8479e62c203, 0x9644954a55206, 0x402e423d5955003228, 0x96914b508cfc6f0e54ec07c, 0x1339ae86a16eb834aecd1a8, 0x151f65b5d519baa9bab85e6dff3a2c22d, 0x15d81a5ff14bd001000e5, 0x955e457d97c18650e1bdc231]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x4d011946b7f2fb2dac87230955a7d6abc231, 0x10d0d5081a62c1a8, 0x20bb5931825931575a7b080222d, 0x848fe54fc2aa8ebaa264344c231, 0x1091daca8412d8abaa2664144c231, 0x82fe4a3c55d539babbab85e6df2e5b0dc239, 0x20bf931825931575a7b080222d, 0x1091fca8412dda5f55ebaaa61483ae95c23e,
0xfca847dbf5473f35d75f0eca2c245, 0x82cea14a82000fb2a0c247, 0xfcc814b6b2a9755375757b9a55dc22d, 0xfbc96412a84ae129d6b769c34202, 0x9ef5081a62c202, 0x10d5081a62c135, 0x1013229c3250c001a8, 0x8486faab2aa9535755f76b823d75d2c1a8,
0x5e78151aa4d1ff, 0x103b5034262c1a8, 0x4554b641ab7a02d95d6136, 0x801043b501a62c136, 0x11552296a15aa84703b22c203, 0x1035667e67f5556ee4ae04a2c206, 0x114578197aa9555cba50022d, 0x101be4abaaba834662c10a,
0x3e3e95ed5004231, 0x41c6a2aa425315655547b802103, 0x1140759552fad8ee04aa0c103, 0x15d5021002c200239, 0xe95492d8000223c, 0x2d9503aaa034ac878123e, 0x3732b20c94c50b7ed674a1124056, 0xe941777d5deaeba607dd3f7057,
0xaec9a5001c200074, 0x80103b501a62c057, 0x54a1413e375f074, 0xaeaa89900005103, 0x103b501a62c10a, 0x80749092eba2cfa9dd850421d4c1cd, 0x101edaa6aa5c1e62c1cf, 0xa8d50a92a0051d1,
0x203db9d5c75480a62c1cd, 0x203db9d4d5480a62c1cd, 0x32f786c61550ba71d206, 0x203db54d5480a62c1cd, 0x203db54d501a62c136, 0x57424ccd811e62c1cd, 0x801681501a62c136, 0x1d5011d94042661cf,
0x56544ccdd9402612c206, 0x56544ccdba404261622c, 0xadcd501a62c22c, 0x2133a4eea82000f3aa4239, 0x8a0951aaa0801c0023e, 0x834eda0a54c0c8d657d5d5fa57b9d5bb2245, 0x5454ab541cf8554a1819d52ec247, 0x3ad05f6a11cfccaadda9cfbe8a54ec248,
0x101d431ca941fa92249, 0x1d682fb59551cfccaaddadfbe8a54ec248, 0xacb52ad52e674eaea0d9d52ec126, 0x1d6829726676e555d6d5fa57b9d52ec126, 0x212531caaaad076855914a2c24b, 0x101908aa90001e42424c, 0x1099d5154aab707141b3aa0c1b4, 0x200765d65572aa6ab6d70254ec126,
0xaec9459bb0011b4, 0x40086adf80a62c126, 0x2482557156566e6554a1819d52ec247, 0x8a001d503c2424c, 0x12412d8ab2b3732ab3a1819d52ec247, 0xac980659724d, 0x1092765d74732ab276d70254ec247, 0x2097752cd9caaa62acaa8006248,
0x426654eca6eae72aa9866b2aa73b1216e1248, 0x33bb7aeaff2d1d655676b27a3f1c3b2d056, 0x101ab691caacc83c240d5, 0x200765d7572aa6e76d70254ec245, 0x8010d5480a62c056, 0x8010d5034262c11c, 0x8010d501a62c057, 0x1681501a62c11c,
0x23000f32eb6d751d266126, 0x3af6a5904a51aaeeab27a9ae615ad136, 0x8592bd3dbae9df954d9b3f7136, 0x10d5480a62c056, 0x20b42c8f3336baab32bd5055ad126, 0x8d0a55aaccdaacaacc82e04aa0c0e5, 0x232c26561b3979b93fa9ae33c9c126, 0x11a1501a62c07c,
0x10d501a62c057, 0xa8640754aa507c, 0xb47b501a3c0e5, 0x74c1a864354aa5126, 0x3e4dd9e055427154, 0x9e84616b54081166, 0x4b7e4b4ae198e31cd, 0x103b501a3c126,
0x742a86471d4aa5154, 0x81995528142a1c1cd, 0x4c3c829b1d4a7203, 0x10d5480a3c154, 0x2fa7e63843a9eba361cd, 0x7ffc709254a81206, 0x16815081a3c1cd, 0x1681501a3c206,
0x7ddc23845502d7c22c, 0x412c04083239, 0x10d5081a3c245, 0x10d501a3c247, 0xd8c7f08a60e62c248, 0xd8c7f08a1262c248, 0x1b18508a1262c0f1, 0x1b185081a62c1a2,
0x1b1850a60e62c1a1, 0x6c63cbad8ea02a9c248, 0x1b1850a1262c0f1, 0x490000000000002c3475ece87ba87dd4e90942c19f, 0x1b18501a62c0ec, 0x6ee47f08a60e3c19f, 0xd8c7f08a60e3c214, 0x1b18508a60e3c24b,
0x6c63cde8aa68324d, 0x1b18508a123c24d, 0x2d6b4f591e3c253, 0x200000000002d76566457bbd90955a94c258, 0x2a354a00eac8e0894c259, 0x400000000005dc8d552eeb2b27b2a0aa814c25a, 0x11aa51c91eac8e0894c259, 0x6d5d6aa97759fd95d2aa814c1fc,
0x1b185081a0bc0f2, 0x1b185081a3c0f2, 0x6ee47f0a60e3c14d, 0xd8c7f0a60e3c14d, 0x1b1850a60e3c19f, 0xd8c7f0a123c0ea, 0x1b1850a123c0ea, 0x1b18501a3c0f1,
0x66d53aa1f93d4a70f2, 0xdd8d0a123c14d, 0x521fac9920e62c19f, 0x1b070a123c0e0, 0x1909ad7743cd82ba1760ea, 0x1b070e0e3c0ea, 0xd89f01a3c0f2, 0x1349007261a1,
0x10000000000073821acce8300c1a2, 0xde8cdd52b32ee3b3032ea1c1a2, 0xdd8d01a3c1a7, 0x80000000000fbdb995fb595b71d839756bc1a2, 0xac8176b01bf, 0x1b0701a3c1a2, 0x52ad4e960c1b0c1a7, 0xb47f0e0e3c1a7,
0x4d60cac9a142661e6, 0xb921ba14d1ea, 0xb47f01a3c1e6, 0x16850e0e3c1fc, 0x168501a3c200, 0x12bbee6cd512a1fd20b, 0x11542c8faa3acc9c10aa152214, 0x150b23aaaaaad9566566c10aa152214,
0x89bf0e1c262c19f, 0x2e01aaacaf856674e1a15220b, 0x2a34b55953e964e1a15222e, 0x1700d55656d332b270a90aec134, 0x832786a5d2c8e14aaec921a14248, 0x89bf0e0e62c24b, 0xac9610ea5324d, 0x8dc6d7d6805253,
0x2b2ee7beb435434258, 0x969f0e1c2a1c259, 0x89bf0e0e0bc25a, 0x89bf0e0e3c25a, 0x40b0ae57427932625b, 0x6c006aa8790625d, 0x8fb2bccc85e564aeb71c650c1ea, 0x33e086a5d2c8e14aaeca8a11a14266,
0x8200d5280e92267, 0xa974b23caaaa8555d4e5ba112a152214, 0x8a159282591f564a1d038112c, 0x100031a62caaaa8555d4e52ba112a152214, 0x152e964795590aaba9ca8a11a14266, 0x103f0e1c262c19f, 0x109d2c940355555fd242c4c214, 0x1700d555556f656764e144c266,
0x8d1e55556f656764e1460bc22e, 0x11a62caacdabdacaccbcc85e93f7052, 0x832786a34c5d590aaeca421a14060, 0x2a3c595590aaba9ca421490c060, 0x10adc78b2aaab77e6fb2e10a90aec134, 0x103f0e0e62c052, 0x9a7f0e0e3c060, 0x103f0e0e3c060,
0x10b23ccbe55554291ee62c134, 0x81bcc80a133fc134, 0x1902264a01caac8004170, 0x83ee4a01aaaac8ba4ec93a4129, 0x21ac95e5ecc057351fc129, 0x83c34e964bd52b9c6395ba41a7, 0x53a591d655466f2b2772395ba4201, 0x81bc81a133fc201,
0x10379034262c1ea, 0x10253e55500c2c13e, 0x151a3eef8576493c22c202, 0x75a1c36aa6470800942622e, 0xcbda54aad91c33e63553004260fe, 0x80c352aaa647d59f31aa9802b66a330fe, 0x81fc80a133fc0fe, 0x8486ba15b09b8c0662c134,
0x2d9052951a5a82d00426202, 0x74061a975a3aaaac85b7e092b66a33202, 0x14e85f95df3f593b9487f351fc202, 0x644a54035550018122e, 0x43505a9f95d0aad97c602a6a4248, 0xda542ca7e574300926a3324b, 0x361a974b29f95d0aad9cd0e6a3324b, 0x10d416a7e5742ab7efe3483a6a3324b,
0x452435d0ad8dc603351fc202, 0x21974a08165d038124d, 0x1b928217e42119ca8e02a6a4258, 0x1b759282591f5642a1950381259, 0x81f81a133fc134, 0x1505a9f95d0aaba97c602a6a4202, 0x103f034262c19f, 0x10f7baa01ea807811a8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0xe84829c7a7202, 0x2f515ef32a502d797187cad266, 0xda5416eeadd9caf94b2e313a673266, 0x21a975bbab7672beffef2e313a6a33266, 0x41027304f, 0x86a0b7756f6542ab7efe313a6a3324b, 0x8200d52c805269, 0x10d037901a62c26b,
0x21a8dddf48556c3189d35b9324b, 0x10d03f01a62c24b, 0x1037901a62c129, 0x138e559165554a6df53d0d5257fb7d1ea, 0x1bb69564b295bb3590adbe85b2a81208, 0x457f80d33fc1ea, 0x6e4a085f9087d4f47494aa6a4208, 0x6ee4a09647d590adbe85b2a81258,
0x81f80d33fc1ea, 0x5320940000e44208, 0x103f01a62c19f, 0x12beb7d64a550957c14d, 0xa81f80d90fc26b, 0x11f8b0052726c, 0x81f80d97c14d, 0x1b02c1df552971e4722c,
0x148155eac85e54b2e373ce0c19c, 0x66d5e7dc03d9fd243e421b6, 0x81a370aaa3aaaaaa80041d6, 0x103c76bca40a14fc171, 0x476bca40a14fc171, 0x193ed2a01caa8078119c, 0x805ae52b7b18686bee0a0c1b6, 0x209f95055d4b2973c2e0c1b6,
0xe868573f41201, 0x15534a01d5400022c, 0x1bb92940a5e5566dd56c0d9e71fc253, 0x476fa40a14fc171, 0x15950efb254b8fba17253, 0x3e1a975a3caac87f043bb50acf26b, 0x23943e555233d76a83f5531fc26f, 0x1b0d468f2ab2557f818119c,
0x1bb9282591f5642b6eee15ea9d7258, 0x11edf4a0816a1950381273, 0x6ee4ad04795590adbbbbcba656aa9d7258, 0x3b6eaaa504b23eac856dddc0e67d71af, 0x405feb555d4c609363531fc1af, 0x476fa4054fc1af, 0x77e5543f2aaaaf6551f660c13d, 0x21a94191e55642aad7bac87fa3313e,
0x476f81a14fc0fe, 0x476f80d4fc13d, 0x5674ab9b2826832171, 0x40766ed2681321af, 0x81f81a14fc171, 0x2a52ae6fdc134971af, 0x81f80d4fc1af, 0x403fd4f7c734210c1b0,
0x103f01a3c14d, 0x152e9647555591aca964f2050c1b0, 0x1064a01aaaaafee964e144c1e6, 0x25d2c8eaaaaabaeb2a63373cc8a39aec1b0, 0x2a91402b2ad3c83b3a2c1c7, 0x479aba35950e9e41d9d2aec1c7, 0x1000acab4f2094241e6, 0x10b6b5755559b95950eedc9b20aec125,
0x2010e0e3c125, 0x100a40a133fc134, 0x53299280000112e, 0x1020c864a01aaaac800412d, 0x100a40a14fc124, 0x201481423c1b0, 0x10d00a40533fc1b2, 0x105cbaf1a8550fbf8c29b9b355bc1b6,
0x67c72ac8a152876fae7d95e441c7, 0x100a40533fc056, 0x2a5d68f2ab255752f8c5da9facf134, 0x100a4054fc134, 0x5da08e9f0ac942e410c16f, 0x201480a3c1af, 0x4000000002d2f21bba8e4ea0a71b0, 0x854d0a93a48a31b2,
0x1d01c7d938207733fc056, 0x43435d9380774fc056, 0x47d781a14fc056, 0x7fdbab37690a190fc0fe, 0x7fdbab37690a14fc0fe, 0x10081a14fc056, 0x20103423c056, 0x764ec095930fe,
0x1b682ad1e55666f54de4ec2d20c124, 0x4948edaa0806b30d80614124, 0x20101a3c0ed, 0x6c4fbd21c27124, 0x2d6ddad9ce1c2705b, 0x6c605564a5306fab134, 0xd8c7b50e1c2705b, 0x3633ee4a50643fab13d,
0x6ee412ac94a658212b16f, 0xd8c7f0e1c27171, 0x5addd2da18118c, 0x1b18150e1c2705b, 0x6c67d810643fab13d, 0x1b1850e1c2705b, 0x1b0870e0e705b, 0x6c4dabd20e7124,
0xeb401fab171, 0x6c4dad9a0e719a, 0xd89b50e0e7124, 0x5b25693208f4134, 0x1b0350e0e719a, 0xc8181065a9519d, 0x37723cbab4a658212b16f, 0x1b070e0e705b,
0x2082501d55ad0145213d, 0x44df97a0e2d16f, 0x80357664f029219d, 0x4aeab33e6b6b2a7ee0c8ba32b1b0, 0x81f857a0e661b6, 0x200e9f0acec8051b9, 0x4701d55abf26be709a10add1c1, 0x1055a501d55aa95141021c7,
0x43087fd451b62d1c1, 0x81f97a0e6613d, 0x116df4a083a82a1d00416f, 0x6df4a083a82a1d03811b6, 0x4a00d0c80e921c1, 0x1300bb27ce8051c7, 0x13df5425d29eab2955d02509521d0, 0x103f0e0e66052,
0x8a1d2806aaaaa91abcb80513d, 0x4769407555552b65a0d6141d0, 0xecbae8d4d6d65e5ce11631b1d0, 0x332971d640df920f1da, 0x801a8407559f2742d45521c4, 0x830fa5e0e2d1cb, 0x11c035559f0674e154a1521e6, 0x1061f0e0e2d1cb,
0x85ff0e0e71e6, 0x8c051aa906b24e85682141ca, 0x43b2eab336a72ebeef0b5e31b1ac, 0x103f18a0e71ac, 0x103f0e0e7049, 0x2010e0e2d060, 0x2010e0e71ac, 0xa864e9b051ca,
0x6c4fbc90e2d1cb, 0x8950a8645d0a71d0, 0x6c4fbc1e2d1e6, 0x743fd94938271e7, 0x21f1855675268261d1e9, 0xa401215281ca61ea, 0x40ff461e4133ed1ef, 0x21f185565641f38261d1e9,
0x25375574930e1fab1f1, 0x65554a93f50abe021fc, 0x941f251b20b, 0x81fbc938261d1e7, 0x17a7debf0caa51e9, 0x45e9401fa5001ef, 0x2f6b72a3a98de6d5f4b32fe3b1f1, 0x81fbc90e2d214,
0x23786a1005215, 0x81fbc1e2d1fb, 0x6c4fbc90e7229, 0x6c4fbc1e71e6, 0x81fbc1e71e9, 0x1b03508470e61d08d, 0x411d4b255072fab1ce, 0x411d4b295b0e61ab1ce,
0x964210a82db0e61d11c, 0x6c4da8db0e61d08d, 0x3fa03ab1ce, 0xdaa4a168522b1ec, 0xd89b5070e2d08d, 0x6c4da8db0e71ec, 0xd81a8643d0d22b23e, 0x6ec94b42a05e24b,
0x3626d54b293d04bb251, 0xd89b5070e7251, 0xd830aa4c3d0a71d0, 0xd830aa6490a2d253, 0xd89b51a0271d0, 0x3608e99d92b521e1ec, 0xd89b501a71be, 0x1b956ffd93e2ab1d0,
0x2d6bdc829695c0bb1ec, 0xd80be9470e71d0, 0x6c1fbe95a022d1ec, 0x360fdf765a0271ec, 0xd89f01a70f2, 0xeccda8c2aa6392be8bb21ab130, 0xb80721b7b5bbd58b673a61be, 0x83dcac9655325b15655542d1b8021e6,
0x81dad8d0e61d103, 0xb9c692c80510a, 0x8d55656cfd5656652604a32b122, 0x80161528e04aa14130, 0x103b5070e2d08d, 0x103b5070e7103, 0x6416195b122, 0x4032efa1528361aaa5590001be,
0x21952806aaaaa91abcb80513d, 0x46a9fc845b0e61d1be, 0x46bfc845b0e61d1e6, 0x5642acc8429f121ab1e6, 0x2354fc322d93e61d19d, 0x1fb34a90ab1b0, 0xeb85d2800071ec, 0x1768a5046b2375575d559fb2cea6a52210,
0x40581755753b99fb5b06a61ab20e, 0x974a08165d0381210, 0x4c00574f900123c, 0x46a9f8645b0e61d19d, 0x46bf8645b0e61d1e6, 0x320129645281ca00220e, 0x81e139d4de5e4fb0e61d129, 0x2fa52e941382be72bee7920aab16f,
0x83dece5d287085433a1a4975f1a7, 0xaa554203a82d006248, 0x46a9fa45b38261d1e4, 0x2b635084caa8d5663b7d2aa954b5d1d1e7, 0x46a9fa45b0e61d0d4, 0x46bfa45b0e61d0d4, 0x33a69542d51b61d129, 0x2001c321da5dd619d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x81fa45b0e61d129, 0xae577cfc33e99146a0d1be, 0x4759fc85b18c62d1da, 0x11a84027559f4874aaa955f5f75ad1a6, 0x46bfa45b0e2d0d4, 0x81fa45b0e2d117, 0x4a7385556c32c96616f, 0x138cf5d64ae35b7022ab18d,
0x3a1775a95b0ea0ab1a6, 0x46bf8db0e2d18d, 0x4c005a8b96841a6, 0xa401215281ca01be, 0x81f8db0e61d129, 0x81f8db0e2d18b, 0x94d355752cb974f3e7ab18d, 0x2539ce5d5a553d121ab16f,
0x7f5672eaa1949e8abea0ab13d, 0x7f5672eaa1949e93ea0ab13d, 0x809fa4f0e2d117, 0x96d162b13d, 0x3a3485e5554a9792460ab186, 0x8b554c8f2ab3e6aaea3b2bac95ba413e, 0xa8742c8e19f0aaace8e0213e, 0x22c1b1433e6aaea3b5ac964ba413e,
0x200e9f0ac95e08618d, 0x107c7355751da4f455f5395b13e, 0x1013f070e2d117, 0x4b3e3ac8ad0713e, 0x5675c33b959d4aaf96395b16f, 0x129caaf2aabb2155f2c0ab122, 0x129caaf2b3b2155f121ab122, 0x7cbe772aaa50c9e8173db0b0f0,
0x100d55564f2aaaa109e4993cad16f, 0x103f070e61d052, 0x103f070e2d0f0, 0x521b9f816f6b122, 0xd8c550caf122, 0x540052aa947240e129, 0x809fc85b0e713e, 0x47297eabb6ba15b7d28d6c6135f7729bb16f,
0xd8d7609e186, 0xdbcee945716577cfd4dd4dfe42062b18d, 0x1b72e974aa0d657cd432a53a4a575f101, 0x6de774a2b8b2aaabe6b6a6ee59f3392a2b0d4, 0x809f8db0e70d4, 0x554004aaa840f0e101, 0x81f8db0e70cd, 0x1d939ce5d55293d04bb0d4,
0x32ee09740b55dd0381101, 0x1d939ce5d5a553d04bb0d4, 0x103f070e70cd, 0x2a0fec2e1fe2ab0d4, 0x4900dd26c484101, 0x5b7603aac8006129, 0x1931c1021395950bcbb96ecb77ab5cb13e, 0x36a180eab3fa480516f,
0x3b2b25040bf770681173, 0x8e5013ab5e564a97b0a2ab13e, 0x1013f01a2d173, 0x103f01a2d0d4, 0x40f037901a70f0, 0x17b1c102b592afc949b04101, 0x40f03f01a70f0, 0x103f01a7049,
0x7d64112b0c16b054, 0x1d0301270f0, 0x2e71666fdc90e7101, 0x200000000000000000012efe9357dd5755555990c966642332137, 0x5d460accd9490e2d137, 0x5d462ccd9490e2d137, 0x9214838ed61e13b, 0x5d462ccd9490e7137,
0x5ce2ccd9490e7137, 0x9b98c5083b4ae713e, 0x5a2ccd9490e716c, 0x80ccd9490e716f, 0x2e48f552793e2d174, 0x26281d4081176, 0x5a2eaa4f0e12d08d, 0x1010d9490e708d,
0x555764e9123b174, 0xa85d25233ab18b, 0x4a50954e13a5aee66057, 0x6c66cd9490e7057, 0xbe820a5defed65757d5d5cdc0eba1920d7, 0x860042f509e0860f1, 0x157015903c000e8, 0xe820a5eddd5555e55656d55d5cdc35042ba1920d7,
0x42ee10ed56de4f06a7103, 0x2e7366fdc90e7101, 0x54b3a0aadba80aa7103, 0x5ce6cd9490e7101, 0x5a6cd9490e7057, 0x84cd9490e7057, 0x100d9490e7101, 0x362e55647f2a06b103,
0x84cbc90e710b, 0x362f5646bf07b137, 0x1d2da0213a, 0x42ae3aea9413d123b154, 0x56448dd31ee3b16c, 0x2b32ae3a9da853d123b154, 0xe8421041d42b93b90c0016c, 0x23b0479d56aa3d53b5b919a8fa6ee32b16f,
0x2e2caa7ea8006188, 0x12524a400768418d, 0x10a6656452a9fa590854d68419d, 0x8249bb0050a940f3a619f, 0x10166840000e4521a5, 0x4104ea64203a8a0816441a7, 0x207eabe75ced4dc6b3d06e3b11f, 0x100508f4b21b52d5416f,
0x3a1084100f42100219d, 0x752d29ba7aac800619f, 0x6c11f6575599d9b74cfdaf46e66135, 0x3b226563eb1a5, 0x4b1ef7555555d73b530ccd9da5730ff1a7, 0x114005423d2c86d00116, 0x11e7f555555d73b59b9905a5737f1a7, 0x100bc90e7135,
0xd83d8d0e66137, 0x6c7cd8d06a7057, 0x129c0760cb1a5, 0x6de4d8590e713b, 0xd83d8590e7054, 0xd83d8d0e701e, 0x1558e755bee58270b054, 0xb74696805057,
0x1558cdf55a5d292713b, 0x2002192432001c0013e, 0xa6f6d4ea32ae9fbbfac955566b1052, 0x5dc094704aabfa6751052, 0x100d8d0e66052, 0x100d8d06a7054, 0x1010d8e70e708d, 0x13e9dbcb4360cb0f4,
0x2fd91e13ea87594a84240fc, 0x100d8d0e7054, 0x1701592540108d, 0x96799070e660ca, 0xce9aa7e17cf5b7d0f4, 0x655a500f6826440fc, 0x5cb2a094f955919aba97e4228424101, 0xaf429eaaaaaa335753d2c865b33aa40d6,
0x13d555557d4d5d4ddfde432d99d55f0d6, 0x12ce10706a660d6, 0x95c753f033c130f4, 0x12ce1070e660ca, 0x1b0e59254010d6, 0x2e5d0a7caac8cd5d4f4b211664240f4, 0x56bb3ea6aeb2571f8bf20ab101, 0x2021070e2d0f4,
0x2021070e70f4, 0x5675d3aeb2b254f9f63b101, 0x5675d3afab254f9f63b101, 0x757cb5d92eca8bb37cb102, 0xd842083aaeefc98c302331ef106, 0x1003c2aa1ddf539caa1410b, 0xd82094f555d959f37f758119af9df106, 0x8ec2104a0d432393b930400117,
0x12c70714666106, 0x12c7070e66056, 0x12c7070e70ca, 0x201070e66101, 0x201070e70ca, 0x6c5ea8f6a04d0cd, 0x1b07b040666102, 0x20000000000000024a6cc9a6e127106,
0xd8270d961266106, 0x6c32a85c3d0877cb10b, 0x1b0e1b00666106, 0x20000000000341f56b2e1f8110b, 0x823ac83a905117, 0x1b0e101a6611c, 0x4a73a85cb53f024ab122, 0x2021b00666122,
0x2305c72800f400127, 0x11d61480a660d5, 0x1b000e593c200127, 0x21e92520b1405ba412c, 0x104aae75b50adaa9baa9bdaa875775432b2a4127, 0x202101a660d5, 0x742ecef127, 0x1b016e4b8112b,
0x1b0e1b006701e, 0x10199b006712c, 0x2021b006701e, 0x1252101a712c, 0x201551dc12a96aaaaaa568264412d, 0x55d54300f6826440fc, 0x12ebd76aaaaa353b59d979d51c762b0fc, 0x202101a70d6,
0x363f1c773f492660ec, 0x6c7c9b212660f4, 0xd83d9612660fc, 0x523079fadb610fe, 0x100d961266106, 0x12c7b00666056, 0x201b00666052, 0x201b006701e,
0x1b070a1266054, 0x1b0701a66054, 0xcbbf478aaaaaab2b36a6f6ab33a38a3056, 0x1971ee82553c3ab210c80608d, 0x870921054a5e95520020cd, 0x10cb8e57415296aaaaab2b2108029540e0, 0x20101a66052, 0x1b0701a7056,
0x20101a701e, 0x150160f057, 0x40000016c13faa878d6a3060, 0x9c8f0ca401cc0ca, 0xd87f597050700d4, 0x4000001432be2a8331ed6a30d5, 0x255daa9e0c870ec, 0x1b045592cc0500d5,
0x6fc5c9660e70d4, 0x9ce895f00b00f2, 0xd84c9660e70d5, 0x415daab920c870f4, 0x1b0455b2410700ca, 0xdf8b0660e70d4, 0x1b090660e70ca, 0x43be4bca60e70d4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0xb7ce30660e70f2, 0xb7c90660e70d4, 0x12c90660e70d4, 0x2030660e70f2, 0xa467f5018d6a3060, 0x400000142aaa0d5e758fd00f4, 0xc8fb60060fc, 0x148c90a0e7060,
0x139f60d801102, 0x9cd980024ecc103, 0xd8fc90a0e7106, 0x1b0490a0e7106, 0x12ce30a0e710b, 0x12c90a0e70d4, 0xa43ab425e310b, 0x4c000000d2b64a8558fd00f4,
0x14a870a0e70f4, 0x148b0a0e7060, 0x2fa1708d5cce758fd000e, 0xd84b99a0e700e, 0xde8955009d000f, 0x574271aba9461670b4, 0x1b090a0e700e, 0x2030a0e7060,
0xa541ef5840b4, 0xad9e522c830ca, 0xa43a8716de30ca, 0x1b187700a70d4, 0x212d40010d5, 0x1b09016700f, 0x80003aeba8daa042a09860d4, 0x203700a70d4,
0x203016707a, 0x200e0e0f089, 0x1b01a0e705b, 0x329f7d14268a10ca, 0xc8370a02f0ca, 0x36000670bd, 0x200e0e70d4, 0x2001a0f089,
0x2001a701e, 0x11420e0f0e3, 0x10a0e0f0e3, 0xd8d3014ef00ec, 0xa8df1fc020f2, 0x1d090a05e30f4, 0x46a6e7f5d30a06c3210fa, 0x5def30a04e3c102,
0x5d2f30a04e3c103, 0x5ef30a04e3c0fa, 0x8d30a04e3c00b, 0xba9ea07c02102, 0x20b5204e3c103, 0x13410a04e3c106, 0x410a04e3c0fa, 0xb5204e3c00b,
0x13aa8200677cc103, 0x10a04e3c00b, 0x10a04e7060, 0x1090a0e3c0f4, 0x1090a0e700e, 0x10a0e7060, 0x1073014e70ec, 0x109014e70fa,
0x10b3014e3c0fc, 0x85b6350213c2e3c103, 0x13014e3c0e4, 0x10d014e3c0ec, 0x1014e3c00b, 0x1014e70c0, 0x1090163c0ec, 0x1090160f0fc,
0x109016700f, 0x131c0ba1075, 0x130163c075, 0x10163c00b, 0x852fb7702191840e4, 0x10160f057, 0x1016707a, 0x10350e0e0bc0fa,
0x1070e0e0bc0ea, 0xfbc05c6e70f4, 0x41c49a937f054, 0xa9630156bc0ee, 0x10701a0bc054, 0x6d5e2f52a50c0, 0x44da873d2f00c0, 0x4c750caa89681bd0ee,
0x45ca873d2f00ee, 0x80b8e3d2f0056, 0x838e13d2f0056, 0x10701a3c056, 0x15010e0e70c0, 0x10e0e0bc009, 0x10e0e3c0e3, 0x272a9873aa4f0ea,
0x806b23054619286044c0ee, 0x7405aa2fd66532f07463c0fa, 0x4000000000000000000004552baaac055e3c0ee, 0x4000000000000000000004552baa82d5e3c0ee, 0x4000000000000000000004552da82d5e3c0e5, 0x8099054e4a8070ee, 0x5e1852e067c2aa55572e94254ec0fa, 0x925b501a0bc0e5,
0x25b501a0bc0ea, 0x9c0056abc1000ee, 0x9ad51ffaa957ab55e70d6, 0x92f501a0bc0cb, 0x2f501a0bc0e5, 0x8afa1501a3c0fa, 0x55411da893527041, 0x1b501a0bc0ea,
0x107501a0bc0cb, 0x6413ba8f1e3c0fa, 0x1501a0bc07c, 0x4b5840e9470e62c096, 0x476be941a3c096, 0x1f01a0bc0cb, 0x4301a0bc096, 0x1d0e85fdaf07e60e5,
0x10101a0bc0e5, 0x101a0bc009, 0x87b501af0049, 0xe8dd502a01cc096, 0x101a3c049, 0x200060bc054, 0x27b5b85344f056, 0x20bc009,
0x23c000, 0x1b0060e700b, 0x103160e7049, 0xd9f60027054, 0x1900e0a7056, 0x2060027004, 0x101a0e700b, 0x20006700e,
0x20e700b, 0x124b6002700f, 0x92f0c1d2700d, 0x151aa1ca16049, 0x92f0c1e700d, 0x125e0027054, 0x920000000000000000001e0c9dcbee5c347e000a, 0x54ad503a5e430433dd2056,
0x11b60027056, 0x1382d3e005b, 0x22a803e0060, 0x1070c1e700a, 0x20e002700a, 0x4b6002700d, 0xaf4a3e41466a400f, 0x540014aa800700014,
0x10760026600f, 0x3600266041, 0x360027052, 0x5e0027049, 0x8d025266054, 0x9d6a2a5af7d6cd006, 0x11a00266006, 0x20026600f,
0x20027004, 0x4a0166600a, 0x20166600d, 0xa8c1b4818067041, 0x401e6600a, 0x20340a6601b, 0x1001a66006, 0x266002,
0x401e7009, 0x2016700a, 0x1001a7006, 0x27000, 0xc001, 0xe002, 0x24003, 0x2006004,
0x1501aa1ca16006, 0x2abbb2f0964966008, 0xabdaa9ca101a6009, 0x3248a00400a, 0x6d57765e101a6008, 0xddaaca101a6008, 0xdaaca101a6008, 0x20000003c00eaaab214bca8681009,
0x8201d65537eeaaaf264a600b, 0xacacaba837b2b2f243a600b, 0xaaaacda82101a600b, 0xaaca101a6008, 0x2080c908100b, 0x4a101a600c, 0x150aa96101a600d, 0x150a9e101a600e,
0x10a9e101a600f, 0xa9e101a601b, 0x8108b725b8101d, 0x7c17cf6aa5d08101e, 0x2101a601d, 0x1000000000000002955ab1c0e601f, 0xbc9c501a601f, 0xadbbc501a6041,
0xadba8f01a6043, 0xdba8f01a6047, 0xacc831c0e6049, 0x7564f6b1c0e6049, 0x155d2740618104c, 0x57564f6b01a6052, 0x2ab2aa175ff87077054, 0x206e87b3afd684056,
0x54957b55b9905e7468e600d, 0x2aab905e654b126043, 0x1006e87b3a1c9ad6057, 0x159919ebcbb87206105b, 0xa8554e2f81e600d, 0x150aa9c501a601f, 0x5e76a49481043, 0x10a9a451c0e6052,
0x5755d27f790481060, 0xaa92155d930b27d283a57061, 0x150aac501a601f, 0xeac9c51c0e6041, 0x10aac501a6041, 0x6411c0e6049, 0x10aa8b01a6052, 0x94f48081061]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x10a8f01a6052, 0xaac51c0e6043, 0xa8f1c0e6064, 0x204002486d00066, 0x8b4b6e4d7b55e0a452068, 0x159556fafa9d46beb7e947ad3068, 0xaac501a6043, 0xa8f01a6068,
0x1031c0e6064, 0x1180bbf9858106c, 0x210301a6074, 0x10301a6075, 0x22fa402e607a, 0x451c02e607c, 0x2a1de74616e607e, 0x364bade74616e607e,
0x19502b165c281085, 0x54f75f9c06e607e, 0xa855f9c06e607e, 0x9562f81e607a, 0x12ac501a6086, 0x4c11c0e6049, 0x128f01a6089, 0x13c51c0e607c,
0x13c501a6067, 0x2031c0e607c, 0x20301a606c, 0x11c0e6049, 0x8f01a6064, 0x101a607c, 0x22556607e, 0x21c0e601d,
0x42c0e6042, 0x57545267c9026049, 0x2006c8702604f, 0x22efe56caa3aa8f029207e, 0x5755657d8502607e, 0x57556578f026049, 0x1482b2101d42b2c82c4085, 0xae6412aa57d565575cc3762c9aee6085,
0x24cc896cb9421c8a302608b, 0x82556aa9d42edb3f84feee6043, 0x82554aad85575db262cc942ee604f, 0x7c72104aba11ea865ec2abf720608c, 0x158412aa57d565575cc36ea2c9aee6085, 0x290655d0aa96e6f65fbcfa608c, 0x1082554aad85575db62cc942ee608e, 0x2baab0767796e6043,
0x575560ec296e6043, 0xaeaac1d8502604f, 0xaeaac18f026055, 0x155d53dd37ae29e607e, 0x153a8f56aaa9575ae6024, 0x2a175d06ad5552a92e608b, 0x155d53df7ae29e607e, 0x15d53df7ae29e607e,
0x4ab2897929da608c, 0x119fb32af25a608e, 0x1000000000eabaa7d97429e600e, 0xb800f03684096, 0x800596416d92097, 0x400794f6840b9, 0x6552a9b1425280b5a600c, 0x575565781e6008,
0x364acad9b01f700c, 0x1492552d754b5500500e, 0x666642aa8eaaaaaa3aab8126049, 0x15d559736773d6607e, 0x17b2e82553d65754955f19d369608c, 0x258fb2baaca86472ea35973c6160bb, 0x2baab2e6ce156607e, 0x2baab2e6c2d6607e,
0x575565c815660bd, 0x64495660c0, 0x104aa955b99559571dba9fe4f32fa6085, 0x5566c2ab363b753fcbe466085, 0x2baa750766bd66085, 0x2baab0766bd66085, 0x8642192521f20c8060c2, 0x1b024aeab2a73085c233b8c6160c7,
0x575560c3bd660c7, 0x6dd434e595660c9, 0x2ab20b7a1c95660ca, 0x197f95084a87b0effa000cb, 0x8019332243c8408060d0, 0x5732242aabeabab36a5556bcacf6e160cb, 0xaccbaae9c76ea2d9656160d4, 0x4324ccc9224b60d6,
0x575560ec2d660ca, 0x3201c2394c86d000d4, 0x803599755d39842e5fb18c6600b, 0xaeaac1815660bd, 0xaeac8c1c828660c0, 0x2b23c3afa17410c2, 0x575646b4c80e6097, 0xaeac8c1c80e6097,
0x2a751db609f5cee6024, 0xaa841decea0ae60c0, 0x542ea13b6c1518cee6024, 0xaeaac1c80e608b, 0xd81947585e60c0, 0xab8c6754808da60c0, 0x159926557dc759e60c9, 0x1950b20a050d6,
0x168017260d7, 0x2b320557dc7919e60c9, 0x2a6ea34aee1d055da730da, 0x400611ccea83c40dc, 0x20ff375590a5aef6154ba60e0, 0xaeac8c18712600c, 0xaeac8c181e6097, 0x15803ee0260c0,
0x15d572e7ddc58f26013, 0x15d572e7ddc59e6013, 0x642ae51d7c75360c2, 0x94b20954b5955384edc996840c7, 0x2a17509d4aaead918da60c9, 0x495082552d555575a50020043, 0x109d73ec892d55557742f6baa275a0043, 0xeb9f40575595485ed422743a0043,
0xeb8e66412a9fabba10aa80608a, 0x1d72f86a6d655210a80c6608a, 0x12baae9cceaea1d918da6035, 0x2159d979d4b5d68d55d5a50a6043, 0x138d91f5642c8060c2, 0x6c00d56554a355751dc9e3f93043, 0x8754214f555555d5aab812600d, 0xea5ee74d2a85ac8a6b4d540cb,
0x36155d731aaba8ee65b6fa600d, 0x575560eda11c6600c, 0x5d364a4bd004a0000d, 0xb9d66412a9fabba10aa806043, 0x2aa25556f7085, 0x65d3720954b5955485d5c15bc600d, 0x575560eda1c6600c, 0x575560eda126006,
0xaeaac18e12600c, 0x57556b0cd80a600d, 0x57556b4d80a601f, 0x17b0412a96ab2baab55755f19d3696035, 0xedaa97ad0541b2154043, 0x874a6caa8eaaaaaa3aabc80607b, 0x360495d56552355757bbcfa6035, 0x3604a85d5752355755abbcfa6035,
0x6c092baacaa46aaeaf768c616043, 0x575565cd80a600d, 0x8032ba84e6175757bcb6c66024, 0x80350ba84e6175757bcd8da6024, 0xaeaac1d80a6006, 0x19d32d57675a90500d, 0x2bb6371aa95dda0e601f, 0x15db48d542aeed49e601f,
0x203c6a11ceaaac86026024, 0x95d5654e675776bcd8ec66035, 0x95d5654e675776bcd8da6035, 0x12baaca9cceaeed718da6033, 0xaeaac181e600b, 0x10aac181e600c, 0x5743c92de6013, 0xae89380fc2601f,
0xaeaacd080a6006, 0xd9d6ed01024, 0xaeac8d600e6014, 0x16aac30101f, 0x127c26033, 0x80082a7d6a807035, 0x6572e155991fa1d2aa890a44043, 0x980991acb54e6846049,
0x6495d5599d53e55775e5d56ce90a8544043, 0x15d59180026006, 0x15d5580026014, 0x7de0959e6035, 0x10aac680a6035, 0x5468fd6126043, 0x544a9478430e484049, 0x2159180026006,
0x202b23a6423948f044049, 0x4094a46a280704f, 0x215554c54c87d6532d5c9426049, 0x742aaa9460ea8c1003055, 0x22554c54ceafa832950e7426049, 0x74004cc8f04055, 0x100174332f4c9426055, 0xe8d1b8d5baa30cc83684070,
0x32d4ceafaabdda09c26049, 0x9641668604f, 0xccab8ea60660a6070, 0x848dc6a59d51cccc83c4071, 0x9e4d287341a294407a, 0x3fbe15d59548d4a5d753085cda28603e, 0x215580026006, 0xa8a11e12de6014,
0xf80b252e6033, 0x2682035, 0x6400035, 0x5400035, 0xe82035, 0x2082035, 0x5544f035, 0x80a83035,
0x1d143a5035, 0x2a68541035, 0x95406f035, 0x64c32f035, 0x12c80ad7035, 0x640dd93035, 0xa940957035, 0xac8005d7035,
0x10000000000000000b7b83035, 0x101a5035, 0x248241035, 0x1481295035, 0x1d04035, 0x4a02035, 0x2002025035, 0x5406af035,
0x250011035, 0x6542cf035, 0x1492a503035, 0x2083a503035, 0x1509a5005035, 0x129aa105035, 0x100215035, 0x129a50345035]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x12c800ad7035, 0x252802491035, 0xa4094921035, 0xa4948121035, 0x214802421035, 0xa81d505035, 0x674d91035, 0xa94957035,
0x4a694d7035, 0x4a0035, 0x16805035, 0x2a082003035, 0x2082003035, 0xac899007035, 0x3a284003035, 0x5473c8c208421035,
0x2680002035, 0x520035, 0x642035, 0x2a0000202035, 0x109400d005035, 0x130000000000000000000000381035, 0x320002400035, 0x26800002035,
0x2a0000342035, 0x320000244035, 0xec80099003035, 0x1528012900303e, 0x150801a500503e, 0x2100010403e, 0x9800000000000000000000018103e, 0x15292900303e,
0x11401a503e, 0x151a02a0503e, 0x1d0003e, 0x450003e, 0x2000000000000000068403e, 0x2003a503e, 0x150401a503e, 0x95492f03e,
0x214a42103e, 0x2d0403e, 0x150403e, 0x127749303e, 0x2d0603e, 0x16a800303e, 0x12e8005103e, 0x2000000000000007800303e,
0x14b4034703e, 0x2928014d103e, 0x80808503e, 0x24a94103e, 0x2a0354103e, 0xc9400d703e, 0xa940095703e, 0x29000010003e,
0xf9c007d703e, 0x10c89b0403e, 0x1d2858203e, 0x54055ab003e, 0x1b3c905428103e, 0x8e6cfd280a503e, 0x195280e8103e, 0x2007874f968403e,
0xebf80e8103e, 0x432f03e, 0xb4c02c1703e, 0x4001003e, 0x3200403e, 0x10d58103e, 0xa43d2503e, 0xbc86a8103e,
0x13816a2f03e, 0x24a4098203e, 0x10c809b0403e, 0x10200151f20603e, 0x2095e18103e, 0x22808203e, 0x114007d703e, 0xa4012150f03e,
0x12a8a00303e, 0x1d094580603e, 0x2750a92006603e, 0x1000000000000001ed020503e, 0x100d2603e, 0x204002a280703f, 0x8c06f03f, 0x3e02b9ec193041,
0xabbde003041, 0x54080c00041, 0x124a0156412f043, 0xc94d28a681043, 0x3a00308c1003043, 0x129401f26043, 0xecc8a505043, 0x12bc086043,
0x100257643b4b26043, 0x10ed783043, 0x104078460c86d00043, 0x14c829182043, 0xc82043, 0x150a92e004043, 0x3b60003049, 0xeb9bc006f04f,
0x9fb8ec70c12604f, 0x5c1ea64ff04f, 0x104001280e9204f, 0x964e9b05055, 0x2f6b72a598de6d5f4b32fe6055, 0x237865005055, 0x7f400055, 0x2d165055,
0x860042f29e086055, 0x10413258104d, 0x25580026055, 0x470a5e6070, 0x1580026070, 0xdbbc12126071, 0x5f40f4c8707a, 0x10bc12126013,
0x1b900e0e603b, 0xe80786607a, 0x84c134b79126030, 0x21780026030, 0x2780026014, 0x80026030, 0x1b75006126033, 0x10a8916126013,
0x250e00a6033, 0x1b7500166006, 0x5754f781e6008, 0xaea8687126008, 0x8694493e600b, 0x4b6e9b3f6643d126013, 0x854f781e600c, 0x10200ae600f,
0x10a8681e6006, 0x250b0026008, 0x2500166008, 0x20090e600b, 0x2001e600b, 0x55ba559280160013, 0x2b617e0b5a6014, 0x2000000000680000000003d45267c126026,
0x8053cb23b65a6029, 0x8003c325a602e, 0x54fb281e600c, 0x802f56abb3afd684013, 0xa89281e6006, 0x15120066006, 0x5200a600c, 0x249740618100f,
0x81a1e6013, 0x100166006, 0x1001e6005, 0x2026008, 0x81a600c, 0x26005, 0x2003006, 0x4000007,
0x2153c02861008, 0x555e76a8768200b, 0x1d5939c0186100b, 0x2155804861008, 0x40a800400b, 0x40084196a08600c, 0xdaaca6c8218100f, 0x1b750d0e1830013,
0x1b559428218100a, 0x195001f0676014, 0x201ba92dfa0201a, 0x2118da4aeaa85e051ec201b, 0x8463685a842b0190c1201d, 0xaaca6c8218100e, 0x155940a06100f, 0x4056c9401c5004014,
0x212bb732b2c9b6182100d, 0x155830e06100d, 0x15581206101b, 0x15583012101d, 0x15580161008, 0x6da67f9202026, 0x10a86870357027, 0x2150d0e061027,
0x23e47fa50cf4949cc12016, 0x150d0e061016, 0x2a006061017, 0xa4090176029, 0x150d012102e, 0x2a000a1017, 0x8257bd2061011, 0xd9caf0e061011,
0x1b53830e06102b, 0x153830e061011, 0x17348120202b, 0x15812061011, 0xad9c189786101b, 0x8f7a3f80102e, 0xd9c189786101b, 0x1256f0382030,
0x6cf676a42c83032, 0x15830386101b, 0x6ecc61b7a8e781032, 0x11ec06781033, 0x94c6bb6f12081032, 0x1583012101b, 0x9f638b7861035, 0x94104157036,
0x1580161035, 0x2001861012, 0x10d0e061038, 0x10d0121029, 0x1314d12181038, 0x2000a1017, 0xaa9caf0382018, 0x1553830382036,
0x10a99af0382038, 0x155830382036, 0x15580482038, 0x1f72890382039, 0x1580482039, 0x1555021b658103a, 0x1fd55855754a33c300d, 0xecfea9ebaafe33a4303b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x64d68df5952b864ed4748603c, 0x2a05a16ab2a170c9f8e0203c, 0x10a0a153aa95faae7b38703c, 0x7556155d55acd8e7700d, 0x1581610732af901d4011, 0xaacaf0e0200a, 0xdba869678100d, 0xa9460b7f354100e,
0x8994c9400e4038100f, 0x10952964dda952d5555543a9801d0011, 0x7e436a541b55555d97f89183000f, 0x7cb05ee5b555552bffc0aaa8100f, 0xaa9caf014300e, 0x3a05841cca80500f, 0x2000000001cb6aaaa94baa8055c4009, 0x80ca8403950002011,
0x4b6aaaa97c81055c71009, 0xaa9caf005009, 0xaacaf005009, 0x43764e55ed30a18100c, 0xaeaa9ad0e18100c, 0x1f01e11b5555e48a200e, 0x403555591b44975e200e, 0x401ba7ce81ca200f,
0x1558300500c, 0x405675403d0018100e, 0x576f44890de200e, 0x4078460c86d0000f, 0x32b2a3b81b05e200f, 0x1558006008, 0x56574bd20200e, 0x56574bc0600e,
0xd8b61ae3c8100f, 0xdacaf00500e, 0x1b58300500f, 0x15830e02011, 0x158300500c, 0x1524182d4700f, 0x15800600f, 0x1000dc7011,
0x200182011, 0xba9ef00500d, 0x3f690a52020f2012, 0x15b4fe700080008, 0x6d522b7565654b1d2aa2472012, 0xa9ef0e02008, 0xa9ef005008, 0xd9ef005009,
0x9ef005008, 0x1003c4009, 0x20003008, 0x40004009, 0x206f038200a, 0x239c018200c, 0x83038200b, 0x228300500c,
0x98300500d, 0x8300500d, 0x207038200c, 0x2f038200d, 0x2008f48200a, 0x10138200a, 0x10382002, 0x20700500a,
0x8500500b, 0x1005002, 0x100400a, 0x100000b, 0x400400c, 0x1000600d, 0x8200e, 0x10600f,
0x40000000, 0x801003, 0x2002004, 0x8002003, 0x87001, 0x402001, 0x40001001, 0x10000002,
0x10004001, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet50.map decode) state50.val = true := by decide +kernel

private structure Good (s : Snap) : Prop where
  valid : ∀ a : Nat → Bool, (∀ c ∈ baseF ++ cube4, OMA.R45Rup.Sat a c) → Valid a s.store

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
    (OMA.R45Chronology.loadFiltered_valid oracle a keepMask (baseF ++ cube4) 0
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

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H4 := by
  intro a hF hU
  apply finalPacket oracle a state50.val packet50
  · apply good50.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := RamseyCubeCopy.cube_closed
