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

private def cube1 : List (Nat × Nat) := cube0 ++ [(2 ^ 96, 0), (2 ^ 33, 0)]

def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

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

private def keepMask : Nat := 0x300000000000000000000000000000000000002a20000000002aa00001000000000000000000000000000000000000000000a00000000000018a210220000000000000000000000000000000a000002ea1802000000001000000000000000000000000000000000000000000000000052c4aa000a000a000a00000000000000630052000003401b7202000022000000001ff216f214e200521ff21ff216a200001bb202a200000000000002a2000000001ffa1ffa1ffadffa1ffadefadee2195203120240036a03120062032a00000000bff21ff2dbda1ff2dab2dbf20200007702001bf20000000000400002000000001ffabbfadff21ffadaeadbfadafa2f9efffc14001000411020014171101e0ddf000000220000000ff1cf3011069fff00fffdeffffff00fffff7b7ff7ff0000fffecef7fffff00fffb875ffff00007db8eaff7ff00000000020110fff5ff07afffff000d0f33e2dfeefffd7fdfffffff00041806210693ffdffffffffffffffffffffff000fffffffffff000fffffffffffffffffffffffff0007d8fffffffffff000ffffffff000000fffffffffff000b596ffebfffff80a38cdffff9f7bfefb9ffffbffdff876660664df9e7fb76040664e61e11b767e46f6ffdeffb79e939041dffee6ed98d92f7e13407effdffdbbffdf6fefffffff6df3ff7edbac63dff9e61bf8000eece600007fff68fffff9e79ffffecfffff9e79ff08f0a328746400c0ac3ac00613f4614ee33fd7ee5fcfffffffffefdeffffffffffffffb92d3fbfbffe37ffffffffffffffe6ff7be70e95ff

private def start : Snap := loadFiltered oracle keepMask (baseF ++ cube1) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x9813, 0x20000000000000000000000000007814, 0x8000000000000000000000000000007824, 0x80000000000000000000000000000000000782b, 0x400000000000801849, 0xac01d280007849, 0xeeaa8020f84a, 0x32a39c4caf84b,
0x19030f209d280f00f5, 0x95437b8284c, 0x4006c04c80284d, 0x412a280284e, 0xb401e96d84f, 0xeb8006f1850, 0x20000000000000000782851, 0x148614805852,
0xda5212a805853, 0xeae95a2b854, 0x5a2aa9475004855, 0x179e55408001856, 0x14bd74108001857, 0x4eaaaa55908001858, 0x2aaaa555508001858, 0x2354e7859,
0x26840f20285a, 0x1f00c4c85b, 0x1d076f80185c, 0x200000000000001e080206285d, 0x200000000000001e0802020b85e, 0x200000000000ee09a700585f, 0x40002aac860, 0x3aeed50a9f8950dee0861,
0x80000000000000020802062862, 0x119bc017f01863, 0x854d0a816a9a1864, 0xb55651f865, 0x43210a920b54d31f866, 0x40000000000000002e55642a170c192a9e0866, 0x8cf90bee00866, 0x1d53e42bb545957867,
0x1300000000d06868, 0x26000002f640d903db869, 0x5255fa6c2db86a, 0x1d5529e42bca40fdb86b, 0x3aa93c85792a81f086b, 0x210cea4ce3bca40cbdb86c, 0x3aa7c85792a81f086b, 0x40000000000000000781b86d,
0x2133642bca40cbdb86c, 0x213e42bc954b7f086e, 0x1d0060820b86f, 0xdb9f215e526afdb86c, 0x4f9080753c870, 0x27c85f703f086b, 0x12e8c017f0186c, 0x27c85f7033c86e,
0x15d552e42bb54d5b2867, 0x27c8c3f7037867, 0x13e42fb8d7786b, 0x27c85f7037867, 0x4600000000000001c9d01a7ded86b, 0x191e42fb8fd386e, 0x1338150ca7664ab619cd9e871, 0x17338797914de4ab2619cee871,
0x14b400b0bd872, 0x323c85f71e186e, 0x64790bee0086e, 0x10c9400a95871, 0x57554a530392ad8a10869, 0x41905aa7dcf873, 0x4f90bee00867, 0x400000000000000007a82869,
0x12e8631873, 0x2a5c81bf831f874, 0x1d7d6a942075ff471f875, 0xa52152801ca0876, 0x32eee77d048ff4651f877, 0x2e30a95210278a0878, 0x4a7c81bf831f875, 0x2f77201dff4651f877,
0x8000026654a005fd64651f879, 0x85209494b6ed187a, 0x400001215797d015ff4651f877, 0x8000000000000070afbe86a4ba5dacb87a, 0x400000000000003857df52196a4ba51faf87a, 0x10000000000000001b855e5f4aa19275fceca31f87b, 0x8040000000000000242affa55011faa546087c, 0x201000000000200000370abcbe954324ebf831f877,
0x42b2efa550c93afeb251faf87b, 0x1008000000000000048565df4aa19275fd5a31f87b, 0x4000000000000038540dd5514abe087c, 0x2010000000000000090acbbe954324ebf8231f87a, 0x2002f74b40570e8287b, 0x27c81bf831f874, 0x10c806f64875, 0x16c877,
0x24c877, 0x20e877, 0x22e877, 0x290877, 0x2d0877, 0x2a2877, 0x322877, 0x324877,
0x20802877, 0x26802877, 0x1d004877, 0x45004877, 0x42000877, 0x82000877, 0x5a002877, 0x74000877,
0x54006877, 0x208000006877, 0x290000000877, 0x2d0000000877, 0x2a0000002877, 0x320000002877, 0x320000004877, 0x540006c877,
0x640004e877, 0xe800050877, 0x2080002287a, 0x114001a487a, 0x1240012687a, 0x2680014087a, 0x5400006c87a, 0x6400004e87a,
0xe800005087a, 0x20800002287a, 0x1140001a487a, 0x12400012687a, 0x26800014087a, 0x8000000c87a, 0x8000000e87a, 0x10000001087a,
0x20000002287a, 0x20000002487a, 0x20000002687a, 0x40000004087a, 0x540000006c87a, 0x640000004e87a, 0xe80000005087a, 0x2080000002287a,
0x114000001a487a, 0x1240000012687a, 0x800000c8287a, 0x800000e8287b, 0x200000208287b, 0x200000228287b, 0x200000248287b, 0x200000268287b,
0xa80080287b, 0x1080100487b, 0x1481200087b, 0x1680a00287b, 0x2482400087b, 0x2143400687b, 0x4484800087b, 0x8000280287b,
0x80000c80287b, 0x80000e80287c, 0x200002280287d, 0x200002480287d, 0x108000100487d, 0x148001200087d, 0x448004800087d, 0xa80000080287d,
0x1080000100487d, 0x1480001200087d, 0x1680000a00287d, 0x248000240002db, 0x214000340062db, 0x448000480002db, 0x8000c80022db, 0x8000e80022db,
0x20002080022db, 0x20002280022db, 0x20002480022db, 0x20002680022db, 0x400000005c2db, 0x80000038012db, 0x980000028022db, 0x800000005e2db,
0x200000000b02db, 0x400000000b22db, 0x800000000b42db, 0x1000000000b62db, 0x4000000001602db, 0x200000000005e2db, 0x400000000000b62db, 0x8000000000580012db,
0x80000000000005e2db, 0x20000000000000b02db, 0x40000000000000b22db, 0x80000000000000b42db, 0x100000000000000b62db, 0x400000000000001602db, 0x20000000000000005e2db, 0x8000000000000000b02db,
0x10000000000000000b22db, 0x20000000000000000b42db, 0x100000000000000001602db, 0x800000000000000038012db, 0x9800000000000000028022db, 0x800000000000000005862db, 0x200000000000000000b002db, 0x400000000000000000b022db,
0x800000000000000000b042db, 0x1000000000000000000b062db, 0x40000000000000000016002db, 0x200000000000000000005862db, 0x400000000000000000000b062db, 0x10000000000000000000016002db, 0x40000000000000000000005842db, 0x80000000000000000000580012db,
0x980000000000000000000480022db, 0x80000000000000000000005862db, 0x20000000000000000000000b002db, 0x40000000000000000000000b022db, 0x80000000000000000000000b042db, 0x100000000000000000000000b062db, 0x4000000000000000000000016002db, 0x20000000000000000000000005862db]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x10000000000000000000000000b022db, 0x1000000000000000000000000016002db, 0x8000001812db, 0x40000000000000000000008000000812db, 0x40000000000000000000000b00000026fe, 0x80000000000000000000000b00000046fe, 0x100000000000000000000000b00000066fe, 0x400000000000000000000001600000006fe,
0x8000000000000000000000078000000826fe, 0x40000000000000000000000000001600000006fe, 0x1000000000000000000000000000008000000816fe, 0x200000000000000000000000000000580000066fe, 0x80000000000000000000000000000005800000066fe, 0x20000000000000000000000000000000b000000006fe, 0x4000000000000000000000000000000016000000006fe, 0x2000000000000000000000000000000000000b000000006fe,
0x10000000000000000000000000000000000000b000000066fe, 0xba6675720d7537e171f6fe, 0xb8cb76b970278a087d, 0x55ba559285820087e, 0x3266c81b8c971f6fe, 0x5ba99285820087f, 0x21900614880, 0x3266c81b8cf1f6fe,
0x266c81b8cf1f6fe, 0x8000000000000937047907a38a0881, 0x100000499c22865a190c594882, 0x8000000000000000fd7bb820883, 0x4cd9037011f6fe, 0x20015646c884, 0x200000000000ee292b003885, 0x5f2a5cb81d3e8a087d,
0x2f952e5cd5d18451f87d, 0x5f2a5c835d18451f87d, 0x4f9037011f6fe, 0x10000000000000004853a034b5c7874, 0x2000000000020000000000000e5d66cb9aa78a1087d, 0x9f206e0206fe, 0x754dc229f81d06421f080e, 0x6664790617685080e,
0x3723c8306bd780f, 0x64790617685080e, 0x400000000000004e94d9715202387d, 0x6479037685080e, 0x400000000000000127e19d4841b71b47787d, 0x2a191ced95d0c7787e, 0x2191ce29324ccf886, 0xa8647903768280e,
0x3b23c8306b59780f, 0x76479060c77480f, 0x8647903768280e, 0x647903768280e, 0x2e0000000000000000780b86e, 0x42a2c84c500687d, 0x154caccc9a746ec8687e, 0x8cf9037682866,
0x54c600d85cc752b886, 0xaadc07d04c2752b886, 0x4f903768280e, 0x9f206e006fe, 0x5a0e09a700580e, 0x1d2c802413866, 0x32299cff07867, 0xec8f2060387e,
0xfc895186886, 0x127403c273887, 0x3add5fc9abaa6eecf888, 0x3aee1d53cbc81591c8a0889, 0x200000000000001f553abf935746e9fb3888, 0x200000000000000004b9c088a, 0xc8f20603867, 0x3bba153cb94550c594882,
0x84990940f90c888, 0x2000000000000000d40046ab889, 0x3a93f53cb94550c594882, 0xad4fd42a1d9d4acac5b0b88b, 0x10145264723f754a088c, 0x10000000020001746c88d, 0x22932391fbaa54c88c, 0x2a55cb8d00fc88e,
0x3fa3cadc1d2f88f, 0x104ab9712a03861, 0x4ab9712a03861, 0x4ab971a03861, 0x200000000000000025565567455014982882, 0x4f971a03861, 0x202800000000000007bcaaaa9401958a0882, 0xcaa80d538288b,
0x9f20603882, 0x7f42ef8788c, 0x115544caca088e, 0x12e800631890, 0x525d14a694ff1891, 0x20000000000000016a2c84c5006892, 0x5ba96ab8000893, 0x5c990b582891,
0x4f90b582891, 0x2999d48645065546d894, 0x5d3250b4cb44e895, 0x323c86beb82894, 0x191e52b06bd53480f, 0x323c86b8c4e80f, 0x64790d718280f, 0x40000000000000386fa0166473ab870,
0x10000000000000120b8f2f26a66473d894, 0x4bae3c8b4c87896, 0x6479018c5d897, 0xeeaa820f898, 0x75ba57f91e6cee6c71e899, 0xcc82e71df4dd66c71e899, 0xc8f20318280f, 0xc8f2028280f,
0xaa5754a50dbecaaac83896, 0xacb92e5274ed56c4e885, 0x9f20282885, 0xb932004891, 0x9f2004896, 0x4c000000000000000000581897, 0x2500000000000000001670481899, 0x7e7543b58289a,
0x1160e0966b72356b59789b, 0x41c1365e4698f789a, 0x41e526cf8f1a089b, 0x83826cbc8d30689a, 0x10c81094b21589b, 0x1900fbad0aa86754153b294189c, 0x41ece6cbc8d0789c, 0x8382e3cf98b07760,
0x810704d9791600761, 0x126de5ee5c334d6a0b881, 0x10705c79f3004760, 0xbcd6e2881, 0x852d49477748289d, 0x40400014e89e, 0x4040123982289f, 0x404007982289f,
0x49d5fc809578a0, 0x127403c11d8a1, 0x20e1bea43291f2d3d8a2, 0x20ef57d59ec00dcad8a3, 0x4000000008123015aa6f4ad8a4, 0x1002fc8d1c828a5, 0x41c37d5cbc8504ad8a2, 0x41c37d5cbc8506d8a2,
0x10905c7979000d894, 0x202e2dc01a2828a3, 0x49d5fc8952858a4, 0x105c79f3004760, 0x405e1bc0004e8a6, 0x8394b2ab979700828a7, 0x80000000100eaa0354c5d8a8, 0x19509405b9828a9,
0x848fab9f302828a7, 0x4040004ac8a8, 0x1000050000181d42a3cbc81c4e8aa, 0x202e2dc001a48ab, 0x10000000000000000f0416ab8ac, 0x101716e003cc5d8ad, 0x2020ef5316a6704006ce78ae, 0x8a74c8e10048ae,
0x54ded5482f0345d219, 0xa65a1900648af, 0xa65a19062828b0, 0x2ef6b4178586f6d8b1, 0xc9d42aaad49a80fa18b1, 0x4b01382002ae7d2ad8b2, 0x1091c79f30282219, 0x1091c79f3004219,
0x8edd47f904818a7, 0x2b7ea950f9ea950caaddeb8aa, 0x15b75552aa87cf04de0b8aa, 0x290f059f0058ae, 0x10a0f20b20048b1, 0x20c1e4a040008b2, 0x2ee483540aa87c0836b2b2608b3, 0x5dc906a94797973c3fd57c8b3,
0x7e42aa82a554d8b4, 0x4001ee703d42a70cbc81fc38b3, 0x11c79f3004219, 0x83aa82cfa80b54760, 0x55c0e5e46897c8b3, 0x8e3cf81c6c760, 0x64327d85ace8b3, 0xcbc79f03828b4,
0x2dd5cfa810cd1b8b5, 0x93a1e5d068b5, 0x10757039795003761, 0x202e2dc01a28289c, 0x11c79f0382760, 0x11c79f005219, 0x200000000000000002a28e70481760, 0x49061801761,
0x200000000000001c2956b85c98d416d894, 0x40f97cf85930689a, 0x81e3cf85930689c, 0x10a4709b34828a2, 0x23cf89530689c, 0x81a3cfbc1068a2, 0x216b77545d00cbe8a4, 0x2e3cf8d3185899,
0x23cf8d3185894, 0x10a4700be3c899, 0x200000000000000016a0820b89a, 0x23cf8d306894, 0x23cf8d0e489c, 0xa400950a816108a4, 0x10a0039364028a5, 0x42da6cfbe4028a7,
0x23cf8d07894, 0x20000000040007982289c, 0x479f00458aa, 0x81a3cfbd6018a2, 0x23cf82e31258b4, 0x23aaf921e28b6, 0x103479f00e28a2, 0x479f01217c9,
0x479f005219, 0x64c123d36760, 0x6da0564dc294c1731d7c9, 0x100000342956bacdc2c17367c9, 0x4a590ceb894, 0x2a76954a4a1267bb348a2, 0x10a5a92835198228aa, 0x8523acdc2c175538aa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0x800001aba956bae42c1778b4, 0x54ed2a9494294c157348a2, 0x4d36d90946194c15948a2, 0x200000000000000004d36d909461cc15948a2, 0x85ad064165b38b6, 0x228f2028228a2, 0x5a0035ac5048b4, 0x214007230038b7,
0xd98228b8, 0x4fd2a952467084ece318b9, 0xa921ee7968ba, 0x8f2028228b9, 0x8f203818bb, 0x642042a684c50068bc, 0x2a6701525426280d9528bc, 0xbdb40834dd2a118bd,
0x6cfa76d90868ee4218be, 0x83d84211eef7256a874bcde54308bf, 0x11b94135b00130bd8c0, 0x10010347934068be, 0x10347934068be, 0x4040002ae8bf, 0x130801fa4d8c1, 0x40400a68508c2,
0x15000c793470e108c3, 0x15000c79341a108c3, 0x10b5a0c80e4a08c4, 0x2022d8a1d91d9a73612f8c5, 0x15000c79341a08c3, 0xa80063c9a162f8c5, 0xa80063c9a07f8c5, 0x10a475afcb99f54d8c6,
0x80800208508c7, 0x15000c7934068c3, 0x1001c79340d08c0, 0x2280180ac0468c5, 0x100000000000000001e44aab8c8, 0x1001c7934068c0, 0x4db0d1ea52858618c3, 0x47934068c0,
0x2148e0142c8c3, 0x2f6d4a94a5364c32cb8c5, 0x4933ca40002c0e8c9, 0x103479005f8ca, 0x406c3d80020828cb, 0x40000000000a90001852ad75c8aa7b7becad8cc, 0x479005f8ca, 0x8f209008cc,
0x8f20048b1, 0x43e5c936ed2308b2, 0x5ece0b486e7f2a18bc, 0x2108e190058cd, 0x800002f4dc14a64a1828ce, 0x84cb92533d86308b2, 0x84cb9254d86308b2, 0x84cb926d86308b2,
0x20f20048ce, 0x82cb9292d8228cf, 0xcb926d8508b2, 0x8000039af97294a1828cf, 0x20e1b230038d0, 0x1972438508b2, 0x20e1b20048cf, 0x19701e8508d1,
0x83c2cbf8042cc8a5, 0x8fa00ece838a7, 0x4325c94123d3c8d2, 0x3215a65cdd501acc8d3, 0xac07365e41e77c8d4, 0x8485cb83c2cc8a5, 0x85cb83c2cc8a5, 0x20000c000783bd9dc08e1cc2db8ae,
0x80000286ecdc0e1cde0b8d3, 0x43b6e084532f4de0b8d4, 0x43b26e08472f4c2db8d5, 0x3a6e2ad8e575d828d6, 0x1d37156dc17f06de0b8d7, 0x1000000000010000050fb9bb56dc173ec2db8d5, 0x52d0fd2cde0b8d7, 0xa5a1e704de0b8d8,
0x21f9f0ff3b2c9828d9, 0x53ee0449bb429db8da, 0x10b97078508a5, 0x10000000000000127040043bab8ae, 0x197078508a5, 0x980000001818b2, 0x32e00308d1, 0x32038308d0,
0x800000000000000167dd40715e0b8d5, 0x2340000000000000254ee7dd402c2db8db, 0x40000000000000024c75280f92f7c8dc, 0x8000000000000002a94a05486f7c8dd, 0x20008000000000000aa772550a8792f7c8dc, 0x100000485addd9353ebd78de, 0x80000000000000000924a00000a16b7764d1d6728df, 0x3200908db,
0x956402e9828dc, 0x52f90146c8e0, 0x3a1e4a5a97411ec8e1, 0x1143bc8e2, 0x3a1e47a9747c8e1, 0x43c8f1c6c8e3, 0xc8f1c6c8c4, 0x7645064075f8d2,
0x43321ad8e91c3cb8d6, 0x200000a16b7dd40e964c0bcb8e4, 0x191e62828e5, 0x29282c66028e6, 0x10f22e532f6bb88f, 0x21e40ccf2f6bb8e7, 0x23791edc16a955452cb8e8, 0xc8f6d8288f,
0x2197972e816867d2f8e7, 0x10000000020000d6e8e8, 0x21647be44e8b7, 0x647cbc4e8e9, 0xc8f97828ea, 0x13c8f1c5d8eb, 0xc8f1c5d8ec, 0x191e3828d6,
0x113202828ea, 0x2107202828ed, 0x10393c3828e4, 0x207202828ee, 0x3202828e0, 0x4c000000000000000007818ef, 0x320048f0, 0x2035908118f1,
0x5a029e70058f2, 0x9a017818f3, 0x5a2aa8e50068f4, 0x2017818f5, 0x16a4b0818f6, 0x20f0818f1, 0x2704818f7, 0x260000000000000000003818f8,
0x36041c234818f9, 0x149e52818fa, 0x130000000000000000001818fb, 0x2903818fc, 0x207818fd, 0x1528000de8fe, 0x11ca0e3a4928018ff, 0x45838e3ad6b57048ff,
0x1958d5505900, 0x838e3ad4ef75028ff, 0x477cac50aa89d3901, 0x85238364db3902, 0x150d6a77ba8f38ff, 0x10674061ed903, 0x11d6a77ba8f38ff, 0x10475986155702904,
0x100000342956bacdcd501937c9, 0x74a2a42a5ff38aa, 0x11d6b7ba8f37c9, 0x214ab4ab32d0aa849d38aa, 0x1034175ac5048b6, 0x20bad6b570338aa, 0x400a0286216, 0x42c57cac2aac8d38a3,
0x5ef09587ef0018ab, 0x11d6b5ab87d38a3, 0x23ad6b570338a3, 0x21a0228ad, 0x17bc030fd6f4c3099768ff, 0x2f0353eb594addc8d3902, 0x2f0352f2a7156ee49f73902, 0x53b2a04bbcf905,
0x10068e3c6aac906, 0x2f035f2b5dfbac9253902, 0x81a3ad6f70338be, 0x23ad6f70337c9, 0x3270905f8a3, 0x1067402bbd8a6, 0x200000000400002ae8be, 0x1b053ef4ca45dbabb8c7,
0x29282c662902, 0x20cc9de992a82dbb8c7, 0x4758970337c9, 0x9333e3ac2008c7, 0x106667de2fb9a5570901, 0x83333ef17e5be5570901, 0x7fc6de963905, 0x24ccffa4f5063905,
0x321f58f0370901, 0x197acc59d8970905, 0xca5d6aa7cd8f089f, 0x197ac69d897089f, 0xccac16b593905, 0x270ac1cb993907, 0x32f58f037089f, 0xf941ad920b901,
0x6de08596756b908, 0x175bae43b56308bf, 0x175bae43b4d08bf, 0x4758f037089f, 0x333fa3ec679938bf, 0x923ac7b4e138bf, 0x24c827c7296af8c6, 0x23ac7b4e138bf,
0x963ac38a51cf907, 0x4a0682eb003909, 0x83c9c2d20dbf954b08540e90a, 0x75a0bac3842aa16e90a, 0xeb47587095423390b, 0x23ac7b4738bf, 0x4758f0338c5, 0x12c92f0018c6,
0x292ac6e00905, 0x54599f79ae00907, 0x115a490b, 0x1784ac3f78d40690c, 0x40395fad4df70190d, 0x802fad641ab946490e, 0x40395fad46bf90090f, 0x6420bd164910,
0x40395fad641bc6490e, 0x20000003c238046490f, 0x1906563de36e8ff, 0x8500d75ac50490e, 0x100e4375ac50490e, 0x20563de31de911, 0x56e4ac1a195553912, 0x2af285c3ae5563975913]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x104375b572f1ffe912, 0x86eb6c8e5e36e912, 0x86eb6ae5e36e912, 0x14942c5183914, 0x4ba39790e1bc64915, 0x56e0c825e3f5915, 0x2e0c8f5bc64915, 0x12563de36e912,
0x20932011c64915, 0x17cac7bc64916, 0x23ac7bc64917, 0x229dc000918, 0x7ec1fd85919, 0x218fa00291a, 0xacc801a5591b, 0x17967900191c,
0x2a086291d, 0x1000000614c87c100291e, 0x4a6ecc9e100291f, 0x19b1e0ea03920, 0x23b5551fdc1a85b3a3921, 0x2000000e2aa8e50068f4, 0x42a6eaaa3fb8309754922, 0xd8554728350b54867,
0x5a0e292b003921, 0xbd8554728352436923, 0x1b38e351924, 0x100000002caa84085c34d925, 0x2b22dc2ab6f224976926, 0x13976a1801927, 0x4057556de438a4928, 0x228006a4f929,
0x202baab6f29036e92a, 0x202baab6f20b6e92a, 0x202baab6f3a1e492b, 0x42efde4164928, 0xadbebf864a16cd92a, 0x4d22d56de6fdc6edcd92b, 0x2500127192c, 0x175f71946edcd92a,
0x1bf71946edcd92b, 0x4000000000000012155ca5d1420ed92d, 0x1000000000000001399652ceea82eea71ad92e, 0x3e00429392f, 0x37ee3895db192b, 0x10aea59053cded92b, 0x1b01c293930, 0x216cb20a71ed931,
0x215d4b20b951d92a, 0x216cb20b951d92a, 0x4a04aced92b, 0x20d5cb20b9b392d, 0x6cb20bd1d92a, 0x29282ca0292e, 0x4c0000000781931, 0x56414042f932,
0x9ecbd903933, 0x2d0096aa41c16934, 0x865ba90dc27935, 0x66542c2bdb4c936, 0x2aba3be8c355dd3c937, 0x2101406c938, 0x22d665437d121593c939, 0x2255564dd12ba593a,
0x170ba7bea532a4bc93b, 0x19500216d3c93c, 0x190007de93d, 0x36f63154d1a556f93e, 0x402ac80293f, 0x1dd4800929000fdd6940, 0x17a5a0169d0e941, 0x4000068003e0024a7c3d315775b2f763dd6942,
0x400006800000000000e001a0f42e802943, 0x24a964b2a01740005ce944, 0x206a6d56cc115555752b21b7ddb30e942, 0x42576d643e70850ac942, 0x5666450850ac937, 0xca80d972a5942, 0x666450850ac944, 0x3e69490d1d2a00543fdd0e692,
0x9a50d2777d2aeb23e9aaa1ffdd0e692, 0x23ac8f08aa900945, 0x9a013bbe957d317575aaa1ffdd0e692, 0x4635647d002946, 0x363564f5002947, 0xb4009dd1d5d64795002948, 0x362d664e14ca85a90ac692, 0xd8b9590b8450850ac692,
0xbaa8c075d36937, 0x1059d0b8450850ac692, 0x66450850ac692, 0x22d429f7d0229f9ac936, 0x22ca9f7d0229f9ac936, 0x19d4fbe8de3f9ac939, 0x12e450850ac939, 0x1913aaa92cab5664aa5944,
0x112b2aabb25df1cccacafff949, 0x44a8433efa4ccaee9fbc949, 0x44eaa864b2a955999595590f944, 0x1390006a4f94a, 0x10000000000000003ca19f7d1bc70ac936, 0x19d0006957944, 0x3a78b749ad32c94b, 0x12864f5e5654d5dd32c94c,
0x12867de56541d5dd32c94c, 0x100006a0126e671c33bdaa5ecc94d, 0x8000000000000000f54a802cb9daf2528067cb, 0xab860f6a837cc, 0x8000000000000000b54a802cb9daf252c8027cb, 0x540b1ec92170206eec94e, 0x2a03765ba170206eec94e, 0xa9741aeaeb6f62800dd294f,
0x2f2400e2a800d0e950, 0x320a65401628006951, 0x4c0074946d00010c952, 0x2b2506aba5d5f57dd404840aaaaaac950, 0x20e003a0007aec952, 0x20e450850ac7c6, 0x5f4194bee9681c7cb, 0x23064fbcaeb42a71bc7cb,
0x1050a7de5655a15db4c936, 0x6450850ac692, 0x804000000000000000f0aefa0470ac936, 0x1282efb2aedb5dd32c939, 0x203fea81d57c94c, 0x1186efb2aedb5df2c950, 0xbcb5ae00d4c953, 0x1064075ac92107d0c899550954,
0x20c8253320007ace955, 0x2302a4a36800d54956, 0x22c50850ac7c6, 0xe832e9fbbeeff841c936, 0x75c187eef2bbfe153fabc7cb, 0x10842ef2b2ad0aedafbc7cb, 0x3a0dab749297c936, 0x17164a58094c939,
0x2ea494c900494d, 0x4ab2094e4004950, 0x9c177d957050ac7cb, 0x5c064000001eae956, 0x2b20a6400aa4006102e957, 0x3e70850ac952, 0x544aaa401e082957, 0x10000000000000000000012fa0964b2e5952ca45550c958,
0x1000000000000000000002cba0964b2b952aaa4954958, 0xcaab4b2e7532caa546aaaec958, 0x10007953f42aee959, 0x400000000000000000007052e825157a55548295a, 0x118c062842aeac958, 0x1700450850ac958, 0x101c50850ac958, 0x7c01ee93ba3959,
0x450850ac692, 0xfb80b504930e7cb, 0x3f24ee8950741c95a, 0x7c0ee8a5504b0ac95a, 0x99c92421295795b, 0x2beaa1526a83a1d32c95c, 0xbaa84a1421254cea595d, 0x428a180195e,
0x20000000000000017c0ed861950930ac95f, 0x200000201000000000000000be074d5d950b0ac960, 0x200000201000000000000000be34d5d950b0ac95c, 0x848bd09530e961, 0x8d406a83215f6962, 0x800000804000000000000000c09595950b0ac95c, 0x533a9dd0565554eb5dd32c963, 0x5e6ca9d3565654d5dd32c963,
0x75ccbd3565654d5dd32c963, 0x200000000000000000001696e956405c964, 0x800000000000000000005957374d595950930ac965, 0x800000000000000000005d7374d5959570330ac963, 0x100000000000000000000ba0f4d5959570330ac963, 0x135697801965, 0x2e65987549a957966, 0x1bb2774d53741c967,
0xdb9ba6acae9aa93c966, 0x554b30e12957968, 0x8000000000000000000018d4fdb1857647bd5f6969, 0x20000000000000000000020f4d5959570330ac963, 0xcac0124af966, 0xbec93e6a955c75d6bc967, 0x1db143a2ee9ad0bc968, 0x2302190d7401969,
0xe81f357655c75dd32c967, 0x1b91c92aca9baab6968, 0x19753c92aca9baa5536969, 0x1753c92aca9baa5536969, 0x20000000000000000000023cd5959570330ac963, 0x40000000000000000000040b5959570330ac963, 0x2000000000000000000000df15ad5d0ce1b4c968, 0x270850ac95c,
0x2e1f7dea16a543963, 0x4000004020000000000000006074d5d55528530ac960, 0x4000000000000000c0895779570330ac960, 0x7ddc7d6952a083969, 0xbb8fad2a574baa4f969, 0x4000000000000000c095779570330ac960, 0x75c0d77916741969, 0x4000000000000000c09577957050ac960,
0x107a691abdc952a93c963, 0x83d355ed54a95dd3c963, 0x106255fd5c75dd32c963, 0x40b5779570330ac963, 0x10850ac95c, 0x85903774757591e55402cce960, 0x494fa7742eb52ddd6963, 0x10377555dafa3caaeb9ce763dd0e960,
0x95cb05f48330ac960, 0x8d1b2a4ccaee9fbc967, 0x8105f48330ac960, 0x805f48330ac960, 0x100348330ac968, 0xc81af9281c96a, 0x407f1fc530ac952, 0x4075ac85d3c952,
0x469857dd6ccaee9fbc949, 0x101c28330ac949, 0x360fdd50930ac960, 0x4000004bdc8e052a098296b, 0x1b1f74152a85bc9ac96c, 0xbe81ea08396d, 0x10000000000000003b1f6c30ca849bc9ac95f, 0x5c05a8249bde7cb]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x8000000000000001d8fa6a957c59bc9ac96c, 0x81d078330ac95f, 0x10000012f67814a827fa5396b, 0x8d078330ac95f, 0x10058330ac911, 0x32e046ea52aaa4bc93b, 0x2eeeeef3f502a683968, 0xbbec9aa12dddf696c,
0xbbebbcfd54d537521968, 0x1d2c200c96e, 0xbbe8a155354a9595d976968, 0x811b2a554aaaeffbc968, 0x20077e355df2c968, 0x2eeeef3f501928596f, 0xbbe8a15503b255595d976970, 0x4201ea42ab2a4f971,
0x802fc70ac970, 0x37259d71ca9dc27972, 0x2d96c941c504973, 0x15009d537d6ceb555ddde56576a74c974, 0x1b301e4a83975, 0x2012373b175aaafafb3fb6a74c976, 0x37259d71cadc27972, 0x8006800000c977,
0x22c00a9413ffe0e1acaac978, 0x25933e90010cc979, 0x25c94000390c97a, 0x1002e4a01b40d0c97b, 0x5a002aa9400075497c, 0x10608020bc200021097d, 0x263c0016a28022d7, 0xa941904866746100015555097e,
0x4100325d70d94eb2dd900aaaacc97f, 0x8016e655e4eae6b2d770a2aaeac2f1, 0x1d2a81659321e5050cc97f, 0xac940494ed6e50b9d09590980, 0x41e4000001acae981, 0x52002ac840003d2982, 0x23c0016a2802983, 0xa540b2c6179fb77d59f55ac50cc984,
0x8016e66e4eae6b2d7350a2aaeac2f1, 0x33beab306985, 0x1007bd8fa5becacac550ac2f1, 0x4ab20940e404984, 0x40095555bd5fc9b20d50c986, 0x15a4190909e109290641210987, 0x131e00001f44e988, 0x1385ec90aa1042caaac989,
0xb81d2c61850ac976, 0x2e2c9430090c986, 0x20c8010aea64a001caaae98a, 0x800de5ee4a53d1aeee862aacaac98b, 0x2e2c9400390c98c, 0x4006f2f72149d9575df65ca2aaeac98b, 0x10005753ba5becacac550ac98b, 0x2000ae8ba5becacac550ac98b,
0x1fb48415ddd0dc2798d, 0x4ab250077d95bb2984ce82aaccc980, 0x941012108250b900aaaaaac98e, 0x8407a174198f, 0x4001503a5becacac550ac95a, 0x16c8764a0e3d07980, 0x64e35bb9df02a1042eaac98b, 0x81d2c61850ac978,
0x2000000000000000000002faeb5d2f7d656eb23ac98b, 0x800000000000000000600f7d0574b0dacac550ac98b, 0xfa8a9528052198d, 0x800000000000000000600f7d174b0dacac550ac98b, 0x1000000000000000000c005d174b0dacac550ac990, 0x2b07c84b4c807990, 0x14929586a5ba14500991, 0x800000000000000000601baee732fd055f56d67ee56421992,
0xee9e3241c993, 0x10a005540003aacaac994, 0x11e000061744e995, 0x850f90c0003aacaac996, 0x1f4b81d2c2850ac997, 0x2164075a8174a07aaaaae998, 0x23b81d2c2850ac997, 0xb81d2c2850ac976,
0x25d2809041285ce82aaaaaac98b, 0x81d2c2850ac978, 0x428093764a5d2aed647aaeac992, 0x5a1a992d820000999, 0x323b8d2c2850ac989, 0x23b8d2c2850ac989, 0xffbca51997, 0x8503d6f7a50cbdeeca8d6d647aaeac99a,
0x859025c6a0001aaaaae956, 0x10e976043c99b, 0xb8d2c2850ac99c, 0x8d2c2850ac949, 0x10000012e2420a56527fa53958, 0x5c247e95949daefff992, 0x97654b3a76a640099a, 0x2001744ac99d,
0x21a0291ba0a5656e1f9ac992, 0x2a6e3e4be959fb9555d4f99e, 0x170801d528399f, 0x1000000000015cc26c9f6c73f66eaa14f9a0, 0x200000000002b8386d9fb37555954f99e, 0x270801d52839a0, 0x4683c2f9ac992, 0x14800808dc2094ea4c9699e,
0x8000017b225a9d5829a1, 0x4280738174a07aaaaaac9a2, 0x8501255904a001aacaac9a3, 0x55214074bbd0011e2aaeac9a4, 0xa4280ea9332a628000aeac9a5, 0x203a1746e603a7562aeaac99e, 0xa400404aa612cd4acadc32c9a5, 0x8d07850ac95f,
0xba80d594839a5, 0x80000097096a17d65276a4f9a6, 0x80000097160eb293b5d92f9a6, 0x15534a53f4aca64230e962, 0xa897568ea039a7, 0x22c1d6562af9ac962, 0x2eaa137b7421254cea59a6, 0x2a90a01a551d9553a10ca862aeaac9a8,
0x1005850ac911, 0x5490192ba92f99e, 0x54007d6dd5654a19a8, 0x6cb0d5032a4f9a9, 0x200000000d5700db6b6f32ba1c9aa, 0x400000001aae018eb6f32ba1c9ab, 0x81a17c70ac9a8, 0x217c70ac9ab,
0xca9d953aaaa61d5ababa1c9ac, 0x25069025219ad, 0xa9ab9baaaa61d5ababa1c9ae, 0x200009744e9af, 0x74a072c00f3a029b0, 0x2990540b20a80005686, 0x3e2aa435d0009b1, 0x1f0a523eb45009b2,
0xa40a142f9ac9b3, 0xe940356552bb29fd54abb95cba59b4, 0x42eab4a1ed049b5, 0x74a01ab2a9559550b55d2ba839b6, 0xeab8d42a555530b45b3b5d2fc9b6, 0x1d571a854aaaa6101b3b5d2fc9b7, 0x81a142f9ac9b7, 0x432a12aaaa6da1142eaac9b8,
0xbe42f0db422850ac976, 0x1f0a521e285d09b9, 0x7e427db422850ac9b8, 0x6427db422850ac976, 0x12e9404965553b2aed68fde3aacaac9b8, 0x6427db42850ac9b8, 0x1f1a6532004a14a43d6fe42acae988, 0x8b3200640003aacaac9ba,
0xc84f1c2850ac733, 0x10a01ab2ad2954dcc607aeaac738, 0x8500d5904a5595995dac81eaac739, 0x655a548e1142eaac988, 0x55a548e1142eaac988, 0x42806eab9cbeea6e633c9a2aeaac9b8, 0x150d3757cfefb85439bb, 0xc8f1c2850ac988,
0x16807bcae28a5164029b8, 0xb42806a9baacfefa631b9d85acaaac9b8, 0xc844b422850ac976, 0x5e030a564a8079bc, 0x2f018465d4854bb2839bd, 0x401a03754957e5e5610942eaac9bd, 0x19081422850ac976, 0x1908142850ac990,
0x2331d2519bd, 0x99c299080019be, 0x54dd4d4eaba722ba9c5009bf, 0xc87d0c22850ac9bf, 0x9640f3853210f142eae9c0, 0x2ad503cea4a84caa10049c1, 0xc873c22850ac9bf, 0x8500d5904b3b2a155da83aeaac9c1,
0x428092ac8252a403aeaac9c2, 0x200000000000000001e5903cea76ea32fc9c61142eae9c3, 0x1901422850ac9bf, 0x190142850ac9bf, 0x10bf8036a839c1, 0xad9e191c2850ac9c3, 0xd9e191c2850ac9c4, 0x106a82f5080f0e9c5,
0x2140f78174a07aaaaaac9c6, 0xca9a4e91c2850ac9bb, 0xcba4e91c2850ac9bb, 0x4ba50125950affa53cd982aacaac9c3, 0x16ab9ee31c12850ac7c6, 0xba4e91c2850ac733, 0x149ea5c23c22850ac988, 0x14cba5c23c22850ac976,
0x850125552cbbaec875a9822aeaac9c4, 0x14cba4e13c2850ac9bb, 0x20ba4e13c2850ac9bb, 0xb4570cc9e142eaac9c7, 0x19b1aa539c8, 0x15fa5c213c2850ac9c7, 0xba4e13c2850ac9c9, 0x15bba4e3c2850ac9ca,
0x20ba4e3c2850ac976, 0xbba4e3c2850ac9bb, 0xba4e3c2850ac733, 0x15ea4e3c2850ac988, 0x209404967de5fe42ba55054de3aeaac9bb, 0x23a4e3c2850ac976, 0x8500e73fddb4d5caa05aeaac988, 0xa4e13c2850ac9bb,
0xa4e3c2850ac733, 0x55c30f6b50cea59b3, 0x290c2004219bb, 0xd93210264219c0, 0xeab9b2ba25413b992fc9c4, 0x251ab84a15d12a09baccabdfc9c7, 0x10a024abf6150974a07aacaac9c9, 0x21404946ae128574a2a8262aeaac9ca,
0x4280928d4e534602abbaac9cb, 0x29f68042850ac9cc, 0x4768042850ac9cc, 0x470342850ac7c6, 0x271ab84a15d12a09baaacabdfc976, 0x214039c6ae128574a2a8262aeaac989, 0x55c26bd775959174a76a5d39cb, 0x755c2a16745f185419cd]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x4e357086042ebaaacabdfc9cb, 0x40000000000000000f0a1a58d5f55c26015a862ad9aac988, 0x168042850ac988, 0x10342850ac733, 0x9e756aa18749775755fbc99c, 0x12acaa54aaaaaab20c1d575df2c9cb, 0x576c6a7eb2b2350941d575df2c9cb, 0xaabf83bb54b610013a49cc,
0x7542c05d5d00009cd, 0x82a014a773f7032b3aaa39f757ddd2c9cc, 0x10f3a0005cac8069cd, 0x9e142f9ac99c, 0x13906112ad59555950fc9b7, 0x8500d3cea7cf2d862aaaaaac9cb, 0x4053c2850ac7c6, 0x13c2850ac7c6,
0x8bab59079cb, 0x43637817c95642aa139cc, 0x42850ac692, 0x200000000005e8087e9d5829ab, 0x80000000000d4861fa757692f9ce, 0x7c7ae80c9d0ac9cf, 0x25000692f9d0, 0xae80c9d0ac9d1,
0x2000006eaba315d3e61f812ac9d2, 0xae80c2f9ac99c, 0xda98eabaa1519d2, 0x1901321564001ce9d3, 0xaa40287b1ab203094bb0ac9d4, 0x6404ea9dfebac940ff83295e9d5, 0x9e8f5d01850ac9d5, 0xff815d01850ac9d6,
0x154805010adca8300de350ac9d7, 0x5490108019d8, 0xf8f5d01850ac989, 0x10d5d01850ac9cf, 0x15d01850ac99c, 0x1167e0a564555fbc9ce, 0xaa402808655a28735e350ac9d1, 0x2101850ac9ce,
0x114759079d1, 0x940a6bc9d7, 0x55214074599d2d4002acce9d9, 0x42c34180c2ccac9da, 0x4551f4f0942bdac9db, 0x230787476a8079dc, 0x3a1aff2eb77d29db4c75599b5719dd, 0x2a3e80c2aacac9de,
0x765ed47d01850ac990, 0x325d31f4f142bdac9db, 0x4f65fc7d01850ac990, 0x4b4fe9c6850ac9bf, 0x7ffc7d01850ac990, 0x3af174f0942bdac9bf, 0x6566d8019d2, 0x9ef85d01850ac9db,
0xff85d01850ac990, 0x9ea4bd01850ac9d6, 0x3af174f142bdac9bf, 0x9e81e80c2bdac9bf, 0x13d03d01850ac9d5, 0x1f03d01850ac989, 0x201d01850ac990, 0x547d01850ac9d6,
0x47d01850ac9d6, 0xe80c2ccac9de, 0x1d01850ac9de, 0x8301850ac9bc, 0x1f0101850ac9d4, 0x9da8a1e305642a539da, 0x100003400000b385dea2da54dc15557ec9df, 0x10101850ac9d4,
0x11abad5080019df, 0x101850ac9d4, 0x1b38023739e0, 0x104bd9039e1, 0x11a00a4a840b529e2, 0x83002ed8d7f7f643aab9e9e3, 0x3eba040f45009e4, 0x2021d40142aaaaac9d9,
0x124707850ac9e5, 0x148f61a7450fbfc9e6, 0x435582850ac9b9, 0x43507850ac9e7, 0x293dda3d0cc2ad9ac9e3, 0x7c18164ffc108c7f2b2bf0afce8e1, 0x12c707850ac8e1, 0x800000000003adec2fa9d5829e3,
0x4707850ac8e1, 0x5cfd021959143219d9, 0x10000105d5fefad5752b293b5952cf9e6, 0x40000174295e9f45f3aefbfc9e6, 0xa45d0c5f3aefbfc9e6, 0x802850ac9e6, 0x2b16c3090fbfc9e7, 0x4000004000000000001e01aa358b61a56455d5f0c9e8,
0xfd8543aa99db97590542aa119e9, 0x20c8019959242005ace9ea, 0x15582850ac9a4, 0xcb8301973d4005ce9b9, 0x40742fba42a0d8c20a3eac9b9, 0x107850ac8e1, 0x850ac9b9, 0xe94007755e30b55dd14129e6,
0x475906b2100009e7, 0x11aa4a84b500029e8, 0x4106a9756900029e9, 0x80ea8aaa12d400a2ccac9ea, 0x985276faead6564bdac9ea, 0x130a4edf0ad6564bdac9eb, 0x8d276bd6b22aefbbcc9db, 0x11a4ed7ad6564bdac9db,
0x3fab59079ea, 0x17580ea539eb, 0xb85fa539ec, 0x234837ad6564bdac9db, 0x25837ad6564bdac9ed, 0xa418f56b215995d2fc9ae, 0x520deb590accaefbfc9ae, 0x4b06f5ac81bdac9ae,
0x21011ead5c655d2fc9c0, 0x366002159829ed, 0x520cb6754a82a59ee, 0x2906f5ab82bdac9c0, 0x106f5ab82bdac9ef, 0x4a3f4097bfc9f0, 0x106f5a85bdac9ef, 0x3ab51aa39f1,
0x11e000f1404e9f2, 0x13b350ce3f0ad6564aeac9f3, 0x9d9a8617b97ad4dd64aeac9f4, 0x3661dc3555d99e4eca39f5, 0x4e01ca436a8079f6, 0x234ad2f5acac90ac326, 0x4695a5eb59030ac326, 0x9d9a87f237ad4dd64aeac9db,
0x13b350fe46f5a9b81aeac9a8, 0x15501ae1d5419f7, 0x8d20deb59030ac326, 0x8004c986beb2d96cdd62aaeac9a8, 0x520deb59030ac326, 0x214837ad5c76b57c9a8, 0x520cb61bb182a59ae, 0x42906f5ab8c95ac9a8,
0x102ce0005eae9f8, 0x40090374a07aaacac9f9, 0x29d1deb50b0ac9fa, 0x2907b36757382a59fb, 0x520deb50b0ac9a8, 0xd9f93a765518d32773aa19c0, 0x8259fb2deaad9822aaeac9fa, 0x5d4d659fb2de8e4ae2aaeac9fb,
0x1d70297ad6564aeac9c0, 0x1d7097ad6564aeac9fb, 0x150297ad6564aeac95a, 0x23097ad6564aeac978, 0x4612f5ac81aeac9fa, 0x19087b0264219fc, 0x806ea9b9326dbbbcacac6350ac2f1, 0xb95a97c8d64ae4aeac2f1,
0x22c000074c850974, 0x2094ba538d722aaeac996, 0xdb95a97ad6564aeac2f1, 0x1b72857ad6564aeac9fd, 0x5a0deb59030ac988, 0x1d5097ad6564aeac9fe, 0x20deb59030ac326, 0x41003412974a7282aaacac988,
0x20deb50b0ac326, 0x148379d4b2b33aaa39ee, 0x520deb0f0ac9ee, 0x20deb0f0ac9ff, 0x4a0000001ed94abb3aa53a00, 0x250000000bdd4a55d90fbfca01, 0x94aa52a4a3a02, 0x42906f4ba5421f2ca03,
0x10f5ba370a10fbfca04, 0x190895593ba4a95d5b2ca05, 0x520def0b0aca03, 0x24aea5e926c1ca04, 0x24972f785bdaca01, 0x4aaf7d82a05, 0x400000000036cc39aaf72aaa83a06, 0x4906f785bdaca01,
0xaa55de55d2169ca5aacaaca06, 0x4790940720150ca07, 0x2fa50a3d4b864aeaca06, 0x23c0000c02aea08, 0x920def0c90aca06, 0x119c1752fbab32157ca09, 0x200e00afae03dd2aa5eaea0a, 0x80000000006d8193431cae81a0b,
0x400000000035d65fc9dbb7ab9863aeac970, 0x14c9406b281a0b, 0x920def0b0ac970, 0x4498dc2f125f4a09, 0x5dd673f5518f4ed52ba5f0ca0a, 0x25d4c96d2000a0c, 0x574a147a9752aaeaeffbca0d, 0x1282013aaad2d9ad00aaaaaaca0e,
0x941002aab4b2772a315d527acaaca0f, 0x41002aa9acaea73ce9e45aaaaaaca0e, 0x42801554b25754800aaaaaaca10, 0x10400c82e1b286dd900aaaaaaca11, 0x4002aa9acaea71ee9e425aaaaaaca10, 0x1000aba50a3d4baa54b0aca10, 0x16804caa964b61928050ca11, 0x259680529db86cc7619280154a12,
0x9450099553598e4ce797492ad350ca13, 0x2001a0964ee542a171a81aaeaca14, 0x9640077553598eeddcc6606aaeaca15, 0x2f1ca5ef0c90aca13, 0x94500999368d5ce794baa82ad350ca12, 0x5e305ef0c90aca12, 0xe820f6a83a13, 0x20def0c90aca15,
0xb8401fa53a16, 0x21383785aefbfca17, 0x103192a50ac84a3a18, 0x100000e6417a973fd995d5b2ca18, 0x800001a100001c9b5692db8df55555566421a19, 0x250000d79020357aaa81a1a, 0x10000034200003936832db8df555555556421a19, 0x200001cc9c1bd2e675995df2ca18]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x574a147a9750470aca0d, 0x5e0def0b0aca0d, 0x6c17af12aa3a18, 0xba8e4007664a3a19, 0x20def0b0aca03, 0x10a41bc090ac9ee, 0x37271f43a86bdaca1b, 0xe8b146ca1c,
0x5563e8b187ca1d, 0x6e4e3e8750d0ac9e5, 0x150f527d2ab741a1b, 0x208009d9274a1c82aaacaca1e, 0x1241bc090ac9e5, 0x100000fd20de955a841c9ee, 0x1334064a83a1b, 0x130072a90aa81a1f,
0x32606066d7d755645a20, 0x11c187760d4a1a21, 0x32f1f451afae841ca20, 0x803b9bb205c82aeaaca22, 0x9429550840f204a23, 0x4034955990b946aaa861aacaaca22, 0x41bc090ac9bc, 0x100000000586666417d856754a6bc9e5,
0x4000000016f733320bec2b3aa50fbfc9e5, 0x4ecd6a05ee55370abdaefbcbc9ee, 0xd9a85bdcaa6efee4bdac9ee, 0xd9a85bdcaa7bee4bdac9ee, 0xd9b983bd6a67bb5d2fca17, 0x1b30f7b954d6e4bdac9e5, 0x3661dc6f2ba9824aeac9c0, 0x4e14c84007549ee,
0x27661ef72a9adc90ac9f3, 0x3661ef72a9adc90ac9e5, 0xedbe417f9da984bdac9f3, 0x366b602f2ba9824aeac9c0, 0x367e02f5a9adc90ac9b8, 0x3661ef5a9adc90ac9b8, 0x756c73325eb954aaa155bcbc9c0, 0x6d4d605eb533aaeaefbcbc9c0,
0x6d4d605eb533aaeaefbfc9db, 0x1b50d7ad4d6a5bdac9e5, 0x1f30b2dbdaa5aeac9f4, 0x6c02f5a9adc90ac9e5, 0x3661ef5ab5c90ac9fb, 0x420120c85c10006a20, 0x150d04aaa6ead50872b32b20ba4a21, 0x540d2a853213e413a4a22,
0x46002c940395002a23, 0x2924a04a95434800467d, 0x3212b541a5548061000a24, 0x212b555402b3aabaaaebbaa525564a281d6a25, 0x1282aa0f6d53f575dd5292aaaaa1145dd6a25, 0x2505541dd5aa1575d955292aaaaa1145dd6a25, 0x11e0001f404ea26, 0x2d0096aa5c10006a27,
0x8003b530b7ad552a5bc9aca21, 0x8003b530b7ad552a5bdac9da, 0x8003b50d7ad552a5bdac9da, 0x6c02f5ab5c90ac9da, 0x6c02f5a864bdac9e5, 0x800a37c6f0baa85aeac9f3, 0x4005482a6f2dbcde5aeaca01, 0x1d70d54212abbd724aeaca17,
0x1d70d5417ad5724aeaca17, 0x6dc2deb50c90aca21, 0xd805eb50c90ac949, 0x82deb50c90ac978, 0x6cc3def0c90ac9da, 0x7490ee87b4841c9e5, 0x6de97d82a06, 0xd805ef0c90aca25,
0x82def0c90aca28, 0x2006017404ea29, 0x1d31c91ead4d6e4bdaca2a, 0x1d31c97ad4d6e4bdaca2b, 0x75c0d2e83a2c, 0x1555533aa841f5dded2fca2d, 0x1d33c11ead4d6e4bdaca2a, 0x224ef7c31212bcca2e,
0x1350b7ad4d6e4bdaca2a, 0x15593d1c83cdeb547ca2b, 0x54d675d291e8e55ababa1c9ac, 0x2aaaa6755083d9b8ad2fca2d, 0x1350b1ead5ae4bdaca2d, 0x1350b7ad5ae4bdaca2d, 0x26a16f5a864bdaca2f, 0x3b6a33f1e02aacaaca30,
0x4005d31c297ad5ae4aeac9ca, 0x277a55baaa4a15557a30, 0x400555569652f0da85aeaca31, 0x555414a40f8eaa5574a32, 0x2aaa6f4a40e98eaa15b90a32, 0x1d30e97ad4d6e4aeac9ca, 0xa6472387a33, 0x807b509aa17ca34,
0xe98feb2df85ae4aeaca35, 0x1d30f7ad4d6e4aeac9ca, 0x4950bb299caa17ca35, 0xa82b205f3c83a36, 0xa9f975d65b79824aeaca12, 0x26a16f5a9adc90ac9b8, 0x26a0d2f5ab5c90aca2a, 0x26a16f0dab5c90ac739,
0xca82506750b2f4a35, 0xa9a9ed938e5552a5aeac738, 0x26a16f5ab5c90ac738, 0x32a0652f0baa864aeac739, 0x5dcd640deb50c90ac974, 0x74d41a5eb50c90ac739, 0x74d42deb50c90ac739, 0x4d42deb50c90ac738,
0x5c0a5eb50c90ac2f1, 0x4c3deb50c90ac739, 0x42d49de812957974, 0x155556a523d5a83aa0fc9c3, 0x864a9d5912a6fd5d2fc9ca, 0xbe8205dd0a839f3, 0x148590254ab695292100067d, 0x5c1a47ab50c90ac9ca,
0x1d5b1878f742b32aaaa139cc, 0x5c1a5eb50c90ac9ca, 0x44a5eb50c90ac9ca, 0x56f0b0fbfc9fb, 0x805eb50c90ac949, 0x17555a4bd5a876ba1c9fd, 0x21d2f5a864bdaca01, 0x43a5eb50c90ac2f1,
0x523d5a864bdac9fd, 0x5ce469dd2b6541955d2fca12, 0x52f5a864bdac9ef, 0x2e60d25b7864aeac9fd, 0xa5eb50c90ac95a, 0x43deb50c90ac9ef, 0x5eb50c90ac978, 0x744a463d129579fd,
0x5564de948f5d2a95d5d2fc9fe, 0x3326f48647ae954aeaefbfc9fe, 0x21d23d7864bdac9fe, 0x7c38ddd255230a12, 0x21d2f7864bdaca01, 0x43a47af0c90ac9fe, 0x2d003557dd4ab76ee6330d9d825aacaca0f, 0x256867400016902280,
0x43a5ef0c90ac280, 0x755a948c7a241ca01, 0x64187748eeab2c94b, 0x55dda97790242a53a0f, 0xa47af0c90ac94b, 0xa5ef0c90aca0f, 0x3a14aa716cbee15b2ca17, 0x47af0c90aca10,
0x2ab7a30a8b4b92aa17ca21, 0x16a87879242ea1694502a2a, 0x10b2aad28001a2d, 0x168049baac95755d7cda52e4f0ca2e, 0x8049bc82175f373ceeba964ab0ca2a, 0x4c3def0c90aca0e, 0x43def0c90aca15, 0x5ef0c90aca21,
0x3af4ee895dd5995d2fca28, 0xcc9bd291ead5b32ba1c9ac, 0x43a47ab50b0ac9ac, 0x10070057d781bbaaa5eaea28, 0x64b037b547ca2a, 0x2164ce5b99b50b0aca2e, 0x100001d4dfab292d8f77555555230a2f, 0x43a5eb50b0aca28,
0x75e03beeaa83a31, 0x200003a83ab671ebeeeeaaa81a37, 0x100000d5dfab2671ebeeeeaaa81a37, 0x43a5ef0b0aca2f, 0xa67540e32a81a37, 0x4c3c7af0b0aca38, 0x250000582103beeaaa81a39, 0x9a0f6a83a3a,
0x4c3def0b0aca0d, 0x43def0b0aca3b, 0x6d5ba28f56a955d5df2c9db, 0x2add147ab5dd55d5df2c9c3, 0x84e14b6f0b0ac9db, 0x8e14b6b50b0ac9db, 0x363ca5eb50b0ac9ca, 0x64c7a0d50554279db,
0x8105eb50b0ac9c3, 0x10416a0839ca, 0x800012ee702f5aa56521c9f4, 0x5eb50b0ac978, 0xede8b2172a8f5547c9f4, 0x40000b568417a5d2b321f2c9f4, 0x1b1f86f4ba5552a59fa, 0x400009d3ea82f2abd547ca25,
0x5ef0b0ac9f4, 0x15023ff4d7bb2a59fa, 0x4cf05eb0f0aca03, 0x4c3deb0f0aca21, 0x100005811feb27faaabb2a59fa, 0x805eb0f0ac9fa, 0x10e4024aa83a25, 0x74303f2647ca2e,
0x65cba0265645a39, 0x105eb0f0aca3c, 0x115eb0f0ac9ff, 0x5eb0f0aca3d, 0x9cea1aa4aa81a3e, 0x20ea9743afea81ca3f, 0xdbace8411ea55655df2ca40, 0x178417a556a15df2ca40,
0x8417a556a15df2ca3f, 0x2a7d005ca41, 0x878f4090ac7a4, 0x9401bd2d5704a84eae7ed, 0x3a550021954b55c032a186107ee, 0x94a92eb80007ef, 0x87bc1090ac7ed, 0x87bc090ac733,
0x200e0d6401aa84eaac7ee, 0x2d015a10ac80610d4c93b, 0x1548010cc856403d5550c30cc93b, 0xbc090ac692, 0x800000000017a0affbf50cea57ee, 0x14a6c1a128393b, 0x1000001001c509013b066649d9b2acb0cc941, 0x2000003ddd97a6ca9d582971]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x9c97d3a34fae84f0ac97f, 0x3a5fa92a1593c9bc, 0x41274a71982aaeac988, 0x40000002aaca3f, 0x9c95e53a5fae84f0ac97e, 0x235df4a755753090aca40, 0x9c97d3a5fae84f0ac97e, 0x5de9f512a597f,
0x22aba7c6fa5fab4f0ac9a8, 0x9c97d3a5fab4f0ac97e, 0x800000000017a0afffb50cea59a8, 0xe8bbd2efdaa4a1d3ca42, 0x10000000000000000000000025dfc6536dc27a43, 0x41dd4fe5d66afa5d9b75375d93b595b5d09dd, 0xe9cfb8fa69abae8f0ac9dd, 0x2000000000000000037077dd5b77aaa39f5,
0xa7d6919dc170aee80610a43, 0x1392fa744ab4f0ac97e, 0x136fa744ab4f0ac97e, 0x2ff4e8de6ed57415df2c9dc, 0x17fa74bf55810ac9dc, 0x5f6a50a4ba2839dd, 0x2ff4e8955810ac9dd, 0x80000079094a0522982a43,
0x2ff4e8c750b0aca44, 0xaabebd8ddf42a704aaeaca45, 0x2ff4e8950b0ac9d6, 0x957a2965c8a1a45, 0x265a7469f50b0aca46, 0x1d37e95741b2cb25ca47, 0x32a3df4a7f53090aca40, 0x269e49bbfd047a48,
0xca9bdefa53fab4f0aca49, 0x1d32d3a5fab4f0aca49, 0x3a65a74bf50b0ac989, 0x2b22574a7f50b0ac996, 0x265a74bf50b0ac989, 0x26a7469f50b0ac9dc, 0x3aa6b0574a7f50b0ac98b, 0x2ae3a74bf50b0ac9b7,
0x2e3a74bf50b0ac98b, 0x26a74bf50b0ac9b7, 0x4000000000039a8e97feeaa554cea5a40, 0x171fa3f4be4e1ea46, 0x5c74e8c750b0aca40, 0x4d4e8c750b0ac9dc, 0x3f65d056b54dd23a44, 0x26abd281d0a554dd23a47,
0x654d2ae8955810ac9cf, 0x4d472ae8950b0ac9c4, 0xcaa65eeb759125aeaac9c9, 0x26a3a744ab4f0ac97e, 0x4d474e8950b0ac97e, 0x5c72ae8950b0ac989, 0x7554e47aa7ae242955d5559b69c2, 0x5c74e8950b0ac9c2,
0x4d4e8950b0ac9b7, 0xb8abd1fdfa9a1f2c9c9, 0x16bc78019cf, 0x173f420804219d6, 0x57c5bb18362da19dc, 0x4d455e94e30750ac9dc, 0x2e3f4bf50b0ac98b, 0x2b2502ff4a895f69c9,
0x2a952df4a9d0f0ac9dc, 0x74d47e8950b0ac9c9, 0x4d47e8950b0ac9dc, 0x5c5ae8950b0ac989, 0xeaa55eeff4a9a1f2c99c, 0x5c7e8950b0ac99c, 0x5664d0e890f0ac9dd, 0x981e8950b0ac9dd,
0x82e8950b0ac996, 0x4a00000000005e80983e9505ac8f2, 0x9a8e508950b0ac9c4, 0xe9457f9ff54fb9741a40, 0x1d32c6a0fa552155db52ca40, 0x3a3ac00007d50a42, 0x9a052520003acae981, 0x11a0003aaaaaaca48,
0x32a1252a1af9a1caaaca49, 0x9aa87a95d3af9a1caaac8aa, 0x9a8e28950b0ac8aa, 0xa98b08950b0ac8f2, 0x80000000000fd5275fe7fd2a99375595f697e, 0x755c30b18b3aaa53989, 0xb8e28950b0ac97e, 0x195930f67457185aeaac989,
0xca9a28950b0ac989, 0xe9a28950b0ac8d1, 0x148099b0e69d7b8d54a31cab5239c4, 0xa9a508950b0ac9c4, 0x137175238d41955592fca03, 0x99628950b0ac8aa, 0x9a28950b0ac97e, 0x93ed68019c4,
0x43e902521a03, 0x8523bc201aacaaca40, 0x1d008950b0ac8f2, 0x1008950b0aca49, 0x1797003491a4a, 0xa960a950b0aca4b, 0x6dcc7050b277a36a4c, 0x854c5e8950b0ac98e,
0x2a6b783a862af9ac95c, 0x11228950b0ac8d1, 0x2330b0241ca4d, 0x400001e76599dd3b3d5f57fd08541ca4e, 0x566ded64df6574c23e821aeac9ff, 0x77744a85f9aca4e, 0x7774f4b50b0ac988, 0xeee98750b0ac988,
0xeee8950b0ac988, 0x76ddf3add94a85f9ac9ff, 0x14e8950b0ac941, 0x228950b0ac962, 0x3252ca80a87f2a597e, 0x2000d6ac9b7, 0x152ccaa9a6ee55187b9b9ac9ff, 0x400000400d2012a9379d375852d0590ca4e,
0x3a6cca961000a4f, 0x54a6f2aaa6bd3dbb5187cb9ac9a4, 0x541ee8950b0ac976, 0x52a11f9a03ccac9a4, 0x547e8950b0ac9c7, 0xb99dbba0a54d55fbc9ff, 0x41ee8950b0ac988, 0x47e8950b0aca4e,
0x858950b0aca50, 0x10000000000000000d7d3fa411f619d3a51, 0x878950b0aca51, 0x10548950b0ac8d1, 0x148950b0ac95c, 0x8950b0ac962, 0x3a6fdd48271ced2198e, 0x7d47d4827704ed21a52,
0x3a27745d12d32ca53, 0x1953703ba0aeeaa42ab50ca0a, 0x1d32f5209dd255df2ca0a, 0x1f2f5209dd255df2ca52, 0x3e24ce6f08950fdbca54, 0x4026554b25b5d928050ca55, 0x7cc51ee9630930aca56, 0x7cc3ee99230750ac9de,
0x7cc51ee9630b0ac9de, 0x4cbd48d0b0ac9de, 0x4bd48d0b0aca0a, 0x8748d0b0aca0a, 0x3aaa077415d121f2ca52, 0x1d5b2f7415d121f2ca52, 0x1d50a9057755215df2ca53, 0x8000000000000002aedfaa977454876a932ca54,
0x1b7307ba0aeea9542ab2ca54, 0x1000000000007e086990801a56, 0x1b7503ba09de55dd32ca57, 0x82ee8d0b0ac990, 0x9bcaeccf87c1a86aaeaca52, 0x130348d0b0aca40, 0x10548d0b0aca52, 0x520ee8d0930aca53,
0x44ee8d0930aca54, 0x520ee8d0b0ac9f9, 0x44ee8d0b0aca14, 0x56425dbf0e010aca53, 0x8948d0b0aca49, 0x13a85407524954a57, 0xd9e861485a58, 0x200000000003fadd693f3f085f655b4a56,
0x495ee8d0930ac970, 0x81ee8d0930ac970, 0xee8d0930aca54, 0xdf861485a59, 0x81ee98b0b0aca5a, 0x9d8412e54ca5b, 0xbf836a807a5c, 0x81ee8d0b0ac970,
0xee8d0b0ac998, 0x8000000000039d8bff187552ffa5a14, 0x1d2c3e59caa15d6bca54, 0x10348d0b0ac970, 0x148d0b0aca54, 0xbc8e1495ad53bd5f6a5a, 0xaad92957a5d, 0x400000000000000154e39253b9a57ca5e,
0x13061dd319dcd5dd32ca5f, 0x367a39253b83aaeaca60, 0x54607a63f5575484a3a61, 0x4c3fcf0b0aca5f, 0x2b1c950801a62, 0x21b021485a63, 0x13eadc350aa5a69aeaca64, 0xf87b084210a42b2354a65,
0x9878d0930aca55, 0x327a49619bb50350aca64, 0x9878d0b0ac9a2, 0x4b21ac3da421d32c9c6, 0x5d2977d82a55, 0x878d0b0ac9c6, 0x80000000009095575070aca5f, 0x8d0b0aca54,
0xef8e918c1523a5f, 0x1315c0803aeaca60, 0x9d82617803aeaca60, 0x27619fe5827aeac9fa, 0x3661fe5827aeac9fa, 0x1000000000003b01f0414b82a60, 0x4c3c4827aeaca64, 0x2d501aa525407a04a65,
0x4c3cfb0f0aca66, 0x150ed6801a67, 0x100000000000d01f04214a982a68, 0x20a46802bd9ec0426a00eaea69, 0x743c487bdaca69, 0x743fcb0f0ac9fa, 0xe87890f0ac9a3, 0x87890f0ac906,
0x803aacaca21, 0x890f0ac8e9, 0x1000000000003507f0414b829d4, 0x10070aca53, 0x9a9b036a6aefbfca64, 0xe89db036e7bb5955b6a6a, 0x1b30fb606dce55df2ca64, 0x3606e4a50fbfca6a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x3a276c0daa94a1f2ca6b, 0x2b6276c0dc94a1f2ca6c, 0x1b30fb606da55df2ca64, 0xb805d503aa3a6b, 0x17b0faf0d5fc5aeaca6d, 0x84819013b574b4abf9196c4ea6e, 0x400002aaaaaaca6f, 0x4c3e8bb0f0aca64,
0xe829c8706ce36a6d, 0x3660760e5532675f6a70, 0xe82d8075f73a71, 0x361f55c5a876b2aa3a72, 0x64c3ed8d5fa0daccfdfa73, 0xe987d057090aca73, 0xbd8182a85bdac7cb, 0x6dc09c64a99faa3a74,
0x987d057090aca73, 0x3a0b61d5b675f6a74, 0x1d30fb60e64a55df2c88e, 0x1b0faae2c7b595f6a72, 0x2f61ce15d4d5d54bca75, 0x4c3e8f750b0aca75, 0x987d0550b0aca70, 0x987d050f0ac88e,
0x5f7a06d4cb594dea73, 0x4ec4d8db7090aca73, 0x129a5529521a76, 0x457d8db55070aca77, 0x4c0000000000007801a78, 0x4ec4d8db0f0ac9ba, 0xe98707b0f0aca73, 0x40000095d2cfa2db27fa5a77,
0x98707b0f0aca64, 0x1000059d9a47291426982a78, 0x292aca082a79, 0xcafd6b23f50cea53a7a, 0xd848b6e6ca7b, 0x1d30e010f0aca7c, 0x130e010f0ac88e, 0x3b24d80b2fca77,
0x10e010f0aca72, 0x9d980db0f0aca73, 0x100000256cdb16914d65a7c, 0x1b30070f0aca7d, 0x2b2615206da55df2ca7e, 0xbd8341b53090aca7f, 0xbd8387b53090aca80, 0x5ec2ca4a98fb0aca81,
0x980db53090aca7f, 0xb86a87b92421ca80, 0x5d540564a90aa83aeaca82, 0x1016f6a2f4a4a85acaaca83, 0x98583b50b0aca6a, 0x980db50b0aca6a, 0x5e43d82370c83acaaca82, 0x4244809daba7fcabf91964c4ea6e,
0x17016eaa6a05479f9183eaaca6e, 0x212a954cb4c100050ea83, 0x84aa6c3982486539086aacea83, 0x10b2aa041e402a84, 0x874301e81aaaaaca85, 0xa980db0f0aca6e, 0x980db0f0aca64, 0x2b21d20e5a55df2ca66,
0x40000000000be0b610e54d5d57ca7e, 0x13500353090aca36, 0x1300753090aca36, 0x7dcf0b41092f50ca7f, 0x1300750b0aca36, 0x130070f0ac88e, 0x55c023001a6a, 0x1f0070f0aca81,
0x100750b0ac7cb, 0x10070f0aca4b, 0x3b67e72a082684aaeaca72, 0x5d4fedef7b65484aaeaca82, 0xaaaaaac994, 0x74164ca1836755936a48, 0x42810e80ea9543487fca00a6f, 0x1b303090b0aca83,
0x2766060030ac981, 0x14834f801a48, 0xb829841faa3a72, 0x366060030aca86, 0x13b3068090aca82, 0x276600050aca82, 0x36600050aca87, 0xe9f8558090ac8a8,
0x1d30358090ac8a8, 0x3a6060030aca88, 0x3e62f424aa15d6bca89, 0xb4fd00ba5a8a, 0x130358090aca8b, 0xb86b5f2010aca8c, 0x1f30357195a550aeffbca89, 0x10000025e52dd02ba148543a8d,
0x179303b182ef2aeffbca89, 0x210e90c27a8e, 0x26060030aca89, 0x2600050aca8f, 0x1f0002aeaca90, 0x800000d0dc93a638c357b5d92fa91, 0x10358090aca90, 0x17bd03632e920fbfca77,
0x1503b182ef2aeffbca91, 0x2060030aca92, 0x200050aca93, 0x1d0558090ac8a8, 0x82acb0f0aca7e, 0x10558090aca8b, 0xbfc02a4a83a94, 0x3a1e30dda55dd350ca66,
0x75406c60a55df2ca66, 0x2b60b637abb4a1f2ca6c, 0x1b05050f0aca6c, 0x8000012f2a16348564255d6bca7c, 0x828bb0f0aca64, 0x2f2aa134e45817bfca7c, 0x1080b705930ac960, 0x828287f9aca7c,
0x105050f0aca95, 0x8000007550953631de55d6bca96, 0x360a0030aca97, 0x8000012f2a036305de55d6bca96, 0x20a0030aca66, 0x42d7425815df2ca96, 0x13b0090f0ac9ba, 0x1590beb50fdaa4a1f2ca98,
0x2a395fad6532a9bb594c9e8ff, 0xe80487f9ac8ff, 0x1d0090f0aca7a, 0x3aa14a6f64835df2ca96, 0x3a00070aca96, 0x15b51fa2db2675f688f, 0x10090f0aca98, 0x230a537b25e55df2ca99,
0xaa84b3ef09de55d6bca9a, 0x3600070aca9a, 0x200070aca99, 0xdb80d81ca1f2ca4c, 0xacb0f0aca9b, 0x80000000000007b3668251a76957a9c, 0x158090aca9d, 0x10f050f0aca9e,
0x82869f9aca9f, 0x8287f9aca7c, 0x1050f0ac960, 0xdac007597a7c, 0x4655904e465d1254bcaa0, 0x206b2e03631de50afdbcaa1, 0x21e0030aca9e, 0x177751b632e84fbcbcaa1,
0x17d0400aa4bcaa1, 0x17701b182ef2aeffbca77, 0x2eee6785a0bba943ba3aa2, 0x170f9197749555d55795b, 0x20030ac95b, 0x400010aca77, 0x10aca8c, 0x855009d5b5ca86aaaaa555d959d5b3d1cbca93,
0x10a003b35517bf25552aceabafdcc9ac9b6, 0x80340879172b6aca93, 0x12e95402755c6e30d55554aabba9dd2ec9e6, 0x11aba08403c12aa2, 0x9d9a8fdf2c0afdcc9ac9b6, 0x102b2a0400e449e6, 0x800ecc0590beb6acaa3, 0x9d981efaead6730dcdacaa4,
0x6cc3eebcaedbb0ecaabcaa5, 0x13b351fbe15811dcc9ac9b6, 0x3a1740801aa4, 0x941a2eaca810369a6eaa5, 0x2594aa84cccc8774991d5555522b4a0aa6, 0xca40f726e103f41a6eaa7, 0x652a1b26f336e1aa40eaa806aa8, 0x9d9a8fdf51d671cddac9bf,
0x25d2800eaca810d556775742d5d92eaa9, 0x13b351fbe58f631c9ac9b6, 0x2766a3f7cb0231c9ac9b6, 0x2766a3f7cb022c9ac9b6, 0x2766a3f7c162c9ac9b6, 0x4ecc0f7c162c9ac9b6, 0x276607be158f669ac9b6, 0x4ecc0f7c2b0269ac9bf,
0x4ecc0f7cb0269acaa3, 0x6cc0d49366bc9da, 0x4ecc0f5e90669acaa9, 0x4ecc0f7c1669acaaa, 0x1d0a1df06d64a19d5acaab, 0x1bb0800e195aac, 0x100000000c340755a5d95bd86ddd7eaaa5aad, 0x13b303df086d6ef67acaae,
0x13b303df086d7b67ac9d5, 0x4ecc0d611c8f615ccaad, 0x1d274690802aaf, 0x27660c3be1582f67acab0, 0xacafdaeaa98b25897ceab1, 0x276607be1582f67acaae, 0x276607be158f67ac9d5, 0x276607be15a9a7acaad,
0x4ecc0f7c2b027ac9bf, 0x9d9830ac6914cea5ab2, 0x1b390618c02195ab3, 0x4ecc0f7cb027acaa3, 0x3a4aa75d2926c1cab4, 0x400000901e01a354003acab5, 0xe8e0c87ab6, 0x4ecc0f7c2167acaaa,
0x4ecc0f7c167acab7, 0x1d2806aead8e656567f5aaea73af63535f9b4, 0x15d5b1caaeabe46fe73eaaee359ac8ff, 0x45aeaab8d427ca6f4bdb09acab8, 0x45a855d7d43aaf94de87b09acab8, 0x4ba9500964aaa6ea77286aab2956964214ab9, 0x12e96413b255754aec921000aba, 0x55402a9d9f684ca4102258,
0x9dadaf42395d0da87669ac258, 0x13ac7d558ff, 0x9f454aaac9e9b4, 0x2aa0e29c0b0806ab8, 0x4280ceefa03e803a4ab9, 0xa4002559080001abb, 0x25d2c827554aaead77970d55541ba4ab9, 0x225406a352ab82376413a4abc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x2164029550adb5fdc3559000abd, 0x2505541c3dd5752cecb86aaaabad043a4ab9, 0x13b2743be158f669ac258, 0x13b2743be158f67ac258, 0x1f0c01ea159b4, 0x4ec2877c2b027ac258, 0x5756d6ae31b996ad59d52fe9b6, 0x756cf555d9186d4cb9d5ac936,
0x756ff42aaa19186d4d619d5ac936, 0x1d516c7be10da8767ac936, 0x1d516c7be15a8767ac936, 0x1d516c7be15a9a7ac936, 0x80000feb6ebcb200cab9, 0x4ec177c2b027ac936, 0x1d51743ae94dbec1cabc, 0x3aa2e877c29067acabc,
0x7490ee8726c1cabe, 0x4ec177c2167acabc, 0x276b6385636b552a5abf, 0x1d516c7be3fb027ac9b6, 0x3aa2d8f7c69027ac8a8, 0x4ec177c167ac9b6, 0x7429d6bdfdbdac8a1d3cabf, 0x1375397143af0ab8f67ac9d5,
0x13b3f143af582f67ac9d5, 0x32beb5556bdfd8564aeae7acac0, 0x1d6eebdeb86592841cac1, 0x12774c1006ac2, 0x27660c3af2b82f67acac0, 0x27660c3af582f67acac0, 0x9badba743af0abab427ac258, 0x9badba743af0dab427ac258,
0xafcaa6fbddacb521c9d5, 0x657d6aaa1d0f95d5b327ac9d5, 0x27660c3af5ab427ac258, 0x4ecc1875eb0427ac258, 0x4ecc1875eb027ac9bf, 0x4ecc1875e167ac9d5, 0x80000003c03755aff2a2ad856cf4b655e9af, 0x80000003c035dd4d6d549dad95d4d6a7655ea30,
0x6dd2a29541295aad, 0x20000000f00dd5b5f2caaed6c3e72a5b9d5e991, 0x276607af582f67ac991, 0x4ecc0f5eb0427aca30, 0x4ecc0f5eb027ac9bf, 0x4ecc0f5e167ac9bf, 0x9d9830e8370427ac9d5, 0x9d9830e890427ac9d5,
0x9d981e890427ac9d5, 0xe92dd084e0c1c9f5, 0x1d274276f7332a341c964, 0x9d981e8127ac964, 0x21b5e8477eb047acaa3, 0x3235ece85aa9, 0x2760baf0d82f67ac9af, 0x96a19df2bab4255eaaa,
0x1527c506aae, 0x2760baf582f67ac9af, 0x4ec175eb0427ac936, 0x3aa2e875efd218421c9af, 0x4ec175e2c27ac936, 0x800000122869af, 0xea810e842907ac9e5, 0xdda9e09402195aa3,
0x4ec174f167acaaa, 0xf9652b574d9d5eab4, 0x9d82e8127ac936, 0x652aa01379b72d52055555745069b6, 0xc9554364de6421aa40eaa8069f5, 0x5aa78c1e1d0002aa8, 0x5a2aa94007504aaa, 0x192a8064de6554a3559d503aaa4ca944eab4,
0x1948064de6554a3559d5032aaa4ca944eab4, 0x329904cbd807955000ab7, 0xc8042bba9aaceaf86aaaabbabb2a599d6eab4, 0xb5417f32fe3559d50ba6ca944eabc, 0x52075f9928d567540acab57654ba6eabc, 0x815d4a40c506abf, 0xc80c1bba9aaceaf86aaaabbabb2a599d6eab4, 0x2e0000000000000000000000000002ca1e3e85afa1068082abc,
0x9652057799552beaacbc9f9f320ca944eac1, 0x26ea6aaf290d55556542eeb799db1ac9b6, 0x5b2d55280001ab4, 0x406c0001044eac1, 0x809552aa5007832a92acac3, 0x1948f6bcc8359081d002ac4, 0x329012acccc95c51baa4832a92acac3, 0x640d779992beaacccf86b2ab20832a92acac3,
0x102b2a948001ac5, 0x1016e0ecd56667c3555559041955d92acac3, 0x1016e0ecd5433e1aaaaacab41955d92ac9f5, 0x26ea6aaf670d55556542eeb799d6ac9f5, 0x10aaa256d385c690d5555413a4ac3, 0x26ea6aae3f0d55556542eeb799d6ac9b6, 0x9ba9aab8209aaaaaca85c1799d6ac9b6, 0x103df4209ba9aa8dfc355555951a1d6ac828,
0x26ea6aa353f0d555565755c799d6ac828, 0x4ecc1877c2b05c4ac828, 0x4ecc1875eb05c4ac828, 0x1d26542fd0dab643ac829, 0x1d31d643af0dab643ac829, 0x4ecc1875eb047ac258, 0xd98b9d50daf4aee4dac829, 0x4ecc0f5eb05c4ac829,
0x4ecc0f5eb047ac82a, 0x5406a94ab209475004991, 0x4ecc0f5e2dc4ac9b6, 0x3a1e000b2a90c9747a1972c0ac9f5, 0x1d31d53af0cbb65c0ac9f5, 0x4ecc0f5e2c7ac9f5, 0x749d09853652942939fa, 0x9d981ebc04ac9bf,
0x9d98308d721504dc2a53a30, 0x175b3d526b90ac8599b0a69, 0x9d981e89047ac9d5, 0x9d981e8247acaa5, 0x13b303d003ac964, 0x4000000a484a30, 0x13b05d003aca97, 0x55555cb54ab846507caa6,
0x2a25765c170a98e14deaa7, 0x1595b38557654c177b505acab0, 0xacad8ebaaaaa60bbdac876acab1, 0x195025d1edbdac947acab1, 0x159502aaefa4bdac895acab0, 0x159502a1d3d5d5a9d5acaab, 0x1d33cbaf0abab47acaab, 0x2ab267aaeca8f6e654df214deab0,
0xe9835dd1edccab545acaa6, 0x150a17efacacab42a15ab0, 0x2ab6ea0aee8d6a28409acab1, 0xe9c8eabba3d975950641acab0, 0xe9c8eabba3d9b950641acab0, 0x2aa6ae6a5f56a683ab1, 0x11f2a140d5404abc, 0x1501800012a54c55e,
0x20000d6acac0, 0xe9c8eabba3d9b95045acab0, 0x195306bba3d1cab545acac1, 0x8f96b40d5a00ac6, 0x8046aa9bec966527aaa055d6acac7, 0x1d306bba3d1cab545ac9ac, 0xaaaabadaa4002195aa6, 0x15593551d4c11d4dd90ce9eac1,
0x11aba087c1002ac7, 0x3a60c3a3d1cab545ac9ac, 0xc9c94ebba5f793750491aca38, 0x1d3929d774a59375045aca38, 0x9d805081d553ac8, 0x10723bb1aaeebd6bad39f91ac326, 0x15dbbbd755dd7c8d49bf91ac326, 0xe9c946abbaf9b3750462aac326,
0x2aab653aa5fc7726eeacfeab0, 0x1d3928d5774b63375045ac326, 0x1d393855774a593750491aca38, 0x1d393855774a59375045aca38, 0xdb84007555ac8, 0x15593938554d1d9ba82d55555ac9, 0x1d391d5774b63375045ac326, 0x3b6539825c899995a38,
0x1593929cd6e59bab543aacac9, 0xaac9c9ca1bca864dd5aad55555aca, 0xfe8e0c807acb, 0x2b2723a983ed950470aacacc, 0x1d392c3af2bab545ac326, 0x21482c2cac9, 0xaac9ab9aa578f5aba55acaca, 0xc9d8ce7fa0655aa6f5acacc,
0xa4a5035737503aacacd, 0x3a60c3af2bab5c4ac828, 0x2aae1d4aa2c9ba8d5ccacc, 0x7520fb01bdccace, 0x1593926ca569bab543aacacf, 0x9aa41a9524a83ad0, 0x14940a9472385ad1, 0x3a607af2bab5c4ac828,
0x8463f979b185acf, 0xe9c8eabbafb7755045acad2, 0x8532ad1be85ad3, 0x203096c21006ad4, 0x2002e9b98ea7fa553baab47acad5, 0x4005d392c3af0baab545acacf, 0x10c7e7b185ad5, 0xe9c8eabbafb9555045ac9fa,
0x4005d392c3af3aab545ac258, 0x41b55e1d50000a28, 0x22d54da3952a9adddbda9ca942aacacf, 0x22e4e4a3952a9fddbda9ca942aacacf, 0x159391ccb6e9b77553042aacacf, 0x1593924b6e90baa9adc2aacacf, 0x207875573df98af5995302aaca81, 0x1d3917af5ab5c4ac258,
0x94908c62d8c57ca81, 0x3a607af5ab5c4ac828, 0x54009559391d57746d975091c829, 0x156806ae9c8eabba4c852be6acacc, 0x2ad00d5d391d577499095545acacc, 0xe9c96bba3d7b5c4ac829, 0xe9c96bbaf7b5c4acacc, 0x3a15a373aada425ccacf,
0x1d392c3af7b5c4ac258, 0x15292a516e03aa6, 0x1d306bbaf7b5c4ac280, 0x3a60c3af7b5c4ac258, 0x11af803593c280, 0x3a607af7b5c4ac9b6, 0x3a60c3a3d5ab47ac326, 0x11e2e41aac9ac,
0x2aa1557643bf71491caab, 0x3a041c2581ab5, 0x3a60c3af7b47ac258, 0x3a607af7b47ac9b6, 0x64c3b5baa6839f5, 0x74c187463ab47acaab, 0x2b27a3a964d63576a83aca, 0x74c187465b47aca5e,
0x1d392d774ba3752c0acab0, 0x1d392d774ba37505acab0, 0xadd92bbaeb6b457caca, 0x3a60d7744ab47acab0, 0x74c18744ab47acaab, 0x74c18746b47acaca, 0x74c0f46b47acaa5, 0x3a60d775ef05ac9fa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x74c1875ef05aca2f, 0x74c0f5ef05aca34, 0xac8509857251a1cacc, 0xe981e8d05acacc, 0x20000b3016a4aa81acf, 0x6c3eca8552943acad2, 0x2b60d7654f74943acad6, 0x2b60c32a7ba6743acad6,
0x1d303d003acad6, 0x3a157747ab505acabd, 0x5544adb8151255ead7, 0xacad97b2a6aca9a5551ead8, 0x3a15775eb505acad8, 0x3a15775ef05acad9, 0x576cb4a84a150415acada, 0x3a2775e3d2c0acadb,
0x33e5a840aca9a55ead7, 0xac8e0c807adc, 0x3a2775eb505aca42, 0x3a2775ef2c0acad7, 0x3a2775ef05acadb, 0xcac97643ba76f6151871acadc, 0xcac97643ba76eb51871acadc, 0x74175ef05acadc,
0x742aee82907ac9e5, 0x744ee89505ac8a8, 0x2b2a05775d6771a1cabe, 0x744ee8d05acabe, 0xe82e8d05acace, 0x54393e9aa03acada, 0x1d05d003acab9, 0xd8c0b6e7add,
0x4ecc0ecb0ac9761cade, 0x9d9818fb05acadf, 0x3261dddfe195052a5ae0, 0x4e5ecbb1829011cae1, 0x654c3e8cd7505acae2, 0x26e697b830eb54ed21ae3, 0x74c3e8f7505aca75, 0x74c3e8fb05aca75,
0xb556fe00ae2, 0x9d9818b75505aca73, 0x4ecc3e8bf05acade, 0x9d987d0905acab2, 0xd93e306ade, 0xe987d0905aca75, 0x13b3030905acab2, 0x1d3030a15901acadf,
0x2b2615326bab8e1eacac1, 0x1d30305505acac1, 0x1d3030905aca88, 0x7ce147b47acadf, 0xe87f05505aca38, 0x170800f1cae1, 0x10000000dec22b8e75d7ae3, 0x32aaa35a1dd1a09eae4,
0x155559376c671a890afeae4, 0x1d0505505acae4, 0xacac9bb60dddaf7a55ae5, 0x1d050905acae5, 0x3a0a001acae6, 0x17526543af0dac9545acae7, 0x564ed4332a5752dbcf95c4acae8, 0x564ed432a1d7dbcbc97c0acae8,
0x92aaa1db2dbcbb427acae9, 0x8000025d6eda3eedebb2b2ac936, 0x6cc1875e5b05ac936, 0x2a0543aeb52ac97c2c9da, 0x213b755bafb5ec1cae8, 0x11b92e335b82ae9, 0x175b1caefa54ac8a7acaea, 0x175b1d43a0fdac9545ac9da,
0x2a0543aeb92aaea84c2ca6c, 0xd9830e83b05ac9da, 0x55d6df3a999b79b945aaca6c, 0xd981e83b05acae8, 0x200001e8a0d79086aea, 0x6cc1875eb505ac9bf, 0x1b3061013904acae7, 0xd9830e8d05acaeb,
0x1590854326f3abc9a9d43aaca8b, 0x3662e427f6755302aaca6c, 0x3662e427f679302aaca6c, 0x15480ad0096b5c106aec, 0xd981e8d05aca69, 0x10b2aa0401e42a6c, 0x4e3fd5b72aaa8fad2d40c9ea8b, 0x2aaea1aa875e157530439acaed,
0x2aaea1aa875e15753044ac9c2, 0x2ab61aa875e15753044ac949, 0x1ddd092e8fcfccf210d6554033a0caee, 0x26aa1c875e57530439acaed, 0x26aa1c875e5753044ac9c2, 0x2721c875e5753044ac949, 0x740095575756a8747a1575304ac935, 0x740095575756a875e1575304ac9c2,
0x3a50387d50aaa543ebaf3d1c51c9c2, 0x740095575756a8747a575304ac935, 0x740095575756a875e575304ac935, 0xbc843d941a1959c2, 0x2725875e5753044ac935, 0x10010aaa952a874aa0aaa5472ac949, 0x15d685774c64a8c7a3acaed, 0x2500210a8dcc211552d5904ccccaee,
0x642a01b40590caef, 0x214020a954c505775521140caec7c6, 0x2725875e5750c4ac739, 0xba64012ca9827c6, 0x2a6ae2747a5753044ac972, 0x10b2aa05e4002995, 0x2a6a7875e5753044ac935, 0x26a7875e5753044ac738,
0x2a275eb51a1c972, 0x4c1875e5750c4ac738, 0x4c1875e57505ac972, 0x640a875e557304ac99d, 0x8070e6f65a872a06b36a16acaf0, 0x2d32dfc75004af1, 0x2a0352fe14a4759000af2, 0xab5435ec33b27feae91d555b2504af3,
0x156a86bd84b27feae91d555b2504af3, 0xa80d50a80b5004af4, 0x21005d2ac84c50006af5, 0xa4121528001ca0af6, 0x20a86bd84df6c105555000af7, 0x7521babb2bb62812d04af8, 0x2556a86bd86764daaa355555b2504af8, 0x2556aa84bd84b27fea5b0d5555b2504af3,
0x26b48747a15b0c39acaf3, 0x2ad501d943214a54336b23492e3dcaf8, 0xab40f66852a555d555b97eaa855449ac9f9, 0x82a07733e8035002af9, 0x2556a86bd86764d2aaa135555525c8ca0afa, 0x20a80d672eafd0006afb, 0xa5aaa120bfc9a746aaac824a0afc, 0x4aad03d9a69d0dca5d5557676d433ea4acafa,
0x4a01c39bd85e0dab4eaf736a1b1acaf0, 0x213267c99652c015d94c55e, 0x4e4b5ddb9d2d87279acaf3, 0x490dd0a6da0002afa, 0x9450d7750aaec9b5546ca802d4afa, 0x5540738161000afc, 0x4aad50d7b0aaec9b5546aaa802d4afd, 0x955a07b34fcc2af7ea557591bbeaa84a6b09ac9de,
0x870b4aa19f5ee9e92acafe, 0x9c96bbb73a5b0c39aca04, 0x1392d7747a5b0c39ac739, 0x1319a53d0046083af3, 0xab4036674555d555b91fda94679ac55e, 0x216556565a0e113b20af0, 0x403655654baaabb36b20ab876659acaf0, 0x260c3b73a5b0c39ac55e,
0x4c18747a5b0c39ac739, 0x156a86bd86764fc6e91d555b2069de, 0x2ad50d7b0964fe42a151d555b2069de, 0x5c05ec83d00069f9, 0x2129ed412baaa934ac84d5555000a04, 0x2556a86bd86764d2aaa1355555b206af0, 0x52d550975bfc9a56664d555002af3, 0x214036640aaecadcb555d5ef5acaf8,
0x55a07b34294aaecadcbf5553e4aacaff, 0x10aa899b0b00, 0x955aa1af6155d934aaa84d5555000b01, 0x2556aa84bbcfe4dee564361aaaa9422450b02, 0x9835ddb9d2d87a6acafe, 0x1306bbb73a5b0c4ac55e, 0x260d7747a5b0c4ac55e, 0x4a00421549f9b84aaea96acac86cccc9fe,
0x1282a1a10ac84c3b33207400caecaf8, 0x5e4c2adf757555d5f61caac9fe, 0x4c18747a5b0c4ac55e, 0x4c1875e5b0c4ac55e, 0x8400035e4082f50ada554195739, 0x4c1875e5b05ac55e, 0x1512bb2dbd575304ac739, 0x54c1aee8c2175304ac99d,
0x4c1aee8c2175304ac9fe, 0x15502a193bc9d9aba9a7aca0d, 0x2a05432a3790cac9421b4ca0e, 0x1000000796aa5c1006a1a, 0x46f0aa8fd000a64, 0x10000009790ab5d6fa10bb8361d9acaee, 0xa9830e8c2175304aca0d, 0x9830e8c2175304ac9fe,
0x9830e8c175304ac9fe, 0x54c1aee8375304ac739, 0x4c1aee8375304aca0d, 0x17553f0f654bba83a199b0a0d, 0x1b181fa283a0e, 0xa981eeceebba9a7aca0d, 0xa9830e8375304ac739, 0x9830e8375304ac739,
0x640a8747e375503ac9fe, 0x80085902abba5d4aaa9545ac9e5, 0x9830e837505ac739, 0x2aa0557655d63576821c949, 0xbd26eaa65a84abad9557521972, 0x253c7a842d308494832090cc9e5, 0x9830e8c1b05ac972, 0x9830e83b05ac55e,
0x2e7205e001972, 0x5d540ca9542fb302aac98a, 0x37ae06ab2bca55a59da, 0x26eaad7fddf01520a0d, 0x981e83b05ac98a, 0x17512bb36394a9c8c7ac9da, 0x10000000004da8085329f0b982a61, 0x5454aabc1006ae8,
0xa9830e8c7505acaee, 0x1750aabbaf3aab45aacaa7, 0x2ea1557742aab45aac9da, 0x5e424fd940599b09c2, 0x54c1aee89505ac9da, 0x54c18744ab47acaa7, 0xa9830e89505ac9da, 0x9830e89505ac739,
0x981e89505ac9c2, 0x981e8d05ac9a2, 0x850e8c7505ac9da, 0x850e89505ac739, 0x1527c5006996, 0x82e8cb05ac949, 0x5492a5fc376859dd, 0x82e8d05ac9fe]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0xaba87947505a15a93, 0x2eaa61f6cab5951a1cad3, 0x2a61f5ef9505acad3, 0x54c3ebc7505aca70, 0x100000000007a87704bba382a75, 0x1550ff67bb8eeba1ead3, 0x40000000aaa617ecf7707acaea, 0x10f6b255bcac947acaeb,
0xa981bc17505ac6ff, 0x5d5c0ecf9507acaea, 0xa981bc7505aca70, 0x981bc7505aca93, 0x10eec654b5ce55af8, 0x17530305505aca7d, 0x2aa7e4ed9ee02acafe, 0xa9818977505acafe,
0xbc842d8c195550a1caff, 0xb8409a2ac8a1d7b03, 0x5544e82797505acb03, 0x2aa11de43fac947aca80, 0x55423f8797505aca80, 0xa9818f7505ac6ff, 0x1530305505acafe, 0x130305505aca36,
0x2be0002a15b04, 0x55406cabd07acad3, 0xbc842d8c375550a1caff, 0xc899d2861c34b05, 0xa82bc7505acaeb, 0xa8289d505acad3, 0x150505505aca80, 0x10505505acb03,
0x1753030905aca7d, 0x2a376c74b5ce55a83, 0x1f0c1ea15b06, 0xa84d92170cea15b07, 0x4375530690acccbcb9a7ac9e5, 0x153030905ac9e5, 0x13030905acb08, 0x1031ea0e84c10001d2b09,
0x15050905acb0a, 0x1050905acb0b, 0x80c6b1, 0x175303d003acae7, 0x2eb2e7842fe0195595aa3, 0x10a1a026aebe57d530d4ffdfa12bceea6f, 0x2ea606001aca6f, 0xa981e8907aca7d,
0x153030507acaa3, 0x15303d003acad2, 0x2a606001aca6f, 0x2a0a001acaea, 0x20a001acb0c, 0x800036ccbd2c9f60982b0d, 0x9d8450b755241acb0e, 0x1f76b87c953f0d1cb0f,
0x13750a55de69dad8c7acb0f, 0x214dbcffb080acb10, 0x150a55de4bf9643cacb11, 0x4dd429514f75505acb0f, 0x3be32a65bf6a083b10, 0x154afc0801b11, 0x1956acab83bdab47acb12, 0x32be39501dad8c7acb12,
0x32be39514fb5b00ac989, 0x4dd49514f75505acb12, 0x9ba98789505acb12, 0x200001a9a0c9576083b13, 0x200000000000000003a2ce7fd8c7acb14, 0x56459cffb00acb14, 0xca98789505acb14, 0x9d98787705acb15,
0xca9878d05acb16, 0x4eec2b24375505aca73, 0x100005a5ab3e16083b17, 0x9d9868f05acab2, 0x7df27fb185b18, 0x7df27fb06b18, 0x2a6cfbe45b383b18, 0x195300b05aca88,
0x2a17d6c575b56821cb19, 0xbd2fe03b1a, 0x4004042aa9dea3948d47d5027c, 0xba98789505ac27c, 0xba9878d05ac939, 0x208164c839a3, 0x12c9c0016abaec, 0xadca12a1542db19,
0x190b92db1b, 0x9af6abb1c, 0x7dc2b293715fc5f7597b1d, 0xbdc2b293715fc5f7597b1d, 0x170a826e2b8fbeea3b1d, 0xad4d0a41d93b1e, 0x2e150645707eea3b1d, 0x175000e597b1e,
0x1147597b1f, 0x4000402964f937420b20, 0x10674002bbdb21, 0x16a9c0b22, 0x204042104003c2465c, 0x400000000000000000000000000081b23, 0xaa9400d2db23, 0x1bf905774a5684dc24cbb24,
0x1bf90420567675dc2175bb25, 0x1bb599fb595599d02375dd571cbb24, 0xbd8e1905b25, 0xb5401651fb26, 0x85aa195512a031fb27, 0x8745161b67b28, 0xaa80e0daa7ea82286b29, 0x17524a58244cb2a,
0x202640fa1b2b, 0x200f0400c1a4b2c, 0x55400e1fb2d, 0x932a0f3e85b2e, 0x8a1d50403c24b2f, 0x10000480000eb30, 0x10800bd95b31, 0x173afc0801b32,
0xeec801a532b33, 0x16801fa2bb34, 0x1dd9000612b35, 0x109640fed1b36, 0x4c00000000581b37, 0x9cefd9005b38, 0x108bd9005b39, 0x1f06ad2801b3a,
0x65320a4064992db3b, 0x4e4c84755002b3c, 0x4000ba50b3d, 0x6de01e597b3e, 0x190c14d081b3f, 0x977ca2b40, 0x10dc0032adb41, 0x8000000000000f014b42,
0x1748061485b43, 0x2003e740b55002b44, 0x955e482b45, 0x64a02dc03908004b46, 0x14941726b47, 0xe85d0164b48, 0x201abe1b49, 0x103af9186b4a,
0x1000001fe3ba8d563489d2fb4b, 0x20174ba082b4c, 0x2a07c8b955005b4d, 0x105e4edb4e, 0xfe800e0cfb4f, 0xa85f2b05b50, 0x3a000233b51, 0x2792425aa4504b52,
0x20f2a0007aca806b53, 0x2f50816a1086b54, 0xa8d50a8b5004b55, 0xb941dd90003b56, 0x152c800293b57, 0x125361b58, 0x46959b018167b59, 0x1041d29400e6b5a,
0x104fd0d801b5b, 0x209ea1801b5c, 0x108bd00ba1b5d, 0x11a40fa4db5e, 0x2a1406286b5f, 0xeaaceb00b60, 0x3a506102b61, 0x152ae402b62,
0x1294550a81362b63, 0x26db05665652a4a862b64, 0xaeb456a4901b65, 0x2680140b66, 0x151aa0062b67, 0xaa895501a5b68, 0x10b577e000b69, 0xfaecea801cb6a,
0x1d280e4b6b, 0x152ebfaecea805b6c, 0x9541e6b6d, 0xb8d652380525b6e, 0x171aca470081b6f, 0x12c8adf000b70, 0x80b45681b71, 0x5646a9424e6b72,
0x20f8c1b18081b73, 0xa8567c1da8781b74, 0x5546780db21a65e286b75, 0x8000008000034000001f4aaa00be95950f2fd4ab81b76, 0x2aa25401841ca805b77, 0x11802f64bd684b78, 0x2ad01055a00f5684b79, 0xb8d647950a8481b76,
0x10e8a2c3520b7a, 0x216baab26ae0bda8542435bb7b, 0x843bae9540b4cb7c, 0x920090a756286b7d, 0x1001c29d58badd4b7e, 0x171aca40381b6f, 0x9255264002c006b76, 0x2000000000000000038a5081e2accab9e45286c7a2b76,
0xaa8c005b21a65e2a84b75, 0x1016dcf297698a2d81b7b, 0x103dcf25573b98a2d81b75, 0x3ae5393d54b16d25b76, 0x103dcf297698a2d81b76, 0x159c9cc50181b76, 0x3fb762aa8252a3b7b, 0x5ca727aa82525b7f,
0xc87918081b80, 0x42b3a9bb285b81, 0x5cf297698a781b75, 0xb9e52ed30181b75, 0x173ca450181b75, 0x2e791a5576425a3b7f, 0x5ca7234aaec8481b7f, 0x5ca7234cec8481b7f,
0xa8b558081b82, 0x2ab3a7f6370e8181b83, 0x3aab2b27f69f0081b83, 0x3babb2a02beddb83, 0x2f3b6333a954aa05a32b84, 0x5ca723496425a3b84, 0x173ca40381b7f, 0x8520fbf2b84]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x15297757565c0d652b85, 0x10a5e902b86, 0x5c2137029759b9233cdb87, 0x6d211d2b14b4db88, 0x76c503fd2dc1cb89, 0x55f54c1a865c0d64b87, 0x5646a424e92b88, 0xaa64b50cb8181b87,
0xaa64b50c8481b89, 0xc8990801b8a, 0x5d431aecea80360b8b, 0x2a7397866642525b8c, 0x2159771faecea805b8d, 0x134a682d20b8e, 0x542a52e84320a1d52ebb8f, 0xa854b6eba1999f17baa3b8f,
0x2a997866642525b8c, 0x2d5baeba42434cb8d, 0x168add551875d9f5bb8f, 0x2d095baaabe1d430dbb90, 0x100000000000000d52a84add555f169b5bb8f, 0x5b23738642525b8d, 0x5b2938642525b8c, 0xb65270c8481b89,
0x124d23bd801b8c, 0x8641999900811b8d, 0x42b3a67cc9e8181b8d, 0xa9ce470c8052a3b8f, 0x426e4ccc8948c0b90, 0x54e723ccca8681b90, 0x2a48407b081b91, 0xacc81a55b92,
0x2b6ea52664e4ada3b93, 0x2d9f484e5a46ea3b94, 0x100000000000000000000532ee05e3354276a1b95, 0x4a50933e58dda0bb96, 0x129401f2e3b97, 0x55327ccbc818c0b94, 0x1529400dbb1b95, 0x1b6cfa6675e79081b98,
0xa5a01e7b6b99, 0x1b6f8fe6555434be0b6e, 0x16ca4e10081b6e, 0x16ca470081b89, 0x2b2b2b6ca8781b90, 0x5656562a8781b90, 0x56727aa8252a3b98, 0x159ca40381b76,
0x3eeb2eeb3a98dc70aae0b98, 0x4ab2ee105563bceae0b9a, 0x56dd64d5c20aab80d2ae089b, 0x16ca40381b9b, 0x5255b0ca1ad74cb9c, 0x4abeeb6194352ae0b9d, 0x15970eaf3ea43aa0bb9e, 0x2a159357539fdc35a389b,
0x4000000003525534b606d74cb98, 0x10000002a5284155c97aa9575bb9a, 0x200000054b2ee105412a9575bb9c, 0x200000054b2eeba0a84352ae0b9e, 0x1494201a5da0bb9f, 0x152940aabd97bea9594bba0, 0xa97dd741557752dee794bba1, 0x152c9abaed9fdc35a3ba1,
0x2a59357539fdc35a389b, 0x6563fb805ba1, 0x2000000000000000054b3ab09543da3b73, 0x54b26aea73f80da389b, 0x152ce85d3000b73, 0x10000002a59775590576425a3b9c, 0x54b25ff0c0797ba2, 0x200000054b2eeab20ae805a3b9c,
0x200000055432eeba0ae805ae0b9e, 0x204204f1426ba3, 0x7554163d7ba4, 0x12743c16ba5, 0xa85b2aaa1afe7ba6, 0x2a593575db3a835a3b9c, 0x64da7b385458c2760bb9e, 0x6ce6a7b3802d97ba3,
0x54a5093272c21d6abba7, 0x36953d9e65462c76e0b9e, 0xd9cd4f67005a3b9c, 0x54a55bd385435a3b9e, 0x1b39a827005a389b, 0x15d928ad3000b9c, 0x2d550c008565336ab323aaaa4d4cba3, 0xc9554a7ed02d532bf362aaa54dd2ba8,
0x4aadd0075d7acca96d00ba9, 0x320136952acfaaf80cb23baa, 0xf8000a9562b420bab, 0x1551400d57556b2aabab56ab420bac, 0x320136952acfaaf80da3baa, 0xac940597bac, 0xacc83c0ebad, 0x9a14caa8d505bae,
0x6d2a991a8f40da3baa, 0x6d2a991a8c3da3baf, 0x1d3b820baf, 0x2ab32f2ea61aaa9424d63bb0, 0x1529478c05a3bb1, 0xda54138c3da3baa, 0x15d9bb596aaa85425a3bb2, 0xa92b2a995509081bb3,
0x2a52e800251bb4, 0x15d9b5753fc9435a3bb2, 0x219f75b1aecea80a3bb5, 0x15d9f753eab9435a3bb5, 0x15d9bb5956aa85425a3bb6, 0x1b4a827005a389b, 0x219d375b4baa835a3baa, 0x54190801081bb2,
0x2bb3a6ea1baa835a3baa, 0x2bb3a6ea7db005a3baa, 0x54b2a6ea1abaa825a3b9d, 0x54b2a6ea7d57005a3b9d, 0x292ac6e000bb5, 0xdb41db005a3b9d, 0x54b2b2bf5015a3baa, 0x2a5d908f68e7fae0bb6,
0x1018676c100292bb7, 0x1d280a2b574a5e82aaa02bb8, 0xe94051aaba52f41555684bb8, 0x4aa0f000192a86bb9, 0x43d04b65d0004bba, 0x85a4a001729006bbb, 0x8900954b6d20000bbc, 0xa8200d5d2c8006d00bbd,
0x2f2502864a532afa8d553214b7c3d2bbd, 0x84d50940e484bbe, 0x65201013b55357959b55bdb5d6ada43d2bb8, 0x19142a04a8565ea1590004678, 0x192c86845f5b75736aaa6541905cc1592bbd, 0x12c800fadbab9b55532a0c82e65d592bbd, 0x100197ae4d4bea3554ca801d2bbf, 0x8000000d20035bb736aadedaeb7d265b3d2bb8,
0x6dab71af80da3bb0, 0x2bb3a6e4cc825a3bbd, 0x1b68235005a3baa, 0x54b2a6e4caa825a3bb0, 0x1b6827005a389b, 0x152ceac73000bb0, 0x3675304e0081bbd, 0x2528075701bbf,
0x94aa0675633b01bc0, 0x36b304e0081bb8, 0x15d9bf0865a05937fbbd, 0x192aa8a606955532af2ab64aa545952cbc1, 0x32555001955532aeaaab64aa9542594cbc1, 0x540054aa83c16bc2, 0x80bd7865554b92416bc3, 0xa821bc0016aa02bc4,
0xe9477000072900bc5, 0x3259001955532aeaaab64aa9542594cbc1, 0x1b2c827241481bc3, 0x1b6827241481bc3, 0x1b6827781181bc6, 0x54af2b50e4bc7, 0x200000db6adaa5791ea5564bc8, 0x6da7573be4581bc8,
0x6da7b3be4581bb3, 0x2d2acdaaaa865964bc9, 0xdb413be4581bb3, 0xa92a3fc042fbb8, 0x36d04e0081bc3, 0x19001b4bbeabe69cfd64bc1, 0x5499bf0124fbc6, 0x2efee3b95b555500e52bc9,
0x2efe9b95b555500e52bc9, 0x279ed566644c964bca, 0x5a09df648564bc1, 0x2e5977524a91c65d2fbcb, 0x5a09df62564bcc, 0x172c855550b1821bcd, 0x5a0faa8e48d64bce, 0x4f3dcccc808564bca,
0x5653ab843f258564bcf, 0x10b4e5d84bd0, 0xa92a57fbbd1, 0x152806eb2bd2, 0x1b59501c252bd3, 0x4f0b8161dfd6bd4, 0x32b3af25b0e4bc7, 0xb41387c0d6493c,
0x1059b555bbf0725d50fb6e, 0x41646b76f20e564b6e, 0x3e0ab3af206d64bc7, 0x75567525285bd5, 0x1d6d8d6b76f258564b6e, 0xb413bc0d6493c, 0x11cbfab655a552555cee0b6e, 0x8e5fd5b2adf75265cee0b6e,
0x64ab203d1da3bc7, 0x11cbfa8aaab77e0e5ce3b6e, 0x16bcfd57d22da3baa, 0x2d79fcf864581baa, 0x172fd94fcdd2f625a3bb3, 0xeb6eeced557c2094a74bcba3, 0x5af3f9f08181ba3, 0x5ca5596aaa94225a0bba8,
0x5cbe17aaa942d681ba9, 0x9e4a12d74cbaa, 0x5cbeea2aaa94225a0bba9, 0x3b3a6b43ebb3, 0x323586aab3be5b681bcc, 0x5cbeea31aaa9425a3ba9, 0x12fba8b32b2af06c4dbcc, 0x3adb16555654d1d81bcc,
0x3adb096555654d681bcc, 0xb41f9f08181ba3, 0x9ea5de85bcc, 0x1d27c2185bce, 0x4a551d84aae2bc3ebd5, 0x25f751ab8542ae2bda3bd5, 0xb413f845781bd5, 0x5cbeea59095425a3bd6,
0x252acd81fad7cbd7, 0x4a559b03f5a3bd8, 0x172fba876b76e3875a3b81, 0x1294a4edb4b6d575bbd9, 0x8433ba6f903bda, 0x172fbab9c2a1571ffda3bd9, 0x2e52acddae954054cbbda, 0x16827f08181b81]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0x2e5f753432e06d4bcba3, 0x5652543a0532151bfbd5, 0x10a41e92bd6, 0x8521fbe1bd9, 0x22ecceea52975ffbbda, 0x5ca5027e6ee17da0bbdb, 0x92a0e855406fbdc, 0x2e5f753432e17da3bdd,
0x1594a550ef9f2a9530bcbbde, 0x2e5f753426ee06d4fba3, 0x4292a9a50ffbbda, 0x9554d559dd4d860afadbbde, 0x12aa83aab3bbe50c11adbbde, 0x5cbeea684ddc0da3ba3, 0x5cbeea6865c0da3bdd, 0x12fba8b332b7248da3bdf,
0x12c8016b632be0, 0x12cbba8b332b722da3bdf, 0x6ecaa2ccac949081be1, 0x2db166656c0da3bdf, 0x964e5b86be1, 0x12c8152807e32be2, 0x12cac2701be3, 0x125415287a701be4,
0x17bb2a8c3906df21d1fbbe5, 0x1d549eab33e06d7c9aa, 0x3aa9b3667c0da39aa, 0x116a5d07ab5a92be6, 0x55406ab54ba0f48a92be7, 0x100001a000000000000300d9509564e546b90bed1dabbe8, 0x1792aa9d64ea1ff501d1fbbe9, 0xaa8099d5246a6806bea,
0x94e72ce81808d2beb, 0x2739caaab5a9c0b92dbec, 0x765422acca8127bed, 0x17d9f7539c27a26da0bba3, 0xaa8580d4bb604548a92bec, 0x5540075755336a682a900bee, 0x81a5d04a0016d552bef, 0xca825d30cadac7361f6d552bef,
0xb413bc4d81ba3, 0xbaccfba8fd55645525b232bee, 0x19b5a92370fdabbf0, 0x2e52a8aab3260f37363bf1, 0x5d42485ad15a6b632bf2, 0x16827781819aa, 0x13c20678990801b81, 0x5c90108081bdd,
0x2d04e0081626, 0x2d040381be9, 0x17a9e30081beb, 0x7430108081bee, 0x21ac70808182e, 0x10000000000000000000000000000000000000f000000581843, 0x5d4bad0caf802844, 0x15904a72757281181bf1,
0x26aa186c700811bf2, 0xc9baa856640f81811bf3, 0x272186c700811bf2, 0x21a491e8140bf3, 0x1d28009c86bf4, 0xce96541d505302bf5, 0x42a635970d567c08c4dbf5, 0x2721ac700811bf2,
0x495501321e6806bf5, 0x2000002000000000001ca95541a4dfac9e864d6ca966456bf6, 0x42ab32b2faf6e15b4967ddbf6, 0x10aaccac8de642b6067ddbf6, 0x10aaccac8fe6dd6c0cf2bf6, 0x9cf9563a8681844, 0x294aab8d66404ddadbf6, 0x139f2ac70081844,
0x9c6aaa0caa8484e6bf7, 0x2721ac70081bf2, 0x66776541501430bdbf8, 0x553ba14aa86b9302bf9, 0x932a0ea82bb85bfa, 0x1559dd55525567c0c33dbf9, 0x15537dd5553567c0d25bf9, 0x2bad5db387c0d272bfb,
0x1504a1ab581bfc, 0xde9e46380525bf9, 0x1bd3c8c70081bf7, 0xabfbf8ad001bfb, 0x4b256acc80597bfd, 0x55b2a14caa8d681bfe, 0xd8723fd590081bff, 0x1b0e46b590081bff,
0x2aeb61597acbcad8181c00, 0x3256964e97704c01, 0xa667742ef32a37b867b3c02, 0xd87237c8b381b9e, 0x1b0e46f90081b9e, 0x361c8c70081bf7, 0x2a529a5001bff, 0x150a9bcab96ab277c95a3b73,
0x2a1599571a55642b5a3b73, 0x55fc2afa3cad8181b73, 0x2000000000000000abadce9fab676c5781c00, 0x2aff32e33b812a983993c03, 0x2000000000000000aa9f8542aa0cad8181c02, 0x2aa7e153f51642b4d63ba7, 0xaa9f8542a2aaa81681ba7, 0x16aaca00c03,
0x1bf2ac70081844, 0x2aa0a84035581b73, 0xa9e8eee42b2a7f6a457ba6, 0x494e964fd240ba7, 0x2bbbaaa0aaaaac83037c00, 0x2afa3573d67c5781c00, 0xaa82a190caa8d681c02, 0x852d2c8eb3340c04,
0x33299f0ff47371c0c04, 0x1994cfbd56f473581c04, 0xac855900a7c05, 0x361ac70081bf7, 0x5d76490aaa81ee5c00, 0x9255d50c89904c0c04, 0x492acaaccc8e324c0c04, 0x175959d52ecccc8046f60c06,
0x159dd92ee80b9a37c07, 0x15959d550a9566470ac637c08, 0x2faa6faaa2aacc8046e5c04, 0x925590865e06c06, 0x2faa6faaa7f5508046e5c04, 0x10eab3a5a809d2c08, 0x4a4aeaa8b502420c09, 0x155004acaaaaac96a4ab6521d2c0a,
0x55401c6a6faaa7f5508046e5c0b, 0x2aa00ebeb3aaa7f5508046a6c0a, 0x11d83fc0c0c, 0x75a552ec80574c0c0d, 0xc8038dc6aa73beaa1008c0c0a, 0x372d5f7cc810426a6c0e, 0x1b94aae9be6402faa6ba7, 0x1b94aaea5566402faa6ba7,
0x372955d4aacc8046a6ba7, 0x2b2950a955664c7846e5c0d, 0x372955d52aacc8066c0b3b, 0x372955d4aacc8066c0b3b, 0xeb5654080ae81c0e, 0x152bbcca8325b5c3ee5b1d, 0x6e52aba675599008c0b1d, 0x175949419377c66756abc0e,
0x20941e1181c0f, 0x1b067406b29840c10, 0x8dc6aba95599008c0b1d, 0x2ea0cea955426eb68cc2e5b3b, 0x5ad4aa8dd27fe3dd592abba7, 0x52aa94aa8dd7f6a3dd56abc0e, 0xa5554aa55509baffc6956abba7, 0x2e31cea955426eb68cc2e5b3b,
0x125403cab1ba7, 0xbea5574ba3d3aca17afc0e, 0x5f5c6abaad0cb8119840b3b, 0x5f5c6abaad0cb819840b3b, 0x9c2aab2aaa15509b8909840c0e, 0x1773b947008c0c0e, 0xcbb9d63804a7c11, 0x2faa5905646fe1eb2aa1,
0x17d4aaedfaabd804a7aa1, 0x1759dd55d0667c0ca7c12, 0x2fae355db387c0ca7aa1, 0x1773b9470081c0e, 0xbb9d63804a7aa1, 0x29d55505bc2d0eabc11, 0x3bbaaaa0a94042d6abc12, 0x2925200226654b082286c13,
0x8eb180069555952d56411429d4c13, 0x2fae35557d387c0c6990c14, 0x11dcca9ae9c27beeed3b7ddd4bf9, 0x542ca94d000072a500c13, 0x23b99535d384f4ad9b7ddd4bf9, 0x47732a6ba709e95a37ddd4bf9, 0x2501cf49407529740c15, 0x2fae35557d387c0c694bf9,
0x3bb20e855b87c04, 0xa4aa0bf287c14, 0x5f5c6aaafa70f818c0bf9, 0xbeb8d554670f818c0b1d, 0x1773ac70081b1d, 0x2355d55596aa86424a7b3b, 0x1976a9c70081b3b, 0xbec8554e70f818c0bf2,
0x176a9c70081b3b, 0x5e7554c6672cb8181bf2, 0xacbc854c61950aa805bf9, 0x176ac70081b1d, 0xbdba85419550cb81811bf2, 0x5edd6654d23509e8181bf2, 0x7ce53a855424f2b83, 0x219a4650081b83,
0x8669f4804f2bf2, 0x10cd23804f2bf2, 0x8d40642aa5cb1bf9, 0x219a470081844, 0x1728557499ff502d93b1b83, 0x2f772aaaba0ccf81811607, 0x106412c816351b83, 0x2a19955d0667cb4811b83,
0x2f7732aba0ccf81811607, 0x9564002ebb83, 0x94aa0967c0f251b89, 0x2f7732aa6ccf81811607, 0x5eee6554e70f81811607, 0x2b9d3a9c32f258564b89, 0x5cb3aa73865c0d652b85, 0x10d6380564b85,
0x2e59d55505667c0cb232b89, 0x17bb9d5b0e67c0da32b89, 0x4b3aa685460e5a32bc1, 0x7556aa167c0da327a4, 0x94a5277c1b01b89, 0x52bf33a701bc9, 0x4000000000029675741d5f1a4aad1fbbca, 0x3aab55d54965c0da32bc9,
0x21ac70081607, 0x17790a9ff7edc06c7a4, 0x14c95c07281844, 0xf9602ddeb85, 0xad856f2b8181bc9, 0x4fe74ea140cd3bca, 0x9fce9d428181bca, 0x153f29d4281817a4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x17f29d4281817a4, 0x135f914c330181b7b, 0x2372a42aaaaba6896dbca, 0x524acca81e4bcf, 0x135f2ac318181b7b, 0x159377f528555554ec25a3b6e, 0x2b32f6aa53f50980da3b6e, 0xbfbfac318181b3b,
0x4dc322664352a3b6e, 0x2bab32a94aaa81525ba8, 0x152ccaaeca555463b525bca, 0x17f2ac318181b3b, 0x54a5082aaf65ba5c6a0bb7b, 0xaa840d3cba8, 0x2a59d082aaf65bd2a3bd5, 0x2f2f32a94aabdb8181710,
0x5767540b4cb98, 0xbfceac28181710, 0x292802c6e0bca, 0x14aa849507bdb, 0xa4a085250fd52ae0beb, 0x10a41272cbf2, 0x2bb2504291c7ad5756bf7, 0x15d92ab4291c7ad575bbf9,
0x2bb255686423bd52ae0beb, 0x124124ac16bf7, 0x3219f66ddc246a3bf9, 0x57642aa590c85c10d2ae0beb, 0x472992aecea802ae0c0d, 0x3b2f6aa590aa85c0d2ae0beb, 0x64ef5564516a181c0d, 0x37267559d4a943b681c0d,
0x2397b552a54a1db5c6a3c0d, 0x54a55370368e7f2ae0c0e, 0x4a9355b2abc16a3c12, 0x3b2f6aa5370a95c0d2ae0bb6, 0x129410a41ee3beb, 0x3b2e329bbc206195557c0d, 0x1d90aa94aab61f0a19591bbc16, 0x15d90aa952b76e06195371ec17,
0x3fa0b597c18, 0x1d90aa94aab76e0619594bc16, 0x2b35000ea0bc19, 0xa94c6b200a9535dc1a, 0x8642aba10ceaf9b6a19592abc1b, 0x10c85574219d5f0ea19592abc1b, 0x3b2f6aa5377840c3a3c0d, 0xe82534a27c2c16,
0xe825d04163fc17, 0x2a53f5538a1286b295372db7b, 0x495083a5ea955bbba0, 0x129adaa9c50ce87a95377b7b, 0x3b2f6aa5377840da3b7b, 0x17f2ac281817a4, 0x1040856719a9, 0x17f2ac0381b7b,
0x5646a96405a3bb6, 0x4d6d30f426b9d1c0d, 0x11a855628c05a3c0d, 0x10a57e007c16, 0x152c8291802c1b, 0x3eee0f97c1c, 0x42aa50c9daca94d0a5c1d, 0x2928652aa1352e7d4bc1d,
0x7e4fd577aa571c4ceebc1e, 0x54ad4a805d3cc1f, 0x27eaa178a09f5db2c20, 0x13f550a864dde1d36359b2c20, 0x33e155dac238997c1d, 0x4d0ca4be5787c1e, 0x268652a152d6a2dfbc20, 0x13f934dde059fd7c21,
0x85a04dac3aa0bc22, 0x7cab00ed97c1d, 0x4d0ca54aff07c21, 0xfaa9faaef54ae385575bc23, 0x7d41dadc0f4cc24, 0x82a02d054016086c25, 0x42caa0000f92a86c26, 0xc95540242ab2aaa1d5455552ae820c27,
0x235565545a9322420c28, 0x7cab2c35a3c23, 0xf95601da3c0d, 0xbaab92280d64c27, 0x1f2ac0381b90, 0xedc8500564c27, 0x54ee64d004ba1c29, 0x2a77326add84821c2a,
0xaecc8219003c2b, 0x7644b9c0525c2c, 0xfa9dcced9d4a129592dc2d, 0x1f53b99db3a94246ea3c2e, 0x964af7907c2f, 0x2a555004a8554ba75f7aa8cd6a6bc30, 0x3ea772aa770a94247662c2e, 0x2a77326bc0caa5c31,
0x336f2aba06940ebc32, 0xdeeac0381c2e, 0xaa82a1086491ccf81b73, 0x82507e9c6f1c32, 0x865ebb04c33, 0x1b539b55db1406956dc34, 0x1539b55db1469da62bf1, 0x1539b55db1469da3bf1,
0x1b4ac01381bf1, 0x1539b55bdb5879013c30, 0x3a4eea949507c35, 0xa6417a303c36, 0x13d8017a2bc37, 0xe947000132a500c38, 0x45e940001f2a500c39, 0x2a736ab7a28f2815e4,
0xa96e6400c30, 0x854e6d54e28ab28c0c34, 0x54e6d54e28ab28c0c34, 0x235bb55db145594a7c3a, 0x54e6d54e28ab281c34, 0x1b4ac0381bf1, 0x2fbbb26a95a9281c34, 0x2fa6755356eda681c34,
0x153b738410a7381c3a, 0x74d46aa714739c2fb73, 0xe9a8d54e28e7381b73, 0xca8da6ebaa5b1eaa86fc02, 0x10a4ba29c20c04, 0x10d616681b73, 0x171cb6de455b52f81c02, 0x32e391dcd1b5c6bc34,
0xb8e5b6f212af97c7a2219, 0x2e3938a2e97c637219, 0x3ebfe3a956b281c02, 0xc9472307c3a, 0x139518552af5fff5c0c3b, 0x200b957d5f0d2b952821fc3c, 0x20075951a81495e55fff54c0c3c, 0x10d6052f8c0c3b,
0x12540fbb96ccfad6dc3c, 0x12540dabaeccfad6abc3d, 0x7d46aa71541d3e8c0c3e, 0x21ac0a18c0c3b, 0x3a6a35538aefd0ca7c3e, 0x12540dabaeccfad6dc3c, 0x3a3f1d4ab3cae4c02, 0x155f50329cdead5ec3d,
0x1951a815b575d98d74a7c02, 0x5aa2d4b308ca7c3c, 0x32a3502b6aebb30ca7c02, 0xb8c29a094ba1c3c, 0x75c7271556094ab2c3d, 0x21ac0a181c02, 0x774a6a957e0830c3e, 0x1d353a9ab7693f04ad1c3f,
0x3aebef1459704a7c40, 0x74d46aa71459704a7c3d, 0x4908b6ae5533c6d2c40, 0x2a549fa524abc41, 0x19b0a996b6aeb970461fc40, 0x173bd55356ed72e08c0c40, 0x21ac02381c3d, 0x3a679354abb5568c0c40,
0x74d47273a9576a08c0c40, 0xe9a8d54d5bb5f996ca7c11, 0x3a67551ad4abf04a7c3e, 0xa54abf507c41, 0x21ac0381607, 0x2ab32156ed2104a17c11, 0x170e286104a17c11, 0x468a2f9bca7c11,
0x8d145f5681c3e, 0x11a28be081c11, 0x11a28a178c0219, 0x7400d959599b3eabfbfbaaaa4e4fc3f, 0x98d1453c6e5219, 0x15d8352805c3f, 0x11a280ce6c40, 0x151228a36821c3e,
0x151228a7821c3e, 0x11a28a7821c24, 0xbbd228a781b6e, 0x115228a781b6e, 0x151228a781bb6, 0x11a28a781219, 0x433ea7d5026703bb6, 0x1375d919f54ae749a5c11,
0x170e28f281c11, 0x2e1c50181c11, 0x2bab32f14739d25c2b, 0x234501860bc9, 0x23450181c2b, 0x9664c1afb85281c2d, 0x8e4d20c2ec81c3e, 0x21d92aaac2e14a91eec42,
0x1b7599369c34a9d7c2d, 0x830f281c3e, 0xe99c030fdc42, 0x854276a9d3b5908c5adcfdc43, 0x1503cf5555282d5526aacccc44, 0x101c915a9001d50c45, 0x215993b5fbdd5f1e495b3dc43, 0x541d4854a484aa5c44,
0xa53aa6eba14fa9c5d33dc46, 0x776420163bd2c47, 0x36eb326d1c69525c43, 0x215993b09fa952294a66c48, 0x25552acbbae853ffa2e9cfdc46, 0x2bab239c2924253d952c49, 0x85664ed65dc14f9ca53d94c46, 0x6dd664c3a3a45281c46,
0x10acc9dcd8ff6294a66c48, 0x2159931d8ff6294a66c48, 0x22940645281c49, 0x15123c5281c46, 0xa9f60195a3c48, 0x150cc94098b281c49, 0x153ec03281c2d, 0x3b3a1ef903c4a,
0x2a2403281c2d, 0x767400d93c4b, 0x2b327631c59ca1ec4c, 0xacc9d8ef5ec0552edc4d, 0x15d599d266459caa5c4e, 0x14abde001c4f, 0x4b256964f7704c50, 0x42b3276338459caa5c4d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x4aaa51de842b874dc4e, 0x4b25486642b9cba1c51, 0x6dd664c3a38b381c4c, 0x14b46d006c51, 0x151c601ce6c4e, 0x215993b19e64e29d25c52, 0x20000001c95e002c53, 0x2a38c0381c4c,
0x776521681253c4d, 0x100000000000aaeeb325536419cbe0c52, 0x5492a94fd04c54, 0x5429752485d4dc55, 0x800000003400000000000000034c96caa000c56, 0x15775992db6c59ca7c52, 0x1512d0581c57, 0x553252490ca46ba0c58,
0x151230146a6c58, 0x4c00000000000000001000c59, 0x150a5d0128266c5a, 0x2a4a764cdb3381c5b, 0x15d5992aa566459ca7c5b, 0x800000003400000000000000034c96ca002c5c, 0x15d5992ab66459ca7c5d, 0x800000003400000000000000034c96c3801c5e,
0x4000005cb64a1b4d381c5f, 0x400000000000000554aa545555b2ccef64dc60, 0x2000000000000002aa64aa2aaad9bf2faa6c60, 0x20d14126c61, 0x1506e90781c60, 0x2a0dc0381c58, 0x40000000000000003d59929c87e54346a73c62, 0x40000000000000003d59929c87e54346b3c62,
0x2bab3250556459caaa3c5d, 0x2a240381c5d, 0x153076009ca7c62, 0x12941f2e3c63, 0x10000000000000000e5764b77a7e7a0976dc64, 0xb5a0556d381c65, 0xa8592eca49081c66, 0x150aaa5d905675dd6abc66,
0x1595d92aba7c59da0bc56, 0x2b2bb25b09c59c6a6c65, 0x2a60d54c01381c66, 0x2a60d5c01381c66, 0x98d3a94246a73c67, 0xeec800ee53c68, 0x2a60ec01381ba6, 0x2000000000000000d7375d92dde9e40f3c62,
0x10000000000000000cdd764b77a7f2e69a73c65, 0x13076009ce6c5e, 0x260ec01381c62, 0x2ba3d1de8030dedc65, 0x83b3c19d25c66, 0x100000000000000dbf3c2e650bd59571aabb24, 0x200000000000001b7ea9185ce14e96fb24, 0x2000000f068081b71,
0x4000000000000036fd5230b9c29c2fb24, 0x1076685381b24, 0x20ec01381b24, 0xabaecbef43e0f3774bc3, 0x200000000000000012ae936de8640d7c01, 0x107678481c01, 0xc864a4c8d281c2c, 0x20ec0381b24,
0x2ae936db7c077bc3, 0x8d00ed91ec2c, 0xbac852c0e17c66, 0x10407169907ca4dd4c67, 0x3299010152a64f5b3154e72efd4c69, 0x65320264992dc6a, 0x800bb29975d4f9bdd53e1377b371c69, 0x200065656655f53e087e377d4c6b,
0x32b3a90ca84a3708e32dc6c, 0x800195d99bd4f9bed3e3753d4c69, 0x33aa1905dadfdc6d, 0x8cb00e9d7c6c, 0x56565f6d3d7d07f2dc6e, 0x656565f6df68df2dc6e, 0x4dd6566cb6d5b78bf7c6f, 0x119601c57bc3,
0xaacc87c7f78ad97c6e, 0x12ca82e701c6f, 0x148614dc70, 0x64a002dc039004c71, 0x45a641f21900c72, 0x16a802990933e6806c73, 0xa8d5948e000c74, 0x9abab219f48569426c75,
0xea4002b2ab26e1ff9bb7aab87f7c76, 0x29507ad32ab3333fe3dff951f41c77, 0x52034ab2ab3333e0ec95554a5b3b97c77, 0x490b2d2526b57c78, 0x29002caacc87edab6950392dc75, 0x2006caacc9f9e8ea1ad92dc75, 0x8d00ed97c6e, 0x2a593de98097dc76,
0x82286455b1d64c77, 0x5295f9294dc79, 0x74a9537084391cea4c7a, 0x5675432b571761c7b, 0x11a01c57c7c, 0x8d342d64bcf, 0x574dcc275480b2e0c7d, 0x24800014900000000000000b126a140f2adc7e,
0x100001a0000000000000094a6cf1a85957b52fc7e, 0x1d0812ef421c7f, 0xc836704124cbc80, 0x9b8d27f91cbb95d52cbc81, 0x8d346aa04f61c81, 0x64659a73dd5a1bf8, 0x8d346aa055a1bf8, 0x8d35b23821bf8,
0x11a68a3821c82, 0x2a766e338409ad93a2bc83, 0x2ba6e338409ad93aa0bc83, 0x8a00d5508cea94dcaa4737bc84, 0x11ab18a381c83, 0xe8135b2381c85, 0xa42a5f787c86, 0x8d35b2381219,
0xecc8a6305c87, 0x11a68a381c88, 0x1748ef5a9d374923c89, 0x171b8ef5a29bdf923c89, 0xae9b984ed29da9bc98ea2aabc8a, 0x1906ef5a9d37024cbc8b, 0x472f77a592ae9bc924cbc8b, 0x8d35e681c89,
0x9495d9001c20c8a, 0x400000000000000003948120879b2556aa84c8b, 0x800000000000004802802c8c, 0x8a9347e581c8b, 0x56f6704124cbc8d, 0x134d94a9f79123c8e, 0x8d347e581c8f, 0x3b61c0c90,
0x11a68581c89, 0x11a1ea281c91, 0x1b3d7000413c92, 0xaa84dc115c61914213c93, 0x5c6e638af7215514213c94, 0x2e37309db2190aa857b3c94, 0x8d0f2564c95, 0x15d37309db20d97b3c7d,
0x11a1e481c7d, 0x5646a4242e1dc93, 0x100000000000000000f4a0120f14b2a500c94, 0x148576741e0e8420c96, 0x5ba992805820c97, 0x148242e1babcf56e54b2a18fda11fc98, 0x2f2013afd410002c99, 0x8400d509400e484c9a,
0x148a01c6b3c98, 0x465aeaa8b502420c9b, 0xa85c7285c3c13c9c, 0x2e9309e52a0575cfc9d, 0x2e936daaa8037bb3c65, 0x11a01c6b3c65, 0x12d6555641a9b250420c98, 0x8d6a81c6a6bb6,
0x19595559b7dacbbfe47f31fc40, 0x5a0b5397419750fb382a6bc6d, 0x646075543bd71404c9b, 0x2d05a9c19d5559bdb18de71c20c6d, 0x2d00a0cacaaacded8d65de71c20c6d, 0x97aaa3d409d594c9b, 0x100032b2aab37b635977fc8e194c40, 0x1003565654de6ecc65377fb426e34c6d,
0x100032b2b337ad573779637b94c40, 0x8dff058c0bb6, 0xe85d2c204c40, 0xe8a1d08a606c69, 0x200000000000000005a40252b2aaa5855feed56cfd594c9d, 0x100000000000000002d2a00a959555fb09bddcba56e470cdfc13, 0x2d5000d0eecaad67dc2dd4c13, 0x100000000000000000350051bacaaab8c261b974aaf9c2194309,
0x100000000000000000350051bacaaab8c261b974adc9c2194309, 0x4a01834a8039297420c9d, 0x11ad058c0309, 0x1d5164abc8a, 0x40021555591972aaf90c6194c8d, 0x231a40a18c0b9b, 0x55642aaa42424dc8d, 0x65654de6f4797adb426e34c6b,
0x65654de6f4797adb42694c6d, 0x232c0a18c0b9b, 0x11964878c0c3b, 0x232c038c0c6b, 0x234038c0c65, 0x361555abc2b214dc6d, 0x1553791e8f2f2c2aaae0c8d, 0x5646a4242e6c8e,
0x155991e8f2f2c2be0c8d, 0x1559930e8f2f2cbe0c8d, 0x2340381c8d, 0xba9d8d004ba1c9e, 0x2eba3432e92ca7a0c7b, 0x5d42432e92ca7a0c9f, 0x80860ca0, 0x864a5555d6ad64bdff1ca1,
0xc8552a533bcb9d3df1ca1, 0xa5baf3a02ca2, 0x12d5cdd76478167b59, 0x2ebb2152f2ca7a0c7b, 0x2eba352f2ca7a0ca1, 0x5d746a424a7a0c9e, 0x125252a80e900ca1, 0x32500aaaaacacc9d42b2d949a4b9820678,
0x200000172500acc9d9f9d42b2d949b210b9820678, 0x800aaaa95b6a5164002ca3, 0x5d4d6a4124a7a0678, 0xba84a4124a7a0678, 0xaeab533aaabae3a8b266bf6, 0x12a802d154ba4cebd55fe5a92ca3, 0x1006383e5cab257aa425dd21cc, 0xba84a424a7a01dc,
0x66c94aa41e6678, 0x15d0aaaaaa6728ddf3dbbd, 0xb5233f466bc0, 0x21b2a6718f3b3df1bf6, 0x854a4a87a68c91c9f, 0xd84a424a7a0bbd, 0xa55233c94dbd4, 0x15185fa00543bf6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0xd82aa461ca66ca4, 0xb8c3cba1ca5, 0x26ca8533a14a66ca6, 0x3e4ae852fe14a66ca7, 0xe93faa06ca8, 0x2000000000000000000034dd495d25fed619d6afca9, 0xd920a424a66ca6, 0xab8e7d33bd696ecdca9,
0xa8cfd024a491caa, 0x4a0037375591b99d55c2c955e7cab, 0x25001b9baaca4ceaaa677c955e12dcab, 0x8024ec7f555554946eeaeaadca9, 0xdbaeace855752157382a9d1cab, 0xd84a424a66bbd, 0xabb5fe181ca9, 0xa4a95243dcae0cab,
0x2aeae30515d733aaa51cac, 0x2aeb0d753e31b23cad, 0x55d640853e324a7cad, 0xabab8c108e370caa91cac, 0x2aa607a92a9551fbcae, 0x40000968004caf, 0x55d44853e324a7cac, 0x55d5c1853e2ca7a9e,
0x55d44853e2ca7a9e, 0x36f256c821eb75b1cac, 0x2eaeaaa1b3852f90ca7cac, 0x74d55d0720d41cad, 0x1d5555255752b192b25cb0, 0x2f2a16ce954d02b2cb1, 0x1779535575e392aa7cb0, 0x36f9b3b5d551f25953986cb2,
0x100f7d37555952a9f5576de7f74233abcb2, 0x400bb2abaa92fce83d7575f56cb2, 0x5de54084e1615ff1cb2, 0x5dcdd412136ebe0cb3, 0x5dd642960eeead1cb4, 0xbbca80036ebe0cb2, 0x3b2a13fac9c1e7cb3, 0x5dd5554d0a4242be0cb0,
0xbbaaa85292a952dd94cfa9e, 0xa9410a451aa51cac, 0x2b2284fee1b7e0cb2, 0xbbaaa8425c0ca77a4, 0x2a7001aa0ba9e, 0x8b483204cb0, 0xe85d06cb4, 0xe85d005ccb5,
0xaaaaa9bd677643aebeaa7d76fcb6, 0x2aab26bb8b1f21cb6, 0x100004800c802cb7, 0x52aa035401e900cb8, 0x2695492a800081cb9, 0x1f2576409bf05cba, 0xca9409000f2a500cbb, 0x195555371419bf505573fcbc,
0x1504138019997ec96d00cbd, 0xca9554101079997ecac2aa500cbe, 0x44e9b9ceb456a476fcbc, 0x44e9bdeb456a476fcbc, 0x113a6f648ad4f81cbc, 0x2a0a9055526f7cbe, 0x1512b22985d542f616bcbf, 0x5416cc9faaa955542f66a6cbe,
0x2ea6059642d92dcc0, 0x15052b3215554aa84e6cbe, 0xa829d96baad9e6cbe, 0x6572aa02cbf, 0x940ccb4d081cc0, 0x1513b21aad9e6c48, 0x2a2764355126c48, 0x2b0c1495081cc1,
0x8ab36432ae75081cc2, 0x566c86aa02cc2, 0x1d0bd558e3bcc3, 0x55400756554ab29953f9eaad27666cc4, 0x74a1b3eabd970c0fb204325, 0x74aaa0a77efad94184baaa04325, 0x29060802081e1000cc5, 0x2b5753d7d30bb3aa06325,
0x10a9495007e3cc5, 0x1375d6a4ff5b1d6e1cc6, 0x10810c84f0806cc7, 0x1582992801cc8, 0x2002b5d6a6390d664029d4cc9, 0x1db07b1da5a7297bcc9, 0x1db07b1da5b697bcca, 0x2707b1da5b697bcca,
0x1198fd2807cca, 0x93a15247d06ccb, 0xd9940ccc, 0x9cea1347d9c0ccd, 0x13542680ba40cce, 0x13542683a40ccf, 0x1354268f040cd0, 0x4906002cd1,
0x9d42680c9940cd2, 0x9aa7e9282ac0cd3, 0x9aa7e9283c0cd4, 0x135429283c0ccf, 0x40000000000000000784cd0, 0x9aaba680a85cce, 0x54a2aa800c50cd2, 0x15559341055a70f5,
0x155d341055a7341, 0x1300000000000000000381cd4, 0x800000000000000021e44d81cd5, 0x1d2800bccd6, 0x4140c5ccd7, 0x40000000012000000c9908001cd8, 0x546a85495f006cd9, 0x16c8257fe41cb8003cda,
0x10c940a135523cdb, 0x1b91ee01caac80381cdc, 0x21eb2003eac8004cdd, 0xdbc126cde, 0x20000174123bcdf, 0x47580002b5c5809c1bd, 0x6c380000182c26a, 0x1000582f5601c1bd,
0x2000b01d601c2d7, 0x1b015528012d7, 0xfbdea1005ce0, 0x1d90c204ce1, 0x52bfd581ce2, 0x1907dece3, 0xe9475d82ce4, 0x20000000a900ce5,
0xe94e1587ce6, 0xbd8ae53ce7, 0xe8509dd6dc36118c0ce8, 0x400001e34149281ce9, 0x100aea9ddbcca9674e6cea, 0x927d283c0ceb, 0x2015d53bb7995be81cea, 0x804a6ea72f320e81ce8,
0x804a6ea7f320e81cea, 0x13a85495016a6cea, 0xd86850175341a285640cec, 0x4000004000000000000d2a028a150aa8c6be6eb52a92ced, 0x83295407494292cee, 0x6da282cef, 0x2000079a19497ca06cf0, 0x85541908001cf1,
0x400000d419080081cf2, 0x2350c98c23de5d90efeccf3, 0x4ecdcee421e41c32a1cf4, 0x3ae772f61e41d2a1cf5, 0xa540415dd57b540845d06679, 0x156804a84e6e4d6c2ab9d19aeb7cc10cf5, 0x235d4c840c52412cf5, 0x200796e4d6c1acaebbeb7cc10679,
0x25b97b0f20f4cad2cf6, 0x1790b6805cf7, 0x276ccddb9c125201cf8, 0xa851e7773c82cf9, 0x1528329246381cfa, 0x1265c53bcfb, 0x55563bcfc, 0x205c01a12bcfd,
0x400000012aecfe, 0x108000830782cff, 0xc800a159280005552, 0x4200a2c84c50006d00, 0x406c0000ba2d01, 0x1503e8022d02, 0x1308016a6bd03, 0x2a94caab4d081d04,
0x14abc484d05, 0x12403c23bd06, 0xa6c200427d07, 0x42b27dc83a4dd08, 0x5490369be62cd09, 0x64aa0000f92a86d0a, 0x15275ab4aa93e66d0b, 0x2a4eb56387e66d0b,
0x549256387e66d0c, 0x3b2fab7707d0d, 0xea52001927745f6b4484d0e, 0x36b4800a49dd17dad133b3a0d0f, 0x1db3df54105b624a5dd10, 0x24bb8f67add775032e7b3a0d0e, 0x27b8f67add775032e7b3a0d0e, 0xb8f672addd50832e7b2621f,
0x171ece549d50832e7b2621f, 0xa9c39184d0e, 0x136ce556b63d0e4b23bd0f, 0x136ce55f63d0e46723bd0f, 0x8f6721d8d54040bd0f, 0x8f6721d8e4040bd0f, 0x2a0eeaae80256abd10, 0xef85e18d62dd11,
0x8f665d8e4040bd11, 0x80000d0000000000006d501a3a8d4f661495284a6356, 0x1d79ee9275950c672a4d12, 0x9d603ea82a4fd13, 0x1d79ee9275d0c672a4d12, 0x4dc2d185f593b5064d14, 0x171ecf57e10832e7b2621f, 0x80000d000000000000600b04e852152ddd6d15,
0x100001a000000000000c00041e852152ddd6d16, 0x80000d000000000000624005d9852152ddd6d15, 0x332901da9fea5d3d16, 0x5401a4d17, 0x3325879fea7a421f, 0x3a2805cbd5bb2fd15, 0x64b0f1aa7a421f, 0x64b0f1abe421f,
0x81f0a346aa7d16, 0x9810f03abe4d18, 0x830f03abe4d18, 0x830b5b06be4d19, 0x17d53b83facea82be4d14, 0x830b51abe4d12, 0x830f1abe421f, 0x742024356,
0x11401a4d12, 0xaa9fea1bd54a159d2fd14, 0x105520024a4000c156d18, 0x65472c3294ebe42e5, 0x8ef46f3a02d19, 0x6547d011ebe42e5, 0x4000001dc2d502b99fe4b4b, 0x5dc75091ebe4b4b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x2e6b83ed92be4d14, 0x747d011ebe42e5, 0x83d011ebe42e5, 0xd86fa0207e493c, 0x9ba03a04a0cd1a, 0xb9ba0207e493c, 0x107a0207e42e5, 0x2a528ee50193c,
0x1087ba4dd1a, 0xa4006652979046a82d04d1b, 0x4aa04b800ea806d1c, 0x25509396f20895555f187e1bd3d1b, 0x250df61d1d, 0x1165550002f549684d1e, 0x200869baa8de3ebe4bfe761d1b, 0x4dcb0d1afe4d1b,
0x64b0d1afe4d1b, 0x52500aaaba2aaadd1f, 0x3e09541e585251d754190326d20, 0x15529fce495faf2a4d21, 0x554b14929fe4d21, 0x21657554e5cb506400d22, 0xaa9629207e4d21, 0x43638494b42a4fd23,
0x967a2e8393b3f2a4d24, 0x11a002ab204d640002d25, 0x2002ab204d640002329, 0x20954242e59ac8a18d654212966b125d, 0x8070336bd2453c2f2a425d, 0xbd87a10ae93320b5d2ea4d24, 0xb9ba10ae93323f0c32ea4d24, 0x173564215d266410c32ea4d24,
0x2ea0064203aaaa8581d25, 0x40f93541aaab3290d2ea4d26, 0x148255502bdc8640309fd69f7fd27, 0x65fa1a07e425d, 0x520014c87c10002d24, 0xaa815321f042aaaaa8581d28, 0x2005c638215556640d610cd29, 0x800ee6eaa992d3a1aa0cd22,
0xc961a07e425d, 0x54f24253cb6a4d1b, 0xa9baa51805d5421d20, 0xa9e484a076a4d21, 0x46ac95470a086d22, 0x2a90b8aa3698e5cf6a4d29, 0xa9e48a076a4d21, 0x10648a076a4ca4,
0xd921a07e4d29, 0x9810d3cbe4ca4, 0x13021a07e4ca4, 0xaca8195577b1864ee5b20fd2a, 0x3ad55004ad2ecadd2b, 0x830d34fe4d21, 0x1061a07e425d, 0x74707b4ba642e5,
0x6c907b4be4b4b, 0x8307b4be42e5, 0x131a87758361b4b, 0x1060f036a4ca4, 0x124048664d14, 0x1060f03e42e5, 0x54d00f9aea2fca4, 0x13d060cfd16,
0x10601fe421f, 0x10aa4a1b0ea525d, 0xa490c9403684d1b, 0x105575675546292add55d6ed21, 0x435509557dba6b7642d23, 0x2005d596740f3a4d29, 0x4020429498af4b42d5542d2a, 0x55c9d04083b3a4d21,
0x8040f833b53cdafaa56402aaa4ed23, 0x2a7e823d9b3a4d21, 0x9bf215e64d23, 0x2a1c01a12bd2a, 0x40281d50a6ea6ea13b50bca55554a8424d2c, 0x810853753750ea84da54aaa542ba41d9, 0x820531a754cf633c2d16ce44d2c, 0x54f01d9b3a331d9,
0x9ee0821f42a4d21, 0x6401664d29, 0x12c01664d2c, 0x492a94aaa01b740ed2d, 0x9542a55500dbaa16ed2e, 0x4002adbd5cd25554b3a56ed2f, 0x10407af5412d6415552c8424d30, 0x54fb09b34a331d9,
0xfa81fe93d21, 0x3a0233d31, 0x8318d557942a4d32, 0x14a4ba5500d7a03ea8aa02d33, 0x10607734a33d32, 0x4fc991f7d4c9dfdd3d33, 0x1174700e4d34, 0x36a90dbaac807e93d35,
0x102f6024a33d35, 0xc936d00e4d36, 0x4c0dc94950eeca4d37, 0x1d0ba1c26d38, 0x23aca470aa900d39, 0xad5df4a13aa0a4d3a, 0x16a75666647900424d3b, 0x255d5999551e5a10be633d3b,
0xbca9280c3202d3c, 0x75b60d34a33d37, 0x134aa50a8007d3d, 0x32024aa50a800c0acd3e, 0x9360d34a33d37, 0x45aca470aaa02d3f, 0x5454a9403c0ed40, 0xb8f6b7590f86639542a191d41,
0x125ee46ea38565cca35d575b50e9ed42, 0x95e0d34a33d42, 0xa8493ab63edd43, 0xe9540994cbda9dd6757c5b35550d42a191d41, 0x4d060d524a33d41, 0xe802b7554fa54054590ba4d43, 0x194faecebbd86dd5502ba33d44, 0x15501dd201aaaaa8581d45,
0x4d060d34a33d41, 0x54ed6415d9281253d44, 0x41507cbadfc9640d55543aaa381d46, 0x2ea2987674d590ec8773a4257, 0x45060d34a33257, 0x1060d34a331d9, 0x5540b1f3a5aaca806d32, 0x4defa0d1e633c77,
0x41504a8564203aaaa8581d33, 0x84ad59029546e3a89559000d35, 0x402eecebab2e33d43366aa0424d35, 0x6450aca4714206d3a, 0x8a6bba53553672024d35, 0x2298ba0d1e633257, 0x98ba0d1e633257, 0x125756e4ab42a024c60,
0xea40a357564323b4e6a0233c77, 0x13020d1e633257, 0xad5ea33c77, 0x400006800000000000000f4cebf9ca16b1edd35, 0x1351ac528a0233d35, 0x2550d903774030781d37, 0x100001a0000000000003002ef8ba2aea8581d3b, 0x15b8562a842151aa33d41,
0x3e002aa4035d000d42, 0x134004a77babd164d5512a33d46, 0x2933ac528a0233d41, 0x133ac528a0233d27, 0x133ac48a0233d27, 0x9200d7dd35, 0x26041a0233d41, 0xa80f3ea24c233d46,
0x2db681fcc233d47, 0x23940fcc233d47, 0xa8157c1a71d48, 0xe86b207df50bd49, 0x156af9dc604aaaaaaabd4a, 0x1060d011acdc7a, 0x1060d011edd49, 0x20c1a02331d9,
0x216ac8555a5f1e9fcccccafd46, 0x13b8f3f91d47, 0x17b6a87df791e9f9baacccafd46, 0x8306e8636ed4a, 0x20048f6fa5121d1210eacd4b, 0x83069e36e99e, 0x830686f6ed46, 0x2a0b08d403d4a,
0x5f760d016ed4b, 0x9360d016ed2f, 0x1060d016e99e, 0x112003937abcc6, 0x9d400a2aabd2f, 0x10638db20824d30, 0x4aa0053755d5992d654eeaabfed5b55d46, 0x23042b202ccae96ec5ae82484d47,
0x2555005d3b53b28eab2a357555f5bff5b55d46, 0x10625b20824d30, 0x20c48a0824c60, 0x80092159496199f3585610cd30, 0x1d281a6002104200d46, 0x135195c48a02413c, 0x290265c6d9297b2d99781d30, 0x1b00264203cc806d47,
0x21a0164201ea821781d4b, 0x54aaa00b21592a8eb2aa1d5555781d4b, 0x405684e9296a02d4c, 0x400953b5372a8b92c81d50fdd4d, 0x2555014177375537bbd4bcb9bdd556ab50fdd4c, 0x554012ab33aa38415568a14d4e, 0x13395c1b8a024d4c, 0x13395c48a024329,
0xca461a4e85d26, 0xa825550155a01acaa806d27, 0x132dc48a024329, 0x8b52ca8fb27b553c83cc4, 0x200254b2a3aaacca554f2f0aecd41, 0x135c48a024d41, 0x2555014100d555542d614d4c, 0x1b0026427c810806d4d,
0x15904aaa12685e10002d4e, 0x955424590f84326aea8581d4f, 0x12aa80ad5d3b530cb8eb66a0ac26e7aa14d50, 0x400d3b530cb8b92c81d50fdd50, 0x20807fb79baa95dc72cf8bab5f34d51, 0x410132aa2eacebb8ea19f7090fdd52, 0x10132aaefd52bb8e592c87e10fdd53, 0x1005577caaadc72cb43fd50fdd53,
0x100977caaadc72cb43fd50fdd54, 0x20c718a024d54, 0x2aa55502d601aea82aa181d55, 0xb4077d937a97470aaa02d56, 0x809d59931ea95dc72c96437f9fdd52, 0xe920c48a024d52, 0x20807b5597572c95cd5d591b8e55fdd53, 0x2695542476ab3320385b2a181d56,
0x920c48a024d51, 0x20c48a024267, 0xcbe4793ec1dbf91d50, 0x20c1a02499e, 0x107ac56ed50, 0x135c728064d52, 0x5fb3a5c9a086d54, 0x1075c58064c7b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x135c58064d52, 0x2a152a6175ab8bb2fd57, 0x20c58064d57, 0x12c96b603d58, 0xcbaf5ab4bc8faa71d59, 0xccbaf5ab4b9faa71d59, 0x1955075ab79faa4d59, 0x2095540992a7643aaaaa83202d5a,
0x15501de01aaaaa8581d5b, 0x9540d35a7643aaaaa8581d5c, 0x4130664085124d5d, 0x130664085124d5d, 0x13066405124d5d, 0x1326405124d5e, 0x37abea516e03d5f, 0x8003eeaa53571c2b2f14a635d60,
0x135433a0725a92d61, 0x4001f7552bb8e15978a531efd60, 0xa955403b90f84326aaaaa8581d62, 0x2555005fb70c8eeab2a0b8ab0fdd62, 0x412aa82fec601aaaaa806d63, 0x2555005fb7b79355555412ce6d64, 0x1326401a4d5e, 0x1559087554f4b8dbaa4d60,
0x12aa802a5dd5c2aaaaa8581d62, 0x42aa4a856d2f12761d65, 0x2001daaaaebf8fb3292ec24d66, 0x400d55551cb8b979faa4d60, 0x1d2bbece87b14e372d66, 0x12e401a4d5e, 0x400d95529ba8b979faa4d60, 0x400d9553ba8b979faa4d60,
0x192c01a4d60, 0xeb6c012a4a13, 0x2555005351b8540aaaaa8581d65, 0x2006eb82282d6a4d66, 0x36d09437aad6761d67, 0x4aaa00bbaeeae5dacaa8581d68, 0x27ea820b968424d69, 0x400dd704500aa4d66,
0x400dd1c500aa4d66, 0x1d1c500aa4d66, 0x1d1c012a4d66, 0x1532cc0676083d67, 0xa9e39e124d6a, 0x1d1c700e4d6a, 0x3b6d34bb6824d6b, 0x76da07b1a331d9,
0x76da07b1a41d9, 0x1530e4c0aae083d67, 0xedb4011a41d9, 0x560e943dbde15d6b, 0x775dd5c22acaa8581d68, 0xe8e05d1a4d6c, 0x1d1c011a41d9, 0x159599d50a8e495791c24d69,
0x1d1c04a8247af, 0x45d1c0892824cc6, 0x45d1c086824cc6, 0x95540b793a7aca806d6c, 0x1d1c068247af, 0x20a8148aa918744aaaa8581cc6, 0x3adddd00a77dd6d, 0x1d1c01a47f6,
0x1bb06a48077f7, 0xaa89555d160ca1d67, 0x2a04072381d69, 0xafc01214abd6e, 0x3a0656567554171ca7d6f, 0x555c399dd294638c0d70, 0xad8723baa98a063d71, 0x800000000000006540c84b37257ac0d72,
0xad963baa98a063d6f, 0x15b6fceedba946381d71, 0xafb7e7656dd46a11c763d72, 0x80000000000000000000ab65ca87dd471363d72, 0xad963da98a063d6f, 0xac94151a7d71, 0x1000000000500000000001540cc8b6d12a6d72, 0x800000000280000000000aa06645b689f2fd73,
0x15f6adaa46b8c37ea0bd74, 0x100000000050000000000056cb9559548a606a1d73, 0x100000000006aaa87fbaa9b99d1ea62d75, 0x100000000050000000000056cb9559548ca063d72, 0xad963ad98a063d72, 0x1555025d286a381d73, 0xad963f98a063d6f, 0x46a007b4fd72,
0x800340000000000061a4b6390a46bd75, 0x1000000000006f65ca94ad931c763d76, 0x6cb05fcc331c763d77, 0xace94a3587d78, 0x1d032a5286a381d79, 0x6cb05fcc51da3d7a, 0x6cb1fcc51da3d7b, 0x14941e1183d7c,
0x400000000000007aa42baa190852820bd7d, 0xbd83519c715e3d7e, 0x8000000000000079549faeabf941d92823d7f, 0x232fafc256a4637cd80, 0x10000000000000000aae33f5d53194715e3d7f, 0x10000000000000003dec65d531c715e3d7f, 0x2613b6fc5f9c6cd80, 0x100000000000080003dec7d531c715e3d81,
0x5655aa1f6a6404d82, 0x890096e8403d2d83, 0x6c2b1fcc503b0ed84, 0x1d243c2185d85, 0x21ea0007eaed86, 0x2ae149c9004d87, 0x6cb1fcc5035ed88, 0xd963f98a063d81,
0x17b15e54d3fab03b687a, 0xe81952955ea04d89, 0x98000000000000000004d8a, 0x200000000000dec579526d66063d8b, 0x5ec579534f8e06387a, 0x87655a68e282d8b, 0x1955ddd9936daa86183d8c, 0x5ec57974f8e06387a,
0x5ec57f4f8e06387a, 0x1277c1006d8d, 0x216854d001d8e, 0x209416a181d8f, 0xa8654a5d28e381d90, 0xa8654a5d28e04d90, 0x6543baaaaa52aa86063d90, 0x5ece55b4f8e063d91,
0x2f672eafc71da3d76, 0x5ece5f4f8e063d7e, 0x290bfaa854318de3d80, 0x150a574b3a2accac82aa3d89, 0x10a425280ee3d91, 0x5eca31a97d4315e3d7f, 0x5eca31a7d4315e3d7f, 0x94b58081d80,
0x154a4036381d92, 0x5ecbf4f8e06387a, 0xbd963f8e06387a, 0x800000aae3908ff6d1da3d76, 0x6c663509fc71da3d76, 0x54e5cba295425a3d7e, 0x2b6e0a842550d3edd5d7f, 0x1b7b3a84ff6d1da3d7f,
0x555cb09ff56381d93, 0x6ca3509fc71da3d76, 0xa9cbf8d40405a3d7f, 0x55dc15015a7da3d94, 0x400000000000000001674a0e81d95, 0x36151a8ffab1da3d7f, 0x800000aa07c7b6af525d94, 0xbb8fc0a105a0bd96,
0x94af1d8e1905d97, 0x765403badd98, 0x40000015577057c7576fa5a3d96, 0x6c2a351fc71da3d7f, 0x800000aa94f8f6d1d25d96, 0x6ca351fc71da3d76, 0xa5a1e7b6d7b, 0xd946a0bf8e063d7f,
0x2000000000000000056d423579d4315e3d99, 0x2b6e0ac9e7f4287d9a, 0x6d3e050ff83d9b, 0xd9c1509aa53d9c, 0xddcf82a128170d9d, 0x36e0ad967c715e13d9e, 0x7f5ea6e0aaac94ecaa0ec9ddd9f, 0x15b70554dc19590a9d96cb613d9f,
0x15b7055dc67590a9d96de13d9f, 0xd9c150e8293d9c, 0xd946a3f8e063d76, 0x4000000000000001ecead50ec813d99, 0xbd80e1905d9a, 0x3f60ae9327b2a85d9c, 0x12526d9e, 0x3653ba67c7095e3d99,
0x3653be7c7095e3d9f, 0x6ca71fc7095e3da0, 0x6ca705fc715e3d7f, 0x6ca71fc715e3d7f, 0x200000000000000000b2b2534d3da1, 0xbcef3a86381da2, 0x56ca171fd572381da3, 0xa65402cfda4,
0x776417587da5, 0x15bbb382ef2a55529542cbda6, 0x56ca171de55da381da6, 0x2000d000000000012a06525b59a7c6bda7, 0x6ca71feda063d74, 0x56ec194974e581da6, 0xd94e3f8e063d76, 0xa852e9549287d7f,
0x3ff25075f69281da1, 0xaab966f7f54dfa492bda3, 0xad9ca0bbca86381da3, 0xad9ca3bca86381da6, 0x400000000000000000003ad97297fd5fa522b2db, 0x1000000000002aaa06525b6a7d25d93, 0x15390668681da3, 0xad9ca3fa863812db,
0x17f0692807da6, 0xfbf554aaa1592ab4c7b6da8, 0xd960bf8e063d8c, 0x4d90cb52682e10d90, 0xb4ae737d997b52bb9270da8, 0x400012aeda9, 0x10000010000000000000005aab42ae953cbdaec85c2aedaa, 0xa800b2aa775d5754a82baa502dab,
0x1550eaacabe7d4315e3daa, 0x800ca4c050a482dab, 0xccaa94db0dac, 0x10977273ed559552870dad, 0xcaa964b6914504dae, 0xbcbf82192c95665ad59354a7f, 0xab963f8e063a7f, 0x36a5d551a557d4315e32d9d,
0xd963f8e0632db, 0x654ab2abb69094504d81, 0x2264262bcd0801d9d, 0x4dd5ff557435753f7b49d87daa, 0x1db3cebd577d61282daa, 0x200000000000000f6cf3b6735df0aec9d87d81, 0x3b679d0d77d61282d81, 0xcb8f55743559593edd87daa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x2000000000005804aaa9c9e756646ab21b53d84bdad, 0x2000000000000000061f40daf, 0x16aab65425a81546db0, 0x2000000000005804aaa9c9e75642eaab2b53d920bdb1, 0x200000000000000e54e4f3ba7559591aec9d920bdaa, 0xcaab9cab2a1021485db2, 0x2aef4aeaa8454855aa0bdb3, 0x32b679dd3a85095e3daa,
0xd9bd40ee2c83db4, 0x3b679dd3a85095e3db5, 0x76cf3a1a85095e3d81, 0x365bdb39a83308ccf23db6, 0x200000000000003dc30a5a0874ddd60bdb7, 0x1b2deda542875cde3db6, 0x20000000000000000684db8, 0x80000000000000fb2d84333eed509d98e0bdb9,
0x4378cdb0c75bdba, 0x1b2dedb428765e0bda0, 0x17dedb428765e0bda0, 0x16b6565db6, 0xe9676edfe5d57d9b5d7bbdb9, 0x42b76b32b377eba484a77aedba, 0x4b77b2a6f763df584b6b21edba, 0x52d751521427dbb,
0x49dbb1efac3b2b7eda0, 0x93a51efac3b2b7eda0, 0x64715b20c9ec2a0bdb9, 0x4f795dd6c801dba, 0x251efac3b2b7edbb, 0x257fac3b2b7edbc, 0x131861686dbd, 0xf8dd2e9b994bd6a3dbe,
0x232fae81dd285a2bdbf, 0x41793a55e6576746e552ebdc0, 0x25001d251dc1, 0x2704fea5cd1dc2, 0x4ae6b6565dc0, 0x941b656191dc3, 0x4630a282dc4, 0x2968a1b65ca191dbe,
0x29dfffb0ace96de3dc3, 0x1fff37432e6bedc5, 0x3ef26e865c771dc6, 0x85fa503dc7, 0x1681fa283dc8, 0x7ffcdd0ca80dc3, 0x7de4dd0c831dc6, 0x1d28266dc9,
0xdf97c2d1dca, 0x40000000000000007ebc3f3bdcb, 0xf814ddc5b1dcc, 0x57bedb6aa54332aa0bdcd, 0xeb805d287dce, 0x2e600f6752a6bdcf, 0xfff8fb32a72e93dbdcd, 0xffbcb6f674e5e51dcd,
0x1ff791f674e5e51dcd, 0x26f7935b2e1ddcdd0, 0x405cbe3b647bdd1, 0x7de4d6c831dc6, 0x10000000000000005d08eaff2fdebdcd, 0x84b3d06dd0, 0x1049830cb523dd1, 0x23742fd315c7dd2,
0x7426b65cd1dcd, 0x964d6c831dc6, 0x855e8e412195dd3, 0xe8cb6c831dd4, 0x942b654f1dd5, 0x12856c831dc6, 0x15e802d251dd5, 0x5e5b65c3b1dd6,
0x5e5b65cd1dd6, 0xbcb6c831dd6, 0x7c5b654f1dc3, 0x7c5e8641bedc5, 0xf8bd0c831dc5, 0x2000000000000000000000e08ff2efd315d409cdcc, 0xf8b6c831dc3, 0x1096c831dc3,
0x20392f801dc5, 0x367fb6545bdc6, 0x8d6c831dc6, 0x1f6c831dbe, 0xf82b9fc1523dcc, 0x16c831dbb, 0x114ea0424a51dcd, 0x3e136fa4c570afdebdd6,
0x2136fa4c570afdebdd6, 0x74709b7ec27aeaddebdd7, 0x43e026554baa4fdd8, 0x2136fa4c53afdebdd6, 0x109828a71ddcdd7, 0x84cb498a75fb1dd6, 0x4660a282dd8, 0x1d01e4a83dd9,
0x1680b15a2bdda, 0x472542915a2bddb, 0x1f36cb0852ba59d1ddc, 0x26fd498afee91ddb, 0x3a14dbeb15cd1ddc, 0x436387427e9315cd1ddd, 0x2026df498ae54cabdde, 0x1d0e6df498ae54ebddf,
0x800000000009f02a7729498afee5de0, 0x11b81292cdde1, 0x27a4190801de2, 0x114350a0a96dde3, 0x21f25554b21498afee5de4, 0x4cb498abfb1dd6, 0x55cbe9315ca5dd1, 0x54485545498ae6cdddb,
0x406a69f498ae5f6de0, 0x406ff498abfb1de0, 0x20000000000048d57e9315ca91de4, 0x42678747e9315cd1ddd, 0x406dd57e9315ca91de5, 0x2ff498abfb1de0, 0x4d498abfb1dd6, 0x4d473bb8b315cd1dd2,
0x8501df9f4d1de0, 0x3ea1ca7427f315cd1de4, 0x1d254e0e63d777fb56de5, 0x17937652a1df6de6, 0x41c9498ae5fb1dd2, 0x200000000005e92baf91a4ecaf6a4fde4, 0x41c9498abfb1dd2, 0x8000000000079b55a797642efbb1de4,
0x100000000002f44aefc8d3abb5d6fde5, 0x49498aa7fb1de6, 0x13c72527e75fdafde7, 0x278e4a4fcebfb1de7, 0x84de038aeff1de8, 0x8149498abfb1de6, 0x49498abfb1dd2, 0x941ffb412aa83de6,
0x1b297fda5d2aa83de7, 0x152b5a56ac83de8, 0xbcbef2d2e95541bb1de9, 0x8e4b29420dbb1dea, 0xa5cd2a85deb, 0x1308006b24eabdec, 0x2354b2e95541bb1dea, 0x11d6a96801ded,
0x11860f316465dee, 0x4c6581cfcf23f6def, 0x1296ea9d0a4fcf23f6def, 0x21498abfb1def, 0x4fd218b6f2ca7b, 0x1498abfb1a7b, 0x192d740d555952cddea, 0x8bea9fd3e8ab6ea51def,
0xdaf82b23d0b5ef72656df0, 0x6e5d4d1eccc95efaaa561bb, 0x126d65e598b61fb11bb, 0xaaadadca9f8001df0, 0xec99e74350a282df1, 0x15559351a855555564c139bdec5df1, 0x806acaa554201ea5590df2, 0x6d65e598b61fb11bb,
0xda8e598b61fb11bb, 0x17caa9c398b61fb1def, 0x20000265a282df3, 0x20f72a92721a97b2d2db82df4, 0xcaa9c398b61fb1def, 0xa8e598b61fb11bb, 0x11ab31565dea, 0x237252a076752a6bdef,
0x4e3ea55d4a3599d55995952cabdef, 0x2790d52aaf82b2550acabdf4, 0x5b6598abfb1def, 0x412aa849633779f686aaaaa1913a56df4, 0x20360005cac8069cd, 0x825550051adaed2eaaaa15557d9d5d377bb6df5, 0x15b6854174aaa15d2cabdf6, 0x42aa8029ec55d95355550cabeceaadbbdddebdf5,
0x472cc5fdfb1df5, 0x647d1ba5999d952ebdf6, 0x209554017d7c50aabea875d67642635936df7, 0x8e598abfb11bb, 0x98abfb1def, 0x42695384c57f74ebdde, 0x218aa9000df5, 0x152875719d656766dcaa51c04,
0x8774cb315ca91c04, 0xd84b315615dde, 0xa4cb315ca91ddf, 0x941ace825d2a85df7, 0x27aaaaca829315cd1ddd, 0x119eaaab2b276e8ddde40df8, 0x3614801c2908004df9, 0x3200a6eaa7eae1f55d537b2bac59b3d4dfa,
0x10a43c24290800456f, 0x46700537b19a85c39004df9, 0x64908029bd8dc24c83740524, 0x14cc800dcdda6b0e55329074056f, 0x2792425a82454dfb, 0x541dd500530af9aea932b219483a94524, 0x41dd500530af9aea932aaa19483a94524, 0x9f2a1401d640688,
0x8996e843d002dfc, 0x20a541269eaaf9aea932aaa19483a94524, 0x9e19537352cf52ef2f156f, 0xa85cb315ca9156f, 0x2aa7a8d53546abdc0, 0x1519e957550acc57f74ebdc0, 0x869df7b3ea8779d287df6, 0x920552a4dd54c6e170e5b234a2df7,
0xa9cb315ca91524, 0x22acaefdcece9555a12b56f, 0xacb315ca9156f, 0x5ad50d052b2ad5086aab2353d2644dbf, 0x1053fe552a9577d0bba46f8f5d5740dc0, 0x1099c9db53746eb3e15679, 0xce800f92ddbf, 0xacb315691dc0,
0x268677425ea56471ddd, 0x8e439cf315691ddd, 0xac39cf315691ddd, 0x259277449ea565dde, 0xfa9e1698246631ddf, 0x1009cf315691dde, 0x15095a15ddf, 0x20105315691df6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x12d8129287df7, 0x32a01f52bd55dfa, 0x42d24f4edbf1dfd, 0x2105315691dfa, 0x105315691dfd, 0x6d5e1172b2feaee5bf1dfe, 0x3ef0398abbf1dfe, 0x7de07315691dfe,
0x105af001dff, 0x2133854aad719bde4615e00, 0x4d0398abdd18c6, 0x920b85f7d06e01, 0x9a073156918c6, 0x20aef001dfe, 0x207315691dee, 0x228a6ecb64aa51e02,
0x4f68208a92dce03, 0x640598ae54eb8c6, 0x4762fffbe565de57523e04, 0x2289315ca918c6, 0x2289315691e02, 0x20d315691e03, 0x8b315691dd0, 0xa7c49ea54e5e05,
0xe800ea5cd1e06, 0x2005315691e04, 0x1315691e05, 0x955e6e06, 0x4000000b55d5941f42bcce07, 0x8000000ddd42bf0653b2aee9509cce07, 0x8679ebd48611e08, 0x2af492d5ea43991e09,
0x250069287e0a, 0x42be390a5a912aa11e0b, 0x43492d5ea43991e09, 0x869f7ef8c61ccdce0c, 0x14e805d06e0d, 0x52182efea43991e0c, 0x15820295452ebe0e, 0x4582efea43991e0c,
0x5729055ea437b1e0f, 0x820eec87e10, 0x458efdfd48611e0c, 0x802fdfd48611e0c, 0x40000040000000000000002c05a3c96e0f, 0x80fdfd48611e08, 0x295702f64ad55991e09, 0x2000000000000014550d844c9d949576e0c,
0x100000000000000a24b6ec9dce8aaa11e09, 0xa64c0db904aa11e11, 0x2d51ad3dc8557b1e11, 0x2b3b1addf1437b1e12, 0x2db1addf1437b1e12, 0x471addf1437b1e11, 0x229c024c83e12, 0x100dbbe28611e09,
0x10d404c819555e11, 0x20173b3b2d9991e11, 0x100000000000000a28d7ec9d94957b1e0c, 0x174803be28611e0c, 0x17803be28611e0c, 0xebbadd8ef5f9c353b1dd6, 0x1265c156e13, 0x1d596efd1255bb1e14,
0x7576f9d1ec9d8a5553f1e15, 0x101fbe28611dd6, 0x2017e28611dd6, 0x1956a65424afb8bfe1e08, 0x2dff15da11e0c, 0x1ff1437b1e11, 0x803ff1433f1e14, 0x2b2ebf708641e8615955e15,
0xac82bb5d9057c55d57d55e16, 0xe8012f1e17, 0x15905276ba73f8abaa3591e15, 0x1007fe284611e15, 0x1000000000000001d002c6abe16, 0x4ab209400e44e18, 0x170096b5c292000e19, 0x114007597e1a,
0x104016a0be1b, 0x1007fe28611e0c, 0x3fe28611e11, 0x1d009bd6282e14, 0x3ba5365a095459d1e15, 0x74a04df1435591e1c, 0x24cb820e1d, 0xb804df155e11e1c,
0x2000000000001842f245597e1e, 0xb80df155e11e1c, 0xba8e586b154f18d5, 0x8b1544ce1f, 0xa96da32e9554197e20, 0x4596ff155e11e21, 0x80aff155e11e21, 0x1003f155e118d5,
0x5cfe035bddda1e1c, 0x2007e28611e1c, 0x19f714b1cace95752a1e21, 0x2509f15da11e22, 0x860df15da11e23, 0x32aae718f29d9575a11e24, 0x20df15da1198e, 0x100000000000000f228c7edd956d6a1e22,
0x406c11ef8abd7e23, 0x409be28611e22, 0x41be2861198e, 0x32609c6e936b597e22, 0x3af05ae1df154f1e24, 0x100000000000001ea125add55d1d61e25, 0x100000000000000f2a106f0ec9d945555d1e26, 0x7478be09597e27,
0x109f155e118d5, 0x1f155e118d5, 0x5610617643f3721e24, 0x1918453cf655d3bd576e26, 0x764a599991e28, 0x207ff9e5611e24, 0x8000008000000000000001723082f8f9d75b6e28, 0x3a0aff58abd55e29,
0xcacac3d3def8a39995e2a, 0x4389f166c211e28, 0x923f947d1b82e2a, 0x3b2e52cfe0a55d91e2b, 0x40ff166c211e26, 0x40ff165611dc2, 0x3251a2cace95752a11e21, 0x1f165611dc2,
0x81be2861198e, 0x9291a7b15521e1c, 0x105087bfe1e21, 0x3e286118d5, 0x478f29da5dd52198e, 0x2036ecee755dd4aa11a82, 0xdec95de130dc2, 0xbdc32fe24,
0x7ce034a852a6be26, 0x80ac358a5f0ebddc, 0x808d58a5f0ebddc, 0x80d58a5f0ebddc, 0x20e9507dee, 0x49dd503a1e21, 0x1bf0c2d1e28, 0x401ecee43a7f2a130e2b,
0x2035628611a82, 0x400e28611ddc, 0x400000000000000039dfa7a56e2b, 0x75a955094caa4daab326aaac806e2c, 0x1d6a55401d909f26aaac806e2d, 0x44a802ee94e5d4355555145d9f7751524, 0x16a5540d71e8250d55554a190554a04, 0xeb52aa06c874139b0d5564a10a954e2c,
0x5ad50353a09cd86aaaaa50c9aa5590a04, 0x168a5f0eb524, 0x1d298fa7bb08b61d2aba04, 0x8b3fddfaeeba04, 0x100e597e2c, 0x40eeed2cf597e2e, 0xc81a812ec842550cde2f, 0x27f2fa9deba04,
0x13ca80a955382e2e, 0x27f2fbdeba04, 0x76fec91bde2f, 0x8a5f0eba04, 0x5a3ac0caba92ebe30, 0x20136773aae79509babe31, 0x8421804eca1559553dbe32, 0x11430eba04,
0x2ee0faca0a552cde31, 0x100e28611e31, 0x20e28611dd7, 0x228611dc2, 0x4341f407bad9dbe32, 0x941e9631455b1904, 0x9dbaa377432b21debe32, 0x1383772f742aaa0ddebe33,
0x36f019b1467b1e34, 0x41bb963149b1904, 0x41e963149b1904, 0x527181212bdd2, 0x4e0d64bfb2a812be33, 0x2f2564b19fcb91e35, 0x17848e7f7840d468ab, 0x5e4ac963164391e35,
0x41ac963164b1e33, 0x41bb8cb164391dd4, 0x3361bbb8d14b91e35, 0x11ddafa1f4aab293b91e36, 0x74a786ea375791e37, 0x364e963164b1e36, 0x41e963164b1dd4, 0x83d2c62831dd4,
0x12a8061485e33, 0x29b0df47db16d60e36, 0x8ae7805cebe38, 0x361bbb8d14b91e35, 0x361be8d14b91e03, 0x364e8d14b91dd0, 0xce80fbb1dd4, 0x3a0c555b1addebe03,
0x6c9d1a2831904, 0x23e81d55aa631dd0, 0x1d1a2831dd4, 0x1d000a31e03, 0x5f431a2831e1e, 0x1097d2022a80be35, 0x153400e15be36, 0x5a002aa940754e38,
0x12858000250e39, 0x1000000000000161aa72f2d9952bfca4aabe33954ddb, 0x8000000000000b05857d3611cef6554139b1e3a, 0x8000000000000b05857d361cef6554139b1e35, 0x108c31a2831e35, 0x8c31a2831e1e, 0x1dd03280ea70e3a, 0x74e694e928aa6330e3b,
0x46eaa14cb4bde6a10e3c, 0x84de5f57265a5eb535f30e3d, 0x336f214c2b18abd7e3e, 0x11a811a318330e3d, 0xa811a318330e3d, 0x10000000000000007b0603b70e3f, 0x32a7800aca8006e40, 0xa811a28330e3d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x100000000004ee945b0e082aa70e41, 0x13a8507628330e42, 0xdda98332c628330e43, 0x158507628330e42, 0x3fb6683b164b30e44, 0x98507628330d9f, 0x6cb07628330d99, 0x8507628330d99,
0x4aa125ca7496d6a6330d9f, 0x851a28330d99, 0x10851a2831d9f, 0xa4c28d145f1e35, 0xac284d145f1e3b, 0xac28d145f1e35, 0x4a50b4c0bf251e3b, 0x428d145f1e3d,
0x851a2831d99, 0x2000000000000058d4a04955de3d9f, 0x2f26c23e955de3e1e, 0x8f74949e282e3e, 0x118f1a2831e42, 0x2d01032a8a631e43, 0x8ae02a755424cbe44, 0x12414a8917c51dab,
0x400000400000000001414a8917c51e45, 0x22468be67771e45, 0xb56737d3da95dc559f0da8, 0x448d154f1da8, 0x10c81f73b2e7ebdab, 0x8d154f1da8, 0x438dd4831e43, 0x871a2831e30,
0x11a2831e42, 0xba9271942b15cd1e43, 0x1064e1716282e45, 0xba83224ab15cd1e46, 0x178d74c610a5d6a3e47, 0x87cc64a810965cea0be47, 0x17506449562831e46, 0x175484a51562831e48,
0xbaca331bbc12a62e49, 0x171c8e55569767554213dbdcf, 0x1750643562831dcf, 0x2753dddbd482a530e43, 0x1758ca615a2831e46, 0x2000000000000015cd29dcb845b2a8a631e49, 0x2286615a2831e43, 0x10641d906282e46,
0x17a9b8f022831e4a, 0x17bb8f022831e47, 0x42aa878700d555540b3a2e4a, 0x574a151d4b25174730e4b, 0x15f1ce96568b2b2f30524, 0x32b6a15b7eebe4c, 0x52aa1296d82021000e4d, 0x3e357286abb2b21174a2e4d,
0x115c781147d1e4e, 0x22b8f022831e43, 0x6c1485555dc93b50a8c66a0e47, 0x20000000000000145748404ee754a75be44, 0x115c1e1145f1e47, 0x115c0f145f1dd6, 0x6ecf27d8da2831daa, 0x22b81e2831daa,
0x2e00a494c908004dd6, 0x3e00ba04000f450e43, 0x3a96c849764a6484995002e44, 0xea552aa13b3ad32424aaaaa806e47, 0x2155425ef3146aaaaa806e4d, 0x114f07147d1e4e, 0x175485e122831e4f, 0xba87ec91562831e48,
0x10bb8c7b628a0e50, 0x4500a2831e48, 0x3ed4aa801d92c24aaaa92104e50, 0x2e002c94b092000e51, 0xb5dedcf0c94555ff791254, 0x4e05ec80795002e3d, 0x55432f6116d14ed1254, 0x15b5799908f3b210c52ebe52,
0xa94a00a4a0fbebe53, 0x54b3321172514ed1e52, 0xaa8642116d14ed1db1, 0x2aaad50ae847bae1485e52, 0x5555aabaad7ddbfb2a85e54, 0x8764d9514ef64a96ebe55, 0xaaacec95742fbb66e14825e56, 0x5553321176314ed1e55,
0x5527e116d14ed1e57, 0x100000000000000eaa243dd90da57a50e58, 0x2000000000000001cf774dc85766330e59, 0x555332116d14af1e5a, 0xaa4fc22da2831e57, 0xaa4fc2da2831e57, 0x259781000e5b, 0x964056d154f1e5c,
0x1555d157423d4d9554231afe5d, 0x5557455d3f422831e5e, 0x1549825a2831e57, 0x26ebb254a89f17c0be5c, 0x1084ba10f629c2e5d, 0x1375d99ddd50717c51e5c, 0x4dc333ba2da2831e5c, 0x9b866741da2831e5c,
0x149825a2831e5c, 0xa5ad5551824662e5f, 0x2992dbc7b6a03aa530e60, 0x5eba040f4a00e61, 0x4cf33a0ffe2831cc9, 0x26f2e843d98c2ad0cebe11, 0x179825a2831e5d, 0xa64a0355416abe60,
0x2aa7bf3a107d1554b1e62, 0x2ab26af3205cf0a55d4e51e63, 0xa98e67421da2831e62, 0x1531c9421da2831e64, 0x9825a2831e5d, 0x2a01aa57b599928f14af1e64, 0xa4250d08642e08dd002e65, 0x11d8c1da2831e66,
0x9bbd806d17c51e67, 0x13d8c1da2831e67, 0xa95ce0ed14af1e64, 0xd8c1da2831e64, 0x8c1da2831db5, 0x2abf37216d14af1e58, 0x55554f56e75647d4be43aa0be64, 0x1680092aaa7ab7276ad7d594d95553262e64,
0x3212c8a3d4d965aa0be67, 0x2aaa3b93b0f2d14ed1e64, 0x1518e155530bb4ee42a992ebe68, 0xe825a2831e5c, 0x825a2831db5, 0x7d42697e2831e5d, 0x2a11e87cebe2831e69, 0xcbabdbdebf14af1e69,
0x2a0fead052ef6de6a, 0x2eaf6a03f14af1e69, 0x36f6a03f14af1e69, 0x26f607f14ed1e57, 0x6ded407e28318a2, 0x5556c2d09f38318d5, 0xbacc814228318d5, 0xdb9c80a28318d5,
0x1507a8c21485e15, 0xdbd80a28317c9, 0x96ec6bc2508318a2, 0xddb80a508318a2, 0xadda5ecaaef978d5, 0xddb80a28318a2, 0x765557ab056282e57, 0x10000000000000000000000001ceb61bd955de3810,
0x1b080a28317c9, 0x1064e738a282811, 0x846d0e28318a2, 0x24ac5801e57, 0x1080a28318a2, 0xeb87122831e45, 0x327e1d29de50555aa62e5c, 0xaab65421ca81546e5d,
0xb5e4f122831e69, 0x16b87122831e66, 0xb87122831e45, 0x8d122831e5c, 0xabfadcb92a31eaad52ebe69, 0x150022831e69, 0x400000000000034ec3a4eafad9743eb4ebe32, 0x1d0bbe92ad29d955de631762,
0xe920355473ab80e, 0x100000100000077799a9004e32, 0x139a122831e6b, 0x646a02555aa631e6c, 0x2700a2831762, 0x4f07147d18b0, 0x9e0e2831e6c, 0x80514a1f1870,
0x7409145f17c9, 0x805145f17c9, 0x800000000000000027992b5a3ce780f, 0x100a28317c9, 0x12aaa803b3aaa999d1870, 0xb9cfa420260c5c92, 0x1002542af6aabaa9572d4ed21b7597de9, 0x5fee4070947d1870,
0xb8640f094a3d1e6d, 0xba64070947d1870, 0x84ab2009741997e6d, 0x112012b2a95286aaaabbe3d410e6e, 0xa64070947d1870, 0x6407094a3d1e6d, 0x740a9fe09597e6f, 0x3208384b6dd1e70,
0x2b3ef252ebebc29ff559d1e71, 0x1fd755275f5e19d55bf937d1e71, 0x2170061183e72, 0x3be48384b3e1d1e71, 0x641070947d1d81, 0x64070947d1870, 0x2ae72fc0642ef94bd81, 0x64087147d1d81,
0x321ab147d1e6d, 0xaa8666422da2831db1, 0xbe407147d1e70, 0x7dc607dce87e72, 0x10e64a03147d1e73, 0x12e4a03147d1524, 0xe9ccdc9bfdadf3831e4b, 0x1d35c9bfdba1f3831e4b,
0x6407147d1524, 0xf85494b149b1870, 0x1750406d147d1e4b, 0x15021eaf801e55, 0x175040f147d1870, 0x2a94c97e1259d1e58, 0x1b040f147d1870, 0x4dd64a50e542d149571daa,
0x400000000000f00d537571a94ba174aabe5954df2, 0xb8252d42d14735711bb, 0x1d0ba1c206daa, 0x4eda9d50217785df2, 0x2a004caa54baf9d5d950d0ee5a, 0x26ead2acaaca1d149751dde, 0xb8252d42d1473b11bb, 0xa82d506d1473b1dde]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0xb8253c2d1473b1e5a, 0x820ceca9e282e5e, 0xc82937555023149b1e64, 0x742e8022e68, 0xbe940c2d147d1e6d, 0x8012b2aa6352ecebaa9467601e6e, 0xb822d542d147d1e6e, 0xb823d42d147d11bb,
0x17040c2d147d11bb, 0x4e01bca4acebdbe, 0x1040c2d1473b1dde, 0x9c030864acebdf8, 0x1954aa655527864acebe0c, 0x1040c2d147d11bb, 0x924c95611475918b0, 0x922ac95611543d18b0,
0x20000000000000026d743dfa4615dbe, 0x100000000000000f2d55dae852b766eeacebdbe, 0x820369fc7d1dde, 0x10406d147d11bb, 0x3a91bfe095978b0, 0x1040f147d1870, 0x10a470c7164b1dbe, 0x470c7147d1dbe,
0x4709147d1d81, 0x108bd0ba01dbe, 0xe807eb147d1dc3, 0x7c5d72e565668b6ae3591dc0, 0x2000d5201aee802dde, 0x6c0f147d11bc, 0xc838fbb6e55486000dc0, 0x11411c0f147591e0c,
0x40052a282e11, 0x1504244aaeb9ca07b485e4b, 0x5dda9d50217785e59, 0x106240f147591e0c, 0xa8212355ddfd54a10985b485e5a, 0x40f147d30e0c, 0x40f147d1524, 0xbb4389154f1d81,
0xbb40f154f1dd7, 0x80000000000f906cefe28752ffa5de4, 0xb4487154f1de4, 0xb40f154f1dd7, 0x2aa7f3293f5a2831db1, 0x1904907154f1db1, 0x8000000000039acbf02baaaf6eb72aa51de4, 0x1040f154f1de4,
0x157281bb2eead931afe0c, 0x40f154f1e0c, 0xaaaa40ab141cde5a, 0xaaa406d141cda04, 0x9db40ab141cde62, 0xaaa40f141cda04, 0xaa40f141cde5a, 0x80000000000f596850646282e62,
0xab40ab141cde63, 0x415fc8f141cde64, 0x3a03080f41e66, 0x5544a94d58692cde6d, 0xcab40f141cde6d, 0xab40f141cde64, 0xb40f141cde5a, 0x200000000003f54aa1429d96dc3251e6e,
0x1593581562831e70, 0x195681562831e70, 0x155681562831dcf, 0x15681562831dcf, 0x55552a5759875365992dfbbbe71, 0xaaaa9554ae395007e73, 0x41acab42a062c2f1be74, 0x55554ceab58f5365992abfbbbe71,
0x155568712283156f, 0xaaaa99d52baaaaa04ed3a552bbbe74, 0x1555681e2831e70, 0x2ea6703deaa3fbbbe71, 0x360afd6429d955642d1e74, 0xb820a4949457bbe75, 0x15681e2831dcf, 0x200000000003d675564292315c7e76,
0x1d681e2831cc9, 0x11ea80714ed1e48, 0x1681e2831e5a, 0x400000000007aacaacc850677775dcaa650e6e, 0xaaca40f141cde6e, 0x1559481e2831e76, 0x2502fd8e0416a806e76, 0x66521deb141cddb1,
0xcca40ab141cddb1, 0xcca40f141cddb1, 0x199481e28318b9, 0x1500da2822ddd, 0x32081e2831e45, 0x2481e2831cc9, 0xca40f141cda04, 0x19481e2831a04,
0x1583462831de4, 0x85eab2f3abe6e, 0x1581e2831de4, 0x81e2831cc9, 0x199007141cddb1, 0x32aa01462831de4, 0x32aa00e2831e0e, 0x33200e2831e77,
0x3200e2831e78, 0x195002b141cdddb, 0xca80918ae6cde63, 0xca8058ae6cde79, 0x19500b141cdddb, 0x1900f141cd8da, 0x22d7f228f7ebb0, 0x564383958ae6bee7a,
0x1555018e315cd156f, 0x1530bf81edf23fbbbe7b, 0x1555012315cd156f, 0x155500b15cd1c04, 0x2aaa02462831de4, 0x2aaa0162831de4, 0x4a5dd287df6, 0x40559086b21021000e70,
0xe84a1d0017bbe7a, 0x153381ed5eebaf736f2d75d57e867432530e7b, 0x32a0162831e7b, 0x1900f147d1254, 0x3201e2831ddc, 0x154a54ff052acecde45, 0x2a194bac6032acecde45, 0x5d54fe4493ba5992aceebe45,
0xaa8058ae0ecde58, 0x15500b15c1d1c04, 0x15500b147d1e45, 0x2aa196e849513a4de77, 0xaa80918ae6cde58, 0x8000003c95aed0922831dfa, 0x10000001790fdcdf34cb41be33d, 0x8f4aabc1014aa0e09,
0x65542aa905c3550b43594e09, 0x5212aa43ca00e31, 0x155012315cd133d, 0x1000000000003b01f014b8256f, 0x100b1541f1c04, 0x2aa016283133d, 0x80000000000000d577002da2bda8, 0x100f147d1254,
0x203462831870, 0x201e283156f, 0x4dc32249dd2a85dcf, 0x32016283133d, 0x2301c62831dcf, 0x1500a3147d1def, 0x10123147d1254, 0x2a01462831524,
0x202462831254, 0x20162831524, 0x119803d287870, 0x200e28318c6, 0x22831c04, 0x10000000000301b28f4a0d82cc9, 0x40000000001aa07aae1d2e945d7dc1, 0x1000000000035550f0e774b6b597dc3,
0x11526dcf, 0x100000000003955d7121974b6b5978ab, 0x42c27d5ea477de0, 0x574c68d14778ab, 0x100000000000000001f0e6465def, 0xcaae809471646df8, 0x2767d07ca3bde46dfa, 0xae980914778d9,
0x20208e28c1d8b, 0xaac859f64628c1dfd, 0x3ab2065f5bdfc3e00, 0xaaaac8186b7b8a0dfd, 0x57654503b67c3e02, 0xae9a891a282d8b, 0x100000000000000faa50eec32eec85e0dfd, 0x100000000003d528650e775666dde0dfd,
0xae98d1a282dfd, 0x32abae2ca3dafc3df8, 0x32a1737c175955c5b3e00, 0x65575c58bb58a0df8, 0x74290f595547b0be00, 0x15d3500a282886, 0x15d3012282d8b, 0xca9ce18d1477dc3,
0x14940a94639b2df8, 0xa877181fa53dfd, 0x6ef4129a93e02, 0x1bb79ba6ce70bdc793e02, 0x1b5aeba6ce70bdc77e05, 0x1b38cdd3671defe377e23, 0x21353ece3bdc77e23, 0x200000000246005b0d502150e34,
0x4000000002c0cf3fc98ccbe157b56a9bdabde35, 0xbaa8c66e9b297cbaaeb537b2e35, 0xd81aa8495970e39, 0x2a0b654dec84195970e3b, 0x984186aa852157e45, 0x21353ec6bdc77e23, 0x400000000000007b860c9ac10e98e612db7, 0x426a7d8d147788e,
0x84d448d1477db7, 0x4fcdcdb0fb2b2aeb59b2e35, 0x84c1d8d1477a6e, 0xe84c68d1477904, 0x150c94ef176564e56a3d89, 0x84c68d14778ab, 0x11bab84355335f64af7aa13904, 0x84d743071477d89,
0xe84d42f0714778a2, 0xe84d4f0714778a2, 0x4202370eeedc77db7, 0x426a783bdc778a2, 0xbc96c822d89, 0xabccbd93db7, 0x109830714778a2, 0x157b7356c5bde46dbc,
0x8000000000000000797e6465de0, 0x10980914778ab, 0x213060e2828a2, 0x17286a992801a74, 0x1729cfa36e46fa5cdbc, 0x213012282dbc, 0x2000000000072a53121f4b6b597dc1, 0x6d267d8d47141772db]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x200000000000002e42a06c1aec895b2dd3, 0x542e7d9c714772db, 0xaa8d181fa53de6, 0x1b498aeb64f997dc3e612de7, 0x55267ab9473142196dfa, 0x157f53f350dda85fd5e47e5d537373dfd, 0x2a172aed4487dc177dfd, 0x4c39b80997e34,
0x2a173ec687dc177de7, 0x2a173ec6bdc177de7, 0x542e7d8d14357dd3, 0x542e7d8d14772db, 0x42e7d8d147788e, 0x1085b38e28a0cc9, 0x74e7d940d55aa10bdd3, 0x80000000000000182a5de03253de7,
0xa85cfb1a2822dfa, 0x40000000002d42e7d95afbb2affaa13de6, 0x1d389280ea70dfd, 0x19559596baee8aaba04e23, 0xd816aa45591d20004fa, 0x2a1791ec6bdc7be34, 0xa40cf056ee5ee505e35, 0xd810d559550aebaee92ba2850e23,
0x42503b528546085142aee39, 0x4250d5508575d77549d142aee4e, 0x2a173ec6bdc7bde6, 0x542e7d8d7b82de6, 0x13c9528caa000e23, 0x20536dd542553145dd142aee34, 0x55425064d67d6c8a10dc6, 0xa85cfb1a2822db,
0x85cfb1a28288e, 0x10c8037b04cc9, 0x2bee4a74ba53dc6, 0x32a15536ca1ee8d6a32981, 0x12a80df801dfa, 0x15051b95631822e34, 0x2b32aad0aac9bb753aad55f50a86, 0x10cb521d0ba2afabde3a,
0x15085571a282a86, 0x2000000016000005da8554db0fba6cfcee4e, 0x2196a43a1bdc34ddc2, 0x15085b1a2822db, 0xaa82e42e01981, 0x11b83e31822dc2, 0x10aa8009972e3a, 0x842d8d7b82a89,
0x1085b1a282a95, 0x85cf2a956282e4e, 0x20000000000000067ea0775de148272de7, 0x85cf4956282dc6, 0x4fd4548de14a83e34, 0x85cf2a56282e4e, 0x42e79ab145de4f, 0x85cf356282e58,
0x400000000000000cfd40e8de148272de7, 0xa99eaaba18f65543aa10be5a, 0x10b9e506282e4e, 0x85cf07145de4f, 0x10b9e0e282e4e, 0x554d1b9e31822e5a, 0x1f550527ebdc5abe63, 0x752590e82b17c70e64,
0x1085356282e6b, 0x10aa899b000e77, 0x95540bb0ae99c2aaa1acaa6565be3dbe79, 0x210a0e282de7, 0x1552c92f08c67bdbe79, 0x2a99f5c8e31822e7c, 0xaa82539f5e8d7c973e7d, 0x108f38e282e7c,
0x4000000000000000fb0c964ff085eb51fbe7d, 0xbc02e74ad7e82a32e7e, 0xae45197d631822e30, 0x108f1a2822e30, 0x1f53f4add18c3d0be7d, 0x153f4add18c3773e7d, 0x108f1a282e30, 0x1b0a9e96aad7596de13e00,
0x4000000000000006c320ffd92810be7d, 0x21028e282901, 0x21700a282e00, 0x210036282e7c, 0xaab7d678c7e0eabe7d, 0xaab7ff4f1af82e79, 0x20000000000000021c005a10abe79, 0x42aa59497d3b9b5bfede79,
0x1552fc91fa8c4ee7d, 0x84aa349497fb03e7e, 0x21016282e79, 0x101016e12e7d, 0x168a002e7e, 0x2353ecedb145abdc3, 0x46a7d9c70947be7f, 0x46a7d8d0947be7f,
0x8d4fb1a1282e7f, 0x2000000000000007eaa7d874c8aa10bdd3, 0x1000000000000003f551250bcad951dabe80, 0x800000000000001faa9f61f764551fbdd3, 0x41aef0ac8c614de80, 0x55416d4908c6fa4de81, 0xed8377e974cd812e82, 0x1577738377e55d18fc3dd1,
0x326f6306dc75d1eb8c1dd1, 0x8d4fb1a282dd1, 0x273ecedb145abdc1, 0x4e7d9c70947ba6d, 0x4e7d8d0947ba6d, 0x9cfb1a1282a6d, 0x4a67d9434876a32dc1, 0x1000000000000003f91250bcad951dabdc3,
0x1000000000000003f912508f4ad951fbdc3, 0x9cfb1a28288e, 0x80000000000000fd3891a282dc1, 0x9c48d147bdc1, 0x77e432980f7cdc3, 0x13891a282dc3, 0x1d0f292282dd3, 0x82d8d147bdfd,
0x1d03d1a282a5f, 0x878d147bdd4, 0xacbb1a282e02, 0x8c1d8d1477a6e, 0x82d8d1477a6e, 0x105b1a282dfd, 0x118d1a282e05, 0xc86740d283e3b,
0x10f1a282a5f, 0xe82a4c6b1477dd4, 0xe8d54b49562828a2, 0xe8d4f49562828a2, 0xe9cf49562828a2, 0xe9d4b356282dd1, 0x4000000e829ab1477dd4, 0xea8cf356282e29,
0xe9cf356282dd4, 0xce825548da1282e29, 0x1551aa176ba5292ddde41, 0x5546aaacbb9dd3ba6ddde41, 0xa9a952801cbbe45, 0x200aaaaa0e85554a748f5d437e41, 0x74ea5a4f1477e29, 0x1593deeacf89096435e41,
0x654ea583f9c272de5c, 0x654ea583f9c72de5c, 0xca9d4b071472de5c, 0xca9d4b071477e41, 0xe9d4b071477e5e, 0x554a6e4a46d09477e7f, 0x5554e55a4f14778a2, 0x5555a496d094771bb,
0xefbfbd40322acceddb2, 0x656e9483dc8523e29, 0x15556addaca969515742dd7, 0xaaa9cab0714272de7f, 0xaaacfbfbaacca86d18c72ddb2, 0x2aaad50823d0d3722dddb5, 0xaaa9cab071472dc06, 0xaaa9cab0714778a2,
0x41cc70974f665a12a80cf9, 0x8000000000030005537ffd92e987547bb2a2cddab1b1, 0xac9cab071477cf9, 0x802acab7642bdd487dc2bddb2, 0xca9cab071477e4b, 0x20676776ae55755212a8410e6d, 0x43b4500b0840541ba94e7f, 0x8555070daa6aefabb3e93555516dea1fb4e7f,
0xe9cab071477cf9, 0xca9cf0709477a6d, 0x1953b81708b95d4cddde6d, 0x5554f23838a3cede7f, 0x5554e7838a3cede7f, 0xaaa9cf071472de5c, 0xaaa9cf0714778a2, 0xca9cf071477a6d,
0xe9cf071477cf9, 0x1d3a960e282db0, 0xaaa9de107145ddd1, 0xaaa9cf07145ddd1, 0x155539e0e2828a2, 0x19539e0e282e29, 0x23d56767432539c241e41, 0x1d39e0e282bf5,
0x16a40995909f26aaaaac802e41, 0x139e0e28288e, 0xa9a003efbe4b, 0xe829ab1477e59, 0xaaaacb07145de5c, 0x15555960e282e5e, 0x1955960e282db0, 0x155505356282e6d,
0x19505356282e7f, 0x3ad0a613a45fff2e80, 0x555642beb593087bba0cadabde81, 0x555642beb593087bba0edabde82, 0x55552aa104c3a1a462dde83, 0x5554b5838a3ceddd7, 0xaaa96b071472dc06, 0x1d0afad55540e8b3a72db5,
0xca822838c6f2ad3d82, 0xaaa96b07145dc06, 0x2aabf6a152e9874fa95ff3ababd82, 0x15550507145d1bb, 0x2aaa0a0e282c06, 0x32aaa37ca7f1744d82, 0xca82838bab2dd82, 0x1950ab655554c0b7751dddc4,
0x19505071472da6d, 0x1950507145da6d, 0x32a0a0e282d82, 0x74d49ab145ddb0, 0xe9a9356282db2, 0x2a65bfb3d56404ad2db5, 0xe9a907145d8ae, 0xc802abbecaceaceaaa98546a0130aabbdb0,
0x1d3520e282dc0, 0x1d05356282db2, 0x1098d545db5075eeb2b2d679, 0xaca9554fc3955d5d74edaeebdabd8d9, 0x15905071472d1b1, 0x1d05071453d8d9, 0x106115566421b55d68aad5da6e, 0x749080c3ee5f95cf6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x1d0507145d0f3, 0x3a0a0e2821b1, 0x154a423d801679, 0x552906b6095978ae, 0x5e93bd0a94ab764fdcc838d9, 0x149daa4aa1a71c83a6e, 0x320a0e28233d, 0x20a0e2828a9,
0xa9d42c7145d8d9, 0x654e1e3bdc5da6e, 0x541c3e4ee96dcf6, 0xca9c3c7145dcf9, 0xe9c3c7145ddc0, 0x32a737c04aae3d73ddd7, 0x1953805145ddd7, 0x1d3805145dde4,
0x654e1e3bdc7b874, 0xca9c3c7147ba6e, 0x1953878e282cf9, 0xcab411c2915e4a1d84, 0xca9c02bddc4bd84, 0xca9c02bdc7bd84, 0x1953805147bd84, 0x4dd61a45bb8e7cdf2,
0x32a700a282df2, 0x200000000003c91fc71ca5dc2a53e08, 0x40000616182e18c528a10e0c, 0x9fd749950f57182109952e0e, 0x434054edc3773aafea99084cacee0e, 0x13b5309676fd5321145990e0e, 0x1160ebba5a9b9eaba04240, 0x1121692dc000e59,
0x41d774b53791d42e0421240, 0x24a4b2ae006cee64, 0x43482e9dc2e28257b82247, 0x757d4b37a5aaf9dc8cd90240, 0x101d3b81e2828c0, 0x74e1e3bdc7b240, 0xe9c3c7147b1c1, 0x1d380593b8a0240,
0xe9c3497b82240, 0x1d3805147b247, 0x1d38057b8231f, 0x3a700a282247, 0x154940b6183874, 0x32a39c4edbdc5d895, 0xa86b50401aa38a5, 0xa94701b6a328c0,
0xe80a1abdc5d895, 0x52d53f825416d89d, 0x4259d0bf6e838a5, 0x10000035d986fe3fa82eb56d89d, 0x8000036fcee06a1382a6e, 0xe80a3bdc5d895, 0xe8e031bdc5d89d, 0xf8e10d4a4da7a,
0xe8e02bdc5d89d, 0xe805bdc5d80e, 0x20000061bb3d685f2d6a0b8d3, 0xe8e3c77ba808d3, 0xe8e3c77b828d3, 0x1000000000004a4615556ca5eb51cea96, 0x4000006800001aecf5af23fea5d6a3d84, 0x1d1c0157b82d84,
0x1d1c057b8289d, 0xeac1e37b82a96, 0x1d01237b82254, 0x53a6f2a7092844edb9, 0xeac2c77b828a5, 0x1d500477b82d86, 0x1d01477b82895, 0x1d58017b82240,
0x100000309640aff95664ffaa0b8a5, 0x1d00b7b82254, 0x1000006dfb40d664ee96d80e, 0x3a380a28280e, 0x100000000000000fbeb5f81c71dd8a5, 0xefd8425552cceac96d6a38d3, 0xfdbadad2a845efba68, 0x3a0162828a5,
0x138057b8231f, 0xdaaa8543a906777654151dd762, 0x3eb760a55b2efbb2aeb51dd762, 0x1ffbf6f9efbb2aeb51dd762, 0x11c057b82762, 0x2db00261838d3, 0x1590960a806a328e5, 0x100b7b82524,
0x20162828e9, 0x10a54a4d906, 0x14bd96654a79e5c64da53, 0x40000000001a557b2cca94f3cb82a53, 0x40000000001a557b2ce94ab3cb82a68, 0x40000000001a5bb6eb8d3cb82a68, 0x5a16c6bdc5da6e, 0xb42d8d7b82a53,
0xb478d7b82a7b, 0x1058d7b82a68, 0x2aa76b21fe09530abda96, 0x542ee921ba53c22, 0xa83714606bbdd7d, 0x64a14d5bdc5dc22, 0x5ae783bdc5d904, 0x2174fd144ed7d,
0x64d5f40e8210a5aae12d88, 0xc9a8c0e8210a5aae12d88, 0x5ae79ab7b82db2, 0xb5cf077b82db9, 0x5a14d5bdc5da6e, 0xb429ab7b82a6e, 0x1685077b850dbb, 0x1685077b82a6e,
0x1680b7b82615, 0x100000357283ca0d82a7b, 0x2aa77a1fe09530abddc0, 0x1000003577302ca0d82dc1, 0x20000000000000000557764a5d1ad975eb9f2dc3, 0x40000000000000000aa9dbb81d1f9752eb51ababdc3, 0x80000000000000001553087d1f974aaeb51dabdc3, 0x667eca5d0562828b9,
0x32b3cd5bdc5ddc3, 0x433cd5bdc5ddd7, 0x108401fa53ddb, 0x64514d5bdce7d88, 0x542b250e35bdc7bde4, 0x8679ab7b82db2, 0x554f2596d7b850dbb, 0xaa9d4f077b8508a2,
0x64ea783bdc5d8a2, 0x5ea783bdc5ddad, 0x32ba60d47bdc5ab7c9, 0x2aa97b064796dca3ddd4, 0x55646783bdc5ddd7, 0x2aa977505616bdd541d8dc, 0xa82aa0bd14b5de5, 0x5556783bdc5d904,
0x656783bdc5d7c9, 0x86783bdc5d7c9, 0x10cf077b828a2, 0x155383077b82904, 0x19383077b828b9, 0x400002d541908001bf5, 0x2000006afeee92e8c3d2ab850c06, 0x1783077b82c06,
0x556563876b7b861a82, 0x556404d5bdc5da82, 0x32aee05547bdc5abd82, 0xaac8083bdc5dc92, 0x2aba34d5bdc5da96, 0x55424d5bdc5da82, 0xaa8483bdc5d1bb, 0x2155956856a0f953bd8dc,
0xa8683bdc5d904, 0xb8c1e195a82, 0xc8483bdc5d1bb, 0x10083bdc5d0f3, 0x2a595909747a0b530ce1bb, 0x201077b820f3, 0x178097b821bb, 0x1b752b4aaa077665aa37c9,
0x20077b827c9, 0x2ae132002885, 0x4020e2821b1, 0x400e2828a2, 0x654a4a4f7b828b9, 0x56546d8d7b828b9, 0x7546d8d7b828da, 0xeb980fd2878dc,
0x1d01077b8298e, 0x255593c548af26da04, 0x553a2d81d1453aba04, 0x5426c6bdca13da04, 0x7546b81faa3a6d, 0x2ba36c6bdc5da96, 0x4236c6bdc5dc22, 0x2054242b3a29cab86114d90c92,
0x850f686be002d82, 0x1b02076baaabaa35dd122850d88, 0x4ddf67cd8f0812d9d, 0x1132a9d08001dad, 0x116f20784000acedb1, 0x15d9b2ec1dbdc7bdb2, 0x2bb365d83b7b82db2, 0x21abb2ea5d8d7b82c92,
0x40006803aecaac8eb3f3dd17c7030a, 0x2bb365d8d7b8230a, 0x5461ec68be5ea53, 0x5746d8d7b8230a, 0x846d8d7b824fa, 0x15391f64fe9554b20d8b9, 0x1009056ee561142ae17e, 0x27024dd5276a1cc87d8121e4,
0x869c83b7b8217e, 0x869c8d7b8217e, 0x86d8d7b8217e, 0xa8674325f8018b9, 0x80000000000000b53579085429282552acddeab8da, 0xae8d077b8230a, 0x108d077b8230a, 0x2590ff7450a5411dd4fa,
0x23fd27bdc5d8da, 0x43527bdc5d8da, 0x42805e0badb9421aacac802a04, 0x401ea40d2eb4dc95950d5557655faae3aaeaba96, 0x4346dbdc5dbde, 0x8683bdc5d8da, 0x5433a13d8de1485904, 0xe8550d16426280cc81212bde,
0x1d4821a5d699eb2a1aaaaac97b60dbfba96, 0x752ad0dd9d6987aba1aaaaac97b60dbfba96, 0x10d077b8230a, 0x1077b828da, 0xe8db1a282a53, 0x1d16282a85, 0x2120e2821e4, 0x21c2282a53,
0xdccb4361ece94e56a32a96, 0x20e282a4b, 0x15316776801a96, 0x1018d7b82be2, 0x54c17c2e955de3c22, 0x168097b82811, 0x100f7b82870, 0x32a2dad2e96d6a38c0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x22828c0, 0x1d28e4a7a, 0xe87870752a3c04, 0x566c68d72a825c22, 0x566c68d74825c92, 0x566c68d7485d7d, 0x566c1eb72a825d88, 0x5566c1eb74825d89,
0x5566c1eb7485d99, 0x1dbb908555ec60b537bd9f, 0x40000000000000035566ee7419c6e956ace9bd1bc, 0x3a1aafa7482d70bd20c, 0x2aab36f02bb9555a0d1bc, 0x2aab36f02bb9555a5da0, 0x195559b78325d23f592ddb1, 0x15559b78325d26f56ddb1,
0x55566de05772a825da0, 0x8a07d287db2, 0x100001eab3773a3ee8699bf592abdb3, 0x5566c01bb9555a0d1bc, 0xc84ad087b287db5, 0x1504a0c9aee01db9, 0x5566c01bb9541d2dd4d, 0x556c37a0757287db3,
0xaacd803772a820d1bc, 0xaacd803772a8251bc, 0x80d5414035555552ddd817d40d4d, 0x1000686d15a2bc577ba, 0x55477806b2aaba5a98581da0, 0x1552d601aaaaaa80381db1, 0x25550500d55555766eee4c2fd40db3, 0x5a02aa940750004dbb,
0xaa8282a95d56556eee6564cf765db5575377dc0, 0x1682555255201aaaaaa8004dc1, 0x20000003aa804aacaabccafddccea54fcaaaa95372ab8d0, 0x260d6c802dc0, 0x20000000000d00000019554005543eab2ab6725198581dc2, 0xaaeabccacbd8e76fd4fcab29592ab8d0, 0x155d5799597b196fd4fcab29592ab8d0, 0x40075436abc200dc2,
0x2abaaf32b21196fd4fcab29592ab8d0, 0x2aab2af33a196fd4fcab2956ab8d0, 0xa81fea045cdc3, 0xaaacabb437fa9f95652a38d0, 0xacac956faff7f2a82a0bdd1, 0xaacd80972a8251bc, 0x469700a96fd2158d0, 0x2549ac0ae8de525c22,
0x17b1bc2047dd1, 0x57656aaf5dd4, 0x5492e8fdabb369f0efdd7, 0x1559285543dd709a9537bdd8, 0x5566de0b74825ddb, 0x5433e85d12a0bddc, 0x1500bc7600ca1c, 0x2017400ba2de4,
0x932ba1642fde5, 0x2aa0a01aaaaaaecdccaaa9b7e527aba2de6, 0xaa8284aaaadaacaadddccac8654fe432973fde6, 0x1001087bb2f08dd4de9, 0x2ab3733ab993fa866de52a0bde6, 0x4a6b8c2aa90a54e1cbdea, 0x2003aa729547b2900df1, 0x40c02aaa8002df3,
0x12aa92d00d555554d08581df4, 0x25550500d555554d08581df4, 0x2ab3733ab97fa866de52a0bde6, 0x5566e640974825de6, 0x155086ea002a3df1, 0xaacd840974825de6, 0xaacd809748251bc, 0x2a3782f6bc842e34dde6,
0xaacd8097485d7d, 0xec8300d25d99, 0x2b3ad78d74825de6, 0x20000000059959682e5aeca52a0bdea, 0xe85d164e00, 0xec94040525e01, 0x2ab3b2556bebd774a977be02, 0x5567667417d7ae82977be02,
0x55676674172d767565212be05, 0x2aa2eca4b63b718e5d93, 0xaac9201b74825c22, 0x5643c3d2a3dd7, 0x64eda0fc0525dea, 0xaac920b74825dd8, 0x151a0dcb94aaadb5be02, 0xaaca805b74825e02,
0xaac809b74825e02, 0x155900374825e05, 0x1500210c86410cde08, 0x1559d68796bc8f26e0c, 0x15590037485e0d, 0x10118d785be2, 0x576de021b74825e0e, 0x5755de015774825c19,
0x576de015774825c19, 0xa81f416a3e11, 0x2b2aa94cebc61482a3e14, 0x80000000000000004a9bab7417cba9fa652a37c5, 0x576de01b748257c5, 0x4ef5a082b71257c7, 0x42b2d05e3577482a37c8, 0xae9201577482a37ca,
0x1bd596e83ff72a82a3e0e, 0x5757ce01b7482a3e0e, 0xea841d9021902a3e1e, 0xaea8a01b7482a3ba6, 0xae9201b7482a37ca, 0x8d558c2785c9281e0e, 0x2eb3add3b53d3872a170b37e633e1f, 0xae9201b748257c7,
0x1281bae01e20, 0x6c24fd7125e26, 0xaed809748251bc, 0x5433e85d12a3e14, 0x4ede30a9742d1e29, 0x3ab2bf05b74825e2a, 0x11c108aaaaaa247ed71e2b, 0x14a8bb2aab201b4dd4e35,
0x15d00374825c07, 0x172800e4afe2b, 0x5ed4504e17f2e3e39, 0x2a09742801e3e, 0x2a76482758653f2e3c29, 0xae920b7485c29, 0x15d0037485e39, 0x24854d08081e3f,
0xaa8178d74825e42, 0x8169fc2052a3e46, 0x33a1755cb0a5763e4e, 0x555ddfc2081b70aa5e4f, 0x5575de01b74825e4f, 0x2591aa7ba1a652a3e50, 0xaae8a01b74825e4e, 0x2aae72ae847bae1485e58,
0xa8ee741ed7643237b72be5a, 0xa8ed5754a7ddba41b72be5a, 0x1550201b74825e58, 0x170b07df7656525e5a, 0x1000007fbbc9cbaf0be95eee31e5c, 0x170400f651e5e, 0x2a177826d0bbba56e5897, 0x2abaef05ba56e5b37,
0x80000000009f2d2385f7674aa5e4c, 0xaa8157eaecc83b9b3f70e4f, 0x2aaefee1568f7cc7b2b2137597e5c, 0x16b43ceabb2e3d2de62, 0x2abbe705ba41d7e5c, 0x5574505ba41d7897, 0xaae8a0b74825b37, 0x800003d56c27085e1d7480de0d,
0x2a5d3f5085c2beca80abe62, 0xa94214c92eee04e63, 0x55426f05ba41d78ab, 0x490a40bb8554a9d74e62, 0x5546f05ba41d7897, 0xaa8de0b748258ab, 0x5556705ba41d7ddb, 0xaaace0b74825b37,
0x1553754005c0e0d, 0x155020b74825da1, 0x15500b74825e05, 0xa9bca8201b74ac0e42, 0xa9b9ce01b74ac0c1a, 0x54a6f00dba56e5e42, 0x5554150c86a157696452de5c, 0x2a778055dd2b7d7c19,
0x2a77806dd2b7d7897, 0x54ef00dba56e57c5, 0x12c834214c8c0c1a, 0x54fc51e3b74a4c0e42, 0x54fe5a01b74ac0c1a, 0x5428055dd2b7d7c19, 0x565dd6557417965cbf592de42, 0x542806dd2b7d7897,
0xa8500dba56e57c5, 0x32a7ea0e809767897, 0x273b2704d2a554a7897, 0x54ef05ba5aa51bc, 0xabce021b74825897, 0x154e84244818ab, 0x16b97a3daea476a5c19, 0x4000d00000106cf,
0x83a10ba1aaaae9f2b265edc1a, 0x80282b23146acaac80212bde, 0x1074bbae86b2ab2ef7ee19779575de42, 0x5c0000000000000000b1c0caa5e5c, 0x20e9775d0d65565deca197795772de42, 0x554096ca99dfe4395385dc33ef21e7f7, 0x1579c3c9ddd2595d77f7, 0xaa81eeba03aaaa8581c29,
0xabce0157748257f7, 0x55e70adb7482a3b64, 0xccc92104a7c19, 0x32aaa55bab527ea5ddb, 0x100000000006f68ad1eaa1d5c62be42, 0x152d85c3d57dba74c62be62, 0xabce01b7482a62b64, 0xabce01b7482a3b64,
0x13f5646359552c2e496c4e62, 0xabce01b748257f7, 0x15393848681897, 0x2a19950823df50a64aa5e33, 0x2a992e9d6554229f43e62, 0x1508a01b7482a3904, 0x74fe54208f66c37f376ae2ba6, 0x150a01b7482a37ca,
0x150a01b748251bc, 0x7c2ac8c07c5, 0x80000000000000007aa74291c2fd975977f707ca, 0xadbcbbaeeec9b7cc7b2b2faea3904, 0x1f2825b0f5ed4df0d40eaea595f1bbcedb64, 0x1533eaeabd6552ae99597d753f3b64, 0x55e705ba56e5904, 0xabce0b748257f7,
0x150a0b74825a19, 0xa807ba56e5b37, 0x4a5bf28b064cbb64, 0x1500f74825ba6, 0x1900064afbde, 0x1500f7485c0e, 0x566d416637790825d6f, 0x564900dba56ee2d6f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x80000000007bb0816f742ab237ebd89, 0x2b24e87ba56ee2db7, 0x10000000000eeb26102dee855646ee2d89, 0x564905ba56ee2d89, 0x564c707eb72a825d88, 0x150201b74921db7, 0x564978d74825c92, 0xac9201b74825c22,
0xac920b7482e2d6f, 0xac920b74825c92, 0x74a5d0a26520dd88, 0x20000000000000000e2aa9475004dd8, 0x2e77ad05e777182ee2de6, 0x7490a0bba56ee2e08, 0x7490a3ba56ee2e08, 0x20941399d3bbd833a2e0e,
0x5cec9047a77706ee2de6, 0x74905ba56ee2d89, 0xca94a0b16a5e08, 0xe920b74825c07, 0x5e705ba56ee2904, 0xcab960821b1ea3d88, 0x10a082b7482a3e0e, 0x36728f1dba57a2e1e,
0x8505ba56ee2d89, 0x8505ba56e5e0e, 0xbce0b7482e27f7, 0x10a01b7482e21bc, 0x10a0b7482e27f7, 0x10a0b748258f9, 0x800000000000000b0412821292f904, 0x2506ca30c8646a6a19,
0x10a0b7485904, 0x1550077482e2a19, 0x1500b7482e2c07, 0x1500b74825d88, 0x295503ce03aaaa8a104db7, 0x20004c653c4b9557a2e1e, 0x807ba56ee2e1e, 0x100f7482e2e1e,
0x100f74825e26, 0x23a4a5a80ad4e29, 0x520adbaa8132500d555541326e2a, 0x1500b7485e2a, 0x1730836f9550b975b50cde35, 0x80000d0000000000001801f6a7b35adea82a900e42, 0x100f7485e42, 0x40000000000000000c2874cac815b9,
0x155924076532b297f3e4e, 0x2b23380eca65652e2e4e, 0x2ab23386ca65652e2e58, 0x4000005599928a5b0bbbd6e2be5a, 0x4000005599928af0bbbd6ee2e62, 0xac920b782e2d6f, 0x1000000000000000054280e9ba6565253e4e, 0x2ae5380eca65652e2e62,
0xaa810a3bc175de64, 0xaa8105bd6ee2e4f, 0x155020b782e2e64, 0xa8105bd6ee2d89, 0x655c6904b6d516e2e69, 0xca92d7ebcca64157f3e6a, 0x15020b782e27f7, 0x2f380e9ba6565321c04,
0x4237c85eb16f21e4e, 0xfa5721007e1e62, 0xa8504b617750af21be0, 0x3e586665f21847e1d74, 0x1909321007e1e69, 0xaa8105bd6e5e6a, 0x155020b7825da1, 0x56490a3bd6e5e5a,
0xa810a3bd6e587a, 0x4000005d0964a39eff6520abe5a, 0xa8105bd6e5e6c, 0x55215504b6d50eb21e6d, 0x10000000001ba1281bcca674aa53e74, 0x800024000005d09451ebcca55564ab21e78, 0xca8642aa0f5e6532b25555d3e7b, 0x200000d954855411ebcca6564aaaa1e7b,
0x15020b7825c04, 0x2a12aa496abbc1592abe78, 0xbcb8a01256f1e7b, 0x8000002fe55d04c3b2eab7f2b372d2e7d, 0x56dcaba18766d4aaef372b32bf0, 0x8500abbd6e5bf0, 0x8500dbd6e5bf0, 0x8505bd6e5688,
0x10000014fca104a37971c82a57ca, 0x13060941750ea57ca, 0x21ef6cbf8a3ace9d33a635d93b73, 0x1b0032aba01caa8781d74, 0x10a0577825688, 0x21d77eebdf7ceab21575f1b73, 0x1369c12a57fe5554aa5b73, 0x5d52dd27db776aa7ea2be0e,
0xba8ad9042bb5d597b90aebe6c, 0x850adb7825b73, 0x5433abab2386d7fe55554c6a0be0e, 0x12ab4f3edbf4c653e6c, 0x10a01b5a82e2e78, 0x5433abab2386d7fe55552a3e0e, 0x10a01b5a82a13c1a, 0x4b20185eab2e3b51be0e,
0x4b20ccaa85d42ead95597b55f1be6e, 0x10a01b5a82a3c1a, 0x8fe01b5a825e6e, 0x10a01b5a825e7d, 0x10aaa13a5595d3146cac806e7f, 0xba865dc2b21a86d7ed5dd55c6a0be80, 0x10a01b782e21bc, 0x400000000009003001ab20e640fa1e78,
0x1369c1186d7ed5dd54aaaa1e80, 0x26b5d0451a5d2fe81, 0xb929275ba31abffe82, 0x1000000000000001ea19d083d7dfb5d55bb5552cbe82, 0x7de740126352fe83, 0x10a01b782a3c1a, 0x200000000004801c802e9320f4a420ce6c, 0x3a006cca8161000e80,
0x9830614a96d2a64e82, 0x16aea6451a5592fe83, 0x1000000000000001e59d083d7d3db5d55bb5376be84, 0x10a01b78251bc, 0x10a0b7825c1a, 0x12945d28efff5e6e6c, 0xbf94292b95c7fb37ae3e82, 0x8000002a12841357ff64ee3e83,
0x8503fb785e84, 0x10a01b5a85e7d, 0x125401726e82, 0x10a01b785e7d, 0x10a0b7855b9, 0x546bed6ed7ceba92ebd04, 0x212090d6556752357476b36e83, 0x2a0520fc795516a1bea5d0e85,
0x5c02e83550e102e86, 0x100043555555575374caad8ed5d36aa336e87, 0x2a55506300d55555475506a02e88, 0x12aa85081086aaaaaa1054076dd0e89, 0x2b00d04a3a8002d6e8a, 0x2a55505010d5555543b726a6a9add0e89, 0x4286e8ea5340cbed90e8b, 0x19934205740c0781e8c,
0x5400ba1aaaaaaad9ba657c6eb61aabe9bede83, 0x800a1aaaaaaaeba4efd2b61aabbcebd685, 0x1557b41bffb7842e50685, 0x955428403555555f4aacaf8755efed18d9, 0x412aa9b210210d555554241506e83, 0x803f4a3d5ba90022e9, 0xa8f5a10dffdbfc6e5054e, 0x64a925413bab8d9,
0x21554d908086aaaaaa1d2a941514a22e9, 0x40000007550050d5555543aeaaa6b76955514a22e9, 0x2aa3d07ffb5a82e502e9, 0x3aaaaa04fee1bea354e, 0x200000000000161554d908086aaaaaa1d2a94feeff7f3685, 0x20d204a43c8121028d9, 0x2aaf07ffb5a82e22e9, 0x55405ffb5a82e22e9,
0x55405ffb5a8252e9, 0xcbc0a4af685, 0x2782094201cae803818d9, 0x104d90806aab2b7a19559b4a815dd4cb2, 0xaa8301ab2b64cad8100d04, 0x1578f9ffb4b825aa9, 0xeb54161afcb2, 0x4f52aa850806aaaaaa114d4a520d04,
0x2550900d5555543abe6a16a952956d04, 0x8c12aa9b2100d5555542283520e04, 0x25550a100d5555542280ed20e04, 0x2aaf07ffb7825aa9, 0x55405ffb78252e9, 0x2a5550502adacaaaf8655564c21553878d9, 0x4aaa5ac07d5d900f6d5902f6, 0xc80309e556556547ab20540d04,
0x1557839aedebfee502f6, 0xaa8284cae9accabe674fe55b3bebe30e04, 0xa554140ab7aaaaf9555553f32a8b77f08d9, 0xa5541402ab7aaaaf995553f3bb5036e508d9, 0x152aa96b00d755401509590e83, 0x2aaf0735dbd5ab02f6, 0x54000caa9f2028d9, 0xa955414035555557caa9eaa02d04,
0xa9554142657d555555f3b27faeaa0540df4, 0x2ba6f6398afb67300e04, 0xa95541426556d65555f3b27faeaa0540df4, 0x52aa0a12aaab6b2aaaf3729feda81b73fe85, 0x2aa0a01aaaaaaecdd8cc2fd40d4d, 0x2aaf0735dbd5a52f6, 0x5402ca929f5ddb3, 0x52aa0a12aaab6b2aaaf3729fedab4b6e2df4,
0x5547aa066bb782e2df4, 0x555ea066bb782e2e85, 0x2aa0a12aaba6b2aaaf929fca96feaf21e86, 0x800000000034000003d2aa002a1aaaaaaeacde54daaaa02e87, 0x800000000034000003d2aa002b2b3a6aaaaaa51ce9f8d55a19f95e87, 0x5547aa066bb7825e86, 0x555ea066bb7825e85, 0x555e0e6bb78252f6,
0x10034eb2a3875776d6aadd4bc60, 0xca940001f2a500e6e, 0x10034eb2a3875776deadd4bc60, 0x209554954806aaaaaa5ce805e83, 0x10034eb2a3b5776deadd4bc60, 0x2ba6f6398afb63501e04, 0x8012a75955579f9feebabcfc5e87, 0x100254eb2aaaf3f0eebabcfc5e87,
0x2aa3d51dadb782e2c60, 0x55422d6a1bd7e1e87, 0x2aaf51dadb7825e89, 0x4e04c8407550002e8a, 0x2005012ca68194b4e8b, 0x1552aa96b00d75541aaa02e8c, 0x156a92a901c25aa99aaa02e8d, 0x320069d655541f3b5dd7579d40e8e,
0x27595556afeaeebabceba2e8e, 0x546b2a2afeaeedbd4eee2d89, 0x15075df54dbc275de8f, 0x1551ea92b6dbd6ee2d89, 0x107a4e85e8e, 0xaaa855496806baaa3aa9eaa02e90, 0x540009d65554f595df978e2d7d, 0xaa955414035d55f4aa9d86aa02de9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x178555364201acaaa8004e83, 0x10027546b2a4feaeedbdaae2d7d, 0x15075dfbf5b1927e8c, 0x2aa3d5256db782e2d7d, 0x5402ca93fba2d89, 0x2aa3b80bd59fd2ca807e8d, 0x15090d555935959b5f7dd57795265c6a62e8d, 0x12aa92d00d5555543555086a02e90,
0x25550500d5555543555086a02e90, 0x546b2a2beeaeedbfc6e2e8d, 0x192aa92d00d555554a50781e90, 0x5547001d59fd6a807e91, 0x255090d555935959b5f7abbca932fea5e92, 0xa8d654574aeedbfc6e27f7, 0x5547aa06db782e27f7, 0x5547aa06db7825c60,
0x555ea06db7825d7d, 0x555e0edb78252f6, 0x5554131cddb782e2aa9, 0x54a02e13ba8df6bdf4, 0x2b3aa12645d05eaeaa1e64, 0x2aa3f305fdb7825e85, 0x5541305fdb7825e86, 0x55461036dbd6ee27f7,
0x55461036dbd6e57f7, 0x655caa1764a7aa9, 0x292802c662e4f, 0xce947bd954b764b262e6a, 0x542435574c2abfeb6f7637550e7e87, 0x25534c0075479286a02e89, 0x12a9a007aa32aaa8435240e4aa, 0x1372aa82806baabe5555d55aaa927974a0,
0x4aa2cb4697abafef2a172cab65464aa, 0xaa8c206db78254a0, 0xaa8606db78254a0, 0xaa80adb78252e9, 0x5756647e4a57ff652ae02f6, 0x75764968efd3f5bf11d9, 0x1753b5d9f176950e74aa, 0x17755d32a5e1d264aaa517f7,
0xa8e06db78251d9, 0xa812db78252f6, 0x55554248c33ea12a34aa, 0x1555537b1c77db1a92a37ed, 0xcac95be1f54dbd6ee27f7, 0x3ae01a96858108d3, 0x80499f52955f24810c07, 0x9555c380005810d89,
0x955492801fdceb95174150db3, 0xbde7552a5201eac94a000e6a, 0x15876d00f565433a31eaaaa9aa3f0e6a, 0x9ba84f565ae954dbc73e1c07, 0x2a3d5036dbd6e57ed, 0xa809c7b2a48587a, 0x32aaa52dea9b782e27f7, 0x55ea06db78257ed,
0xaa84950f0bea4807a19, 0x12a4259904a006500ad6c07, 0x5212ccab4a00650a802a9542f3, 0x8552cf20e166ec2b761aa5554a19, 0x15019070b37615bb6a9aa5554a19, 0x522ccac94a00650a802a9542f3, 0x52014c843c1000236d, 0x522eafc20f2096ec2b61b52a55542f3,
0x86a06db78252f3, 0xa8606db782536d, 0x8e06db78252f3, 0xa80adb78254a1, 0x812db78252f3, 0x74280ea34aa, 0x5468fbea06ea34af, 0x801aaaab251eb23b516a3642,
0x42fba4857ed, 0xaaaa809b78257f7, 0xaaaca954c4acadac981f597a19, 0x1555952a8b595fb516a3a19, 0x5d556552d7acfa8bf594bb73, 0xa82f854ea142d1c07, 0x3e90640000ed54569, 0x830164a0001e594c41,
0x563a4007a8005d45a3, 0x42a8b2d01d5b36aaaa7c952a15554569, 0xc85426be760650aa9cdcecae1f6a1d45a3, 0x12a84c7a0650aa9cdcd6afa076a19545a3, 0x46007e94b901d4c41, 0x825bc0ca155db3735dea64bf6a155545a3, 0xaaacbee4b5dbc7e5569, 0x15559264b5dbc7e5569,
0x2aab204b5dbc7e5569, 0x2aab20b5dbc7e5569, 0x15aa400eb60b5a3, 0x5575aa01531ca1b3b63d, 0x5556416bb7825569, 0xaabb9545acfab4b72ea3a19, 0x2aaba0a7ab3ea62520b73, 0x5555dcaa2d67d5bb37ea3a19,
0xaaa806bb7825a19, 0x5490554a0bf534eb73, 0xaaa80db78257f7, 0xaa82afea9d7ffd6a5b73, 0x5575aa955596cab75aaa0b63d, 0x155001b782563d, 0xbaae857acfab7472ea3b73, 0x5d575e77a9d7ff47ea3b73,
0xbaaebcef53affe82a3b73, 0x1755d3c9dee55f582a3bb0, 0x17552cef5affe82a0bb73, 0x15001b7825b73, 0x14a8b27fa038402c754bb0, 0x12854a64a00184133a2c41, 0xa54a19559d03e4d9550fb9d954c60, 0x4c0070c80e1d4d6f,
0x14a8b21d01e64b373550fb55d954bb0, 0xce82d5064c1a284dd002c60, 0x20daad596818a10edcd407ea554c60, 0x40070c80e1954d6f, 0x5a2cb40c59935cd5752dfb55d954bb0, 0x402ee961906a02bb0, 0x1292d904a0200165954689, 0xb5aa10db9404f53321541aa1954689,
0x94341280f823541aa954c41, 0x16b542109404f53321541aa1954689, 0x2d145013d4ccad26a103b55d954689, 0x2d6a820a809f26cac806c60, 0x4032e0b9684a2d24, 0x149202ca9beec9af5dfc1579d40689, 0x806ca9bbacd7aefeb757ac0689, 0x155005953b9d9254d56556f3fb2be1f98e,
0x2e000000000000000000000000000000073a0ccca8b202d314322aaa9a900c60, 0xdc86042b5778253257, 0x87a9416103a94688, 0x16a822cb5b2e3f9365642155684833, 0xb541165ad953d77f3356554155684833, 0x40d017b9d39355555652aa02834, 0x1252aa0b25d4ca9ebbf99ab2aa0aab7454833, 0xac8602bb7825257,
0x9214ac94596800001688, 0x8208238003c972a02689, 0x490a7674d92800001833, 0x15990df5dbd6e5569, 0x21995914b20030401b256583, 0x29906d6032e32a926e6aa4a952aa554583, 0xb45b05cbbe955c573552956ed2aa94583, 0x4fdd2a806a500834,
0x2b205f5dbd6e5372, 0x3b2a9d5d92efd6bb97569, 0x1550059531ec92a6ab2a1b79fd95f7af583, 0x564035dbd6e5372, 0x12c95ab32492b673db583, 0x554a092543bab835, 0xac806bb7825257, 0x8574fac72ea3583,
0xac80db782598e, 0x854aaa010ad6db37, 0x6452c9403c0ebb0, 0x15005b7825bf0, 0x8dad50065a01cac806c34, 0x19065656640392a640c41, 0x2aa00ba6eb32a6e7aacaade4af372e5c60, 0x4b5080eb7740aabd24,
0xaab4025da5917541990837279, 0x960bb7825279, 0x1005b78251bc, 0x409a73e638a5693, 0x150902e9cea8b570caa8f977ff, 0x1482e9d542e32f9de6354ffd22f, 0xaa84d55565baf2aa7d78e4022f, 0x406aa0a01aaaaaa80381c60,
0xaa84d55565bafaa7d78e4022f, 0xaaae9c85bafaa7d78c422f, 0x1555d390b47aa7d78c422f, 0x5554e163bc7e522f, 0xaaa9c2c7782522f, 0xacaceb9d2549bdfc872e9, 0x159004778252e9, 0x15024778257ff,
0x2ea96aaa8c133662886, 0x23a5a3c55d0fb9d961dd, 0x3e1a554d480961255555525781238, 0x32052aa008a01aaaaa8581b7f, 0x13554aaa6a404b092aaaabbbaaa00238, 0x42baa2eaaeaceaa93ee2238, 0x42ac2a115555545501d4d24, 0x555e06bc7e5238,
0xaa805bc7e5238, 0x3b3b76ae6e9f4a5dd56ab8fa, 0x1500f7825238, 0x2f259c14cdfc8aa38fa, 0x102477825ae7, 0x2f27285186ff652a0b6e2, 0xa8201800955684ba6, 0x2aa95500509f9b9abaa8eaaaaa995569450d28,
0x554a002b4075004d57, 0x1529419025a30ca855555000d6f, 0xab64015654ed67555aaa732a9d50eaa3d28, 0x54d090b541f5bd6f, 0x100f78256e2, 0xaaaaaaac872a6dd6b81d28, 0x4b537d4a000d7d, 0x64264145687aa3d434b52d88,
0x2016b14c4806db3, 0xa85000f60ea6806dbc, 0x10ed550500d55555250781ddb, 0xaa86e5675234a9e9ddce6de9, 0xa84cacca57de6556a3bdf4, 0xaa87a7ca57fe564e6de9, 0x1550f43a57fe564e6df4, 0x2a6854a4a75e6e02,
0x2aaaaaab25a98581da0, 0x80d54096ae8e555cf5525d687ed4dbb, 0x425541456ae8e555cf55233d687f254dc1, 0x320ba4a54075500181e05, 0x320ab202a01aaaa80781e05, 0x3212aa0baa0435555909a17f26e26, 0x212aa0a1bc3555590a94a17f26e5a, 0x19095505d3bc35555909a17eaa54e5a,
0x2000508e55657523f687f254dc1, 0xe80e003ab21d5f2900e6a, 0x954aa6caa92d011d652903540e83, 0x108e55657523f0ca95b254e6a, 0x2aab9023ff39785df4, 0x2aab9d1461952554ee3d4d, 0x279c0ea8eaa0e4bd6b81657, 0xc84c8280ea8d5556c26337597eb5ec152b78]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0x2e16a1201aaaaa80581d88, 0x321320a03aa35555b09dc9bacbe55a179dfb78, 0x55430372db785114, 0xeaada500b78, 0x1555ce8e14af95d54ee3d28, 0x2aa0a01aaaaaa80381c60, 0xa4a1d25e6d4d, 0x5543172db785114,
0x5256fade3b4a0, 0xa8e06db7851d9, 0xa812db785d28, 0xa80c94ce7a04db1, 0x10247785de9, 0x3212aa2742e86aaab3ad28581df4, 0x155578bbdfb7ac0102, 0x1d27c26e6a,
0x2a03540c20e84, 0x2aaaf176bb7ac0102, 0x2b2f176bb7ac0372, 0x2aba5d16b39785a19, 0x2b2f176bb785372, 0xab822c5b785b3b, 0xc8105544c89d3e42d032a15002f8, 0x80000d00000000000000061caaaaacb420ca855aa942f8,
0x6405ad9073fba59b4a5b2610b, 0x80e404c8e10200049a, 0x848f3adb9aaaa85217750ca95aaa610b, 0xaa942c89d0ba1c84900554c4e, 0xaa862c5b7ac0102, 0xaa862c5b78510b, 0xa8e2c5b7852f8, 0x5545b0f525563b372,
0x5556076bb78510b, 0x5746076bb78510b, 0x5740b6bb785372, 0x1240032ad63d, 0x197773f65a37f7, 0x150045b7852f8, 0x3a03fafae5c2698e, 0x15005b785a19,
0xbb9a03b07db3b, 0x10045b785ba1, 0x2eaaa32d57e54ea24a0bc0e, 0x2eaa3adebc72a24aa1c4e, 0x57416bb785c0e, 0x7c33eae024e8ce1c4e, 0x2db055dbd4e5bd0f, 0x8ee67538aab2a172eaae3e35,
0x9554015e6d4dfa15bd504b9f72ebe39, 0x229bdbabcb98a15f36dcca92e85, 0x47055dbd634bd0f, 0x47055dbcd4bd0f, 0x25550052abba9417559517abee6e3e86, 0x25550052abba85755950b9d9d91d62, 0x4aaa0b1a7c219357542cca92e88, 0x426aeaa84b5004e89,
0x47055dbcd7d53, 0x8e0abb785d62, 0xa80ebb785e8c, 0x278d5dbcd7c4e, 0xca41e4e85e8d, 0x155004aaeaaac96b2a2fc98a3be8f, 0x8ee6faaa73657f49993d797e35, 0x42b015dbcd4bd0f,
0x42b015dbcd7d0f, 0x420b5dbcd7329, 0x8416bb785be2, 0x554012a155592d6541c8e3bd0f, 0x816bb78598e, 0x54495c2e5525ee3b56, 0x1552ce35972afadee3b56, 0x1005b785b56,
0xaa8286aaa80ceb8d5652aba0dfdba1, 0x2aaaa075646a35243f74c4e, 0x1f183c2903d53, 0x1255726d64, 0xaa96157d75d46aedf74c4e, 0x15500c5785c4e, 0x1501c5785cc4, 0x4dc4ca52ab2903d65,
0xa812ad4caaa8755555192ba7f74d68, 0x1900c5785d65, 0x102c5785d68, 0x100f785870, 0x2f2fb4b4f7c081d11, 0xbe801ea0be35, 0x5e490595029d7e39, 0x1799052f3a93237d7e42,
0x17021aa4c8c20e85, 0x2eaa4a5e7526525e42, 0x2aa4a5ebb7825e42, 0xbaa920b2a4c821e86, 0x85a12b54161afe8f, 0xaacd9d2d33adbcd7d11, 0xbd2ff7e8f, 0x36b360daaac0b52de90,
0xaacd9d2f3adbcd7d11, 0x1559b3a5e75b785d11, 0x8000012aa2aa5e75b5585a94, 0x2aa33a5e75b785a94, 0x2aa4a41bdbde6904, 0x175d06521ffae4e6d11, 0x3ba56fade6e90, 0x3e055246ad000634b,
0x2000000000680060026a840b50026e6, 0x20000000000000000000000000000000000001aa14207c7d06555048181e92, 0xaafad2f5dbcd7179, 0x155252f5dbcd7179, 0x800000000000000000002b4010a64fa0843, 0x2000000000000000000015dd46ea0d5255431ad845, 0x2aa4a5ebb785179, 0x5a1925756142845,
0x55490ebb785179, 0x6644987b7485846, 0x1555eac4dbc1d736d, 0x238642784121d4846, 0xdbe65545ae8b202904, 0x41955955d3d74bab2a00a94, 0xca554016655655754b5d50bbaaaa9d46191aba94, 0x1b75535b7155555455021d4e04,
0xa83332aba7ae943202e92, 0x1551a84aedeadd7a94, 0x2aa35095dbc1d7a94, 0x2aa06832ab2ab2a7aca943202e92, 0xa95540142ab2aa6ea4baea9ed54eabaf1abe93, 0x49559559591d7415969540e94, 0x152aa8028556554dd4975d53daaacea336e93, 0x2aa30d5dbc1d7a94,
0x400536655574b5555594c813bfdd5a, 0x155005995595555534d5564190e6c0e92, 0x2aa0f5dbc1d7a94, 0x2bb20a940baba9a4abd5a, 0x2905494ad936a2fe92, 0x1b70263ad84e93, 0x5541ebb7825d5a, 0x1755979c13592ff7e94,
0x1548013a07caaac802e95, 0x415485913a2876d2a526540bb254e96, 0xbaacba44adbb27f7e96, 0x9fc009f7e97, 0x3a600f2acbe98, 0x200003400000000000000e1fa2aaca8581e99, 0x1d4b642532a95d595955072a06ca354bebe9a, 0x100d54aeacacaa835555d1dad8ea971e9a,
0x10aaa049adfd32e4aaaaa806e9b, 0x294a86a75203aaaa8581e9c, 0x2ab2075dbce77e96, 0x2ab2075dbcd7e94, 0x55640ebb785e9d, 0x1b5537a564a6b25e6e9e, 0x74950292ff7e9f, 0x75553b2a91bede79f7ea0,
0x2aa0f5dbcd7e9f, 0x177915b336f264fa0ea0, 0x1554eea40dba5fa0ea1, 0x1d554eea80adbcf3a0ea2, 0x5541ebb785e02, 0x332075dbc1d7e9f, 0x3e180664ea0, 0x3202f5dbc1d7ea1,
0x320f5dbc1d7ea1, 0x6490ebb55825ea2, 0x6640ebb7825e9f, 0x6490ebb7825ea2, 0x290494bba4a800ca0ea3, 0x3a02edaba4a96ab2d90bb20ea3, 0x641ebb7825ea1, 0x1d92826deff7ea3,
0xb855a4dad7cfa59533dea4, 0x2e7e0873ab764fa0ea4, 0x6640ebb785e99, 0x7dca09b57285ea5, 0x641ebb785ea6, 0x2a4eca85ea7, 0x5564100dba41d7c22, 0x13ad9cbb29d7ea8,
0x1f9f06994929d7ea9, 0x2ab2085d0dbc1d7ea9, 0x15593d856dbc1d7eaa, 0x2ab20856dbc1d7ea9, 0x5564100dbc1d7c22, 0x8404aa9b7485eab, 0xeac96f42f54daac1594beac, 0x2ba6f64ea476303cbc,
0x85a50987ba485ead, 0xa8412c9401597eae, 0x155938f6dbc1d736d, 0x2ab2056dbc1d736d, 0x556400dbc1d7eaa, 0x10ab8c2f00d25eaf, 0x7555c610aa90a6525eb0, 0x7555c60aa90a6525eb1,
0x2aa4856dbc1d2deb2, 0x2aa4856dbc1d7cae, 0x2aa0d6dbc1d7cae, 0xaa837780e5ea9, 0x7555c61086e926525eac, 0x55404dbc1d7a94, 0x5dd7411255f0cab60eac, 0xaac8201b7825c22,
0x2eeb230692afac1575beb0, 0x3aab225adb7825eb2, 0x1b19fa2beb3, 0x854329524127760eb4, 0x755640adb7825eb0, 0xcaaae875a554b7652a3eb2, 0x3aaaaab228ae1bf60eb5, 0x55640adb782536d,
0xaac801b7825c22, 0x5d554a03b187baae0eab, 0x5541adb782536d, 0xaa809b78254a1, 0x40554dbde6a94, 0x52090dbde6ada, 0x21411ba15dd4d5d654eed4999d1dad96971cae, 0x80000d000000000000b00254d5d654edd554599d5fb50a829714f4,
0x1005faeacacaa83559d1dad96971eb0, 0x82122dd4d5d654ee4d4999d1dad872971eb1, 0x81228dd54ed654dd56c9559d1dad96971eb2, 0x40000680000000000058012a6aeb2a776aa2cceaf9ca94332971eb1, 0x80000d000000000000b00254d5d654edd554599d5fb528429714f4, 0x46802eb4a001ed4cae, 0x1000dd5dd654dd554f559d55b39528425571e96, 0x10424054d5d654dd555c9559d55b39528425571eb6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x10264dd5755c6fe0e5543cca6eb7, 0x1060549403d5202eb8, 0x15081eed372da40654aba04a6eb9, 0x5d5dd654dd554f559d55b3950a84a571d11, 0xabbaca9964599d5f395284a5714f4, 0x149400c7abb2a2d5542950ab540d11, 0x4ab2025ddfd32e4ca9a900d81, 0x2a95500553b5d959725555421950ab540d11,
0x742aa8482beaea6b7f766c80d54e96, 0xa5a02fd4d6feecd559d54a43b2154e96, 0x4ceaa025ddfd32e4ca9a90051a, 0x4137a8555415f006e9a, 0x556400dbcd74f4, 0xaac801b7854f4, 0xaa9201b785c22, 0x1d55165a37b4bde6d11,
0xaa809b7854a1, 0x6564a39d524c814f4, 0x641adb7485d11, 0xbb9b8719542ec81e2a, 0x641adb7854f4, 0xc809b7854a1, 0x5327a57604d11, 0x43d2bb7485d11,
0x542ce6bb7825e2a, 0x5d4d6e594d76e01e94, 0x10000000000000000000058476104ba7e9481e9a, 0x21687ca000eaa, 0x85a1fb0015993eb0, 0x100000000000000dd3ae52fe723bf02b1c1, 0x42d0a66490ca52a13eb1, 0x920e3908555215eb2,
0x2a30f35dbdf825eb6, 0x3ab6391a761b1e85d86, 0x5472af9184eba, 0x5463c26bb790825ebb, 0x5463c26bb74825ebb, 0x8000000007492a84a723b790825702, 0x5461e6bb74825704, 0xa8026bb74825d86,
0x10000000000004aa94244c81e94, 0x52d0b6d87ea0beb2, 0x5aa6390fa95582a0beb6, 0x55630a6bb7825ebb, 0x2eea6b7b04eb2555a3ebc, 0x4000000000000000000219bb91a7a9516a0b7c1, 0x54d0a6bb7821c7c2, 0x2f63b990a7a9516a0b7c3,
0x7cf4506caf, 0x54d0a6bb78257c2, 0xa8026bb78257c3, 0x542ce6bb785e2a, 0x1f0a56a6ebd, 0xa8026bb785e2a, 0x8000000000006ec947064c81ebe, 0x8000000000003ce806265a3752,
0x40b9e6bb74a80b753, 0x4eb0a6bb790a80b753, 0x4eb0a6bb790822b702, 0x7c30a6bbd1825753, 0x920e32645cebf, 0x810a6bb74825702, 0x2aa63370fa95582a3ec0, 0x4eb0a6bb7825ec0,
0xdc95ab253db5f918212b835, 0x810a6bb7825753, 0x810a6bb785835, 0x5454a97c0806ebe, 0x80a6bb785be5, 0x47b0adb785c45, 0xfac706485ec0, 0xb932155214c81ec0,
0x2751ff6525ea8, 0x54d0adb785c22, 0xe810adb785ec1, 0x810adb785a94, 0x80adb785ec0, 0x40bd2bb785ec2, 0x5decf608d5614c81ec3, 0x47b0ebb7485762,
0x8106b67e14c81ec3, 0x12d237b759994baaaacabc84aaabeaea0bec4, 0x80000000000000006a35875dbc855aa3ec5, 0x1d537b1c8235586575546ea3ec4, 0xbc7a1ca52a3ec6, 0x2a35875dbc855aa3ec4, 0x2a35875dba55aa3704, 0x2a555991e3b7a83ec4,
0x10006800000e6c5, 0x5755b3209e7d433aaaa5592fec5, 0x15d56cc8279f50c8555264ec5, 0x2a6875dba55a5704, 0x4000000000000000000015a03f0a64e6ec5, 0x2012a1d2caa9f322e5a0bec7, 0x200000000d0093408eaaab2aeab6eaab3ccacfec8, 0x54d0ebb7485ec8,
0x5cf560925763ec9, 0x1072ce841f5590d326355d5e50, 0x40875dba55aa3ec9, 0x810ebb74a823ec9, 0x810ebb748a3752, 0x83c9d9bedb83eab2be105264ec7, 0x1d3b9d99046ab0a55564ec7, 0x52aa04b459d91d55545b285db7,
0x810ebb74825702, 0x810ebb7485762, 0x20000000000000006cbb8365d1a806d11, 0x2ee0d82355fae5a3d11, 0xe8107e12555a3db7, 0x755630f23b782a3e42, 0x755630f23b78a3e85, 0x40000000002eaca864197afdaad5aa3ebb,
0x3aba0875dbd5aa3ebb, 0x3aa6875dbd5aa3704, 0x754d0ebb7a823704, 0x14aa9652aa35d4aaecea0b7c2, 0x1d368d2ab5dbed60be42, 0xe810ebb7a8237c2, 0xcbb87208d564c81e42, 0x810ebb78a3752,
0x177706c0204a7d11, 0x2b625542fe85, 0x10000000000000001a4823adafad55264eb6, 0x754d0ebb7a83704, 0x740875dbd5a5702, 0xe810ebb7a83702, 0x65dcb046ab26564704, 0x810ebb785702,
0xe8f601b7a823704, 0x1d0201b7a823704, 0xa52021b78a3753, 0x2951a37dd6e85762, 0x1f0201b78a3753, 0x10201b78a3704, 0x2e7b554ee0d5995753, 0x1b021d6cb7c2,
0x1d0201b78589d, 0x10201b78589d, 0x21a92495d916aaaab23bf05a94, 0x74a035dbd6ea3ada, 0x17bd4b5fa1b723ae6, 0x774d09b782a3b73, 0x2006c8dc5aaacefdbd6e533d, 0xe80ebb782a333d,
0x1240126ada, 0x1d001b78a3254, 0x203efdbd763583, 0x1d05efdbc56db73, 0x80a4ae5d7564eaacafdad8659d0c0e, 0x4007f07cefdf8472bdc0e, 0x202924aeaa8b955591df865556c45, 0x4007f07cefdf8475d702,
0x52aa06a415516aaaaba955506c0e, 0x203efdbc56d702, 0x52aa1291415516aaaaba955506b73, 0x407dfb78a3702, 0x2a0032aa505540f90c754797, 0x554aaa004b32baaba2dabba86ed6ca7beb79b, 0xaa955409928575545aeaadd56ca7beb797, 0x203aefc2bf363797,
0xaa554016657557541b57750ddad94237bb73, 0x2a08032a905547a9b2181c0e, 0x4075df854f63797, 0x15009550aaa6125655652aa02b73, 0x5554035a9553b735cd565ccaaa00c45, 0x4000cdbaa9da9a855f3aac6ab63e42, 0xaa801b21553b5306eb2e7551d4c22b05, 0x2a0812a905547a9aaa02c0e,
0x4075dbd4f63b05, 0x1552aa812d05545aaca82aa02c45, 0x255502c007549684e42, 0x154aa802842aa1d4baacaf9d56615f35de47, 0x4075dbd763583, 0x41b6bb7a82379b, 0xaa802c9554ba975595f3aac633f3b73, 0xbcc692807202d3c,
0x2aa5550059dd55d3d5655aaaa02c45, 0xc9434e3595b9f6abe7d, 0x452aa94035240ee9c, 0x16aa802cecaaaeaea5d5657fe556a3b537be7d, 0x20292a2aeaa8b955591df865954a94, 0x80ebbf0a823797, 0x29550074ce03aaaa8581a94, 0x201a19d54d7495555596a9a6ee44,
0x80ebb7a823797, 0x2050515526e5549619d567a73f0b79b, 0x155012d9d4aaed92b2ad555684a1b, 0x12b864eaf9d566b93f0b79b, 0x3eee1855f3aaccaf20b79b, 0x80ebb78a3583, 0x1001b78a3702, 0x1001b785524,
0x1b0cf080da3797, 0x171ac338c05a379b, 0xabbcecaea7d23265a3a1b, 0x4a993ac94d648a3b05, 0x2a6be93b48e3265a3b73, 0x54a51e6b265a3e04, 0x9d467693604e44, 0x10652f58081e47,
0x774ad256a6e7d, 0x5271e6bb78a3e9e, 0x11caaa8b58081ea2, 0x271e6bb78a3ea3, 0x542907eb265a3ea4, 0x4d4291e6b265a3b05, 0xecd8dffa1b785845, 0x11e6bb78a3845,
0x1519c1936063b05, 0x1535f49fa854fa3265a3e04, 0x2aa0c84f08181ea5, 0x54aaa02ca4bb22d55555b204eac, 0x2d0955baa96d5de416643b21540eb6, 0xa5541494dabbb9b8b59550ec93aba2eb6, 0x52aa0a0326aeee6e25e5541570763ebb, 0x52aa0a0326aeee6e25e554150ab63ebc,
0x864ca02bb782a3ebb, 0x864ca02bb78a3e99, 0xa4ca02bb78a3e99, 0x8062800eac802ebb, 0x10335cca9d82eaaaab2646ea0bebc, 0x265b0ebb78a3179, 0x295500ecce03aaaa8581ebd, 0x52aa0edb49542a2d555742aa04ec1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0xae8255509164203cc806ec2, 0x6540d6876b26ea1d6556542aa04ec1, 0x1002d4e772673aeaedbaa9f7a2ec4, 0x2aa332c93aad90b6a62eb6, 0x10e8a1d0a606ec4, 0x54194a80bb2101d5555b204130, 0x494aa81ce900d55555b21540286, 0x8069ab32a1d555564aaaa0540ec7,
0x5546659275450b6a3eb6, 0x201a6ac9ba875955919aabc6e7a2ec1, 0x201af59964335d55dbd325b7f, 0x4ca02bb782a3b7f, 0x25356655455f006d33, 0x2f59dc9a8ca6baa0abcf26eb6, 0x412aa8284fd552eaafa6e319d6554ee1ec024d, 0x5540ba6eb2154943aaaa8581ec1,
0x5f2332c8abaa2bcf2e324d, 0x4194aa803a5500d55555b204130, 0x1126534abb78a3130, 0x26534abb78a3130, 0x4ca02bb78a3130, 0xa85641529c3da3179, 0x801bab2aaaa05d5555b214224d, 0x2004aeacaaaab4afaabb1e524d,
0xaa4e02bb78a324d, 0x135caaa9d82eaaaab2646ea0b544, 0x8069ab32aa0d55555b21540a94, 0x400bf595555506aaaad90aaea0ba94, 0xb4e02bb782a3544, 0x10ac8a1590a07a94, 0x15502d601aaaaa8581d5c, 0x215955550faad9502aae3286,
0xb4e02bb78a3286, 0x432b2d2a841eaea3544, 0x1d595952aaaaaaa85aa12a3544, 0x1d5959550aaaaaaa85aa48a3544, 0x273bf37eabaaeb7ed0aaea3e9d, 0x273bf37eabaaeb7ed0b6a3e9d, 0x85d55b2ab2a16a929d6abeb6, 0x52716ebb78a3544,
0x1d5555d2a94fa3265a3b1d, 0x15500515521aaaaa8581bee, 0xa9417365e9d, 0x10000000000000000000155565aa7fa9321d6abebc, 0xecaaacb9d72aa75265a3ebc, 0x153755593d655640d25ec1, 0x522ac843d002ec7, 0xaa802cb555421acaa806ec8,
0xa4e02bb78a324d, 0x3b2d2941eaea3544, 0xaadacaaaa55664a7bea482a3c8a, 0xaadacaaaa554253df5265a3ebc, 0x2a3540c20ec9, 0x1759555172ab2069597eca, 0x4e02bb78a3286, 0x525bb951616bdeb18c6,
0x5a157b5503ffdce92ecb, 0x52557b5551611dbdf618c6, 0x2602bb78a3e04, 0x202bb78a3e04, 0x12836a807ea4, 0x554a3ec4c81ecb, 0x2eaf2a6cac8552a12a3ecc, 0x2e072a6bb782a3ecd,
0x546aa1032f626525ece, 0x2132a6bb782a3b8f, 0x2132a6bb78a3b8f, 0xd8cc35c35a3c50, 0x3ae07a6bb78a3e2a, 0xadd9676656674391ee0ecd, 0x2e07a6bb78a3e2a, 0x4085c61b785ecd,
0x54a56a8d50d756ece, 0x2bb3ad07b02a3ecf, 0x1779750eb667434b23ed0, 0x213a6bb78a3b8f, 0x2b6b785c2b, 0x25548649b7485ea3, 0x32637fff04d74fd9fb592d1ae, 0x5256a8645507fa3282,
0x153b953f3b86ab3e3fd9fb5971ae, 0x2d307f5dbc15971ae, 0x4325552cf856a1ae033d, 0x82501d616d50004ea3, 0x209aaf9d77a3b782ae05a2, 0x54a56aaacc8aa1ae09aa, 0x26a07ebb782a31ae, 0x26a07ebb78a35a2,
0xaeeaeaaf8e654e457d820834, 0x2e07ebb782a3834, 0x2e07ebb78a35a2, 0x2a55501b2d6da6e, 0x25d0a8d50d750ebed, 0x213ebb78a3bed, 0x1b1980c35a3c15, 0x4baf6abab32a18edeb7592de2a,
0x8742ab2070e4a7ed1, 0xca85550255201acaa81212ed2, 0x405541406efd6d5c9555550b2dfcfed3, 0x26a015dbc1592de2a, 0x462c95540954da546acaa832181526, 0x64010949adaa96aaaaad555a85ed4, 0x26a015dbc1597ed3, 0x40000000000000000001baa371cf564b2adddb71fed4,
0x4d402bb782a3ed4, 0x4d402bb78a3ed5, 0x17579551432fedb1ea3ed6, 0x15318432fedb782a3ed7, 0x15318432fedb78a3ed8, 0x75c02bb782a3ed8, 0x402652a77321acaeb5fe75e30a, 0x12aa94f55559692a4cee50,
0x2e015dbc155e30a, 0x5c02bb782a330a, 0x5c02bb78a35a2, 0x2a6055dba41592d834, 0x10cbbccbfaf567d5bb2e35372de50, 0x2a6055dbc1592d569, 0x2a6055dbc1597329, 0x54c0abb782a3834,
0x36f95040bb29772dc2c, 0x526055dbc15372dc2c, 0x526055dbc1592d569, 0x526055dbc1597c2c, 0x42b3b2a0c8b7825e2a, 0x4c0abb782a3834, 0x4c0abb78a3130, 0xaa802cecaaacc836baa29a374eb7f,
0x5540166ee56641bb357d9a374ec2c, 0x2a075dbc1597329, 0x56cdd55ba170cfa9329592abb7f, 0x52075dbc1592d569, 0x53b2a0b95a85b7f, 0x52075dbc1597569, 0x2075dbc1597329, 0x17955593197d2d516a3b7f,
0x4b2007fbd4bb0, 0x1779555993c2bb516ae04da, 0x2b6aab263cb85516a3e2a, 0x36aab2aa53acaacfa932e356abe50, 0x40ebb782a62c2c, 0x36aab2aa53acaacfa932e356de50, 0x40ebb782a330a, 0x40ebb78a3286,
0x566743c4c329, 0x2b503d35dbc156d5a2, 0x56a07a6bb782a35a2, 0x296b56641f3e3692, 0x2b503f5dbc15971ae, 0x8000000000000005aa8aa12d522a546b1d, 0x2b50f35dbc1597b9a, 0x1f9180eb081c2c,
0x56a015dbc1597b9a, 0x2aef277248492652a3cd3, 0x1b04ea002a3e50, 0x560febb782a31ae, 0x15d94acca4b63b794e05a2, 0xac0abb782a3834, 0x1570cf00da3a1b, 0x2aef26fb20849b1ea3b9a,
0x248e0806bfe, 0xabad9bec9d72e73652a3b94, 0x803ebb782a31ae, 0x177b72843fe3bc15972e9, 0xaa9875f006a3968, 0xe8026bb782a32e9, 0xe806bb782a3257, 0x157973d7909a0b295955257,
0xa66566525152197f55d55a2, 0x1b3674b950027c3, 0x40d35dbc1597257, 0x400000d5ba195d97fb1dd93a5569, 0x1b30572ff6d1ea35a2, 0x81a6bb782a3257, 0x81ebb782a3257, 0x1b7575b5903a6bb1ea3569,
0xa81d45782a3834, 0x273e63903a6bb1ea3569, 0x2bb782a3569, 0x29358157d721d1dab834, 0x81ebb78a3834, 0x20febb78a3b1d, 0x202aa014201aaaaa8581b94, 0x40abb78a3130,
0x2bb78a3583, 0x8fc2c378a3b1d, 0x1531a8555590808a3b9a, 0x54aa71edb782a3b9e, 0xa9540adb782a3ba0, 0x2a5280405a3bdf, 0x152a801b782a3b9a, 0x2e0c8758081bed,
0x175555593197d2d1ea3b7f, 0x4aa71edb782a3b9e, 0x5c93ec9b785cce, 0x2a49414ffe82a3e04, 0x6dd655a3579d54b764ab60e5d, 0x1b75d91dd6655431e82ae07ff, 0x4aa13adb782a37ff, 0x1d569f469b57285b8f,
0x252b6dcad50d72ee5d, 0x9540adb782a37ff, 0x3b2aab2bad3bbfa9329597b87, 0x954e0bb782a324d, 0xb92783b7852f8, 0x12a801b782a324d, 0x154801b782a37ff, 0x46ee30a65a3b87,
0x52d05ecbfea0bb8f, 0x14801b782a37ff, 0x2aef257961764ee37f7, 0x12a801b78a3b9e, 0x14801b78a3cce, 0x6fd4067543782a3a3d, 0x4cf3a6aad0fa956de5db5bb90, 0xa540adb782a3b90,
0x14a801b782a3b9a, 0xa801b782a324d, 0x80000000000000000000000000000000003003c00d57b977555d0d74195284a656c, 0x4c69280d2900ba0, 0x424a86aa5aeaa52a92000cb1, 0xe955402fe15d75529549032a50053b, 0x2aa0142a6abe5752654a1950aa640e5d, 0x17f2accaa93fa103e72aa941df]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x412aa805fd43aeaa52a92000355, 0x20804a9aafa85d5f6ba14a9432aa971355, 0xe95540fe15d75529549032a50053b, 0x82aa0142a6abe5752654a195284a679b, 0x848b2feeaa33f757daeeaae83fea94690, 0x2a503ddb33b69015555d55dd14a6ba0, 0x14a801b78a3355, 0xa801b78a356c,
0x2f6a6faaa0a92652a379b, 0x801b782a379b, 0x2e7906aa75fd32e4ca9aa150083d, 0x80000000000038201aa6aab953570d64a195284a653b, 0x26b0127ea6b7f766aaceaa54a1d92beb83d, 0x4d60242a6b7f6aa66aeeaa54a1d92beb83d, 0x848b2feeaa337975f0daeeadb83e6eea941df, 0x16801b78a31df,
0x801b78a31df, 0x1b0cf00da3355, 0x10546a80c8151a, 0x5574a0d1552a356c, 0x1357574f8baa552652a3690, 0x26aeae38baa552652a3690, 0x1357574e8faa92652a383d, 0x26aeae17aa552652a3690,
0x26af617aa552652a3690, 0x8036fb782a383d, 0x4d3feffdaadaaae0b1d, 0x1d287fadb782a32f3, 0x4be5b50dcba2bb1d, 0x10049b782a31ae, 0xaeaa9dc966ecaa552652a32f3, 0x55ed4a14ed543782a3690,
0x153dc8eaef2f6d19aa383d, 0x75421a95b782a32f3, 0x75421adb782a32f3, 0x74a1adb782a32f3, 0xe802db782a32e9, 0x4d4213ae92652a32f3, 0x10809b782a32f6, 0x1009b782a3257,
0x1b57b055bb6b630d2a32e9, 0x107adb782a31ae, 0x10aaeaa9664edfd52482a32e9, 0x36a2ed42a90a652a32f3, 0x8554dd555a4b7ff652a32f6, 0x11edb782a31ae, 0x2db782a31ae, 0x1b782a31ae,
0x55de4a121764ee3257, 0xdb5fe1812e9, 0x809b78a3257, 0x1b78a31df, 0x82d275b7852f3, 0x10806bb78252f6, 0x82d2bb78252f3, 0x4054a5aaaaac818136d,
0x9640ebb78254a1, 0x400000000000000354fae149c292caa5690, 0x40d2eb54b6d500044ed, 0x5d55dc0cf23b71264690, 0x3a0024bdacee9872f323b19ce64265, 0x25d001242b255d7caac8cd43b4dbfd367, 0x148250d066436d595edd9a8b202702, 0x32a55090421b6acaf6d5cd55aaaa02702,
0x940b6bb7825367, 0x941ebb7825265, 0x554034aabaaa14f9a024690, 0x212ab2067b323b71264702, 0x1006bb78252f3, 0x554343564702, 0x32aaba0176564733, 0xc92ab32d277ca479b,
0x1d56caaa9532a1c6647c8, 0x41ebb78257c8, 0x2bb78252f8, 0x100cb47f7, 0x83b78257ff, 0x36f2503f1c8f6f83d, 0x17501a431e6483d, 0x1b78251ae,
0xa4578641bc, 0xaa459599db3ab75eb20690, 0xb40ebb785286, 0x2a76ae7312ab2d38a66690, 0x104104fd6762, 0x43d647d50007ff, 0x42b670a72bb7a41526, 0x5756c0abb785526,
0x32e119326155853253b2f845, 0x410015142b291d65566420a10c84c, 0x40090bba98d990dba9e547c945, 0x57540b6bb785372, 0x42ee0be1b397d80945, 0xa85dd641aaaaac8181946, 0x57541ebb78525f, 0x856c0abb785130,
0x25153ebb7851bb, 0x8541ebb785130, 0x2ee17ebb7851bb, 0x940b6bb78525f, 0x9490ebb785325, 0x941ebb785130, 0x20000000000005800d5d3e640d60c1bb, 0x1006bb785130,
0x2935426ab4b5d625f, 0x2bb785325, 0x2a1277f345, 0x1f13277f367, 0x1b7851df, 0x13bd94cac81372, 0x2051d99e55cfbba2b524, 0x15959508523b33cd9f525526,
0x15375950523b33cd9d6525526, 0x565766432936818c10583, 0xaee814c57825526, 0x2b3aaa5990c94170b7754, 0x154814c57825754, 0x42d4843a0a929d7834, 0x15034c57825524, 0x135b96c8533ca656522b754,
0x404c8050845, 0x10e814c57825526, 0xb5400f6384c, 0x9ea83cc5785341, 0x2004c57825341, 0x4c57825524, 0x2004c5785754, 0x4c5785372,
0xbdac855551860a5895, 0x12c81c578254a1, 0x1283c57825265, 0xbdca8290def8fe56520d8c6, 0x153b375041acfca6565258c6, 0x153b37501acf9ba6565258c6, 0x10ca81c578258c6, 0x17b7704399590ba6566c4945,
0x10e81c578258c6, 0x20000000001aaa5070beecac81945, 0xa64b20155763946, 0xeecbf8352aaad96d948, 0x2aa034255528aa31dea8f5e963, 0x16821c5782a3948, 0x2aa00b2555282aa354ea87555e963, 0x2aa52d555565aa02a1e,
0x1681c5782a330a, 0x1681c578251bc, 0xabeb95eda181814a1, 0x20000000000b6b91ed7858c6, 0x200c5782a330a, 0x200c578252f3, 0x5e6d410d2494ad30a, 0x5c6a083df90564ee3569,
0x5c6a08359f90564e54569, 0x5c22dfa7055e67c9, 0x2f6aaa15554f715e68c6, 0x14b5400173d948, 0x1681c57851bc, 0x2ae385239efe5642ad286, 0x85522a87715e6569, 0xbcd9bc0016d7c9,
0x800d92972aab2d51a148c6, 0x200c5785130, 0x554016766565752aebaafb3e811bc, 0x2aa00a73722a5546a737075251bc, 0x2f554cb7f40d2a0b1bc, 0xaa80297555209855e67281286, 0x9a1c578251bc, 0x1550059fb554ab46a9739f281963,
0x1993c1acf9ba65652a3963, 0x21c57825945, 0x23955593ab21d1e5963, 0x32aa12d55556532181a68, 0x1975568f590ba67525a6e, 0x1552aa802975544985532a04b05, 0x100c57825260, 0x83c578257c8,
0x4578257c8, 0x4003d54014c7aaa94c8d53a0e1945, 0xaa802a65545aaaaa832181b1d, 0x100c5785945, 0x415785b56, 0x3a9785b6c, 0x45785325, 0x100564a0ac81b6c,
0x40bab7825b9a, 0x812f254cac81bdc, 0x2b7825946, 0x100000000006eaaccc864ad7f952952a70b6c, 0x1d5d9935b6ffbf9bdf952a70583, 0x10b41ee7202b6c, 0x6f4c2a3fdabf9bdf952b0bdc, 0x1b72ca4d4cab752a70bf0,
0x21d55971fed5fcdefe752b0bf0, 0x9e197fa4dce4fa95dbc0e, 0x8c2b211d6efcdefe752b0c0e, 0xe81477825bdc, 0xab807529aa0bbf0, 0x100477825c0e, 0x1681477825a3d, 0x81477825a3d,
0x15372a433aa176525b9a, 0x47782562d, 0x21d0bf856525949ce5a3d, 0x10a949bf03b9a, 0x46b2ab207a1707525bd5, 0xe80b7825a3d, 0x10077825260, 0x1782562d,
0x270aaaa373ba655e67c8, 0x1785569, 0x554143756d5555406a046ea37c8, 0xcecdf80556de4b7537bc0e, 0x332b29040aadbc8153f0bc0e, 0x1b682d4081c20, 0xce8d404509ea3c2b, 0xce8c14509ea3c2b,
0x1550505999f9557bc6aa0852a62c77, 0x333a71e6bb7125c8a, 0x199db9501fdb1ea37c8, 0x333a71e6bb1e57c8, 0x33a71e6bb1e5279, 0x332aaa91ebb712a3279, 0x21770129ac081be2, 0x1501aaa075c0c77]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x20d6c802c8a, 0xcc82086806aaab235b204cb1, 0x320ab20a01aaaac80381b46, 0x12a942aaa828086aaab21483fd40cce, 0x86aaa828086aaab21483fd410cce, 0x420c8dc3403555590bfdb2a02cb1, 0x9e003ab21d4db204cd3, 0x2aa255563fce8,
0x112902d010d55567552fed555175410184, 0x10014355559d6baaa99dd557e7e554013a, 0x224ab20a01aaaac802900184, 0x40aaa40b40435555924ad554a4521c7, 0x333ae06b26bb1e513a, 0x2ff3f0155b2425b1c7, 0x100132aaba163b95156625b4, 0x7429485d03f4d688,
0x3332a3707abb1ea31c7, 0x66740a6bb1e513a, 0x6740a6bb1e51c7, 0xce814c51e5279, 0x66541a6bb1e55b4, 0xd9614d7604689, 0xc8026bb1e55b4, 0x19004c51e55b4,
0x75554e3cc51e57c8, 0x9554a0cc82905a3834, 0x2b2ba903a6b757125c2b, 0xa9dac8559142d01cb1, 0x19480054ee5a0564ceeaaa022cce, 0x177955bf0645d0437554abce8, 0x1d559b1fa6bb1e5cce, 0x2159b1fa6bb1e59aa,
0x42b36166bb1e59aa, 0x14874329d6d9bb63c94, 0x2eeaaaba16bb3c2a3cce, 0x85640a6bb1e59aa, 0x2bba13a6b751e5c2b, 0x2bba13a6bb1e5c2b, 0x800000000000006e811fcd7601b1c1, 0x1497ca086835,
0x8740a6bb1e513a, 0x46aaaab6708ed48ea324d, 0x740a6bb1e513a, 0x74274c51e51c7, 0x1000000000000000f00000030ca43a7657eb4b2f6, 0xe814c51e513a, 0x134329286a042f6, 0x8174c51e51c7,
0x65abaa528e042f8, 0x1004c51e57c1, 0x10000000000000002280067c4, 0xb92f08be04c2b, 0xa5aa6e98a04c94, 0xc94274c51e5cce, 0x1928214c51e5ce8, 0x190a814c51e5cce,
0x192814c51e5d24, 0x16814c51e5341, 0x6ded53299906063d30, 0x10a8214c51e5ce8, 0x10a814c51e5ce8, 0x2b6e093b6d1e5d30, 0x12814c51e5d24, 0x572a948edb0aa388c,
0x814c51e5c2d, 0xcbd86e98a04d30, 0x1908a14c51e5d36, 0x190824c51e5267, 0xe8542064c55c83219, 0x10824c51e5219, 0x1024c51e5267, 0x4c51e51c1,
0xc85410e7f1ae0b524, 0xaa9494942aaa04e65a2, 0x6674f25e982a048b5, 0xa8a10016f2950da000c2d, 0x10cabaeaaca966d902b7ccd, 0xaec9405225523cce, 0x5a0233c0611320640ce8, 0x10cabaeaae966d902b77c8,
0xccca9c1e98a045a2, 0x3a1496fa6b750f57c8, 0x549680ae8d5555cd655233d687eaa548b5, 0x2016e968d259568b3a6261, 0x32990500d55564132a1500184, 0x100f357c325500877, 0x5a3554192816102000584, 0x16815492c8992c36fb0281be5,
0xeedacbbea467a1950b542184, 0x402aa4b4043555590a4a17eaa541d1, 0x41ab40b40355559d695b204247, 0x81682a5d5555cf55256c932aaa541d1, 0x21603544c802261, 0x80434043555590a96e4db21422f7, 0xccca84e98a04184, 0x199950298a041d1,
0x19950298a04247, 0x10c9ac698a042f7, 0x1495a5977a8397d5572f9, 0x155955327d6674cea0e6584, 0x5546a4a95752f415a2, 0xccc86e98a04184, 0xccc824cfe04584, 0x19990498a04584,
0xa82180009556845a2, 0x329000541254e954c84284, 0x20000020000000000007002a9dabfac9cc8320ac853a9258e, 0x55674d28000057c8, 0x40000040000008000003acafb8049e955741aab20031a, 0x7f54ab2061ba927c8, 0x1d000eced5d55ddee56f22b8d3a9210b, 0x93a78c2c550004253,
0x1d000eced5d55ddee56f22a53a9210b, 0x85200109295407494292253, 0x329002aca8216b846ea90031a, 0xcc961e98a0410b, 0x2a1b95415024b21e59004253, 0x564015babf319a95cf415f184e1253, 0x3a006caa84dcdf4d57e0aa643a6253, 0x815280cb64b21e81a10425b,
0x1d01b2d0d664aa59d6c85aba1625b, 0xcc86e98a04253, 0xfbd41501a0a9ecd7eae51aa66f4125b, 0xb552002b4001c1631a, 0x32928eb0050f283dc162ce, 0xce8ab3a06940f5004370, 0x10865deb29501b3aa928caaab39cead6562, 0x1b000000000000000000000030400123c040dc1681f,
0x41908a501914b260e802416820, 0x32951a020a820b552c84821, 0x1590004ed65472e5aefcdaa4676154b562, 0xca5468082ba505aa5e192b833, 0x1000ee554272e5aefcdaa4b66a3b2ce, 0x199183982a041f1, 0x1b5846a48072ce, 0x100000000000200000058040cb8106aa9baa653d,
0xaaa865dcb0acd54db354fb562, 0x19904982a04820, 0x1990498a04584, 0x7f43ccfe04833, 0x1902e98a04689, 0x19b0398a04833, 0x320098a04689, 0x210498a04219,
0x20498a0483b, 0x66d614cfe0483c, 0xc8a4e98a0483c, 0x131a801eaae3877, 0xc86e98a041c7, 0x1914298a0483c, 0xeaca9c798a04137, 0x292677c71fa523754,
0x10ca9c798a048a3, 0x40de4cfea028a9, 0xaca9c798a04137, 0x239502298a048b5, 0xca9c798a04137, 0x1950298a04137, 0xc824cf6a0425b, 0x744a7c32ef412f8,
0xa7d72153421820, 0x100000000000200000034813bb2fd00381311, 0x80000080000010000001a4004276aa6fd5df4fac9a4b66ae3257, 0x42d4ee9321534212f8, 0xc824cfe04257, 0x190498a0425b, 0x20098a042f7, 0x98a042f8,
0x10338e04311, 0x195557d28e525f1ea62372, 0x15b68e504281584, 0x6655c11b53e04372, 0x2ab2aab6752653e0a265e, 0xcaaabaaaebe8525f1ea322f, 0x65555c13d3e0a265e, 0x56da2e53e047c1,
0x6655c13d3e0422f, 0xacaaa824e8e0a2723, 0xcaaa824e8e0a2724, 0x19500b2a03e2821, 0x565556d4b0e82e0a2372, 0x55544a4a95705ba28a9, 0xaeadaaacad9a95b13a28b5, 0x84eebaaeadfd94135587a19,
0x565556d45e82e0a2372, 0xc801297555555b3394bea04a19, 0x800150abaaacad9a5557517621d9, 0x565556d45e8e0a21d9, 0x10aa8476682e041f1, 0x2ab2aaba3b353e0a2372, 0xacaaa84e8e0a21d9, 0xcaaa84e8e0a21d9,
0x5c60efc056d65e, 0xcca84e8e0a2723, 0xcaaa84e82e0454e, 0xcaaa84e8e0454e, 0xcca84e8e04724, 0x54ee54175c8307aa38a9, 0x42aa1b874d913aa0b8b5, 0xa4002a7eab6a90f5f2044f4,
0xdebe82ab2f9243aa0b6f, 0x12abebfcadddf271840b6f, 0x21557d7f0dddf271840b6f, 0x3aaaa19f5a5c0ca7bc4, 0xeaaa8e1e8e044f4, 0x2a7eaf79353e0c0bb6f, 0x159fb48525502efb60b9d, 0x75557c5e8e04657,
0x925007860006dd484b, 0x10aa94e56c6b4cb92d7bb9d, 0x1007d3d575f22420bc4, 0xa400957d7082eef55525dc04a6, 0xeaaa84e86a044a6, 0x1d5550c932175ec94a591b6e, 0x32ad0115a00795684b79, 0xeaaa84e8e044a6,
0x4db794953e0c0b4f4, 0x5542b272c3392a62b6e, 0xaaa814e8e04b6e, 0xaaa84e8e04468, 0xca84e8e04853, 0x42ae4fece80a58a9, 0xaa961e8e04b6e, 0xcc961e8e0a2723]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0xcc961e8e0410b, 0x17d73d0020662723, 0xa94baa1225a389b, 0xc961e8e04bc4, 0x66554c0ff1ea62be3, 0x1559553d7a4df1ea3238, 0x665542d3417587b75, 0xaacaa86e8e04238,
0xbcabe8011ea36e2, 0xccaa86e8e04184, 0x54fd4f47e8e048a9, 0x10aa846e82e04be5, 0x54fd4cb353e0a2b6f, 0xaeaa86e8e04238, 0xfaa9eb80052a38a9, 0x954c69353e0a2b6f,
0x10aa86e8e04184, 0xaa86e8e04238, 0xacc86e8e04253, 0xcc86e8e04724, 0xa9dc98f5416063724, 0xec86e8e04253, 0xc86e8e240be5, 0x525999353e0a2c28,
0xc86e8e041c7, 0x85665eb282e04238, 0xaaaaaacd8c37d7b55b12ea62102, 0x2ab2b32d0976a127253, 0x1550033a84f2490b410be5, 0xaa9600a1b48654f0e8108d3, 0xb521292a901075dd5006c38, 0xaa8e0032ab20d55f204114,
0x10a292a901075dd50581b77, 0x665557d278e04102, 0xccaaa8e78e04114, 0x2febea30df1ea0b341, 0x17f5f386f8f537b571, 0x85557d278e0a28d3, 0xa4a7061a935db77, 0x2951bfadc6ed07aa70be5,
0x65aa08292400e2a84c38, 0x8000000000000000072955141a00794c8a2c38, 0xaa6410404016a900c39, 0x152a84dcd641974bc89d7bb9e, 0x219006104bc5, 0x8656646c8e4810be5, 0x54b07d2ad9dd5954fc38, 0x8555473c713a2b77,
0x10aaa8e78e0a2571, 0x10aaa8e78e047a4, 0x56564194b850da5b9e, 0x1995550428e04b9e, 0x10aaaf8c28e04341, 0x42aba095a1a5597be5, 0xaa828285556d567de3768d25597bdc, 0x332aa19f5c7913aa0bc38,
0xccaaadaaeda5c6d71ea62ae7, 0xaacaaaf838e0a2372, 0x10aaacd9de371d965597657, 0x4005408c20a19, 0x10014de5555e1c72c7ae7, 0xccaaaf838e0a2102, 0x10aaaf838e0a2102, 0x64202ae3289fb54d1d9,
0x85557c1c7346372, 0x10aaaf838e04341, 0x199555028e0c3372, 0x199555028e04114, 0x215550282e0a21d1, 0xaeaaacc99d2e377db2caa31f1, 0x15d5559930a91d8c59597372, 0x42aab2286e393e7aa054e,
0x42aab20ee393e7aa0309, 0xaeaaac868e0a21f1, 0x15d555028e0a21f1, 0x493ba491d9ec93372, 0x10aaacaa99d2e37b9b2caa624a6, 0x8555664cef1bdaad837759754e, 0x85554e3c713a2309, 0x10aaa9c78e0a2309,
0x21555028e0a21d1, 0x15083c0861f1, 0x21555028e04114, 0x17d75b51badc65f1ea0b309, 0x5f5ca6a07f07aa0b468, 0x46eb72507d3e0c0b4a6, 0x10ca8e78e04309, 0x1dd54ccbfd3e01b4a6,
0x2195028e04468, 0x10aa9678e044a6, 0x855fda9282e300b54e, 0x21551838e0a2102, 0x21551838e04341, 0x2155048e0a2102, 0x21551428e01b1d1, 0x21551428e041d1,
0x2155048e04184, 0xbd9b992b486063341, 0x10c8253e0a2102, 0x86563d3e01b4a6, 0x10c8253e01b4a6, 0x10c8253e044a6, 0x219048e041c7, 0x116b7f4f8e4f5b341,
0x1003665473d3e0410b, 0x1000b2be93d3e0410b, 0x32be93d3e0422f, 0x64693d3e0454e, 0x152c1f4bc8e5275b341, 0x65473d3e0422f, 0x64b3d3e04257, 0x1519d56be55f1c962309,
0xcaf838e0a210b, 0x195028e0e1309, 0x252a56be55f1c87341, 0x195028e0410b, 0x19048e04137, 0x130538e041c7, 0x10ac8e78e0422f, 0x9f5521225212b238,
0xac8e78e0424d, 0x21748c04e04257, 0x10ac8147587114, 0x14a41690022f, 0x159028e04114, 0xa8353e0425b, 0x3a50a554864bb0cad309, 0x15068e04309,
0x10538e041c7, 0x4a0000000000000000c5548001341, 0x10000000000000000612aa7ca00054e, 0x5a15519542b2b924ee50185, 0x17b35719554aa32bc92777b185, 0x2f66ae32a9d2b91ea62030, 0xe8e78e04030, 0x1d1408e0a2185,
0x1d0c18e0424d, 0x1d028e04030, 0x2008e04030, 0x138e04185, 0xaa8153e01b54e, 0xaa8153e0456c, 0x155028e04571, 0x336ef70a9f0577583,
0x336e2854facb775e8, 0x46e2854facb77657, 0x336ef70a9f5962102, 0x66dc50a9f5962102, 0xa5410a9f5962583, 0xa5410a9f587583, 0xcbab8a152a05a625e8, 0x14a82153e04468,
0xa82153e04468, 0xdbc32a805583, 0x15028e04468, 0xea8a147584b583, 0x675450a9f587657, 0x95450a9f5871d1, 0x151428e90002c, 0xa8a153e041d1,
0x12a8253e04184, 0xa8253e041d1, 0x15048e0402c, 0x85e2c7587571, 0x84129f584b102, 0x84129f587102, 0x4129f587571, 0x8253e044f4,
0x1048e04137, 0x12862d3e04311, 0x831e9f2dc4468, 0x128353e01b468, 0x128353e04583, 0x862d3e04311, 0x851e9f2c75e8, 0x8353e01b468,
0x8353e041d1, 0x53e044f4, 0x8e04137, 0x4979fe044f4, 0xcaaa821cfe063247, 0xbb86e1cfe04583, 0x755410e7f5923219, 0x655541125f1ea35e8,
0xaca9290be04657, 0x6555410df592310b, 0x5dd556e24be0635e8, 0xa820f1ea365e, 0x755410df592356c, 0x65656e1cfe0635e8, 0x2f579d6a8273f9d5ee56b5, 0x656410e7f58aa3279,
0x656410e7f59236b5, 0x450e84a01ed6723, 0xaa80d50ac842a01ed6755, 0x76410e7f58aa0b756, 0x76410e7f58aa3756, 0xbcd326757, 0x76410e7f5923219, 0x32b2757125f1ea37a4,
0x1d3749b899df1ea37c1, 0x32a6eb7125f1ea37a4, 0x32b2775125f1ea37c1, 0x3a282efac6eb468, 0x656410df58aa310b, 0x5dcc170df1e5468, 0x2eefb0df1e556f, 0x76410df58aa3468,
0x2b32252d75866756, 0x76410df592356c, 0x4dd765329382a2407a4, 0x5d5656e09c51ea37c1, 0x2aa03664cf2a594babc67017ca, 0xbbd65641617011df, 0x55406c8aaa54ada8119aa380e, 0x2b2b70e7f58aa31df,
0x56410e7f58aa313a, 0x7d540525f58aa0b1bc, 0x2b2b70df58aa31bc, 0x56410df58aa31bc, 0x6410df58aa31df, 0x555410e7f5923131, 0x56410e7f5923131, 0x56410df592313a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x6410df59231bc, 0x2000000a850e7f1c820f1da, 0x10000015fc10e7f1c8e41df, 0x76410df587247, 0x6410df587279, 0x655c30e7f1ea330a, 0x555490e7f5866468, 0x65490e7f5923468,
0xbca861be0454e, 0x7490e7f5923219, 0x6549485f58aa35e8, 0x65490df58aa310b, 0x32a4a419df586630a, 0x55549485f592330a, 0x6549485f592330a, 0x65490df592310b,
0xba80f1ea330a, 0x1041560635e8, 0x2fa1a65253d1ae3102, 0xbbb86904be063102, 0x7490df592356c, 0x954c60df58aa3184, 0x9a103bcc692f689, 0x175bd38275d8d79556b5,
0x10019595992a943ca9aa1054002e, 0x13c09528caa000066e, 0x5d55c304e2acfae36b5, 0x5490e7f5923468, 0x4326308299df592a14a6, 0x5490df592310b, 0x490df5923184, 0xca920b16a51bc,
0x7490e7f58a525b, 0x850533be0244a6, 0x7490df58a556f, 0xa8104e7f58e4583, 0x7490e7f587219, 0x7490df58725b, 0xbfa94209c558a641c1, 0xbfa94208b58a64265,
0x7419903aac3b2f56f, 0x1d2403c21d6b5, 0x755a104e7f586a456f, 0x15d6877409ba53b2f6e2, 0x429d2459be7616e5, 0x5490e7f5872f7, 0xb9f4a7b235d3594646e6, 0xb9f4a7b27d359464752,
0x4bd2e874a7b27f586a4756, 0x16bb874a7b235f586a46e6, 0x16bb874a7b27f586a46e6, 0x490e7f5871c1, 0xb8ca04ce5f586a4571, 0x10b40177e06e6, 0x490df5871dc, 0xe921be0631d1,
0x101ff152a3265, 0xca94a1a14aa54f4, 0xcaa42095260caaa3756, 0x654aa104aa53f152aa179a, 0x5d5546e105252746eaa17c1, 0x55552104aa50a752aa179a, 0x5d646e10ff146ea37c1, 0x5652104aa150a746ea627c9,
0x55552104aa50a752a3756, 0x55552105250a752a3756, 0x5d5546a0d252746eaa17ca, 0x5554904aa150a746eaa179a, 0x5554904aa50a746eaa1816, 0x43194fd214ddcd833, 0x17951a8fa550a9fa5eea6283b, 0x5554904aa150a746ea379a,
0x5554904aa50a746ea379a, 0x179530a8fa3729fa45535ab7c9, 0x5554905250a746ea627c9, 0x5554905250a746ea379a, 0x5554905250a752a3756, 0x13750b3a97f0a5eea37c9, 0x654905250a752a37c9, 0xa9bc820a42a1146ea37ca,
0xa9b8ce0a4a1146ea37ca, 0x564905250a746ea379a, 0x1d295e5d7f6f251816, 0x15909faa74aa17f12aa62816, 0x5f4603f1aa3833, 0x5d4dc22468d7e83b, 0x56467052150a752a37ca, 0x1d294beea7bbf3816,
0xb75ba550a8aa0aceed83c, 0x2ea6e50a550a87dd74aaa3816, 0x2ea6e0675522957ea6283c, 0x7c23770fad234d853, 0x364a9423770f963554d853, 0x5649052150a752a3756, 0x564905250a752a3756, 0x74905250a752a37c9,
0x80000000002ea9bdd9436dd3aa556d7ca, 0x2577042a006abe5853, 0x1000000000025d53729436dd3aa556d7ca, 0x564a5046b0a74aaa34f4, 0x1d59992a8236cb8aaf6aa137ca, 0x214921dca54adfd83c, 0xeaccc855411b65c557b556d7ca, 0xaccc855411aa7c5bb556d7ca,
0x5649046b0a74aaa37ca, 0x5d4dc907b652846ea3870, 0x800000000000000000037564a54ad61146ea389d, 0x5649046b0a752a379a, 0x5649759ce114aaa3870, 0x2ea6e4a4b2bf146ea37c1, 0x564904d0a752a37c1, 0x4ec906a70a752a389d,
0x74904d0a752a37c9, 0x10e2aa9543a494abb974c8a2, 0x2b3aaa550e8d66d4ffdc55570cc8a3, 0x5d4dca52e8d46a1482aa38a3, 0xae941aa03a1c8a5, 0xa84cac6a6aaedd7b969c8b5, 0xaa9b949d1acda85367556d8d3, 0x5543f2e8d6e54e5c3db96d8b5,
0x5564afe5d1adca9f867556d8b5, 0x2a6e529746a350a41556d8a5, 0xa84acc82a121e8b5, 0x54dca52e8d46a1482aa38a3, 0xacbe806105aa38d3, 0x5666ce08d470d6aa18e9, 0xa942e9c6a50a1e8fa, 0x54dc92e8d46a1482aa3901,
0xa9b9208d46a1482aa389f, 0x1505d1accb85367556d968, 0x85d36fb1d9a8, 0xac95f7a350b85367556d9aa, 0x2a6e529746a70a41556d8a5, 0x3a0ba3d9085b5553e254, 0x564a4e8d665eecb295553bb968, 0x2aaa31a4fb934e9aa,
0x567649d1accb854b29555e968, 0x1fb0eca76ecb29d3bba3d, 0x54dca52e8d4e1482aa38a5, 0xa9b8ce08d42e148aa379a, 0xa9b9208d4e1482aa379a, 0x52f2434d8a5, 0x2a6e12370a8536b56d8e9, 0xa9b9af851b854d6d4aaad55bb968,
0x2a6e529747b6a1482aaa1a3d, 0xe9400975ae2a4b, 0x2a6e529747b6a1482aa3a3d, 0x200000000000003d4dca4e8de654fd4aad5553e968, 0x400000000000007a9b949d1bcca854aad5553e968, 0x54dca52e8cea1482aa34f4, 0x54dc7b65d1bbda855a9555e8a3, 0x54dd65f7fca84ab29574bb968,
0x54dc92e8cea1482aa34f4, 0xa9b9208cea1482aa34f7, 0xafdc568014fc, 0xa9bcefb94ec7e1f61c57f, 0x153724ba37f70867556d89f, 0x54dc92e8d61482aa34f4, 0xa9b9208d61482aa34f7, 0x2aaa49746a726cea589f,
0xbaaa983d25a9bdb5575b8a3, 0xac9208d4e1482aa389f, 0x8000000000000000d22aa456d8e4, 0x400000000000002dc80e9baa0238e9, 0x2aaa3746e50a6ceaa3968, 0x8000000000000000000003aaa812cfbcca85367555ea3d, 0x2aaa12372dba6ceaa3a65, 0xac9208d61482aa37ca,
0x20000000000000001e1c089f, 0xa9b925d3cdadba4556d968, 0x153724ba79b5b748aa3968, 0x15dd02b253085d36b56da65, 0x1d00b2a2c8e10a7f, 0x557740ac94fe6dd2aa95594bae7, 0x555676495929fcabba5552aa0bb16, 0x86564d95007b6e,
0x55676495929fcabba95552aa0bb16, 0xaaee8215929fcdba5552aa0bae7, 0x14aa8951806b6f, 0x42d6a8aaa9f5bb75, 0x153724ba79fb748aa3b16, 0x200000fd4c96d2000b77, 0xa9b92feb273dba4557c870, 0x2a6e49564e35b748aa3870,
0x2a6e49564e7b748aa355e, 0x105d9785d36f7c870, 0x7e74ee09beeea84b6bd1bb311, 0x2a6e4974e7b748aa3311, 0x1dd043a1065552ad3dd55e, 0x5212aa7ca0008fa, 0x400ba0850901, 0x9baac9db6774df7775b2d972c968,
0x54dc92e9ce148aa355e, 0x5e422aee95405549c79a, 0x5e4a759d95405549c79a, 0x336e2aee95405549c968, 0xaaa964b2ee76550777a71bda65, 0x1559d92ceea4a148aa3a65, 0x1559d6ceea4a148aa3a65, 0x54dc92e9a148aa34f4,
0xa9b9209a148aa34f7, 0x80000000000800002e47e59d3b3b6fcb66351b9c756, 0x85290bb8177a1a65, 0x2ea494c0090cad3, 0x400000eb2094cb2801ae7, 0x2b24974dd548aa3756, 0xaaa8dd2a6dd36b57cae7, 0x373a3979dd3d801b16,
0x2161c002da50b90, 0x1530700d555554f90801561, 0x1015a2ca843950002b9d, 0x5a03a8b552801b9e, 0x8240aca81b3435a50bc4, 0x800000000000030595555adadbb54ef5752a7b537b49a, 0x4243676e555cf5cec2a76d1323bdc, 0x566412e9a148aa349a,
0x32aaa5484dd0a6d6a0bb16, 0x655a537d6a9daca82c9eeebe0, 0x56492e9a148aa349a, 0x32a2fca90a6d6a0ba7f, 0x19531e549dd0a6dcaa3ae7, 0xac9209a148aa34f7, 0x169a08067c1, 0x800003e532083ba4d827ca]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x65492e952148aa0bae7, 0x9ba8dd2a6dd36b57c7ca, 0x65492e952148aa37ca, 0x64dc085a1d26ceaa3b16, 0x2242d739329bd1bbe0, 0x366ea6874e72652aa0bbe3, 0x9ba9baba7bd296ceaa3be3, 0x4dd4d0fbe542abab6b55bbb16,
0x13751ba35dba6d6a3b16, 0x65492e9a148aa3b16, 0x944e94c6552842aa3be3, 0x15d1ab73bd50955cea5be5, 0xaee81d29dea84aae75b2ebe5, 0x200000000000002d4ed640ac94ce152a82a0bbf0, 0x7492e952148aa3a15, 0x4000000d5ee41d5d9fb950a6d6a0bbe5,
0x157b9075767ef6dd36b575bbe5, 0x12c81d93dd36f74cbf0, 0x7492e9a148aa3b16, 0x332a550fcaa50a6d6a3a7f, 0xe9209a148aa37c9, 0x80000000000000f08b271e020ba7f, 0x854c5d9e482a2bc02, 0x2aaa36cf2415f0bbc0e,
0x200000000000003d55499d052148aa0bae7, 0xcc8b273a6dd2aeb56dc1d, 0x1db1a86e9b7abebdc22, 0xca933a0a6dd36b569c7ca, 0x2aaa4ce8290a6d6a37ca, 0x5554928290a6d6a37ca, 0x4000000000000078452da4e11aa0bae7, 0xbb8533b636dba55aa12bc1d,
0x17731ca72733dba6d612bc23, 0xa9b98e539399edd36b7bbc23, 0x3a63955ce60f50fbbc24, 0x5649282670a6d6a0bbe0, 0x2eea2941338536b56dc23, 0x2b2678d4e90a9455595c28, 0x15924a099edd36b5d5c28, 0x2727305d36f571dc38,
0x15926ec133dba6d6a3c23, 0x2b2494133dba6d6a3c23, 0x5649282670a6d6a355e, 0x800000000000000000003d7452d8f0d6a0ba7f, 0x800000000000003bb98f3b63552dba55aa12bbe0, 0x100000000000000753731ca72752dba955aa12bbe0, 0x153731cb6752dba6d612bbe0, 0x2b249414dba6d6a0ba7f,
0x2b249414dba6d6a38d3, 0x564928290a6d6a34f4, 0x56c79519d2487a6b, 0x15902537d552dba6d6a3a7f, 0x56490a90a6d6a3a7f, 0x150203a1152a3be0, 0x555492867b748aa37ca, 0x216a5000c28,
0x27c9dc9a4170d6a0bc39, 0x1533e76caa7b748aa0bc44, 0x2a6796caa7b748aa0bc44, 0x2a67c9cabb70eca3c39, 0x556c706b72a4942a32c48, 0xa9c8e5bb9351a9215d556dc48, 0x56492867b748aa3311, 0xac9250ce148aa355e,
0x2aaa62ecb524157e756, 0xbb98f3b2634adba55aa12b7ca, 0x2b24ce89b748aa37ca, 0x26e1364c6d24155d2ba74, 0x400000000000001de74496a48a2bc1d, 0x400000000000007800bdc9cbaa9b66ddfdeca90822100, 0x2b24944dba455d5283, 0x5649289b748aa3283,
0xac92512148aa3288, 0xac921ce148aa3311, 0x15917a572dba6d6a34f4, 0xac921a148aa3311, 0xe8b4c8074f4, 0x9832d9cce148aa36a8, 0x7492bb4e148aa36ae, 0xaecec80b251756,
0xe9250ce148aa36a8, 0x9832d9d2148aa37ca, 0xe925706148aa389d, 0xe92512148aa3288, 0xe921a148aa3311, 0x36174e3b8d3, 0x565452e95214c823a3d, 0x565452e95214923a66,
0x56492e95214c823a3d, 0x326eeca4fd2ed797a6b, 0x56492e95214923a3d, 0x190cebba54a97e62ca6b, 0x9d42e108213e6a74, 0xaaca8b3bbaa1d0a6de3a86, 0x6e4beb4bf801a87, 0x159514bbaa1d0a6de3a86,
0x100000000000e59d766fd2138c21a92, 0x159514ba7bd0a6de3a92, 0x260c8f75fc0ba1ae7, 0x3610af46b61295caeb, 0x564c72eebadeeb41d2bcbe0, 0x215fee8fc0215cc0e, 0xc87fba3f4a97e62cc0e, 0x15fee81295cc23,
0xa98c95081a93c39, 0x15924ba7bd0a6de3be0, 0x159514bba5d0a6de3926, 0x2b2a29741d0a6de3879, 0xd84361d1bce925f77c926, 0x564c72eebbceeb41377c926, 0x2a632556e0a86f0eda66, 0x2b249741d0a6de3926,
0x56492e83a14923a66, 0x842bd55001ca6b, 0x260ad665417e3ca86, 0x3610af66c1e15ca87, 0x7564c72aaacc9af55337e62ca86, 0x6c215ecd804ca6b, 0x7564c7ef76a505f657ffa87, 0x2b24974e70a6de3a86,
0xcddb8572a372932b77ca87, 0x2b24974d0a6de3a87, 0x2f0b9564e7326e521c0e, 0x564372e9ce14920bc0e, 0x1000000000000000000025646303f2654e3bc44, 0x20000000000000000000681ee915c2e0bc48, 0xaaced266dccfb3ee3c4e, 0x564672e9ce14920bc44,
0x56492e9ce14920bc0e, 0x1b085d002e2cc56, 0xaa8029542a59d55f55539fa6554293c62, 0xac854a57acda84ab2afe66c62, 0x56492e9ce1492355e, 0x3a130b9555525326cee3a86, 0x2b228a377f31cdd6e0bc0e, 0x177748aa96dc6f,
0xa9412ac9a60e521c72, 0x564672e9a14920ba86, 0x8ddfcffef4ee3c0e, 0x56492e9a1492349a, 0xac93afe6e8dd2bc8e2, 0xac9209a149234f7, 0x13b19ca1dee8dd2bca3d, 0xcaa64b6914504a86,
0x1f01591c32000a87, 0x3fab325b0cc81a2cc44, 0x43c8565b61901426c4e, 0x575664b2309c1c22cc4e, 0xcbfc02c293c75, 0x1b31801293c7d, 0x9d97dca1db4bf377cc82, 0x2a76a12c8dc2177d03e2cc84,
0x2a76a12ade7ef754df77cc8e, 0x5a1a6356d8d6465d590a806339, 0x2d0d5b75b1dc82aa5d6a80629a, 0x1d514aee7bd0a6de329a, 0x1d24aee7bd0a6de3339, 0x1d24ba7bd0a6de333c, 0x3a4974f7a14923a92, 0x13b293a79f0a6d2e3be0,
0x5674a9b2d866c82, 0x74a52e9ce14923be0, 0x7492e9ce1492355e, 0x17f096ecec1097f2abc710, 0x11a1e09f410801a5b, 0x1d5096ecd5c1d0a6de3710, 0xcd8d50841ce2dbe0, 0x36a129542196877ee51be0,
0x4000000000000001e6ff7d0ba0ce36c44, 0x3aa1295dc1d0a6de329a, 0x3a5295dc1d0a6de329a, 0x3a529741d0a6de329a, 0x260c074281339, 0xb43a4516e3710, 0x7492e83a14923a92, 0x546a83e526ae7,
0x7492e9a1492349a, 0xe9209a149234f7, 0x54c63cf09a552f55e, 0x4ec979e116e355e, 0x55649d0bba05b16, 0x14aec32d2853276554dbe0, 0x2aa15534b21d24ba66c0e, 0x7492890a6de3288,
0x540bcf0a74ee349a, 0xe921a1492349a, 0x150555421e814554be0, 0x19b24ba99d0a6d2e3be0, 0x1b24ba99d0a6d2e3be0, 0x1b5513b3e386f69cc0e, 0x3649741d0a6d2e333c, 0x1189d94e9cba8541d3ebe0,
0x15b512ee99d0a6d6a3be0, 0x15b1aee99d0a6d6a3c82, 0x15b1ba99d0a6d6a3c82, 0x1f512ee71d326b56dc0e, 0x954141d0a9455570ec94, 0xa8a5773de854aad5553ec94, 0x65d43ee02d0d6a3cb4, 0xa84a52dade8536b534e6a8,
0x1b514aee3fd0a6de36a8, 0xda84a5d2ee8536f34e29a, 0x36a295dc1d0a6de329a, 0x36495dc1d0a6de36a8, 0x3649741d0a6de3be0, 0x2b635dc1d0a74ee3c82, 0x6c92bb83a149236a8, 0x6c92e83a149238a9,
0x1d2800266a92, 0xb932db50ec82, 0xd92083a14923922, 0x36a295c7d0a6d2e333c, 0x6d452b8fa1486e3cb6, 0x15b51363d326b56da4c, 0x36aa106785329555ecbc, 0x2eaa29459d0a6d6a3cbd,
0x1b514aef9d0a6de3cbd, 0x157551369385329555ecbe, 0x36a295c7d0a6de333c, 0x6d452b8fa149236ae, 0x95401e6c50, 0x6c92b8fa14923cb6, 0x74a1ad166cbd, 0x100000000000000000acaae86e61b52af656dcbe]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x6c929ba14923cbe, 0xd9203a14923cbf, 0x5f455b83a4826e3cc2, 0x5f455b83a1486e3cc2, 0x1f51ee35326b56dc0e, 0x170754f801ccb, 0x1778061485ccd, 0x2aa2adc1d0a6de3c94,
0x2a2adc1d0a6de329a, 0x5455b83a1492329a, 0x200000000000000000000df51367d6a6d2e36a8, 0x400000000000000000001bea26cfad486e3879, 0x1f51367485326b56da66, 0x200000000000000000000b3b5550b67dd0a6de3c94, 0x400000000000000000000b514b67dd0a6de333c, 0x54558fa1492329a,
0x4bad486e0b33c, 0x21906efe9b7d826a8, 0x5ec75b83a1492333c, 0x2eab326d9f5bf77a352ad6ae, 0x175599166cfba1486e36ae, 0x2f21494e4eb2155ce31d879, 0x12563e8536f6da66, 0x24ac7d0a6de3a66,
0x4958fa14923c22, 0x2e0b2a0e8536fb6c38, 0x400000000000000000000034b554b23dc6e3c94, 0x2000000000000000000000b65528cf4a86e9b2ccb6, 0x40400122ccbc, 0x1d496e01422ccc2, 0x1000001ede4321f570a5205cce, 0xbaacc99c7e35b6869797908,
0x2f248ed47ed0d2e3908, 0x49041d0a6d2e38bc, 0x2f248ed41686b57c2b6, 0x49041d0a6de37c9, 0x92083a149234f7, 0x83b995560ee3908, 0xbc8d932fb43bf797923, 0x124affd0a6d2e3a49,
0x2494dd0a6d2e36ae, 0x5e66525392feb87675f6a49, 0x124a6e8536f5ea95, 0x2494dd0a6de3879, 0x10000002f2190e9ab85293c22ca49, 0xbc923b32fb5369797a95, 0x179247665f6a6d2e3a95, 0x17023b33ee85369797c02,
0x4901d0a6d2e36ae, 0xbc923b32fb536b59788f, 0x54ad28532d57568bc, 0xaa85704751a5a95, 0x2483fd0a6de388f, 0x155097667dd2455936760, 0x4901d0a6de3311, 0x2a16a4256a74ee136ae,
0x9203a149234f7, 0x100af126e36ae, 0x100000000000000000001d6c0c5f2746ae34a0, 0x400000000000000000007e0262f8ceeed6ab760, 0x92b061486e34a0, 0x10000000000000002a104b697aecee3760, 0xbacca5b697a5eae37c9, 0x652db1bda8532a7794b877,
0x490d0a656e3877, 0xa86764aaa37d90a43794b879, 0x4906b0a43797879, 0x408ff6e914ee0b8bc, 0x921a1486e37c9, 0x400000000000006f80eb51aa3a5f, 0x495830a6de3a7f, 0x490d0a6de3a95,
0x175242a6dd329997c10, 0x6e4c32e9437484323c38, 0x56555202b4a7cb6, 0x5d5450a90a65323c10, 0x175977974aaf74ca81cd3, 0x55450a90a65323c10, 0x5495830a65323c10, 0xa92b06148323cb6,
0x65c92e949152a3cd3, 0xdab93e00aa0bcdb, 0x2aea0dbb526546ea3ce4, 0xa986b0614923cdb, 0x1755574b85bbf72ae81ce8, 0xa8ab061492329a, 0x92b0614c823c10, 0x92b061492329a,
0x921a14832389d, 0x8000008000005d4de52db4fdba65465bcb6, 0x865333b69b5095654760bcdb, 0x9210d614c823cb6, 0x920d614c823cb6, 0xf92d3ea5deee7b6cdb, 0x2ea3554052ff763ce4, 0x920d614923cdb,
0x2557f2adbe4f63ce8, 0x921a14c823c10, 0x490dd54923cb6, 0x921a149234f7, 0x66d36977cc10, 0x2a24d50aa89377ccb6, 0x3a4ad25a6ce6e3ce8, 0x7495a4b4826e3c22,
0xe92b034826e3ced, 0x5291a5f63cef, 0xf941b7719564f63cf9, 0x65495e87486e3d04, 0xca92b03486e3d04, 0x100000000000000000002d41b4836e908eae3d0c, 0xe92b03486e34a0, 0x100000000000000753757643189557c833,
0x200000000000003e540d29189557cd04, 0x1571bb21536b57cbf0, 0xba9f7b218d367557c870, 0xa8150ecdbcdfa895593cd0c, 0xac9215d9b79b1867557cd0c, 0x4007b55cb9bda9ad5242ccbea, 0xacfbc9dd766d6ee6d367557cd24, 0x1d256e32d36797cd0c,
0x1d25692d36797ca66, 0x151bb20a4d95553bba91, 0x9ba9babb21155a9555bbd24, 0xba9baa5fb1e7574ed28, 0x137525757652d0ceaa0bd24, 0x32a4adc65a6cf23d30, 0x15357d03a4bfa8752a5d36, 0x5dc0dc6e2a6ceaa0bd36,
0x54ed65ab71afe9d8675556b342, 0x212a76b3250a97ec0b262516, 0x153b596854b6b63cf262a56, 0x4d5c95b8d470ceaa0b342, 0x10000000000000000ab206e13785e7555bba56, 0x7ce5843d953a2bbe5, 0x3a4adc65a6cf23342, 0x11d9c2f377e7b2a857ad,
0x3a4ad25a6cf23a56, 0x2ea06e53fa867557cd30, 0x26ea06e538d367557cd36, 0x32a06e538d367557cd39, 0x13b256e3536797cbf0, 0x2765518ccf6e93b9cd36, 0xe95467287d3a, 0xb54f0021d50000d3b,
0x1d256e91536797c51f, 0x5aa7199c969cad4, 0x4eca651a6413b9cd43, 0x1002ed6e1553548cee6d56b62caaccbea, 0x17de857556d3653f86c954d45, 0xea9554b6a500554d4b, 0x4002aceaa9cbada940a924acccd4c, 0x400000400000da60864a840b52d4d,
0x4002acbf95d5233b9b5f595bb5aaaaccbea, 0x3ab3aaa15b49b20150cd45, 0x168049da8ec2b619b93d951cf0ccd4c, 0x2d0093b597f2d866e4f6565e7aaccca11, 0x1d256e3536797c870, 0x1d2563d536797ca11, 0x40000000000127e995f0bd5aa5d0c, 0x4da75994ce9dd367557cd39,
0x5ece71d41550e9cd4c, 0x3a4ac0d36797ca11, 0xae95a10ba60d39, 0x4d5f66ec2bb3a7610bceaa3516, 0x4ef64a15d9d3b73caceaa0b516, 0x27649d5c16a6cf23d24, 0x9dec9436e53b73caceaa0b516, 0x1514327d801d4c,
0x13b24326e53b6caceaa0b516, 0x1507dd43bb276085f94d4d, 0x2764adc16a6cf23516, 0x10b5401ff1d24, 0x74a0e980b57ed4d, 0x2bbb3ef3729fee8955352ed51, 0x2a282549d3b1cfa94dcfd46ae10aaa62a87, 0x276486dc6a6cf23a87,
0x195dd9f749bec9f9dea855572e87e, 0x2764adc6a6cf23516, 0xac94a15d997b085e757e87e, 0x113bb2aa15d085591abb704, 0x400000000000000000000b2aae955423cef0a87, 0x159294eae50de436757bb633, 0x2aa568427b3d953a2b704, 0x12ef5742a685d754704,
0x25deae854d0a354704, 0x200559296de4dca60d9532a2b87e, 0xac94ab729f5d36757bb633, 0x212c80ad3087e, 0x75c00f59559f2, 0x1024356472b6b72af3a76055534bb2d0, 0x848696e555cf5ceca76d1323561, 0xe8c600d55bbb5b,
0x3a49d5c6a6cf232d0, 0x3a4adc6a6cf23342, 0xbb5be7273eba55aa5516, 0x54ec6dfb39f5d4aad555e561, 0x749581a6cf23561, 0x15a52314aaa3633, 0x4ec958f548323a6d, 0x3a4adc4aa4197c952,
0x1729c39f9b96da6d, 0x172a8c619dbb95ea7f, 0x7495b89548323a7f, 0x3ba52e83211ce67597bc4, 0x3a49d5c6a41969cbdc, 0x40041aacbf0, 0x3a5164dfdd460369ccfe, 0x1d7f7518d3a55551bdd39,
0x3a4add22a4197c51f, 0x3a52adc699c197ccfe, 0x3a52adc6a4197ccfe, 0x3a026e5328cfe415569ca6d, 0x3a4adc6a4197c952, 0x20ed8cabad6abd51, 0x1dd2956e50b97a635554dd55, 0x3a529d5d22a41954dd55,
0x3a529d5d22a4196dd55, 0xb8c012753dbd5a, 0x232cecaa31a415554abd62, 0x3a33ac0d3e3935abd65, 0x3a49d5d22a4196d2d0, 0xe94d3d006bdc, 0x179d518d3a55554dd39, 0x200000000000000000005d29a6e5518d3a5556abd55]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x1d256e9153e396dd62, 0x3a4add22a4196d2d0, 0x20ed8d3ad6abd55, 0x3a52564a61a35f6d68, 0x12837bae77baa96dd70, 0x3a52adc6a4196dd73, 0x1d256e353e396dd65, 0x2506f75ccfaa96dd75,
0x3a4adc6a4196dd65, 0x12942acaa53a955ed76, 0x8000000000000000000174a0379426777bd77, 0x3a52add22a7c723bc4, 0x74a55ba45483232d0, 0x74a55b8d483232d0, 0x8000008000001808108151f, 0x232f4a1e35556bbc4,
0x21904212afea97baa0bc87, 0x80000586415b955d2b5dd9550ccbc87, 0x8c2eb74bdd3a63555bb174, 0x14ab56e9d7d0e5427176, 0x8c2eb74bdd3a5555bb174, 0x1dd7f04dca651a564c6aa0b176, 0x7495b8d48323176, 0xe92b0348323176,
0x12fb94124ceb575972d0, 0x3a52ade2a7d632d0, 0x74a55bc54923342, 0x1d294aa1dbd29ddcc2eaa1561, 0x74a558199fd63561, 0x7490b9b0eea3626, 0xe94ab034923342, 0x100000000000000000000460576705dd2a0b891,
0xe92b03492329a, 0x546e0f79b2342, 0x200e957891, 0x2ad2b46be12592d952, 0x1d5377ff70bf29e44a7f, 0x2aa00af66b2a87d5657edfee55e6c87, 0x82000ea9aca5f555559db93f95b2bfaecc87, 0x20954025dd4cae50d55554321640cced,
0x3a5295e5a6d466e3c87, 0x3a5295e5a6ce6e3c87, 0x964e3718aa1377cce8, 0x2728266ced, 0x3a5295e5a41377ccfe, 0x412834ce9f4cae0bd20, 0x173da77d0c9574a6e0bd4d, 0x412964e91a564c66e0bd62,
0x412964e91a74c66e0bd62, 0x74a52bcb4826e3c22, 0x26a85abb3e3bc87, 0x3a5264eeef0eae32cfe, 0x1b537285756a0fbc6a6aa6d62, 0x2aea6e50a8ea0f96d2aa6d62, 0x800000000000000018775542a3aceea7dec6a6d65, 0x200000000004800003c5928001d73,
0x7574ee42a1aeee86aa7736ae51d78, 0x400532aa03caae8181d79, 0x10ac8542a1aaaaee9b76aaa54d7a, 0x1000005a9baa8d5ca1aaaaee953672aaa54afd, 0x3a5295ee299fcae3afd, 0x363554052ff763c32, 0x774a5280c99d436ae3c32, 0x747a0d074e6cae,
0x249bb4374954b6ae3d7a, 0x3a5295e599fcae3561, 0x100000000000000000000a3027f2b574ee0bc32, 0x3a5295ee2a7cae3afd, 0x800c8dcbb20f5557d74bb4fc32, 0x3a5295e5a7cae3561, 0x8a17546e0bafd, 0x2777d18aa96dd20,
0x11a5746e3d7e, 0x24cb4f199c3eae3d7a, 0x74a52bcb486e3afd, 0x1002577cc22, 0x8000000000000000000003a995e7c78f71eeecc32, 0xe94a0cb486e3cae, 0x400410004000001aaaa8dd2f20b5200708, 0xfe84a1ed022cd7a,
0x40000000003d6421bb8c94801d81, 0xa9bcca5a748cc15f777cd86, 0x1d24af2d36977cd88, 0x3a495e5a4377cce8, 0x10000000000000000f016abd8c, 0x26d94fb3ee0bc87, 0x40000000000000000000aa07ecbd74cae0bd90, 0x2f3964e91a7c66e0bc87,
0x21a7fb2f4ee0bd4d, 0x200000000000000400000550551cf267599bf2aabd93, 0xccca4b270e5263b5794b879, 0x3a495e5a7cae3561, 0x7492bcb486e3851, 0xe920cb486e34a0, 0x2b24aa4e91982b592d879, 0x1d24af2d36ab69cafd,
0x829d23305caa3c87, 0x36364f1a945569cce8, 0x2000000004000a68508c2, 0x21480154327fea01d2d4d, 0x1581da8151554d6c07552d93, 0xe9257f8ed376569cd4d, 0x1d295429bbf729ceab0a87, 0x1d31ca1d975542f615b9cd93,
0xe9257fb5376569ca87, 0xe9257fb536f69cd4d, 0x15007f219095400750cd94, 0x46a9251c9619280b52d94, 0x1003a8547524954d95, 0x2ad0d03b5373f50aa9adcb96565555ea5aaaacc243, 0x8d5d0420a1486a0952987, 0x2002d92d56657aaa06320,
0x1d24af2d376569ca87, 0x21754d650f2c2edd94, 0xb54f0021d000a10aa8, 0x15681ecdd5370a85543a7ab7557d9f951baecc8a2, 0x150742ca9f9ce31412aa06d96, 0x541d1aa10a99e6db365a82aa0416d96, 0x410bc308f080320290cc197, 0x55aba3542154986565ce6cb52caaa8154aecc10e,
0x82a030e76b2fe550ac9bb97555cab723570cc10e, 0x270c84aa3a8b206197, 0x23c0003ac802283, 0x2a06bd9fe6e153f550faaaaacdbcb956370cc197, 0x1242421739b6642aaaaac802320, 0x4a08694333a30e8d500a10351, 0x2a282a84327085642aaaaac808a10351, 0x1d24af2d36f69c10e,
0xa5faa6e2b64af615951c197, 0x40c748ba13772bc003d2351, 0x577d653770fd8d5ef72ac351, 0x1d24af2d36f7c197, 0x1002b7c351, 0x3a4832d2af6569c557, 0x1d176749cf2b569c566, 0x3a4832d36f69c10e,
0xe98e3b3e6d2aeb7ac566, 0x3a4832d2af657c66f, 0x139e4b1c870, 0x3a4832d36f7c66f, 0x749d09f5ed559d55950d8a2, 0x3a4b4e918a6757c8a2, 0x20202a020f43e830979, 0x8d2ba952ad97d,
0x749065a497c99a, 0x14a87dd219de, 0x277ddd9285a16, 0xd987595ac259dd5552cba3f, 0xe98e5970ad8425bbd555509bba66, 0xd92a195daa43af615d5a87, 0xe9257fb6436ae5557a66, 0xd98b93aac259dd5552cba3f,
0xa810c2b612a4fa87, 0x5409dab612a4faf0, 0x1d24aff6c86d5caa1a3f, 0x276638565cf2774dcbeccecbafd, 0x74c72c9de6f5e436aa3992bafd, 0x3665eacafc6ea59bf592cbb09, 0x7495d57adaa53727550fd4d, 0x13b31d5656576a370e47230d88,
0xe9257adb643727557be5, 0x6cc5cac7eeb2ff5995d4d, 0x74c72c9d6ce75d5423795992bd4d, 0x6cc5c9d7c6ea59bf592cbb09, 0x2b638615b04a9d92cbd88, 0x1d24aff6c86d56a1b09, 0x3a0e8b934a6fbe5, 0x10c33bcd8e436aebaa0bbe5,
0x6cc5cac07aaa62d4d, 0x56492c9d6cef2f7595597401, 0x1d24aff6c86d5ca3401, 0x4b637b31ba3f, 0x74c0cef37af2b97d7b2ba66, 0x869d8d93add8c175f5534ed4d, 0xac92593adb6437955377d88, 0x15931cbe15b0779577bd96,
0x1d24aff1da6d563a56, 0x1d24aff6a6d56a1b09, 0xabbeb5a7fb1b9d43aa62d4d, 0x1d24aff6a6d563401, 0x3aa6e52a646e2c86d56a12d0, 0x1559350eb235084d759596ba56, 0x3a495e5a6d5caa1254, 0x42aa812b32aa03aca82450a56,
0x2fa155409555990f640ae806a66, 0x3a495e5a6d56a1254, 0x2ab27638d4691b9d5ae22d0, 0x15dd12a371656b537b2eb, 0x3a495e5a6d5632d0, 0x10e730c3a12eb, 0x13b1b2ef9286ea1556ba66, 0x4ec6cbbe4bbb6e5556ba66,
0x1d24af796a6dea1a66, 0x9d8d93add8d36e5556bb02, 0x2a04b2e15b6a6dcaa0bcae, 0xd86647677904323d4d, 0x10d733eb6779042aa3d84, 0x1d24aff6a6dea1a66, 0x2b2fe4ad840732a2bb02, 0x554ddffdd74fbb66e14825b09,
0x3a497c25a6dea1cae, 0x3afe4aaaa8cb372b79d575ba12, 0x3a495e5a6dea1d88, 0x27662de2baa5642ae2919, 0x1d24be1f6a6de3a58, 0x100000000000001fa342db1b865537bd96, 0x1d24aff6a6de3401, 0x2b2356c274a8332aa0b88f,
0x1d24b2e1dd186e5537b542, 0x80000000000000f59316bbe91b8c25755b919, 0x1771aaaaa32d49d534bba56, 0x3a495e5a6de3197, 0x174c95adb48ece7542, 0x13b176748d36a7556b919, 0xac812cffd8d4c72e35553bba66, 0x749065a6d56a1254,
0x9ba8bb3a46a557fd534e919, 0x1590dc76748ddab537b8e5, 0x749065a6d563254, 0x749065c86de38a3, 0x749065a6de38a3, 0x215a7f6a752a38e5, 0x9d920cb4923919, 0x1d25a7dd1bbccea3a66]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0xa9b9295530af2ddd96bb02, 0x200000000000a3ddf5e74259950db09, 0x3a48612cdc27b9955d84, 0x7490c25a7c72a1d84, 0x56494aa993af2dd77556bd88, 0x7490c25a7d6a1cae, 0x2057754270b8bba2bd84, 0x92e12d681d88,
0x7490c25a7d63561, 0x137305d2aaa0de5bba2bcae, 0x749065a7d63d84, 0x2b2495554c2731c833aa0bd96, 0xaaa8463557da0, 0x40000000000356495d0f56472dbb5556bda2, 0x19005955359435d39c8db654eda4, 0x290097753b9435555d590ed97da5,
0x56490f575647259bb5594bda4, 0x7490c25a55b23da2, 0xe92184b4832388f, 0xe92184b4923851, 0xac92d9fdd18ab3aa0b88f, 0x2aa3d9d75507cd2, 0xaaaafa75d54baf723d20, 0xe920cb492388f,
0x4c1671a6d2e38e5, 0x3e3b5df637067d96, 0x276486f6a6d563919, 0x4142656a757ccbf, 0x5554cfdd28c2ea55bb9596bda2, 0x1000001000000000000000bd264aef211ff2aa621e4, 0x19526527e16a6d6c231e4, 0x1d24f66f6a6d6c231e4,
0x2a14eefef6770de3926, 0x1d24faf6a6d6c231e4, 0x1d303eaa63d3ba6d4e5926, 0x3a486f6a6d6c231e4, 0xd805d2552a15926, 0x3a486f6a6d5631e4, 0xd8d949fd55576de3919, 0x213749c69559dd549ca15,
0x1343293fac86dd23919, 0x6ca9287ce8, 0x159350dd5233b9b5f595bb5aaaaccbea, 0x1d2437b536f7ca15, 0x4e28729507bea, 0xe9a1374ecfda86dc2aa0b8da, 0x3a0376594a8332a2bbea, 0x3a486f6a6de3a58,
0x80000000000000582c81551cea3bea, 0x66420e8556c6aa3da0, 0x65437950aa12cea5da2, 0x749016b8ed563da0, 0x3a11b9574761b2a5da4, 0x74c72cc874ef21b5bd69bbda4, 0x749016a6d563da4, 0x4000000000000000000001d4cf30dad0c33acda5,
0xc8a0c8566fd5dae96dda7, 0x749014ab8ede3da8, 0x749016b8ede3970, 0x26eaa151fac86dcaa3da0, 0x8d990edfac86dd23d43, 0x532518e56e97cda2, 0x1306e30e957575552a50f5, 0x3a63ebdc876fd555755c721c0f5,
0x3a4a8d4aa6de3946, 0xd99401fa4ddb0, 0x961b90acdfacadcaa3224, 0x3a480a552aef6d0f5, 0x3a480a5536f6d0f5, 0x749014aa6de330d, 0x3a480b536f69c0f5, 0xe8d990e9de56e555ac10e,
0x3a480b536f7c0f5, 0x1d343323b3bc821555bb31d, 0x15682a14815d01d406aace14c, 0xba98e63990ea985f675572e10e, 0x159264b3a15d0a55750bb10f, 0xca98e639909da985f6e15572bb10e, 0x3a494d6a6de310e, 0xa8d5243780caba06aaaaae14c,
0x151aa04adad674c255753b0b62aaace14c, 0x9d98e61b909db85f675572bb14c, 0x749016a6de310f, 0x20a9bd1b8ede314c, 0x1054defaa6de317f, 0xa8120eeee632a9a8dcb2b2aaaf5d7aaaab9c182, 0xeaceaa955ef4c6b9b0a350c30d, 0x5409125773f4ab8dc672b2b3655d0facec243,
0x5aaa0aa16756ecdcaaf6b6ea7d5500aaec30d, 0x46acab4a072ad04311, 0x80ea0a296461d9069a2eacc31d, 0x3a483536f7c0f5, 0x1d1ab26331a4be357e182, 0x6554aa9f28aad06243, 0x42daa00796a80042d4, 0x32d5048f96a80042d4,
0x4002daa796a800430d, 0x74c74d8ce655cfd2ea355b0bb243, 0x1708001d52b31d, 0x7490c5a6d563182, 0x74906a6d5631e4, 0x7490c5a6de3182, 0xe81d55551966d556e55b3b243, 0x19552aa947500520288,
0x74906a6de314c, 0x4342bc17f, 0x42b5271a74ee3182, 0x20a3b6a84ad551bd243, 0x749122a497c243, 0x7490699c97c2ce, 0x74906a497c0f5, 0x749132d492330d,
0x102994ae85576541556ab49b, 0x749120aa496d49b, 0x749122a4196d176, 0x4aa1257c51d537, 0x20000000000d0a47bf64295d2b542, 0x749122a496d176, 0xe922454923243, 0x13bb1a75a0b30d,
0x200000000000000000005d0154de8cceb26756ab49b, 0x3a4834cfeb6d49b, 0x3a48353eb6d49b, 0x74906a496d176, 0x5cdedd2926355b9f55bb542, 0x1d05aaaa5328cceb6755bb542, 0x3a63e4a658267f0e267, 0x74906a7d631e4,
0x3a4a554b1986a555bb267, 0x2a6e0c81ed4b3ba2b49b, 0xe920d49230f5, 0x7c6810aa89377c176, 0x7c018d36976d176, 0x7c6871982b56d182, 0x7c6870b5592d243, 0xfae9af2d36b56d267,
0x1f1af48d36f6d267, 0x3e0b48d36f6d49a, 0x7c169186f5ac49b, 0x5d5455d5d949dd4aad991bb542, 0x100000000000000175527576422aa4a15bb554, 0x2aa297465a6d563542, 0x2aa295e5a6d563542, 0x2a295e5a6d563542,
0x2497465a6d563554, 0x2495e5a6d5632d0, 0x1b557acb691b742a5542, 0x3ea25e91b742aa0b542, 0x2495e5a6de3267, 0x153727dd46f0a43aaa3542, 0xba99c005573f554, 0x1f31c7e3aca92756f554,
0x1080a9a15080002c561b4, 0xf98e3f19575f6a395e542, 0x10017d08335d297cdf6a3f554554, 0x1012013aa482561, 0x49065a6d5632d0, 0x49065a6de32d0, 0x192c32536abb649a, 0x192c32536fb3b49b,
0x40000000000000684891a94954d542, 0x7c58671a6de349b, 0x422ceca7394aa4f542, 0x108b35a9f6cbeeb236542, 0x800000000422ceca7d7d8256d, 0x1f31609f5f6757e542, 0x2a135dc2a6941554cb309, 0xaae9aeb0dd4aa159554cb309,
0x1000000000dcea4a7653eba6dd23574, 0x542906a6d6a0b309, 0x54906a6d6a0b574, 0x4906a6d6a0b542, 0x54c706a6d6a35b4, 0x1f516f38d4aaeb5b2c638, 0x54906a96d6a3638, 0x4906a96d6a366f,
0x4906a6d6a3182, 0x4906a6de3176, 0x7cc70b2f4aa549b, 0xa8520d5282aa0b309, 0xa920d5282aa0b309, 0xb920d482aa3574, 0x920d482aa0b174, 0x920d482aa3243,
0xec8067386309, 0x98e0d528aa349b, 0x98e0c574a82a3542, 0x98e0c5748aa3542, 0x98e0cb48aa3542, 0x98e0d48aa3633, 0x920d48aa3635, 0x98e0cb4a8a32d0,
0x7cc70b2cece64a0, 0x98e0d49234a0, 0x8c0e91a74ee3696, 0x920d492330d, 0xf98e0cb0d6a34f7, 0x7c3b2a002376cb696, 0xf98e0cb1aa3696, 0x36b329186486b56d182,
0x175d935abadbd76cabafd2b6, 0x1d50c85426b0a436ea93fd703, 0xf98e0d0d6a3182, 0x21b0002148052b6, 0x45b58914275777564840fe, 0x2480742aa921f3421a2ab81101, 0xf98e0d12aa32b6, 0x400000000000000000000f40bad1461f54f,
0x1790a474bdb2956ab703, 0x2f21484fb7d22b704, 0x40000000002000001f54b215d53f5856d6dd5947ad, 0xf98e0d1aa32b6, 0x1f2f4d4b1ba9dc1555c327, 0x100000000000000750b75741bf51aa354f, 0x100000000000001f2a16eae82951aa354f, 0x32bee52bd230d6a3197,
0xa98e08cb0d6a3685, 0x11a9fa55df4a16876154f54f, 0xa98e0cb0d6a3197, 0x17735e4f69f5e354f, 0x2a94843f6b456d703, 0x10baa765dc9ddd6a37ad, 0x1592a5dd74b19ddd6a3739, 0x4c70465b5d6a37c5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0xa9b8520cb3056a37c9, 0x115e1d2ed5ef56bc7e5, 0x98e08cb0d6a357f, 0x6d64d0c986950d4eaa17c9, 0x98e0cb0d6a34f7, 0x4c7065b56ea357f, 0x86420aa48522b7c9, 0xa8520ce52852a37e5,
0xa98e0cb1aa3833, 0x54dc29065b64aaa0b574, 0x1001ff6ce8791eb555a0b851, 0x2ab252a9e5b652a0b879, 0x98e0cb682a0b574, 0x7490691bbd2a357f, 0x98e0cb1aa0b574, 0x98e0cb1aa357f,
0x113ea35d4eead569c851, 0x7405bab85c15b1d879, 0x6542d049f56a388f, 0x1f2fd4b1d9f6c2a3327, 0x475ee93ba3851, 0x32a6581d69f56a3327, 0x2a7e919ed0d6a389d, 0x1000007feae549d5d25cea158a2,
0x20000059eacc27afd87732a38a4, 0x54c719ed0d6a389d, 0x1dd2c6d5959d69c8a4, 0xa98e02d0d6a38a9, 0x21dbf054ef63591cc8b3, 0x32a65874aa29f56a38d4, 0x54fd20d0d6a388f, 0xefff8f6ff7dd5a1955555c51a,
0xa98e0d0d6a351a, 0x2a6e4af85b5d6a35b4, 0x4684dc550cb5eca38d4, 0x2aa94a84d5676a12ce78d9, 0x13f4a8d2cb5d4ea38d4, 0x13f4a8d6b5d4ea36ff, 0xb841675d83879, 0x27e9504b5d6a36ff,
0x20bedd7a063d5c8d4, 0x153595426fd69ddd4ea38d9, 0xbb9ead4322957542ee5574c88e, 0xbb9ead420e957542ee155534c88e, 0x1537f74a43b82ee55739c31f, 0x263a8d6b5d6a331f, 0xfebc2ee55054ef63595c327, 0x4c7504b5d6a3327,
0x27e9185b5d6a36ff, 0x4c7185c95d6a36ff, 0x4c7185b5d6a3739, 0x2002f5c88e, 0x4c706b5d6a38b3, 0x5dc202e8ae7d78d9, 0x5dc2d08210abddce1c7cb, 0x4c6568ad0d4ea38a9,
0x4f5602d0d4ea38a9, 0x98ea090d4ea37cb, 0x54dc95f0b0dcaa35b4, 0x3a6874a0a9a15b39c8a9, 0x98ea090d6a3327, 0x4c7185cad6a3224, 0x98e30b0d6a3224, 0x4aa032c00e54865b4,
0x2000002000000000001e55009d7731e5a1d4ba5e429c6ff, 0xbb841685d1b83648, 0x26e134ecabaef2f79dd55c739, 0x1537083a76a15056af2955c648, 0x96576186739, 0x98e0d0d6a3182, 0x3fe90ad0262ff327, 0x2a7e9501b8d5d5648,
0x54fd2a0371aa36ff, 0x154a4023d8178a, 0x2a7e903b8d5d5648, 0x54fd20771aa3327, 0x200000000000000000005956952508ddb26754f648, 0x200000000000000d6cfeca4a5126176f6ff, 0xa98e0771cea3648, 0x200000000000000d6cfeca4b60573bcb6ff,
0xa98e0771aa36ff, 0x54fd20d1aa379a, 0xa98e0d1aa37cb, 0x7468721f2a15851, 0x85ddd0e8588f, 0x4fd20771aa3327, 0x25164a7696d8a9, 0x1000002f564fd2178420cd8118aa,
0x4fd20d1aa379a, 0x98e021d682a38a9, 0x4c703bb55cea38aa, 0xafe8e48078d4, 0x4c703bb6cea3626, 0x4000004000000000000003c07402ad5fb, 0x98e0771cea3648, 0x98e0d1cea38aa,
0x4e53ea6e4a0f8da, 0x98e077682a3626, 0x98e0771aa3327, 0x5e7567792773757f55e626, 0xbceacef154ef2afea3626, 0x3bee503e55d47648, 0x98e0d1aa3327, 0x1000000000000000750380ea3626,
0x100000000017d40554b652a3633, 0x7c2906b4155e633, 0xf920d682a3633, 0x1f5d482ac82f66751fb02c, 0xf920d1cea302c, 0x400000000000000000001d4483a025554f2b6, 0xca852505bad9d956f648, 0x742906b4baa30f5,
0x55caa90a64a7648, 0x32ab6b5aedf5ddb26356f6ff, 0x5da651caba1642f704, 0x4906b6cea30f5, 0x6754505dd2852722b6, 0x920d1cea302c, 0x920d1aa329a, 0x5d56469cb0d4ae32b6,
0x7cc1259ddd2e32b6, 0x153f4823f6b5d5636ff, 0x153f483f6b5d5636ff, 0x13f483f6b5d563704, 0x654b21a950d4ae37c9, 0x5ba5b456d7cb, 0x26383f6b5d5637c9, 0x32a1355e18d992d8a9,
0x36e60d954e3d1255578da, 0x159992aa55465b5d563254, 0x27e9065b5d563254, 0x1952a42aaa31955a1d9552d704, 0x4c7065b5d563704, 0x8000000000000079953974843f1db75238a9, 0x27e9065b5de38a9, 0x2a638c1f6b5de38da,
0x32372a843b055df1f8e5, 0x646e52c9fd2b25d5d94ad8e9, 0x11ec7d505908, 0x2a6383f6b5de38da, 0xdfe800e4bc8e5, 0x26383f6b5de354f, 0x129212eb78d5e5cdf4359559d91b2548e9, 0x54c7065b5de38e9,
0xacbb9eac2ab2615d3842b2ba62c911, 0x425040214a84c501555000919, 0x3aa16425cea5b0742acaac8082922, 0x1004bb9eac230aca9c21775d3d4c320, 0x4a2a8484a673146cac806911, 0x2e002c94039004922, 0x14ab5aa04aa94708006923, 0x94155097b34c33a1b0e55540a9561d6,
0x4a2a8484e73146aaac806911, 0x4c7065b5de31d6, 0x54322827612a4f2b6, 0x7cfda1b38775b6337972b6, 0x15550a4b676c8ae33797320, 0x157730ac292a945d2aabfd923, 0x27e906b5d5632b6, 0x4c706b5d563320,
0x42020804266923, 0x210dd69dddc6e394c, 0x3a6862ac9454a9c956, 0x260bd69dddc6e394c, 0x4c706b5de394c, 0x5c2005646fa597956, 0xe84a0d7b83959, 0xb9fb4f1d4eafa555795a,
0x75657fa56472ae552ad95c, 0x1d28030c8695f, 0x15929543a3f50863d9552d962, 0x4c707ed0d563952, 0x25500955556ce85a84abae6f95c, 0x2550183292a1ea12a86962, 0x12a804aca9bfbceaead66beefebae6bc962, 0x2095402527ab0caa98467ebbeba3377c12f,
0x4c7065cad56312f, 0x3a50eceba0f97962, 0x98e0cb0d56312f, 0x7cfcb035538c27952, 0x27e581aa9d5e432395a, 0x27e161aa9d5e4323969, 0x32a59d1825ae5d23197, 0x1532bce8c1195767dc6e38b6,
0x98e304b0de3197, 0x80000000078dfe551cfa18b6, 0x15372955ed6be551643c96c, 0x200000000959294aff6ae5d23401, 0x159292fd70aa9d7c26e396c, 0x98e0cb0de3401, 0x922816957969, 0x260b15f2a3377c96c,
0x13f0d0554eaf21952f95a, 0x2f25340a6bc96f, 0x7de5e180262c970, 0x98e0d0de3182, 0x2a7e9065b6c72395a, 0x523eebb8c3b325552d96c, 0x27e9062bb6c72397d, 0xaa80995484a0deaf8ddef36ae3986,
0x27e9062bb6d63986, 0x4dc29063ab554c72396c, 0x27e9065b6c72395a, 0x2a1355561a9b76396c, 0x27e9065b6d63987, 0xa98e490ded937d954d98e, 0x4c7062bb6c72397d, 0x4c7062bb6d63986,
0x2a6fee5063ab554c7230f5, 0x4c7065b6c7230f5, 0x4c7065b6d6397d, 0x4c706b6d63986, 0x23831d65432a96d98e, 0x98e0d68a3992, 0x74fd20c5734a399a, 0x153fd75c80ac7a6e39b9,
0x4fd20cb05c7239b9, 0x4fd20cb1c72395a, 0x4f560c5734a39b9, 0x2a5906437ac7b239dd, 0x170c00aa4cb9f9, 0x2a6e5f706386d5d4c66e0ba11, 0x2000000000000000254dca5063ad5d4c66e0ba11, 0x20000000080000000254dca5063ad5d4c66e3a11]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x98e0cb1c7230f5, 0x54fd20c5734a39dd, 0x2eeb514ee32a02, 0x2a7e90659b76396c, 0x9ac2f2e1f40aa69dd, 0x4fd20cb1d63956, 0x2a59055435a9b76395a, 0x4000000000000005ce96741acadf673a696c,
0x982e0cb1d6396c, 0x264ccb87dd35aa6987, 0x13d3acac259b76399a, 0x98e0cb1d630f5, 0x4fd20d1d6395a, 0x98e0d1d6396c, 0xbbbceb6a96d986, 0x131c19602399a,
0x5d24941ae69b9, 0x3e90a1b9d6d46e39f9, 0x85edd2980269b9, 0xc9fa41a023a11, 0x9fa41a02379a, 0x131c1a0235fb, 0x8520cb1d63956, 0x920cb1d6302c,
0x2af596c27538c2755e, 0x12419602355e, 0x490686f979b9, 0x920d0de3176, 0x10a52677a408e3, 0x11bdea10059f9, 0x541263b43ee0ba12, 0x230d6a5003a14,
0x200000000000000000001541248b3ee3a15, 0x920d68a330d, 0x1241a023a15, 0x54db63f1f9ddaeb7bba3d, 0x4db63f1f9ddaeb7bba40, 0x4de6f295ff0b86ea736bba4c, 0x98e3f1f9ddaea77bba40, 0x1305c7a5f186aae736bba4c,
0x131c60f9ddaea77bb985, 0x131c60f9ddaea77ea40, 0x150a801a64a4c, 0xe9400d3d6a56, 0x33a63f71f56ce18264a57, 0xfc836a5f801a58, 0x1305cba3f3bb5d4e2ba57, 0x131cba3f3bb5d4e2ba57,
0x26f262c306caad5929ea5c, 0xcc9f8dcaf5b3d954136ea5c, 0x982e5b2f9dd4aaae77bb49b, 0x131c1f9ddaea77bb49b, 0x131c1f9ddaea77e985, 0x5423f480936ea57, 0x98eba7e0a55aea77e31f, 0x112f2776801a5c,
0x131c60fb5aea77e31f, 0x54fcdd01264a40, 0x9f8dcba3f4ab55ce5a5d, 0x2e63f729d8fc1264a5f, 0x1305c11fb5aea77ea66, 0x131c11fb5aea77e941, 0x2a6ea1a7e9505a61b88b, 0x10000016e16a4a4aa65c53b9da,
0xa9beaa5a53f4ab55ce2b9da, 0x46bd9b95ed2b699f57bba70, 0x1305c1fb5aea77bb49b, 0x1305c1fb5aea77e49b, 0x131c1fb5aea77e31f, 0x32d018759d3f1ba956d250e5c6a1549b, 0x10eb3a52a5f20a736e985, 0x80029ab5c1e96d2aae77e49b,
0x263832daea77e49b, 0x86ed7d542, 0x9829f1fa55aae737d985, 0x260b823f6b5d4e5985, 0x15317a348daeb3b2da5d, 0x210f63fb1b5ec64a66, 0x263823f6b5d4e57c5, 0x225c7a1801941,
0xa5401ef5ca5d, 0x100000000000000b305de5f4ab6ce0d88b, 0xa4ab1b5c352d9da, 0x1d30e77c614ab5c352da71, 0x26383f6b5d4e531f, 0x4c7065b5d4e549b, 0xdb82e991fa55aeae37d88b, 0x1d305c6f23f6b5d45ba72,
0xca98d2aeeab1d4eeaf7aba76, 0x9d42a2d493526a7d, 0x199531d42b23f6b5d45ba8f, 0x15305d323f6b5d45b88b, 0x2a60ba647ed6ba80a72, 0x7e41707e953b85a91, 0x2e60b823f4a9dd745a95, 0x2e60b823f4ab55dc0d2d0,
0x10a98e7b1fb5af7e3ba95, 0x231c702464a9f, 0x4c17047ed6ba80985, 0x3e61b6414a877ba1aa0, 0x21531d4b23f6b5d45ba8f, 0x7c35303ed0d4aa1baa3, 0x23530d57de416b5d4a3baa8, 0xaaa98ea15551fdfab5c5dad6,
0xa98755990064adf, 0x1531d323f6b5d45b88b, 0x2a63a647ed6ba80a8f, 0x450e84a1ed06aa8, 0x54000eaa40e64ab, 0xfb986aa591fb5af7e3b701, 0x45ff70153b85705, 0x1755b1d6c5fbf53b8464707,
0xf810aeca42464708, 0x131d323f6b5d45b701, 0x7dcc3550ac8fdad7bff3ca5e, 0xdbc97631fd8daf63b2d2d0, 0x263a647ed6ba802d0, 0xcdb838951e4aa3, 0x1bf0d574fc14a9dd5dc61bad6, 0x1b502baba3fb1b4237d708,
0x2a63823f6b5d45b88b, 0x54c7047ed6ba80a95, 0x4c7047ed6ba807c5, 0x216815d2008eb, 0x2005d2e82985, 0xaac86643e1081456ad6, 0x9d4de4c0790de82ae7, 0x2f6a60ba57ed3bba806ff,
0x4000009f908dde5f4a9ddec59a0, 0x2a1462d801ae7, 0x2a60ba57ed3bba806ff, 0x40012a0caed, 0x556576643e101456aee, 0x2a60ba57ed6ba806ff, 0x2eebb250bedb4b6bd5bf7a72, 0x2780ee5b327504b655682aee,
0x4000000cbcac9b9cd85cea57a875267de, 0x10a986a972fb5af7e3b7de, 0xa94d29a04648da, 0x2a63a57ed6ba802b7, 0x1b7305de5f4a9dd5dc54ea, 0x1f77b775b0eeaa9cdbf675260c1, 0xfb986a972fb5af7e3b0c1, 0x131d2bf6b5d45b0c1,
0x2b2a7f255d33d8ed2a9b9b7d6ff, 0x32a7f255593bd939bb4a8dd4aa0c2c3, 0x20000020000000000000004da9fc94968fb9b7d701, 0x263a57ed6ba802d0, 0x11a982ef2fb4eef7e6701, 0xbc986a1029153a1705, 0x3261a83f6b5d45b0c1, 0x2a6383f6b5d45b701,
0x11228606f5c707, 0x54c707ed6ba802b7, 0x26383f6b5d45b0c1, 0x4c707ed6ba802d0, 0x1953186eaa71d4eeaf7ab31f, 0x742ac97f4aea7004ea, 0x9405835d550a9423595d749deca6705, 0x9400d595550a942795d5a9deca6705,
0x6564d599557b2fbab5ed217c9, 0x80c1acab4abbaaeae391b5d4aa47de, 0x8006aaa857dc27dd79ddd4a67de, 0x554c17065b5d45b88b, 0x9566542a52af8b204a68cb, 0x4000006b26ea1528f21d91ad4a6921, 0x54c17065b5d45b9a0, 0x1000595550a85427dd79ddd4a67c9,
0x7554c7065b5d45b7c9, 0x854c7065b5d45b921, 0x1549400b61ba5e, 0x1b5550a8547dd7b5d23ba71, 0x1f5530d41ebdaf7e3ba72, 0x42ca8542a3a8325026a76, 0x4000069fec2a51d542bd582a8f, 0x54c7065b5d45b31f,
0x201e7aacca854aa1eee8cd6ea5f7701, 0x20035755542beea1eebdaea5f77de, 0xaa982e0cb6ba807de, 0x80163500d5555641a1488b, 0xa982e0cb6ba808cb, 0x4006aacaaa854aa1eee8daea5f7701, 0xeaa98e0cb6ba80701, 0x10a98e0cb6ba80701,
0x100394e14a435555591caf5b7705, 0x974001d5550a854359559582ab5b7705, 0x4ba0009faa986a7aacac15df5b7705, 0x4ba01a5dd294359559d9d1250c7c9, 0xa98e0cb6ba802b7, 0x6dcc210d463a9dd7521701, 0x1b7305d21bd5a9dd745705, 0xeec877fbab53b857de,
0xbb9dca775520a9dd56a1b8da, 0x36e60b83d5a9dd5ca3b921, 0x17308d41ebdaf7e3b945, 0x1d2a6ed6b3bea03956, 0x3a54955ed376a0397d, 0x574a92af5dd6d4fb6be497d, 0x55642af6aa2deba4eef6f2697d, 0xfe84a07ad0269a0,
0xb986a4debdaf7e3b97d, 0x1000555592dda7e556415cc24a72, 0xa55231b494da7f, 0xb8c7b59095435555599182ab5b52ba7f, 0x210050766280cc806a8f, 0x4c7065b5d45b0c1, 0x8dcd5aea50dead5af6d2d31f, 0x400055556764a9fddd1b5d5c09c02c,
0x982e0cb6ba8002c, 0x1b3f0ba4afe5562c31f, 0x400d53f92aa8aebbbead5df5b3c575, 0xe954065801ca025ee, 0x42801559d0c205742ace82705, 0x16a55426fe5af67e725e9aea8ccb2374fcfc31f, 0x984e0cb6ba80254, 0x2abb261aeaaec81156a431f,
0x4006aacac8542aba79559582ae55b7321, 0x4006aaaaac967536b2ab20ae37d51d, 0x3ee630a85eab2b055caa0c31f, 0x36ee56aaaec8023b7321, 0x1f0025201aaaaac802575, 0x14aa84a46332ca1caaa806686, 0x204b8ca10cbd9543555559df05ec1c705, 0x26eab250a8eaaab2b05d5c60c811]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x9cba006ccad8cb, 0x40eaa5216d06945, 0x25e865ecaa3aaaacefbadd5cc20c325, 0x565ed6555479559096eb3aa10c325, 0x98e0cb6ba800c1, 0x36a63aac3aaac6d72d0, 0x654209c34bdf4531f, 0x800000000000003a98e05555e802d0,
0x400000000000002bdb9baed2632557ae92f31f, 0x5cc125ae54e61b31f, 0x6ddc02e8ba957325, 0x98e0cb0d4e531f, 0xcac983affa5eeee949c4f7, 0x1f731c1fa5eeee949c4f7, 0x2a0411fdda8646e379c704, 0x2e6383f0f2ae37d4f7,
0x95406a0c55495569b57486705, 0x13f80352d79a, 0x5427665a2b8c64811, 0x255018755559d54956461ab8dc63b2d8d9, 0x2550095f7305cab230d5d3ae379c5b4, 0x200355654dcb3bbb6b2ab20ae37d51d, 0xfb98e0c1654aa451d, 0x1092012f5c5b4,
0x131c1961a8012f, 0x128146431f, 0xda98e0d6ba804f7, 0xa982c30dd52451d, 0x741cef7013d68d9, 0x1953058a042641bc, 0x54c706b5d4e58fa, 0x3b25ae4077d957,
0x32a7e586282ba37d915, 0x1953f0d25aeae37d1bc, 0xa98e0d6ba801bc, 0x1531c1a1a802d0, 0x6426d9c0536e915, 0x4c703bb5d4e551d, 0xb8494515ce6495c, 0x5dcdf7aea55aea792f961,
0x1593f36ce2ab5d4e6496b, 0x7cef7b372852a77759fbce96c, 0x22f8525255aeae37d97d, 0x4c706b5d4e551d, 0x4fd230b6ba802b6, 0x98e30b6ba80606, 0xac9f8716ad75fbf0d2b6, 0x98e0d6ba802b6,
0xb8494515d24320, 0x173121ea5eee76f224, 0x5cc160abddce64224, 0x131c1a1a80224, 0x54c71f8c570eb82320, 0x54c71f8c576b82320, 0xa98e08c576b82603, 0x4c71f8c576b82606,
0x655b67f801870, 0x8aa0306b2f373ee53e67d3a7975916, 0x4007b9fa4ba316caab2536bb95c, 0x98e08c576b82916, 0xda9838c751a6495c, 0x654c275d0ab43208264961, 0x19531d74fc14ab5d6589d, 0x54c70465b5d6549b,
0x4000000000000000000005abbaacc985d7fc638ee13b72c685, 0x6d4c7568c750d26685, 0xda98e08cb6b8289d, 0x2000001e6554ce3f18e2838fa, 0x654c271f8c750c5d8fa, 0x400000f3a52a8d4db5c7961, 0x1000003ce854a0affa6daed9596b, 0x19950a95aabfe950dc2d96b,
0xfaa854b2dff48afd696f, 0xaa54abfe34fab494d97d, 0x36aaa1528fc63ab5c5d96f, 0x2a7e91f8cb6b8296f, 0x400000f2b3ef3ad55ff4a86fa90d9b6, 0x20000079375295532d4a86fa4d961, 0x332bef3b2555ff4ab5dc2d961, 0x54c71f8cb6b82320,
0x10a49d180ce4961, 0xaa52102a1742d9a1, 0x32a7ea150841b9705dc6a4a3d, 0xadc16e08053ebbff04a40, 0xdaaa8542a0baceecbab5dc66a69, 0x23e94a3a82d026a71, 0x469f2ba400ea4a72, 0x54fd208cb6b82a3d,
0x20255555641a14a69, 0x432558daeee17da76, 0xdfe9c0024fa7d, 0xa98e08cb6b822b7, 0x1252780149b, 0x1537994823f4ab564a5603, 0xa9bcca47e3f4ab5dc78e9, 0x32a7f292e8fefd5aee77da80,
0x219000614a91, 0x94c27047ed6b82a80, 0x54fe525d1fdfab5dc6a4a80, 0x4c27047ed6b82603, 0x2a949dcfea96858e9, 0x1590a8547e3f4ab5dc796f, 0x5408d5bf6368597d, 0x2638fc7ed6b82320,
0x173194ba3f4ab55a557f, 0xc8ea1d1fdfab746a4606, 0x4c7047f636b82606, 0x4c7047ed6b8257f, 0x54de64cead1eefab5dc7278, 0xa4f34faaf99d5000068b, 0x83e84a1ed0422c708, 0x984e08d236b82203,
0x984e08cb6b82278, 0x27e37568d236b82603, 0x4fc6e08d236b8268b, 0x19095a100ea4708, 0x4c17568d236b8202c, 0x982e08d236b82311, 0x32aa5552cc8c7368f66603, 0x276a6e1528574dc368d646a4603,
0xca4bb206121468b, 0xab402a65552a15559db594cdd8f46a468b, 0x564a55d09aeed9cdb5dc650c1bd, 0xa9b8542aad1eefab5dc71bd, 0x7f4b5d90064603, 0xa41146aaaaac80268b, 0x400655403aaaaac8027c5, 0x54cae55d1aacace8daee70fd7c9,
0x150019779f61aaaaac80288b, 0xa81e31ddef761aaaaac80296f, 0x4c7568d236b8202c, 0x98e08d236b821bd, 0x5567554ab631efeab5647203, 0x556755baab336bd164e4288, 0xa9b854aad1efeab5647203, 0x2ab3b33ab631efeab5647288,
0x4c7568cb6b82203, 0x98e08cb6b821bd, 0x214486ee7d73288, 0x200aaa6eab329d3575f99dd5ae7d6193, 0xf98e0cb6b82193, 0x984e0c576b821b3, 0x104a3d0aae032b7, 0x9fa93607969f9ee311,
0x98e0c576b822b7, 0x74371e9473493311, 0x984e0cb6b821b3, 0x37a4dcd98b56a83254, 0x179000614566, 0x400000000004e7e18cc5ab5da1457f, 0x15372fb96ca9f1dc272db, 0x574c72ee5b28ea1822db,
0x98e0cb6b820c1, 0x2b2ab20fef43343a11d6, 0x1f31c12921821d6, 0x94325a4606, 0x1d9930b8fca03fd2f114, 0x2b320965aae3b4b9feecf7c9, 0xca9b8a0d5045e8a9, 0x654dc5504a12ab56478a9,
0x984e08d6b827c9, 0x3a15f704a2ab56478a9, 0x54fd208d6b821bc, 0x149402ca148a9, 0xe95a591fd6de14de5e6, 0x4fd208d6b821bc, 0x4c17046b5d6551d, 0x982e08d6b8280f,
0x200000000000003f7cea3f28a02b8a2, 0xa9b94a3f2fd5ba52dac5e6, 0x98e08d6b825e6, 0x4c214e1bb5dce4288, 0x98e0776b822b7, 0xf984e0d6b828b3, 0x654de4b5c8a0648c7, 0x984e0d6b821b3,
0x4a51e8b56a83254, 0x3f3ef7b92852a7776fbce288, 0x15d2cbbbce2ab5dc2d8fe, 0x98e0d6b82254, 0xf984e3f196182288, 0x984e3f196182278, 0x984e3f1a182114, 0x1309c11a182288,
0x108c289524e457f, 0x3a1528fc65ae5c7685, 0x54b2f0165a489d, 0x4c71f8cb0cd48e5, 0x98e3f19618212f, 0x3a7ea51f940e5a4197, 0x98e3f1a18212f, 0x2ee7ebee5d0414e4197,
0x4fd208d0cd41d6, 0x32153fee8c05b5c278, 0x55554b25934844b9466685, 0x9fa411a182197, 0x4000000013a639d2e82551dce41bc, 0x2b25975ac85534e10c1d6, 0x1305c11a1821d6, 0x131c11a182197,
0x1f309c1a1821bc, 0x1309c1a1821b3, 0x211830e0272d0, 0x6f4c394941e5a4311, 0x131c1a1821b3, 0x410408564224, 0xccc98471ea5db263dd32d0, 0x20000000000000000664ad979cc35531acecf2db,
0x32192a8214ddaab3ea33311, 0x80000000000000013332550429bb554cb32db, 0x109401d4652db, 0x8000000000000000ab33256cbd2ed5531acecf311, 0x32192a821ddaab231ed57f, 0x2b33267043bb554cb32d0, 0x137993086a3d4b9ae54293311, 0x100000000000000015642568ee1654a633685,
0x2b33267043bb554d32d0, 0x1d09401a61b311, 0x2b33267043bb64d3685, 0x4b6170492954ed633705, 0x8000000000000000bb3255043ba4dd4ce531e4, 0x8000000000000000ab33255043badd4cb31e4, 0x8000000000000000ab3329043badd54a53870, 0x8000000000000000ab33255043badd4d31e4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x56664ce087714d3705, 0x3276d07e2642f870, 0x9842e08d6852d0, 0x74250fe26564701, 0x56664aa08956aa818a2, 0x984e08d6858a2, 0x400000000000000000005a8340414d8c7, 0x2a5554a64f26e5218e2,
0x1599930b8231df65dd38e2, 0xa9412ac892d8d218e5, 0x1309c11a038e2, 0x4bee082265648fa, 0xbb97dc00852630b8fe, 0x26fbee082656490b, 0x674c7ee9025261b915, 0xe8103b5e4f61916,
0x19d29417ad5b25fd91b, 0xc982e08d6857de, 0x982e08d6858da, 0x9862822656490b, 0x16b4377674260a80cc8241291c, 0x15027654007d0425a, 0x8008205aaaac8181921, 0x47d502016ba4952,
0x64c3058e590ecb957, 0x4c7046b55a3495c, 0x10665545e8b73617ab96b, 0x80000000000000029a8ca305434bcccea5ffa528f3, 0x4c7046b55a2b379, 0x1568541752a536ab6179c91c, 0x20000b535942175508b9b7b1ed96c, 0x80002d408eaaab2076ba4970,
0x4c7046b55a596c, 0x104a071b8c2195971, 0x2000000006e95255b71a5e54320cfe62c, 0x43a52b6f752fa137b79ee62c, 0x2b250a82f7b4dd23462c, 0x1066554596faf61f5709, 0x10f06001e16e971, 0x42b2d9507a1a16e97d,
0x7555a51d555640ec24980, 0x98e08d682562c, 0x2b250a82f4bb554e3b204, 0x800559285417ad4eeaa5fab686, 0x4000000000000000000002aa9aaa90f46537550dfaeab709, 0x2b250a82f7b554e3b686, 0x42b25282f4bb64e54709, 0x202bab25283d4a6e4ea3391b,
0x564a92a9292c954196f, 0xc98e08776a84399f, 0xc98e08776a8391c, 0x215929417efab64e50c63e, 0x2085417efa8ee4ea0c956, 0x64c7568d6a84363e, 0x23eac94a017aa499f, 0x64c7568d6a83315,
0xc98e08d6a83315, 0x98e08d6a8363e, 0x40000000000000000000682151e06cdcea4686, 0x100000000000000000001aa6818b37df7d956, 0xa5522b4c74d9a0, 0x2b250a82f7b4dce699f, 0x98e08d68590b, 0xe94a0821ed649a1,
0x64c7ee0bc185264915, 0xc98e08d05a34957, 0x80000000001200000000001d30d47d93aa93f0ab95c, 0x8160014d51d555644d819a6, 0x40000000000ee52ca5fba0dfefafc9b6, 0x8e63254072069e5, 0x190013f5908540720a49e5, 0xc98e08d05a5915,
0xc98e08d1a5327, 0xac94a07cd81957, 0x1b05c17a5caf675d695c, 0xbaa43b3195eca559a6, 0x1b1fb82f4b95ecea49b6, 0xc982e08d0b6643, 0xb7dc17e8caf675f595c, 0x19305c11a03643,
0x20000002bf75f654ecea337de, 0xc98e087704b67de, 0x9aa0bf75caeeabf595c, 0x4a59094072069a6, 0x1931c10ee083307, 0x1931c11a083307, 0x36b61a814cf76bd67de, 0x1b1855325eadd5cea47de,
0x3630aa643add5cea4915, 0x36b261a81542b7723d3b91c, 0x1931c12c6037de, 0x1931c11a03327, 0x131c11a03327, 0x211c040564643, 0x27e934a265633701, 0x984ef00d64701,
0x131c1a03624, 0xbc8c2e3f1a182701, 0xbc8ce3f1a182814, 0xf8ce3f1a182815, 0x5dd5491f86570c695638, 0x2eaa48fc6b5d65638, 0x5d5491f8d6b82870, 0xbaa923f1a182870,
0x19750e16182909, 0x2b6a11fc3bb5da4915, 0x3e1b8fc65b5d6565c, 0x3e1b8fc6b5d6551d, 0x5fc95f0759285638, 0x3e48fc65b5d26193, 0x7c371f8d6b82193, 0xf86e3f1a182193,
0xf923f1a18251d, 0x80000000000000002bcacbf98e3f6b5d721638, 0xbc8c2e082d6b82638, 0xa81f56a0365c, 0x1000000000000000032aa95ba3796b5cfa1701, 0xf8c2e08d6b82638, 0xf8ce08d6b82638, 0x101400000000000001e6faaa57d8fc782701,
0x17919c11a182701, 0x800000000000000019adaaabfb747e91ceb21814, 0x1f19c11a1821bc, 0x2ef2a1f72bfc0aa5701, 0x17f57adfa971a64814, 0x7d5ffab2315d52d593e870, 0x1f0dc10ee182193, 0x1f2410ee1821d6,
0x6d54249d8d68264701, 0x7c9046b5d65701, 0x100000000002f4043f338ea97d870, 0x1b55092b2255aed7d86b, 0xda9208d6b8286b, 0xf9208d6b828b3, 0x13f59902295556f5d55915, 0x1f2411a182915,
0xda8ce0870e5264260, 0x2b62642f91c, 0xcbaf87d2f4b8a93b7980, 0xf8ce08776825260, 0x5fd44aaa8a968579b, 0xf8ce0877685980, 0x1b519c10ee039a1, 0x17975f2e55e970d8664814,
0x40000000000000003975f0ef4baed264814, 0x251fcab49f7284e1d9a6, 0x1f19c10ee03814, 0x1f19c11a039a6, 0xf94a08272d641ae, 0x6d544aaa8776864643, 0xf9208776851ae, 0x6d4a52ac93e0a479b,
0x2ab3b2098744d8218fa, 0x1f2410ee03814, 0x1f2411a03980, 0x5e547a00f57e9b6, 0x108ce3f04ee1828a3, 0x1519c104ee1829b6, 0x108569006449e9e5, 0x1514250ec1264a28,
0x119c104ee182a3d, 0x10923b504ee1828a3, 0x2e97399aa92eaa5a4a40, 0x42eab4bed004a43, 0xa923f04ee18220f, 0x1524104ee182295, 0x923f04ee18210f, 0x1db0016a8320f,
0x124104ee18210e, 0xe8a00d3d0e295, 0x150a8295557d15d7de5a6483b, 0x2a000233823d4ba9555a59b6, 0x2157ad555f4157548264a40, 0xaaea8295557d15d4b2d36e83b, 0xaa80ef95d505430824320a49, 0x20126ebab3215047b21b28a647c7,
0x12410ee1827c7, 0x4671f82d6b829b6, 0x424ae9f823b6a41a49, 0x1247e3f6b5d65a49, 0x574a519e375b185a51, 0x248fc16b5d65a51, 0x8491f82d6b82a52, 0x20000000000b73b2fa7c33d9d5266a57,
0x248fc7ed6b82320, 0x491f82d6b82320, 0x8ce3f05a182114, 0xa84f2e35b04012ad815, 0x923f05a18210f, 0x2007659d38374d6e12f, 0xb869280c1d02815, 0xc8a1590c20062b5,
0x1750ace9c26d9d6f6e89d, 0x10195d555770b86d4d61b5a14917, 0x4687b57ad2801a49, 0x2d01555d555770b86de4660b5a14a57, 0x4a3383e33586b7e89d, 0x94676a82d0d6589d, 0x2f50a47a9cd09842004ff, 0x2a0d50caac8f53e82130ea9ba419a,
0x40400ba082218, 0xe8025d55d8565d431f9f9aeeac8ba419a, 0x11a00ba0843c1229f, 0x2aebab26aad71aef9aeeac943a5219a, 0x233c95416b5d6519a, 0xbaeca8211be97552aad955529f, 0x233b5416b5d6519a, 0x4670416b5d6519a,
0x2f6b617948fc0f612b5, 0x21551fe544ab556a44ff, 0x8ce082d6b82570, 0x4000000000000000bbbfb09a3cea5638, 0x424ca416b5d65638, 0x8490416b5d65668, 0x2aa77cfd8fc0ea47c9, 0x86eca082d0d267c9,
0x10ec9554c6a62dae9f787a, 0xa9da84aabaee10a6c6abbe6557, 0x21695d200917, 0xaeacc95575c70ceb7e673958, 0x8499482d6b82557, 0x1092082d6b824ff, 0x490416b5d65638, 0x4aae2d47e9516a4668]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x2357b27414ab5d2a4668, 0x1000564c2f3eeaee1379b752f529c7c9, 0x496a82d6b822c4, 0x4ab33a050b9d5cb37a0, 0xc8644dbd217c9, 0x87827d4c840c5630f, 0x2000000004000ba082218, 0x92082d6b8230f,
0x128ce082d0d65638, 0x175d95043b294db5664668, 0x15aaec26e2dfab964eb217a0, 0x55413b59552ceebe5a487a, 0x1bd5f2e5414aae56647a0, 0x8ce082d0d6519a, 0x119c105a182114, 0x1dd94bbae85ba0265219a,
0x124105a182114, 0x12411a18219a, 0x2529a5080811bc, 0x124105a031bc, 0x5436f0468755a5570, 0x2bad9059f413d6638, 0x29534b3aafb2d668, 0x200002aea82aadf33aaa93f5668,
0x20000685d3e43f3b2bb77a0, 0x210867f2a5eb8755a6483b, 0x10dbd5a39e6755a5668, 0x21b7ab4b18755a5668, 0xb847a1b61aa8183b, 0x436f0468755a5570, 0x56649046e847e5668, 0x86de08d0e825668,
0x154b9c10ca582189d, 0x40000000004c82df7667556c21b8e5, 0xeb85d5a2eeb55a52d0, 0x10bdd652366741f6638, 0x8467046c955a57a0, 0x5b217baca468741f6638, 0x8467046b55a52d0, 0x108ce08d682525d,
0x94ab20b705761638, 0x2579586543bb556a47a0, 0x21b79bc6b5e683b, 0x86e4e08d6857a0, 0x8000000000000000000090c20a90d54ea4851, 0x40000000000000000000001252e81a5daaa7b2f88b, 0x108ce08d6a832d0, 0x8467948d68557f,
0x108ce08d685851, 0x2119c11a03705, 0x8437948d68258e5, 0x1086e08d68258fe, 0x3322a8271cecc7ef5814, 0x436f046b55a51ae, 0x8752a09c2709a5570, 0x875a08e76825570,
0x875a08d682525d, 0x109208d6825570, 0x86de08d6a831ae, 0x86de08d685638, 0x1d92aaa4fe90b45321, 0x8455948d685321, 0x849758d685340, 0x109208d685321,
0x212411a0357f, 0x9208d6825311, 0x98d44aaa8a9685668, 0xc956401054a0f7a0, 0xa6de08d6a83204, 0x46a2554efa9685709, 0x8ce08d6a83814, 0x9208d6a83204,
0x2b2ba5504f22cdcea4685, 0x9208d685668, 0x1719c11a0831e4, 0x6de08d05a5685, 0x49046bde5686, 0x9208d1a51e4, 0x119c11a03705, 0x6dead152083709,
0x2329def7aecea483b, 0xdbc11a083685, 0x19241152083709, 0x1241152083709, 0x12411a083843, 0x400000000000001aafb761505e06757ab853, 0xdbc11a03853, 0xaa4aa0706cea1b88b,
0x12411520388b, 0x12411a031bc, 0x10923057685705, 0x9fd83b00ea583b, 0x80000000000000feaaaa6a940b5d664764, 0x27e4b491bb5d65764, 0x27e4b45bb5d65765, 0x2fea26c74b5aa5766,
0xb9daafae65c653da4136e767, 0x40000000000095318248a64853, 0x27e33acb1ba95417e260, 0x4fc9051bb5d65260, 0x13f196ea7a84aa09fceb767, 0x4fc903bb5d65767, 0x424b491bb5d6588b, 0xed835296f9bf569bb8a2,
0x2a12f20028a3, 0xaed8bf625e3f569e8a2, 0xaaeacb5fd54c5046af2336e180, 0xaaeacb5fe4c5046af2336e180, 0x424b45bb5d65180, 0x20000000000093f71efeabd5aa5236, 0x84903bb5d65236, 0x109230756825564,
0x27e4b494b5d65705, 0xa9859c9e73864764, 0x4fc9680d8dd657e7, 0x4fc9680b5d65765, 0x9f9acaf382647e7, 0x4fc9054b5d65260, 0x1b02d3d0e766, 0x15495d4f38ecfe07e8,
0x4fc906b5d65767, 0xb40c0101046c2da, 0x436f680b5d654f1, 0x424b494b5d657e9, 0x52a0852aa939d7c24853, 0x5d774ebb16f552ad5999129f, 0x849680b5d65180, 0x84906b5d6529f,
0x2000000000000037d404c70aaadeb214f1, 0x100000000000000a25767ebc33d6564, 0x4fd404c7ae56644f1, 0x1009c87f060f765, 0x80000000000000584628e15b2866431d, 0x9f920d0d654f1, 0x8000008000000000000005854aa1597a840764547e7, 0x1095d19f57cfd2e4483b,
0x400000000000000001613a6c82a5a17216e879, 0x15d57bbc7796566431d, 0x10920d0d6531d, 0x10923075680d325, 0x5fd542d8e968644f1, 0x4fc969296b82564, 0x52aa6d8095b75f5, 0x9f920a96b82260,
0x55542ea75994a86e4775f7b395249e, 0x4a500d957364004a8, 0x150920a992b824f1, 0x15db0cbec9a9b0675f5, 0x150920a96b825f5, 0x84969296b82564, 0x2e0dcaea3ba5a73b2f5f6, 0x10920a96b82260,
0x15092d0192b82180, 0x150920d92b82180, 0x5424b473ab9de62b4, 0x5215d403eecbc2c2, 0x150920d6b82180, 0x10920d6b82254, 0x54aa3c70c89d2bc260, 0x1086e0a1907c260,
0x54141542a1f453aac57d249, 0x8482a8540c51aaac579c249, 0x21241a182249, 0x1241a1821b3, 0x10920d685260, 0x21241a03295, 0x41056a5642f2b4, 0x1241a032b4,
0x7c079dcde6dd65dca6353092a3b51f2c2, 0x100d5182ebfe0a8ddaef4f2c2, 0x806a8dd6e61fd2a8ddae0acdf111, 0x11615b0e1b822c1, 0x100d5182e3fd2a8ddaef4f111, 0x201aa305c7e0a8ddaef4f111, 0x54638fc151bb5da42c2, 0x5460b8fc151bb5c3f111,
0x5460b8fc13bb5c3f300, 0x44af9ea9682b031d, 0xa8c171f82a376b82325, 0xa8c171f82776b82487, 0x2a31d7fc151bb5c3f49a, 0x54638fc151bb5c3f1b4, 0x4000000000000000057d43d2aab4cae182235, 0xa8c71f82776b821b4,
0x4000000000000000d0bbcc85674a50b93f3622c1, 0x10000000000000003574d5e642b321db849f9b3f2c2, 0x2a7aa3a874f670dd460f2c2, 0x2ab760ca4f67b4852f4, 0x155b575ba874f670dce0f49a, 0x2a305d52a0a8ddaef4f49e, 0x2a766a48e5410b92794f4f1, 0x2a305daa0a8ddaef4f563,
0x54f54750bb8270dd460f564, 0x2ab6aeb750bb8270dce0f580, 0x57d41750bb82a30dce0f564, 0xa9dbca7f5dc104aad56f593, 0xaadd8323704e1b825f5, 0x5460b820a8ddaef4f564, 0xa8c1704151bb5c3f111, 0x54f54750e82650dce0f5f6,
0x151badd52a09ddaef4f49a, 0x2a305d52a09ddaef4f49a, 0x2a305daa09ddaef4f49a, 0x57d41750bb82650dce0f49e, 0x5460b8209ddaef4f49a, 0xa8c170413bb5c3f300, 0x80a864760959749a, 0x40000000000000100955d77990ac9cb6e1254765049e,
0x54c23aa54f6776ba81049e, 0xa8c754a82a376b8504f7, 0x54f54750bb8270dd4655563, 0x155b15e75dc1386e7997564, 0xa8c175682a376b82580, 0x98491ca82bae4850593, 0x54639ad415f576b850593, 0x153082e082a376b82705,
0x15182e082a376b82111, 0xa9841754a82776b82193, 0x155f05d57654192a955a7325, 0xa8c1754a82776b82193, 0x15f505d575dc19f0dcef0325, 0xa8c175682776b82325, 0x15182e082776b82111, 0x54c23aa5413bb5c3f300]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0xa984754a82776b82487, 0x546e0aa54151bb5de349e, 0x155b550c3d801564, 0xa8c754a82a376b82300, 0x100000000000000eab6aed90e826575292349e, 0x557d5ead504cae182235, 0xa8c754a82776b82193, 0x54f54750bb8270dce7235,
0xa8dc15682776ba802b6, 0xaadaa86a7704e4820f3, 0xa8c75682776b820f3, 0xa98476a82776b821d6, 0x1000000000000000000000000556ec194ab4e1b82235, 0xa8c76a82776b82235, 0x54c323ebb8270dce72b6, 0x1518e082776b82111,
0xa984754a82d6b822b6, 0x1bd120142c2c1, 0xcf890b2c0ac2c2, 0x5463afda82d6b822f4, 0x2abee0aaeca82950de3182, 0x202f72a2a5bffa1300, 0xa8dc1552a82d6b82182, 0x52030972b2aaa5b2ac9a6325,
0x80000172a7f25550aaaca95774d46ae977c2ce, 0x1950c95542aab2a552aa55de32ce, 0x1950c95542aab2a552ab5de32ce, 0x19f7054fe5414ab5de32ce, 0x32a7f25554a8fd4aa957575b5b93325, 0x15550ca54fe54152ab5da332c3, 0xa8dc154a82d6b822c3, 0xa8c754a82d6b822c3,
0x404fd676424e81c2ce, 0xbdcb5ed4b760a1d4d325, 0x400000000000003a8dc153b82956852ce, 0xa8c75682d6b820f3, 0x5655a92aad9caadffd7633c, 0x800000800000000753709ba4c36be5ab451dd487, 0x4000004000000003a9b84dd261b5f9d3a81f2dd49a, 0xa985c11da82d6b821d6,
0xa8dc11da82d6b821b4, 0xa8d436a82d6b821d6, 0x400000000000003aaa9ab2591da55be3ed33c, 0xa8c76a82d6b821b4, 0x80000000000000751bb5646e7b4ab4f61d6, 0x2a675a5fee40a93235, 0x151b82082d6b821d6, 0x200000000000000152f2f72e359280d33c,
0x8000002fa929797b94ab5ec5487, 0x1518e082d6b82111, 0x20000012aa05f965c53b1d6, 0x1730b857413dbd84b2e357e1d6, 0x8c754a82776b82193, 0x1908389513a11d6, 0x5d42afd8ad35a83235, 0x175572d57654f63cfa12bf,
0x151aa070487, 0xbaa8150ca9ed2a1822bf, 0x1527554ad9d0b7c1649e, 0x80000000000000182cb41568a34ab, 0xa921f6b064f1, 0x828284a6fe4f7, 0x2eaa67aa95532956a8349e, 0x8c754a82d6b82193,
0xbfa80b8270dce7235, 0x5c63c8dcf6950c96563, 0x15f7504ef2a5d70fba3056d, 0x8000000000000057f52ca6f2a54ab42f656d, 0x231d5a7b6b5c96580, 0x463ab4f6d6b82580, 0x8c755482d6b82593, 0x100000000000000ae31d4caf294ab42f656d,
0x100000000000000ae31d4cae994ab4f656d, 0x8c75682d6b8256d, 0x400000000000000024996aaaa8456b82593, 0x8c76a82d6b82193, 0x118e082d6b82235, 0xb8dc397738cd5f553725d6563, 0x2f6760aceed8f74ff7b555a9, 0xac6159dd92eeaa554975f6,
0x2a257ed4f6d6b8251d, 0x9ec0bd93563, 0x544afda82d6b822f4, 0x1529219582e182615, 0x1000000000000000eaefbea13ab429d36ff, 0xb8cc355ddf199d5af63d6700, 0x2535fd47e950ec5704, 0x55564351e8159972705,
0x55e4839395a774e, 0x42aa4840d40674f, 0x201776ee55eefe754274b56d5ba9c338, 0x100000000000000ea6a1ff75d595b59d51ac943f72350, 0x94aa5280d406764, 0x2ebb215504eb3aa31d660c764, 0x2005c94039000c795, 0x4000000003a98c32eeabbb6b3aafad57bd53f722f3,
0x2a61d54aa7b6b5ec52f3, 0x100000000000000ee31542ff33ae87c62b338, 0x100000000000000ee31542ff33ae87c3b350, 0x54c3aa954f6d6b82350, 0x544aa954f6d6b822b5, 0x54f5cf5652bad99d5af7e6764, 0x2a7afeb0accadd99d5aeafea4764, 0x544aa54f6d6b8251d,
0x54c3aa95416b5ec52f3, 0xa987552a82d6b822b6, 0xa89552a82d6b822b5, 0x40000000000000015f4baf95dd96b5da42f3, 0x65cbb214802af338, 0x3213d3a86426af2d6b82557, 0x200000000000000000000e032aa56bc9da161990c764, 0x940141929820023a,
0x20000000000000000000182a12aa56bc9da161990c764, 0x1000001000000000000003d202aaaa085e410027e7, 0x556dd4f6a7fbe3305b7aa644f6, 0x554a7b53fdfb935b5ec6417a, 0x4f7b3ab56c23b4f6, 0xa8954a82d6b8211f, 0x1000000000000000010b52b2aaaaab53b5da417a, 0x54c39654f6d6b8217a,
0x5449654f6d6b8217a, 0xa892ca82d6b8218e, 0xb8dde77aabe373b5ec52b5, 0x200000000000001c36306852be5d62f3, 0x1d5bb06fca3184b7e55030, 0x200000000000000002f66e63185d54353b5e46030, 0x40000000000000015ee4a054b5e462f4, 0x80000080000000075339bcc36a7d3a965d649a,
0x2ee1302eaab737baba795f3b5517c, 0x544b54f6d6b82030, 0xa896a82d6b8217c, 0x1731a94d3db5af2b2f18b, 0x5450974f60fee419b, 0x449654f6d6b8217a, 0x2f762aa95532956a8318b, 0x2f762a865532956a8318b,
0x892ca82d6b8217a, 0x896a82d6b8218e, 0x200000000000001dc663856642b7c16193, 0x54ca1aa86416b5da4246, 0x54c3aa86416b5da4246, 0x2a61d5a7b6b5da4246, 0x2a650d676416b5eca32b5, 0x200000000000001dc66394dc4ab7ce32b6,
0xac350a4ad06ce32bf, 0x54ca1ab4f6d6b82193, 0x2beea4a416b5eca32b5, 0x400000000000003b8d4529b8952ce32bf, 0x2a63509546e7b6b5e4e32bf, 0x54c3aaa4f6d6b822bf, 0x54c3ab4f6d6b82193, 0xa94a1339b82d0ec64316,
0x54c399e416b5da4316, 0x15d684ef6416b5eca32b5, 0x8000000000000002a94a1909b86570de3350, 0xa98704f6d6b82350, 0x556cb53b9ec0ae44f8, 0x554250974f6d0eca351d, 0x544827b6b5eca351d, 0x54250974f60fe7559,
0x544827b6b5de351d, 0xa8904f6d6b824f8, 0x54c3ab416b5ec64568, 0x54c3ab416b5da4593, 0xb8c2553ba65ad6cafec5a9, 0x54c70ab416b5ec55a9, 0x54c3ab416b5ec55ea, 0x7dc7ba5ee1825f5,
0xa9875682d6b825ea, 0xa9870416b5da4316, 0xa987d282d6b822b5, 0x1530e082d6b822b5, 0x556dc553ba640aee1700, 0x200000000000001e4250a9ddd6d2a4aa1704, 0x2aa0954eff7200bcec764, 0x5490ab416b5ec55a9,
0x5c6384b457c704, 0xa895682d6b8211f, 0xa890416b5da4700, 0x1512082d6b8217c, 0xbf96b7040ae433c, 0x33a08ae001764, 0x14aa84950077c6, 0x2e7ae3dc16b5de37e7,
0x80e94bba0347e8, 0x24855a7b6b5ec5579, 0x2ebee084b5de37e9, 0x44ab4f6d6b82559, 0xdbdbee4d1d612afd9c579, 0x6deca537353a6b5d2afd9c5b4, 0x100000000006abf8ef228eb6efcac7ee, 0x800000000000005757b50a84cba3969ac21555c579,
0x24ba7556564ce08347ee, 0x40c3657b5b7599595933a9654f5218b, 0x44ab416b5ec518b, 0x895682d6b8218b, 0x112082d6b82493, 0x209554018d563086aaaabab37834fa, 0x9c3630abd655655660824ff, 0x1386c6156bcccaadaf6379c559,
0x2a651855ae11daf6379c56d, 0xbe8205dd0a83703, 0x9deec6156bcccc8d5af637ab703, 0x2a651855ae11daf637d56d, 0x10e57aa8d4dd76ac703, 0x40000276c6a048762cf705, 0x1b036740b950027e7, 0x54ca30ab5c23b5ec647ee,
0x2a63855533e3b5ec60c7f1, 0x54ca30ab4e3b5ec60c7f3, 0x2a6518555271daf637d7f1, 0x2aa77630bba8642e85ec647fd, 0x2a651855a71daf637d56d, 0x54ca30ab4e3b5ec6456d, 0x200000000000002cce174fab684647f1, 0x54c3ab4e3b5ec6456d,
0x200000000000001dca38b7b7c19c7f1, 0x1095d43b7f3, 0x100000000000000ee331c5a9d743e7ad7f1, 0x80000000000000753198c2aa5acad5be7f7f1, 0x100000000000000ea651855a795ab7ca47f1, 0x4c5a8ed3200e57d7fd, 0x554aabb333aaabd3a9aaeca47fd, 0x100000000000000ea63855a795ab7ca47f1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0x1552cd8e765433abaeca47fd, 0x54c3ab4e3b5da4246, 0x10d8da5553aa9daa1f9b32f3, 0x5541c385810007f1, 0xa98704e3b5ec642f3, 0xa98704e3b5da480d, 0x2a61d552255af6137d2d5, 0x40000143632877ec50d292701,
0x2a61d552e0d5af637d0eb, 0x11b95297aa8d477d76ac2d5, 0x200000000000001c6e4aa7ede6e55b6e36e2d5, 0x54c3aaa44ab5ec640eb, 0x1494a555d3b1476aef2ad4ea, 0x15d9d4a9ad22b5da4568, 0x54c3ab46b5da40eb, 0x200e4b0aaaa8403d6103,
0x2018ddca3b861191, 0xa987046b5da4316, 0x201ee5426a3a854e908f57f3497, 0x2012aba6bf2150abc2107aae2568, 0x14806148556d, 0xae9afc85554b9908359574e568, 0xa98754a9c76b82497, 0x100000000000000ebb2630aaaca9b9491aaa1593,
0x100000000000000ea77261aaea9b94c7682a36ff, 0x54ee455549c76b822bf, 0x54ee45569c76b822bf, 0x400000000000003a98cddaabaa6e5fb0a54155e2b6, 0x2a6396aa84dc3b0a55c4e2b6, 0xa98c5569c76b822b6, 0xa987569c76b82193, 0xee872fba15959d55c568,
0x200000000000001dee4a31ac94c2356842a3568, 0x54ee4c304e3b5ec52f3, 0x2aa776199cddeb50e4e3568, 0xa9dc98609c76b822f3, 0xa9dc8a09c76b822f3, 0x15318a09c76b822f1, 0x3a017406102f3, 0x1d14051faeaecaa84c5506400568,
0x3a283bc61ecac516400633, 0x4150055537b90f98aa0c816aece568, 0xa9bdc87cc50cbeb9275752e568, 0x1530e09c76b82350, 0x54ee45568d6b822bf, 0x54ecd568d6b82568, 0x2a72a16977b5de35ea, 0x2928ee54a0e8d5555c633,
0x400000000002d41005553b914c676fe90b42555c6ff, 0x15318a0b876b82633, 0x15318a08d6b822bf, 0x1530e08d6b822b5, 0x4e19155ae1991ab5da0c559, 0x2bb22ab5c23b5da4559, 0x155554c843c102568, 0x47aa042d41025ea,
0x2bb22ab4e3b5da46ff, 0x2ab2e7082eab320afae4701, 0x5555aaa11d55564aea380703, 0x2ab2e382eab32b51c6e4703, 0xa8d500e9d680f, 0x5665c6a11d540b3609e810, 0x2a004aaac98d5423aab6400812, 0x2ba6ab4e3b5da4701,
0xd8d555d5c253d235cc4815, 0x2ab76630ca9433ab5d5c64815, 0x2ab76630ca9433ab5d524828, 0x11aaabd9f955aeab32b506546483b, 0x15557b3f50ab5c32b506546483b, 0x4058d555409f32ab2085a351853, 0x13aaae82aa3aaacc9c76eee13cd1b5, 0x54a630ab5c23b5ec6458d,
0xaabd9fa855439597b5ddc240df, 0xaabd9fa8554b597b5dcd4240df, 0x2a53f50aaa4e3b5e4a40df, 0x44807b99535572eacbd557424b17ee, 0xaabd975543595978eddcd4241b5, 0xaabd975543d5978eddcd42483b, 0x54a630ab5c23b5da40df, 0x1095d4658d,
0xaabd975543d597b5e54241b5, 0x106c6aad92ee9d2fa057ee, 0x8900f7201aaaae80283b, 0x54a50ab5c23b5da41b5, 0x54a50ab4e3b5da4559, 0x1552cd8e765433abade47fd, 0x54a2ab4e3b5da47fd, 0x100000000000000eaaa6b50a87ab2a751e4853,
0x100000000000000eaaf2350a87ab2b51e4853, 0x47aaaab4b2a1ca06862, 0x155791a8543d597b5da4868, 0x82b550cb4230e9ddf7ee3386b, 0x5490ab5c23b5da486b, 0x5552abba79c08413870, 0x2aaaf2a30aa956382fd6870, 0x155793855533f2f0da4870,
0x2aaaf2b721526c1f5413877, 0x5490ab4e3b5da4877, 0x15553f4b75c3a7152e488b, 0x544ab5c23b5da488b, 0x544ab4e3b5da4246, 0x1550952955f97b5da47fd, 0x155973a7767c05d6896, 0x2aa00c6aaaad509810008a2,
0x7676563350c2938a3, 0xa92104e3b5da47fd, 0xa8904e3b5da480d, 0x10000055537391a7752287637d705, 0x2bb2630aaa46e85da42d5, 0x16aabf9be8564be91ab5ec646ff, 0x92300d55574240e705, 0x2aafe6fa1569aca5f55aee7f5500,
0x555fcdf42ad35948d5aee7f5500, 0x2aafe630aaa5c3b5da4500, 0x2afe630aaa5c3b5da4500, 0x2500d555505ef674f6ed5da1d7b77d525, 0x2ab3a630aaa946e85ec645a9, 0x155553b2bdc98db6b6a83684, 0xaac9d95ee521deae85dce4525, 0x2ab3a630aaa46e85da45a9,
0x54a630aaa5c3b5da4500, 0x2aa72a350ab5c6ea1dcee46ff, 0x190eaab2d0aae9f6127815, 0x1146aaab670836b6537283a6a4828, 0x20000000000001643aaaad9c2abab2e3bbd568464828, 0x10000000000000b21d5554de150acbcddabeab7ca4896, 0x20000000000001643aaaad9c2abaaaaf365d568642c3, 0x1555535a8543b9b51ab56c68b4,
0x190eaabe70a874336ea1d8c248bd, 0xab42010fedc38c3, 0x1000000000000006aaab6a30aaeaaab8c1568642c3, 0x554e30aaa5c3b5da42c3, 0x100d2e2dcee4191, 0x424c918d21b0ac9edf8c25bf7f0d4ee, 0x12460af595d584b61fe6ff, 0x54a50aaa5c3b5da41b5,
0x200000000000000d5554d6a150acbcddabeab7ca4525, 0x400000000000001aaafb842a15979bb51ab7ca4525, 0x800000000000003555f7085575555e6c156864182, 0x400000000000001aaabcb842ad7b37b51ab7ca4525, 0xaaaad8d42a1d0cdbaea84ed6ca46ff, 0x5490aaa5c3b5da4182, 0x54a630aaa46b5da41b5, 0x54e30aaa46b5da42c3,
0x15557b2bdc98db6b6a832d5, 0x5490aaa46b5da4182, 0x800000000000007559931a84fd55522b492f2d5, 0x1539712b3aee01dd2f525, 0x967455287e035a9, 0x100000000000000eaa72e6329faaaa4568642d5, 0x80000000000000795593195ba76ef6864684, 0x55554f46f65529d5c0836ff,
0x55554f7d5ed4c195d5bd5186c647ee, 0xaaaa9d98ded4c1dd5bd50ec647ee, 0x155553b31bda983bab610ec647ee, 0x200aaaaa6b57b53357aa3ff7b6e828, 0x55554ecc615335dff55ab7764828, 0x54a630ab5c70b5da40df, 0x195d2942aabba31b5ae4500, 0x54a630ab46b5da40df,
0xc875555b3854fe4ee150b476e42d5, 0x54e30ab46b5da42d5, 0x200000000000002d4e5c90acebbddeab492f4ea, 0x10055555085edfd67caa1d2e4500, 0x400155550ae85d4fe15758fae42ed, 0x200000000000300055542a10a9ad2eb568642ed, 0x802aaaa8665edfd64352f52e44ea, 0x802aaafb842feb29b0ebbae44ea,
0x5490ab46b5da4182, 0x544ab46b5da40eb, 0xa9c610435b5da4246, 0xb800000000000000000000194a3938f404376246, 0x2e000000000000000000002d5546309c9de02dd6246, 0xa9c61046b5da4103, 0x15557f3f7b9d555551755d6129dcf246, 0xa921046b5da4246,
0xa89046b5da40eb, 0x15154a698062ed, 0xaaaaf8ded574f5772d27316, 0x400000000003daa00aaaa1318557564a7b6168a704ea, 0x800000000007b540155542630aaeac94ce168aa14ea, 0xa94c615549ce16b824ea, 0x2aa7a350aaa4f3e10de3525, 0xa85c8755553938675554fb610eca3593,
0x2000000000000147aac9bc2aa15eadeab7cea1633, 0x546350aaa46bb616b861593, 0xa8c6a15548d4e16b861203, 0xa84ac9c6a121e300, 0xa8c6a15548d4e16b82203, 0x2aaaea350aaa4a72b6053a1300, 0x5556c6a155494e56c2182300, 0x5555aa104a73e1c7a1593,
0xa9c615549ce16b82300, 0x1d042abaee5f91b5de70633, 0x1d042abaee5f91b5de3633, 0x3ba50a874a14aaadea1684, 0xa94c615549c76b82633, 0x40000000000000005d5ac96d63684, 0x24ab5743d95aba1700, 0xa554016e0f7ee,
0x402aaaaac802800, 0x5752abb29b55594d97c6aaa1700, 0xa554001b3f801, 0x55f46a15549ca36b82701, 0x80000000000000b512a5acbbfab6ec2380f, 0xa801aab26a350aaa46b3bb65fb95553e700, 0x261e55deba165c83812, 0x643cabbd76774e52e5c7a1828,
0x1555b1a85552359dd70dea1401, 0x205c875559351a8557564e50aa3b4e700, 0x85c879577aec9e52e5da2812, 0xa8c6a15548d4a36b8202c, 0x200000000000001d5552aa15694e74602a1401, 0xaaaaa5542b61dc04497, 0x1b18d41234e7fc0ae683700, 0x56403b9597fa9c8dd524ccabeca4109fb80f,
0x80ac805590f2000237a, 0xa9c615549c76b82401, 0xdea93e007580, 0x200000000000001d54c230a9acf2f68a3812, 0x10eaaa2aea8485a12dfad829, 0x15555391a8542a5042d5d2dfad829, 0x8000000000000075553d1854557595ab45b6326, 0xb655d73a1a4c83497]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x2aaaa72350954a0dba674a34a0, 0xaaaf8c2a66acbdaefb6326, 0x100000000000000eaaba50a9aca72f68a386b, 0x1000000000000006aaaa6b55d50a8564f42ea0270896, 0x100000000000000eaaa72350ab6564e56a023896, 0xaaa9c8d426dcfdb86fb68a4, 0x200000000000000d5556c6a150e94e3483548a5, 0x14855979d977755078b4,
0xa9c61569c76b82326, 0xab8615549c76b82525, 0x8000000000000075550cc85552359fd568a3701, 0xa9215548d4e16b82203, 0x400000000000003aa455497ea023701, 0xa9215548d476b8202c, 0x200000000001ed50055555d508557564a67d568a3812, 0xa94a15549ce16b822b6,
0x200000000000002e432d5d5928aa0234ea, 0xa9215549ce16b822b6, 0x1132a2842c502300, 0x100000000000000eaaba50ad8e72ee390aa62812, 0x555553215577026ad1c0b8a4, 0x1559d990aabbe9c0f2ae28a5, 0x87e153080161fb8b4, 0x5652a0959ffd5539795b00ab94e7c209fb8bd,
0x96a6faf80c891fb8c3, 0x1505412a7b53b5535571a8cd7d4b1cdbc26121b4, 0x1b15412d953f539ff2af9efb37eeb399212b, 0x200000000000ea03547755535570bfa99ca72e6a3930e6212b, 0x54082caa7fd4e46ea926655f64e7dd4e612188, 0x2a03566490c8e950041b4, 0x54082ca8f6aa72faea926655f64e7dd4e612188, 0x800000000003a810d51dd554e5c26bf269f397357d93046a612188,
0xa9215549c76b8212b, 0xde9be007188, 0x200000000000001d54c610a9acf2f68a31b4, 0xa921568d4e16b8611b8, 0xa921568d4e16b821b8, 0x55554210a8555655e30dea1203, 0xa921568d476b8202c, 0x2aab6e10a9aca73e10dea11b8,
0x2aab6e10a9aca73e10de31b8, 0x5a2874a70bd76203, 0x155554c87c1002259, 0x3e153460b4502268, 0xa921569c76b8212b, 0x15240fefdb86fb6193, 0x400000000000003c9c9d46751aa0231b4, 0x2aaa6f5099e47af0de3193,
0x10aaa8a195010b45b61b4, 0x800000000000000503ae5568aa11b8, 0x15154208d476b861268, 0x15154208d476b82268, 0x1000000000000006aaaa99099e7a1f68a32b6, 0x10de3d74b5dea11b8, 0x1524208d476b821b8, 0xaaae98c26977f39f35532a1268,
0x55555aa130b0b45b921b4, 0x200000000000001d5426309bca73e168aa1268, 0x200000000000001d5426309bca73e168a3268, 0x200000000000001f74a131e94e368aa1280, 0x15298c209c76b82268, 0x200000000000001d55aaa13794e7c20a12b6, 0x2aaaa9557b31829571c6e72cb, 0x1538c209ce16b822b6,
0x1556aa84de539d1b5b2a12cb, 0x1594a802aaaaa554fcc26400297, 0x1538c209c76b82245, 0x2aa131f564a90b5dea128a, 0x2ab32a11ebac9a113262297, 0x555421308d64a90b5de3297, 0x4218f4b1b5dea12b6, 0x100000000000000eaabafe1f265dc602622cb,
0x2a078ca02d5ba5062d2, 0x540382395509ba4ba151ac94fb3f2d2, 0x150025555426f21977595084d5ceecf934e2d2, 0x5406a8eeab2ee130bcf207b52e1b7, 0x1524209c76b821b7, 0x2af2a70a87521f78724d, 0xc8755551bc855765b6e1b20b297, 0x1000000000000006aaaad50a8555b65748aa0b174,
0xa921568cb6b8202c, 0x54a635d5548d6b82174, 0xab84615548d6b82174, 0x170000030d8c2a625e182297, 0x5554c230a9acaaeb610de32cb, 0xa4a53fd4e99daddf502d2, 0x41ae55716e7d5c2eb, 0xab8461568d6b822cb,
0xab861568d6b822f1, 0x32765703ea83a15972f6, 0x2000aaaae95ed426ae55b579029530bd1c6, 0x4000000000006000aaaae98ded575dcab6a3531e31c6, 0x3a0b5e83d680042fc, 0x156802aaaae98ded575dcab6b305e318a, 0xa94c615548d6b821a1, 0x451aaaad9c2aba6ab49b95a3add1b5,
0x2aaab6a37b55d772fabe8a955bd2fc, 0x400000000000001aaaada8ded575dcab67531e3316, 0xa9c615548d6b82174, 0xa94c61568d6b820df, 0x47aaaa9e8dedff4ab6ae04151bd1a1, 0x2aaaa72a37b53becabadaca83e3f0c297, 0x134ad49ed6453f551bd2c3, 0x1000000000000006aaab6a30a9acaaea7568a31a1,
0xa9c61568d6b820f3, 0xbc993f386abedad2a53174, 0x12ac82055904e4800413f, 0x410055555d50bdaaebba4153056a700f2, 0x8200aaaabaa17b50bb9545305e3174, 0xaaaa85742eb0d40d2301a1, 0xaaaa9f85edff4beae0742aa301a1, 0x2aaab6eba1535954253584c6a30255,
0x8000000000000035555b708543a55bbd568a31a1, 0x1000000000000006aaab6e10a874aa5d568a31a1, 0xa921568d6b8212b, 0xa94c6ba08d6b82174, 0x17d3af8f675450de31a1, 0xabe9c208d6b82193, 0x1570c208d6b82174, 0x15298c208d6b820df,
0x15556a84de3777b5b231a1, 0x1538c208d6b820df, 0x2b2eea11bd2ef0de30f3, 0x1555b7084de3777b5b23111, 0x1524208d6b820f3, 0x2bee306f7b5de3111, 0x2b2148523d786f7c193, 0x2b2148523d7b5de3193,
0x291d674b76b821a1, 0x2be9063d7b5de3193, 0x1f1bad25b7b5c6c1b4, 0x15f4ad2f7b5de3111, 0x6429d6ecdbdaef7c1b4, 0x151208d6b82111, 0x4a0aa84843a13146aaaaa806193, 0x801092eeb6f3a197acac802203,
0x740292eeeaab7b97acac802203, 0x2e1865271daeb379c245, 0xaa8129515521aea806255, 0x80084a03aaaaac802258, 0x8008a03aaaaac802268, 0x2e1865271daed79c245, 0x5c30ca4e3b5da0c280, 0x74b2092541559086aaaa6d8e39528a,
0x321648cd73a150ac9edda9daedf09c173, 0x104014aa807500217b, 0x25d902ab7564908eaaa151827b0a9bad1ad, 0x74e0f6aca8c92555574343202b6, 0x1d9f00dab757d5ea66aaaaea9d4bbfe6712bf, 0x3a707b56546f53d55574343202b6, 0x1d380bd59752da9dcbd67542ea6b5b9d1ed1ad, 0xca955424ed5ab2faaab702aa56ac2cad13f,
0x2e1865235aed79c13f, 0x5c30ca46b5da0c13f, 0x74029eeeaab7b97acac802173, 0x4a0aa8152a6300e555405d6193, 0x5de56194decce8ee777ab1ad, 0xbbcac329bd9906e777ab1ad, 0x2e1865271daed7d1ad, 0x7402956eeaab0cbd6564240e173,
0x5c30ca4e3b5da4173, 0x5c30ca46b5da413f, 0xb861046b5da41ad, 0x4a50836b213b5da0c193, 0x4a50ca4e3b5da0c193, 0x239f0837a13b5d660c1d3, 0x1f30940e75831fa, 0x239f0837a13b5da0c1d3,
0x2486537a13b5da0c1d3, 0x155085654175959bbb0e561203, 0xaadb85656537b3650e46633245, 0x5e6e7dee537b3650da3328a, 0x2486537a3b5da0c1d3, 0x490ca4e3b5da0c193, 0x2bf0837a3b5d661b203, 0x2bf0837a3b5da1b203,
0x7400ae8c00aaaaac802280, 0x1000000000007d00a7baaece86537b23d1e428a, 0xbc975ee537b3270da1b280, 0xbc975ee537b2f0da1b211, 0x26f3b3b332abae2edd8fe42245, 0x1550053792ecccacca8cbb763ffd3e245, 0x2486537a3b5da41d3, 0x800000000000005f09fa82b3ae3ab492cb203,
0x490ca4e3b5da4173, 0x800000000000005793f3f2aeca8dd6eadd2ceed193, 0x100000000000000af27e7e9d5551b82add2ceed193, 0x2d9571cce81ab9aa4ced1d3, 0x17032aa63d5d55d9530855dc759b74fc1d3, 0x400000000000001cc8575767555520ab7ca0c1d3, 0x200000000000000cde410ceaaaa4156860c193, 0x8000000000000057909fa97555520ab7ca1b1d3,
0x490ca46b5da413f, 0x921046b5da4191, 0x7450b7d274128001193, 0x2a078cbb94a86ce3597351af8f23193, 0xf8cf4c83d0001d3, 0x955aa1febaa9f282aca8060e7, 0x800000000003a8016ee5f0ca4f2f529230e7, 0x10aaa8435d5903ddfe193,
0x5dc30ca4f2f0de30e7, 0x5e4252a47af0de62193, 0x2f210a9523d7b5de3193, 0x921948d6b820e7, 0x56774342f6b6f62800d95213f, 0xcaa54014ddd5e172b9f6deda12daccc13f, 0x2eaa7e65f0accacfde8bbb2a114f, 0x124209c735b8213f,
0x124209c76b8213f, 0x17f3c97777b5de3193, 0x401f92a76f653be82f372a6b56abcaacc1f9, 0x2004c3a9babbd76fc2b2af2eeef7aaa3caacc203, 0x14ec8274ab213d90800d5552211, 0xe9c3f542e353d9f1dfecb40555521b9, 0x642a01b40590c1fd, 0x9c0b38000d5521fd,
0x10e0000fd2e82211, 0x12e80a76a14a9ecf8eff65a02aaaec1b9, 0xb8614c8d6b82150, 0x1f30941a15831ab, 0xbcbe97c2b3b22ab5d6a314f, 0xbdb2bf6d72ef8071b9, 0x9214c8d6b8214f, 0xa9abcbaba55054d61d93cc164]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x124208d6b8214f, 0x1000000000007d28069baf473aaaa356db492f164, 0x326b6c9546d8dc395193, 0xe940e3d2a52c299d240e1ab, 0x44ca46a3b5da4164, 0x2e6aea5520a9c8dba1173, 0x890465b5da4164, 0x9541e1b82173,
0x11208cb6b82193, 0x11208d6b821a1, 0x100000000000000057d91b66ca3ab5da41ab, 0x2eb36155c25ab5ae41b4, 0x1595d990bcf7d05466a41b9, 0x2b210864a6e7d9ac954aa41c9, 0x2a48675e3ab5da41ca, 0x2000000000000000a391b66ca3ab5da41ab,
0x200000000000001d5c610bfab8b568641b4, 0x2000000000004ab84bb06a51cf, 0x54dc217b2d80ab4e6a41f9, 0xa9b84212ab80a9dce6a41f9, 0x15555d085fd54dc2a9ab5a41b9, 0x200000000000001d554d2e153f55992d8cd7e5ea41fd, 0x2a9085fd5642a9a9dda41b9, 0x549095e3ab5da41ab,
0xaf5c2b3ab3254ab54971b4, 0x1701984b5706e141b9, 0x56417b5975dd9b567d56a4130, 0x2a90864a6e0a4d65fd2a41c9, 0x2a90846ef1cd67dd2a4130, 0x2a90846ef1de7dd2a4030, 0xa921063ab5da4030, 0x400000000013a1bf6a94db06a641c9,
0x173f9e6ea285d6e57f1ca, 0x55556a3537aa98cdab2f2eb2b2a7111f, 0x151c7b2ab24eab9dda411f, 0x1d2406553863511f9, 0x5471955642ab9dda411f, 0xa89063ab5da411f, 0x54e3095e2bb5cb51c9, 0x549095e5b5da41ca,
0xa921065b5da41f9, 0xa89065b5da41f9, 0x5455d50c8adb182641fd, 0x49095563ab5d664203, 0xbabc55287e03211, 0x40c5b0555ee5ea0a552237, 0x200000000400012a4178, 0x49095563ab5da4237,
0x26a184ad32daeb3f5240, 0x15243c506245, 0x5c30855a6e2d8dd664240, 0x49095e3ab5d664203, 0x49095e3ab5da4203, 0x921063ab5da4030, 0x2f20542aa12b6c6d53f517a, 0x800000000000005973f4b64c64ab413f2b240,
0x4495e3ab5da417a, 0x89063ab5da411f, 0x89065b5da411f, 0x400000000000003a922d9475682a31f9, 0x4000025e4ae0687692f240, 0x205342280e946c25e, 0x250b49637007260, 0x2051864c28349946c25e,
0x1537b384b6550eda73b5c25e, 0x54d0e941d5074a5126c, 0x80000000000000f5b990e55ec0ab8b950d26e, 0x40655cfd1a36280, 0x4a01a371d200239, 0xa9212bc756b8213b, 0x940e40c600217d, 0x5cd6561d5557b2c357b4bafd17e,
0xb8612aac756b8217e, 0x173d58f252cdd955c1f9, 0x5d4a680933a9f2230, 0x400000000000002ba9fbfa87545f51b499b0237, 0x100000000000000aea630a8dd56c720aa545db0237, 0x4dd419db29e4c83239, 0x2ea61842ad90552aefd514c, 0xb8612bc756b8214c,
0x9212bc756b82237, 0xa985fce1001d5c239, 0x64e4b6595d9bb69ad74a5125e, 0x200000000000002e6c2b6d577f51cd62ecdc26e, 0x80000000000000b55b2d9655dc61a9a9c5bb125e, 0x2be91eca3ab5de3218, 0x892bc756b8217a, 0x40000155e4ae2a95c570de317c,
0xaa42d89b0134c218, 0x8ce12876055995239, 0xa83bbaee6a83a1353ba5d5edc0ba9541b1, 0x2b36709556430bb5c332e1b1, 0x56410955641bb5dea601b1, 0xacd9c25b28a9b73dabfe100, 0xa9212bcb6b82100, 0x490a864554b5aaaa3017c,
0x2e484aae51eea955aaaa11b1, 0xbb8612c98e91326311c9, 0xb8612aacb6b82150, 0x3f610a8dbe7b2a8517d, 0x1719c250ec0aa19117e, 0x9212bcb6b8217d, 0x3219354ad4899b417e, 0x892bcb6b821b1,
0x12420c756b821be, 0x46708f490927d2f1c9, 0x12420cb6b821db, 0x1120cb6b82218, 0xa921282ab5da41ab, 0x3fae789704a6b21a, 0xa921284b5da41ca, 0x55e562d9c550de321a,
0x2000000000001bd84b1aa521b, 0x57d62d9c550de3239, 0x100000000000016fcf5c0d0de323a, 0x11a028000000000000aaf2572853260bcade323a, 0x20000000000002a94c678f0de3242, 0x56754320f7548525e, 0x293dec876055995267, 0x2b3aa17b2da41750aaaa126e,
0x1529425096b8223a, 0xa67477280000310c, 0x100000000750424aa0bb87665ef76e4a4ba9540fc, 0x152425096b86110c, 0x32284760550ceb11e, 0x400000001d652125594bbeae9bc8b76e4a7dc551b0fc, 0x152425096b820fc, 0x10dcc97419d6b5c395100,
0x5eee5a5539f655aeb993411e, 0xb8612a82b5d66411e, 0xb861284b5d664122, 0xb861284b5da4150, 0x172a8553361718d5aeb3ec17a, 0x5ed5e74feae3255afeb2a317e, 0xb861282ab5d65100, 0xb9f7b36170dd4aad5559517e,
0x921927e4a1cab9b2a482180, 0x101375392bbabbb9baba4b2a48211e, 0x1041d0a961002180, 0x5c309567b5d72111e, 0xb861284b5d721180, 0x100000000000001652bdacca94ae7682a62183, 0xb861284b5d65100, 0x170c25096b82122,
0x2a2ae96c5a9dd5a611b14c, 0x94a12a82b5da4180, 0x10a84d558c271ab, 0x800000000fbec02aad50d946e95b32e821af, 0x5d54204a54a4fdab1b0, 0x20000000023a40dd54d6af776ae374f9975c71af, 0x2536741e50865f2a7536454190, 0x942c0012e821c2,
0x9212a82b5da414c, 0x921284b5da414c, 0x5caa1506c2e2ab5d6a317a, 0x32eea2ec2ed903ba1180, 0x2a2e96c2ef71cd4190, 0x9212acb56b8217a, 0x193b5096654aa14ab5d6a3180, 0x179759fd5c6a2ab5de3180,
0x124250556b82180, 0x4909567b5c6c186, 0x9212acf6b86110c, 0x65dd4e13c6724ed111e, 0x9212acf6b82100, 0x55421096c670ba955aaaa3011e, 0x117f675f0ba55aa517c, 0x12425096b8211e,
0x2000000000001bd85c51a717c, 0x3a1bf6a5545152ee117e, 0x200000000000001d7d23d9c55685183, 0x40000000001a9f05ec2e52a8555aa5185, 0x57d23d9c96b82183, 0xf85325b0b8aa182185, 0x2000007ef696d8d4550da4186, 0x1125096b82183,
0x92104ab5da4130, 0x12420956b82130, 0xec8a0c80e414c, 0x12420d6b82130, 0x80000000000000b909b9afd6a135bc8173e14c, 0x400000000000005aadb9b9afd6a133abc8b1e14c, 0x1120d6b8214c, 0x100000000000000ea651ab5746b95558664180,
0x800000aabfceccab4e54f0da10c185, 0x2ae1184bb6abed0da4180, 0x1570c25db55d3aaadfa1185, 0x55c30976d54b0da4180, 0x740855fe551cfa118b, 0x15531c2a1db55d3aaadfa118c, 0x4000000000000013e856baaaefebd6f61190, 0x4000000000006900d59d28543b6aba75558a4190,
0x2aaf2350aaa46b2f0da41af, 0x54e30a876d54b0da4190, 0x54e30976d54b0da4103, 0x5490976d54b0da4103, 0x200000000000001d5c30976d5435558e3185, 0x15556aaeae847a09b4d190, 0xaaaaa6754092831b0, 0x2aaa6aa353f91d5644b831b4,
0x200601744c821b9, 0xaaaa9aa8d42ab21f5d12eb754d1b4, 0x190932100f611c2, 0xa9212edaa96182185, 0x2ae184bbebed0c3f1b4, 0x55c30977d4b0c3f1c7, 0x23d56eca106bfe831c9, 0x2a484bbebed0da41b4,
0x472593bca7d4a2bd211c9, 0x800000000001e00aab3a50955574d43551e0c1ca, 0xacd9c2abbbafaf0da41cf, 0x15555355519fa4e35ddf451cf, 0x200000000000000d564e546150efaead7ddc7ea41db, 0x5490a877d4b0da4103, 0x5490977d4b0da41ca, 0xab8612efa96182174,
0xacd9c2b6eb3a630f27d5c1c7, 0x5490977d7da1821b4, 0x2aaaa6aaa30ae87d74d777dfb4d1c7, 0x2aaaa6aa70aeaee9ae9aeee937549c1c7, 0x1000000000000006ab208543ba6ba75558e31c7, 0xa9212efa96182100, 0x555de1559084cb0d2a4185, 0x400000000000001aaabc9c2aa95d6ed94692f1af]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x5490aaee8cb0da4103, 0x5490cee8cb0da4185, 0xa9212e8cb0da41b4, 0x2aaaeaa70aac847a25caf611c7, 0xa92155dd19618202c, 0xa9219dd19618202c, 0x15555b38575567417be421103, 0x43aaaa8212a94eae0af2185,
0x152425d196182100, 0x175516bb6aea289d5c103, 0x404355fa37cc185, 0x200000000000001d490976d5c155586103, 0x175570a14b5556fa157c1af, 0x80000000000000757916bbb2ad555861c7, 0x2b2765700d4dfa15971ca, 0x100000000000000ea486777dc1555861cf,
0x40014c850142, 0x192cd92e0129571db, 0x200000000000000d5490977dc1555861b0, 0x1529425db061820f2, 0x2aaaa9908574321a1d1bd18a, 0x12aaaf9c26e908252601c7, 0x152425db0618202c, 0x152942a1d1a182103,
0x55554109cd9646b248612b, 0x1529425d1a1820f2, 0xa5541b387103, 0x742e8520a9cb51bd12b, 0x100000000000000eb3670a874b67553a8612b, 0x152425d1a1820f2, 0x137350c33bbea1aaac3ee4103, 0x200000000000000cddc30976d5435558a4103,
0xaa45550a96100012b, 0x5c30976d54b0da4103, 0x5c30977d4b0da4103, 0x290aab742a8dd4d12b, 0x200000000000002dc615d2e8c35558e3142, 0x25286493000174, 0x170c25d196182103, 0x170c25d1a182142,
0x100000000000000af3a50976e43551e4180, 0x100000000000000af3aa14eaceb86aa0318a, 0x100000000000000af3a50cee8c35558a418a, 0x94a12e8cb0da4180, 0x1793f283b721aa9a5d6618a, 0x490976e4b0da41ad, 0x100000000000000af212975675c35558461af, 0x8000000000000057550433bbae1aaac7f1b0,
0x9212e8cb0da4180, 0x9212edc9618202c, 0x100000000000000af2e0f775c355582c18a, 0x12425d19618202c, 0x12425d1a18212b, 0x367caa5a12d718a, 0x100000000000000ebd72a44cbc9a6196, 0x2a484a121820fc,
0x80000000000000529e1485836118a, 0x1000000000000000005848993754edba99da16aa16e197, 0xb8612bcb0da412f, 0x170c25796182103, 0x80000000000000529e14aaab55efd2f12f, 0x2e184a12182122, 0x5fd612c98264eee1142, 0x12425796182103,
0xcb9a8b240291bd142, 0x2484a1218211e, 0x3a0ed000122, 0x200000000000001d64296ac855558612f, 0x564296e8d5c8212f, 0x238730d801142, 0x100000000000000eb21fb6d94355586142, 0x56416c7ae54ea3150,
0x5643f6d095c8212f, 0x5fd23e8c164fa1142, 0x100003de4255d0c98cd0c35c150, 0x899d79618217d, 0x3270001555185, 0x4006dd5754aa6f652b8bd559d6e18a, 0x1125796182142, 0xa4aafb2807150,
0x224a1218211e, 0x55dce42f8c3550d61c12f, 0x2af32a07c65ae56512f, 0x200000000000001d5df4aff12a0317d, 0x55e740f8cb5c82186, 0x6dc124dec75512718a, 0xabb98d03550d61c197, 0x55e74085ae56512f,
0xabce810b5c8217d, 0x564108fc63d8a33b3c18a, 0x1524208cb0d6518a, 0x2a4841196182100, 0x3b6e0adab40b3b7186, 0x2a241196182197, 0x1538c208d0c3ad1ad, 0x1538c208d0c5d1af,
0x542c0d556f593ac1b0, 0x1538c208d0d650df, 0x5520a67cf0d60d12f, 0x1524208d0d60d12f, 0x1524208d0d650df, 0x2a48411a1820f2, 0x2a2411a18212f, 0x2283cfae92984b55b8318a,
0x2a4841a1820fb, 0x800000000000007d0a77d7a3cb4d0fc, 0x2a241a1820fb, 0x83ea56b4a09b83130, 0x8000002df926355b5f6ae641d17d, 0x248411a182130, 0x22411a18217d, 0x2241a18218a,
0x3a030f8011ad, 0x741747e9595821af, 0x1d54a854268011b0, 0x433ba3f1bab5c5d1b1, 0x1d6a85468011b5, 0x8c33ba5d4ab5c5d1c6, 0x118677414ab5c5d1c6, 0x10ce8036a831c7,
0x4612e82956b821ca, 0x24e8524fbb5c91d1cf, 0x4612e82d6b821cf, 0x21b4b63b70d655655660821db, 0x230974c20bab9dec09c1db, 0x4aa01aaaaac8021e5, 0x8fd56974104c2801e6, 0x23cd2acaaa409add524183,
0x205425d30ead64aedb50d1e6, 0xa81a555db39f8577e40f2ee11f9, 0x4a3da9fcee9eaac95d4c72eaebe417a, 0x2a19dd30e95d64af6379c17a, 0x1186774c20bab5ec09c17a, 0x81e0676a9590a4d5557466eb75dd7790ab1db, 0x20676d590ee9874aeb77bd7790ab1db, 0x8e970a4aaaaac8021e6,
0x3a018e953b242a53775591f95edd40b0d3, 0x1186774c20bab5ec0d0d3, 0x1186774c20bab5c5d0d3, 0x52a4932ef2bc17a, 0x118677460bab5c5d0d3, 0x20022bc6a12e9eaebcd6ed72ad10c, 0x4759569400e441bd, 0xad425d30ebcd6e9572ad10c,
0x40d4acad8d420073a2c128, 0x5433ba61d3aab5c5d1db, 0x118677463ab5c5d0d3, 0x276d4854dcafb0d4e1c1f9, 0x9db7742a6e57db5c2b9c1f9, 0x11867744ab5c5d0d3, 0x542ffa3d5ac95d43d0e7, 0x542ffa3d5ac95c5d0e7,
0x542ffa3d5ab5c5d0e7, 0x2309744ab5c5d0d3, 0x82855e9caccadea82976bb10c, 0x819d92dd39508e55aae376e1c6, 0x40305f6cb74e5665ed5fb76e1f9, 0x14a84ba6d0da9adc4e1f9, 0x819fb65ba73b3faad54bffbb10c, 0x14a84ba6d5ab5d42e10c,
0x4fa01e16bb1f9, 0x2b2a9559550b50ad467b1fa, 0x80081954aacaacee9eaedbd82a12ede1fd, 0xa84ba6d5ab5d42e10c, 0xa84ba6d5ab5c4e10c, 0x4612e8956b8210c, 0x21000d0bd1ca, 0x4272743bb5c5d1fa,
0x4485b8970a4aaaaac8021fd, 0x14a84ba6d4bb5da4203, 0xa84ba6d4bb5da4203, 0x216435526b572fec8eb2a1ab24e20e, 0x2309746b5da4203, 0xa8012b2b6359551d54557aa8320e, 0x194a84ba3d4bb5de320e, 0x4612e8cb6b8220e,
0x4612e8d6b8213f, 0x75ba01a77d1cf, 0x3a4dae7c753b85203, 0x8000000000000073b6acd87c4ab437d218, 0x461044ab5c5d21a, 0x461046b5c5d22e, 0x202026104750d615230, 0x94c3e255aed6ac18e,
0x21682d200231, 0x42d27540d8e5209bb233, 0x2135cffa55aed6bb233, 0x85b36e95093631dece9e235, 0x10a566dcaaa1155aa92e9bb235, 0x461044ab5da4236, 0x2000051eb2add9d0a25fc3237, 0x8c208956b82239,
0x13b6a87f20a4b6776e23a, 0x8c208d6b8222e, 0x6cc0d43dbab42ee423a, 0xbcaa2c84ab6b2ab21b1cea53240, 0x10407e3dc27e51ee86d4dcae3ced0c1, 0x84ba255aed7d0c1, 0x109744ab5da40d3, 0x42d9ff4ab5c3aab13b,
0x108231d5aed7d13b, 0x15082255aed7d1be, 0x1082255aed7d13b, 0x108c11d5aed6ac203, 0x2108c11d5aed6e030, 0x2a1044ab5da0c18e, 0x21044ab5da0c203, 0x2a1044ab5da418e,
0x21044ab5da4030, 0x1509747e956b8218e, 0x2a12e8c756b820e7, 0x13b339ba3ffb50c3e31b1, 0x400175cc84ba61590f9af2e31db, 0x212e8c756b82203, 0x212e8956b820d3, 0x26586f2255ab36f2310c,
0x94a0fff0c218, 0x13b08657e255aa9969c10c, 0x4208956b82030, 0x1509747ed6b8210c, 0x2a12e8cb6b820e7, 0x3b7e5ddd1fffa8951fb10c, 0x212e8cb6b8210c, 0x212e8d6b8210e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x4208d6b8213f, 0xe9af567407defb2d14b, 0x74d6b2a9d78d554d2fa379c14b, 0x8b292ec8564cb21755052e414f, 0x150109c0fe1418e, 0x2a12e98b0da414f, 0x2a12e8d0da414b, 0x8e12e82d0da41bd,
0x154940a3b83203, 0x212e82d0da41bd, 0x3ba02e17acdb92e420e, 0x800000000000007d4ccaa75e355558a420e, 0x55665635292e421a, 0x4a12e98b0da421a, 0x212e98b0da414f, 0x212e8d0da414f,
0x2767b095fe551cfa120e, 0x212e8fda18218b, 0x9ba92a9d1bd55d2fa95c1bd, 0x8473a95553a7caee9377c20e, 0x55425d1a8e18222e, 0x1d24b0b805233, 0x749246ee1b5052a9c235, 0x4001770542157ac87e46b7769c128,
0x2001aaba5f0ac87caf2f6d236, 0x2001aaba5f0ac87d72f6d103, 0x5425d1961820e7, 0x425d19618202c, 0x6476e8059552d103, 0x9ba832aa716aaf74eafb9c10c, 0x425d1a18210c, 0x100000000000000fadd5f81c57d128,
0x100130823a86d6ac10f, 0x200000000000001c2d27540d95ea2b18b, 0x2a1046fd0da418b, 0x10af821aa86f76641db, 0x3211821aa86f76641db, 0x108237e86d7d20e, 0x814e7182e0a86d6ac10f, 0x21046fd0da410f,
0x21046586d7d18b, 0x4208cb0da0c1db, 0x4208cb0da410f, 0x841196182176, 0x19d5954876675cb2f7a0c1f6, 0x2104686d7d1f6, 0x8000000000000000000000ea118e2872b3ac20e, 0xb8fa0b5b2f2390ecef22e,
0x4208d0da0c20e, 0x1001f52aa946fe92d555542a6e109, 0x5655aa1f682644181, 0xce9a053554002c0e1a3, 0x74d02843aaab0e80140e1a3, 0x2b6e08d0da40c6, 0xbf75baaa610350eea64109, 0x54208d0da4109,
0x4208d0da4181, 0x84ea104ba0ad49c1a3, 0x4208d0c5d1a3, 0x8411a182130, 0x128235aed79c183, 0xcab9cc6557eebab8baee0c1b5, 0x2504686d79c128, 0xc8037900755959b7f3d041b5,
0x1007e2a856afeac87cdcae1b2ca9c1ba, 0x82fe41ab8dcb09dc2e53cdaced1be, 0x3ef3babcdbc97d75642bae5739dee9c111, 0x4ba35aed79c0c1, 0x2766951f4169a643a4111, 0x20040aea523eac802183, 0x4001577d597b9047a0957d1ba, 0x4058555dd7ed6d55cb5d590baaf49c1be,
0x22974686d79c1ba, 0x974686d79c0c1, 0x5327f86d79c111, 0x1046586d79c18b, 0x827f86d79c111, 0x104686d79c0c1, 0x1d240b0b85111, 0x104686d7d128,
0xa9fee947f625a7d91c1ba, 0x9d9805b545ac1be, 0x9a08cb0da0c18b, 0x9a08d0da0c18b, 0x208d0da0c18b, 0x2a52e8d0da41ba, 0x252e8d0da414b, 0x202dcd095aacacdbf9742acb1c3,
0x104011d80755500017b, 0x12e8d0da417b, 0x100000000000000001d554adf9f69ab4332bb1af, 0x8650465b5da41af, 0x276190827d6a976e1b5, 0x5aa5046b5da41c3, 0x8162f7546e714209216e0ed, 0x12bb9460bf4d6ed6bb0ed,
0x250465b5da40ed, 0x2a5046b5da410f, 0x25046b5da40ed, 0x1d50a8bfe0964b76e10f, 0x1046b5da410f, 0x800000121a8e29a656630b11f, 0x12bad6d4715dab3b714d, 0x4a08d0da40ed,
0x208d0da411f, 0x16a94ba7bfb50c5d114, 0xea8fd7ad5aeb56d14d, 0x4ecc702cee76af164, 0x1529746b5c5d186, 0x129746b5c5d0d3, 0xea549d3dcbfa85532aa13218b, 0x2908554321e34851af,
0x2a52e8d6b82183, 0x252e8d6b82186, 0x97416b5c5d18b, 0x9746b5c5d14d, 0x217fb6e9e348518b, 0xe94c69282a531af, 0x12e8d6b8210e, 0x25046b5c5d164,
0xea4a7f3bd56523797c1b5, 0x2f27dab9be31c3, 0x1046b5c5d1db, 0x9d87757e255aef5e1e2, 0x208776b821e3, 0x208d6b821a1, 0x800000000000007d338553a065ef954d1e2, 0xbf836af1fa,
0x54a5d1961820e7, 0x54a5d1a1820e7, 0x9d85c6dd1bd55ee99549c114, 0x10dbb93a055556e997c114, 0x3a171b746d7550de3183, 0x4a5d1a182114, 0x25d196182142, 0x25d1a18210c,
0x54a08d0c5d0e7, 0x1bf7f25a11e4fa1114, 0x5208d0c5d0e7, 0x208d0c5d0e7, 0x411a182114, 0x211f62d5aa977d11e, 0x200000000000001f5e43d875558614b, 0x423ec5a86d7d11e,
0x423ec786d7d164, 0x75216d8b152a61b17b, 0x847d8f0da4164, 0x21617f6baa8374cf17b, 0x2b321baa8374cf17e, 0x8e479b815505e4183, 0x3a17c10d541ecdfc186, 0x10754c86fa002196,
0x100ca86d7d0fc, 0x104a86d7d0fc, 0x10686d7d0fc, 0x106b5da411e, 0xebaf94fa1d556e976e0fb, 0x20d0da40fb, 0x211f62d64a7796d11e, 0x3a0a7204a0014c,
0x211f63daef6d11e, 0x1791d40016d164, 0x54a1baa9aef2317b, 0x423ec786f6d11e, 0x1d48543ab320ea9ad47e314b, 0x1d4854fa3daef6d14b, 0x6ec21be831e4fa114c, 0x564b75506f2317b,
0x8424786f6d071, 0xe83c964a8711e, 0x3a90aa6c786f5e14b, 0x4000000000000039d86400ab455e14c, 0x27648e3daef5e083, 0x41a182071, 0x1575fd8235aaf7d083, 0x2a6f55d4808abfa1b088,
0xabbd4a15287e0311e, 0x2aaa7e2b5e65643e0314b, 0x2aa697282255aaf7ab14c, 0x2aa692b82255aaf7d14b, 0x64de150469bde40ed, 0x2aa697282255aaf7d0ed, 0x20000000000000016aa4840d40614c, 0x2ae4d82255aaf7d083,
0x5495d1e35c2f14b, 0x555d72bad0c0d6414c, 0x55de5044ab437d0ed, 0xab83044ab437d083, 0xab83046b437d0ed, 0x552a53e6d7efe717c, 0x552b2104e56640dca4160, 0x2eb482255aaf7ab17c,
0x2eb482255aaf7d17c, 0x250000000000240003c0ac800317e, 0x5c182255aaf79c140, 0x5c182255aa5b7d17e, 0x20000000000000002404affd5055261b183, 0x5c182255aaf7d088, 0xb83044ab437d17c, 0x294ccea64e56640d63317e,
0x219d5d4c997f74b2b657d186, 0xb83046b437d18a, 0x1041132b7d196, 0x2000000000000001ea52bdb572ab1e0c19a, 0x118dc151414d19b, 0x2a52855a255aaf79c19a, 0x54a5082255aaf79c1ab, 0x2aa12855a70d5aa5b7d190,
0x2a52ae84265953ae947a1b1b1, 0x2a52855a70d5aaf7d190, 0x2a52855a255aaf7d182, 0x54a5082255aaf7d182, 0x54a282255aaf7d190, 0x155556a840c78119a, 0x2ab367d50430eaab7d1b1, 0x2ab367d50412aab7d1b1,
0x155021ae7811b4, 0x566ce104482aab79c1b5, 0x5566cf6e08607d641b9, 0x5566ce10406eaab7d1b1, 0x549082255aaf7d182, 0x54482255aaf7d1b1, 0x33aa1082f5ab56ca0c191, 0x642534613a9ede1b1ab]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x25968270d5aad37d1b5, 0x25968270d5aaf7d1b9, 0x9564010542cb1ba, 0x4a282255aaf7d190, 0x2aa12ca826eab55e3310f, 0x4482255aaf79c10f, 0x2d68270d5aad37d140, 0x2d68270d5aaf7d140,
0x5540a4f182aa93b50ab04e, 0x5541595045282aae57ab04e, 0x4482255aaf7d04e, 0x800000000000000000005d0ec57bda6eb7d088, 0xa89046b4c17d140, 0x89044ab437d17c, 0xac82103872b7d17e, 0x5448235aaf7d0eb,
0x448235aaf79c0c1, 0x2d68235aaf7d10f, 0x2075533aa17a3a81160, 0x448235aaf7d0c1, 0x89046b437d10f, 0xdb82255aaf7d140, 0xae8219d5aaf7d160, 0x15954aacaa8698f2ab79c17e,
0x108219d5aaf7d160, 0x1082255aaf7d04e, 0x108235aaf7d13b, 0x8235aaf7d160, 0x1046b437d088, 0x5c3505546aad3a4186, 0x8dc1514214d18a, 0x55cd7044a82f7d11e,
0xab83044a82f7d083, 0xab8304682f7d0ed, 0x24aea644aad3a4186, 0x5641577044a8f7d18c, 0x200000000000000fd008fc0414d18e, 0x15906dc13ea8df6b7d190, 0x490a64e32a4dde1b191, 0x549b704e1a82f7d196,
0x55652d568e331ab, 0x549b7044a82f7d11e, 0x52aa0354a4a800318c, 0x490a64e1aa4dc7a1b190, 0xa92104e1a82f7d190, 0xa921044a82f7d11e, 0x14a9641e73bfd7d182, 0xa89044a82f7d083,
0xa8904682f7d083, 0x24aea6520a8f7d0ed, 0x8904682f7d0c1, 0x105b055fe436b32f1564186, 0x8f70a4aaaaac8181191, 0x1b704e1a82f7d140, 0x4708273ea82f7d196, 0x2b2ad5990d307617d1ae,
0x108273ea82f7d1b1, 0x2104e1a82f7d04e, 0x749246eeb51414d1b5, 0x43826ea82f7d196, 0x2b2add90d307617d1b9, 0x1041ba82f7d196, 0x1044a82f7d196, 0x13c214c840fc0811b1,
0x21289550d55bcd5afa7aca8061b9, 0x1b704e382f7d1bd, 0x2104e382f7d17e, 0x2104682f7d13b, 0x104682f7d1ae, 0xdcac202dc2f1be, 0x80000000000000000780494d50f226d641c3, 0x5497b044a8f7d17c,
0x24840e0d811ab, 0xa9210468f7d10f, 0x9a10468f7d10f, 0x2b4fa82f136b7d1c9, 0x10468f7d0ed, 0x1068f7d0fc, 0xdbd4209c748e4128, 0xdbd4209c71e40c9,
0x1b0c209c705e4128, 0x10f26ca9ba470eb2556f0d8, 0xa8aa104fa7505e40d8, 0x15154209c3505e40d8, 0xcaacade4de432f58aab6e182, 0x1524209c3505e4182, 0x1524209c705e4190, 0x40cec96eda8567d52aae96e1c6,
0xb42997feaa65d21b14f, 0x1d6a84146811c9, 0x92b6e09c3505e4140, 0x1254209c3505e40d8, 0x134209c3505e4140, 0x9b6e09c705e414f, 0x134209c705e414f, 0x1000000000000000126f5b7052eb505e40c6,
0x1000000007848d51e06b6ac186, 0x29757b052eb505e40c1, 0xdbd42089505e40c1, 0x10000000000000000321f7b195eb50552640c6, 0x1b0c2089505e40c1, 0x1b0c208d05e40c6, 0x2b2d57b0461e5d3e0c9, 0x151542083b05e40c9,
0xaa98ef60bc0d640c9, 0xa92f6089505e4109, 0x15242089505e4109, 0x1342089505e40c1, 0x1524208d05e4083, 0x134208d05e40c1, 0x100000100e900929aa1e404e0c6, 0xaa8214c8954b824109,
0x9af608d1e40c9, 0x134208d1e4109, 0x1008080c84208e9256bf510f, 0x11a09c706ca4111, 0x8d04fa7505e411e, 0x8d04e7d505e4128, 0x11a09c3505e411e, 0x11a09c705e4111,
0x11a08d05e40c1, 0x11a08d1e4128, 0x10609c705e413b, 0x209c705e410f, 0x8a08d05e4141, 0x208d05e414e, 0x208d1e411f, 0x20d1e407c,
0x1519c3293d80810fb, 0xdca838025952a9c177, 0x2b7a3823d7b5454d0d3, 0xde8e08d476a8a10d3, 0xde8e08d476a830d3, 0x1bf1419603177, 0x360c11a8e0830d3, 0x195072868117c,
0xa94ab202655a3180, 0x1b0609c76a8a1181, 0x1b0609c76a83182, 0x4a2a64a2aaddc67141, 0x360c138e083141, 0x360c11a8e03177, 0x360c138e03183, 0x15904208d6c05a30fb,
0x15555b38414681186, 0x5566ce105e2d54a3c196, 0x80000000035566ce105ef6a83083, 0x1559b38532f12eb295c1ae, 0x1308bd380d211ae, 0x2a48411a8e083083, 0x321eda083100, 0x5554299047a1b5054d1ba,
0x2b214c823d7b546d0eb, 0x8000002b43bf73780b1bd, 0x565e3047af6a83193, 0x2000000000000b5001909323c0c5c0f6, 0x2a2411a86a0830f7, 0x2a2411a8e0830f7, 0x2b2aa9553a7fc7ba0ad0f8, 0x92a1046a1ab546d0f8,
0x9a1046a1ab546d04e, 0x9a1046a3b546d04e, 0x2ef679907a90d54aaa0b0f8, 0x92a1046abd6a83056, 0x5656c6b3216b21c810f9, 0x1254208d476a83056, 0x134208d476a830f8, 0x2e38411a86a0830f9,
0x15b1ec830fcaadc4cb17e, 0x1375695a3ef9bd61ab051, 0x9b82a1046b21f538e421197, 0x24a8411a86a083051, 0x268411a86a083051, 0x2e38411a8e0830d8, 0x175b384020a9ba810f9, 0xa9bab56641ef98f2a956ab17e,
0x47bbad8d420723a9ba81197, 0x1d240292861d1a3, 0x2a6eb6359907a0d4dd52a0b17e, 0x268411a8e0830d8, 0x2ba14c83d5ab5a29c17e, 0x2ba14c83d7b546d04e, 0x2bafb9047af6a8304e, 0x200006800000000000000142994aa9c355b80b0eb,
0x9656686160, 0x23411a8e08304e, 0x21eda0830d3, 0x9af609c76a830c9, 0x9a104e3b547c0eb, 0x1524209c76a83100, 0x134209c72ca8317e, 0x134209c76a830c9,
0x810a7226c5c0f8, 0xa85e3786193, 0x2a484138e0830f2, 0x130bbe007190, 0x26841386a083051, 0x2684138e0830d8, 0x8d04e3b547c0eb, 0xba4094d85140,
0x11a09c76a8a114f, 0x11a09c76a830eb, 0xcbc6094c355b8314f, 0x9554b212244d181, 0x5674634c854375b80b182, 0x5643f720854306c1f2196, 0x8c7066527d81197, 0x2a24138e0830f7,
0x2341386a08311e, 0x3a14ca642a1b82fdd12f, 0x1d03290a860d8114f, 0x234138e0830d8, 0x1524208d435685083, 0x15294202dda30f7, 0xac8214c94635698e10f3, 0x2ab36a30800810fb,
0x1524209c35197210df, 0x1524209c356921083, 0xaacd9c29371c61b810df, 0x148937708c7020f2, 0x1524209c356850df, 0x1494209c356850f3, 0xed9c29371c61b810fb, 0x1329c209c3529321100]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0x108b537389061111, 0x137054209c61519721051, 0x134209c3568321051, 0x134209c356921051, 0x109c2094f4f081083, 0x3add54a981bea0ab100, 0x1db51ca8654dca03f54eb100, 0x134209c352c85100,
0x177b3cabdca6309ecdd2a3111, 0x27854ded46baa001fcab0e9, 0x4dd6c6a10e30a8ecde50e9, 0x134209c35685030, 0x1494209c76850df, 0x2019e4329a10e9, 0x9a104e3b49f20fb, 0x92a02a85494ab111,
0x200000201e0aea1d5756c6baa1e401bbb0f0, 0x134209c76921051, 0xa675402040eb0e9, 0x2b367d50f292c6b0f0, 0x2e13855a7176fba53083, 0x134209c768272083, 0x2f6795503da640eb0f4, 0x3b635950064be72cab0f4,
0x92a1046bab2c8250f4, 0xc8400db8110fb, 0x9a104fab2c8250f4, 0x9a104fab68250c9, 0x134209c7685051, 0x148a09c356850f0, 0x8d04fa7568250f3, 0xd97d532f0da8d3fb0f4,
0xedb8293714c2b81100, 0x92a017a5b111, 0x4e51adca7e92929112f, 0x217fb6a9b9d20d8513f, 0x11a09c35682513f, 0x1000000000480000009b29fb3f2614f, 0x11a09c35685030, 0xa4504fab6850df,
0x8d04fab68272083, 0x400000024ca6435b4f41d0f0, 0x10d565472d87114f, 0x8d04fab68250c9, 0x12954a5010df, 0x8d04fe968720f0, 0x65bfb651a517e, 0x11a08d476825182,
0xce92aadb0cbb8c2aaa7750aacd088, 0x54065a8000c5014d, 0x200058900d556640dc0e186, 0x5d412befaa601b2781133, 0x400000405812eeb2e3531d866d475d9d93c3e0c6, 0xb805c72153025455596b8111a, 0x11a09c76825088, 0x11a09c7685030,
0x14864dc9296cb691051, 0x8d04fa751a5051, 0x11a09c3529250c6, 0x11a09c351a50eb, 0x8d04fab1a72083, 0x8d04fab1a5083, 0x3a0532f71bad36720c9, 0x65eb2a3296de910f0,
0x11a09c71a5088, 0x74990435bda1d0c9, 0x234138e5010f0, 0x2341384e030f3, 0x234138e030c9, 0x21eda030f3, 0x94a11ea7529250f4, 0x8304fa751a50f4,
0x8304fab1a5100, 0x854a931abde511a, 0x10609c2351a50f4, 0x10609c351a511a, 0x29508235f33b55a5056, 0x10608d4271a5056, 0x106094c705a512b, 0x10609c271a512b,
0x10609c71a512f, 0x20c138e03133, 0xaa8029c86da09caaa858113b, 0x2aa0364de6dd4b3219f555f87b2b213b, 0x5c11afeeb55a513b, 0x208d42705a513f, 0x104faa705a5100, 0x209c23505a50f4,
0x104a7e9681c11e, 0x209c2705a50f4, 0xaa8029b985c1948d5e6728112b, 0x1bb06a500dc5141, 0x203aaaaac8181170, 0x250564bd599b06dd2a3176, 0x105747d50abeb4de0d176, 0x11747d50aebbde0d0fc,
0xdd8fbab33e12ee5c25176, 0x2a6a55566de0d46a0b177, 0x1948d4271a0d0fc, 0x3e042903141, 0x208d4271a5056, 0x209c271a512b, 0x1281afe06176, 0x1948d4705a517b,
0x94f0eca81c4c182, 0x1686ea52e80b183, 0x208d4705a504e, 0x1948d471a513b, 0x208d47292513f, 0x208d471a5056, 0x104fab05a514f, 0x104fab1a5177,
0x209c71a1c0f8, 0x1704e3975a511e, 0x2e09c705a511e, 0x54d552946ea632e80b177, 0x209c705a504e, 0x104e39497e0d3, 0x20209c729250d8, 0x875b9c71a50ed,
0x209c351a50ed, 0x209c729250d3, 0x209c71a504e, 0x4138e030d8, 0x405a5010e7, 0x2082e71a50f3, 0xa41a4094d10f, 0x2a08e7281cc11a,
0x208e72921c11a, 0xdc8e2940655a311e, 0x564108255755246957c12f, 0x11a086a71a1c12f, 0x2086a71a1c100, 0x235ea825b7319de54aaa3133, 0x208e351a1c100, 0x208e71a1c133,
0x83777dd682510e, 0x25069280713f, 0x232c1c2b08114f, 0x45704abe1584aa514f, 0x2e08e71a514f, 0x170414aa87177, 0x23a8255f1a6dd2a0b186, 0x432254a2cce8518b,
0xb9d94dbb3196, 0x9803daaf1404c86197, 0x8e2c940173200001ae, 0x1df750695564cb32501336fd4197, 0x4d0aa4a01ed61ae, 0x1000000007aecd4ca9da74cb3215009337655554119, 0x150190d256402c28413d, 0xa9f5412abc8cf2ae9b1cb082,
0x4208e351a5082, 0x24aeeb5406acb0c3, 0x208e351a50c3, 0x208e705a50f4, 0x208e71a50f3, 0x1047ed1a50f4, 0x3272a708237757f2d2a310e, 0x11a08c2b1a1c119,
0x8306eeea51a512b, 0x11a08cb1a1c12f, 0x208cb1a1c133, 0x372a38237757f2d2a310e, 0x23774df8da313d, 0xe82106eeae52922b02c, 0x426e01542a6ef6175b142, 0x11a08c2b1a502c,
0x11a08cb1a510e, 0x46ee948da3119, 0x208cb1a5056, 0x2082d1a50f4, 0x11a08952921c12b, 0x148a08951a1c11e, 0xa8504ab6e6e8113d, 0x5d408975a8cb5cc13d,
0x11a08951a1c100, 0x208951a1c11e, 0x2672eaab4beb5086b133, 0x42a7d50aa26dc33ab0fb, 0x1342089529250fb, 0x11a08675292513d, 0x3e3aed42b6fd7142, 0x7c75da856cb65142,
0x1295ed556f59714e, 0x7c67da95f65142, 0x11a089529250c6, 0x80058ba24739eeaccef9acab6155cc1554142, 0x11adec12abab84fae9575b142, 0x6c7175a55bf114e, 0x2358412abab84fae9575b142, 0x11a086751a5051,
0x32bbb3215d0955dd42ef272ae9b56142, 0x42d03ded23fb115f, 0x657766420955dd42ef272ae9b56142, 0x100e4856ea4105ce7a6856feb50555cc554101, 0x4a54ce80c102159, 0x2791a9dec12abba84f2ae9b56101, 0x134208951a5082, 0xa5aaa0542907f1101,
0x125400e15b142, 0x11a08951a5051, 0x208951a5049, 0x11a08d2921c04b, 0x134208d2925082, 0x10ee086b29250c3, 0x11a086b2925083, 0x4bd70aaeea52a84b0c1,
0x47597d75250c3, 0x1000009d25463abba94aba55fb0eb, 0x1f1ca52a82a15510ed, 0x2000013a4aaf8eaeea52a8c62b0ed, 0x11a08d292504b, 0x208d2925082, 0x11a08d1a5083, 0x208d1a5049,
0x234112a50104e, 0x65290cc8e7d702054, 0x208d685056, 0xca521991ce302054, 0x234112a0304e, 0x23411a0304e, 0x411a0304e, 0x41a03051]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0x100705a64054, 0x834b0d65056, 0x4b0d65082, 0xbc0d2e83083, 0x13243807088, 0x10090d650c1, 0x10d650c3, 0x2182071,
0x834751a50c6, 0x1099d40d4712aa130d3, 0x9542ca1850e7, 0x8d606a39655a50d3, 0xdcaba41dd409840eb, 0x11ac0d472c8250ed, 0x46b035d5975a50f0, 0x4003eb68e595dda50f3,
0x4c2b34d2974154d0f4, 0x8d606a3975a50f4, 0xafa9c0d4172ba840f8, 0x138f551abdaa9dee120fb, 0x85dc25907e12d30100, 0x8d606bab29250f0, 0xf98032c8954d100, 0x138f551abdbc7ae120fb,
0x11ac0d4729250f8, 0xaaaaa8e03101, 0x467ae84e1e5e109, 0x4a05555f481d55bb10c, 0x5606a39655a50d3, 0xac0d472c8264109, 0x9ac0a92c986a110e, 0x2b1eaa3965aa50fb,
0x20555509da6f509dd0fc, 0x563d5472c82720fc, 0x4dc6e15504f0b964e43a31114, 0x563d5472c8250fb, 0xac0d472c8250ed, 0xac0d4729250f3, 0x835c568250fb, 0x13b2a875775282e1d56d0fc,
0x40a87572db9ec2109dab109, 0x46b1eafa372bb823109, 0x954e06e12946ed10e, 0x2b1ea5975a50fc, 0x56065975a5083, 0x213b0aa8757757f1436d083, 0x49902ce1edd000109, 0x213be401aa56a9d53a2b9955521d2114,
0x21a42abe0e850921211a, 0x57d63d4b2927211e, 0x6f412755d9254111f, 0xb5a0033c001f420128, 0x57d63d4b2925083, 0x8d63d4b2925083, 0x563d4b2925083, 0xac0cb2925083,
0xac0cb1a5083, 0x1d241caffab96455e030, 0x4c1aa39655a5030, 0xa4a1efe060d3, 0x15551ddacfaa30eb, 0x84c12aa3975ae20fc, 0x84c12aa3975a50fc, 0x84c1aa3975a50f4,
0x8000ca60953946cfdd10e, 0x4c1aa3975a50f4, 0x9835427292510e, 0x84c12aa32b4de511e, 0xfa981e9698e111f, 0x4c1aa3cec820d12b, 0x9835472c820d11f, 0x9835472c825030,
0x4260955d595ba50d4, 0x84c12abab29250d4, 0x754d41bea55a8e10ed, 0x84c12aadb29250ed, 0x10982554729250f0, 0x7d4c0f52bc74d0f8, 0x4c12aadb29250ed, 0x98255472925030,
0x98354729250ed, 0x42a696aaaa383d6e0f4, 0x835472925054, 0x835c51a5056, 0x834b1a5083, 0x10a9b80f5c267030c6, 0xea40d54271b210f3, 0xa40d5427293210f4,
0xb82d542729250f4, 0x80e5542729250f8, 0x82d542729250f3, 0x83d42729250f8, 0x40eaaa3a875a50fb, 0x6dc16abab29250f4, 0x416aa3a875a50fb, 0x75409e72c8fee2100,
0x8416abab29250d4, 0x41f2aabe92ec210f4, 0x6dc16abea51b210f4, 0x7541e3528d95710c, 0x8416abea51b210f4, 0x8416aa3975a50eb, 0x292ac6620fc, 0x1082d54729250eb,
0x32aaa3287b5950f0, 0x2970f55194f97556b0f0, 0x1182d54651b210f0, 0x416abab29250f4, 0x82d5472925030, 0x83d4729250ed, 0x83554271a50f0, 0x2bab29250f3,
0x5472925054, 0x1006ac9adffba92aaaa58ebba500f0, 0xbd42a4af9aa0860f3, 0x1006e9adffba92aaaa58ebba500f0, 0xa806c92aaf26806030f8, 0x10058eaaf2693aad5b2f400ec, 0x461654f590000f8, 0x4039c2aaeaa5492aaaad5b2f400ec,
0xe9cb87eaaded32ea37b50fb, 0x1003badaabac9baf92b2ad5b2f4010e, 0x80356d55d64dd65c95956ad97ba20ec, 0x1000000000000000007001502f4bb08610e, 0x36e1faaf6b1a511e, 0x6dc16af6b1a511f, 0x16800a432325564b781b123, 0x421f2aaf6b1a502c,
0x843f542b292502c, 0x1082d42b29250d4, 0x82d42b29250f4, 0x84686fa91b21100, 0xaa80d5684a5e8ad0010c, 0x57b3a0f41d68411e, 0x4a00b29928000111f, 0x1082d4b29321100,
0x2003375d9d7d553fbad5ceaa9d5d2114, 0x40000000000000000b6800a955664c2514573843aa002d, 0x8012eeab33afaaa0abbdceab21d5d202d, 0x1082d4b2a42502d, 0x46b732a6e7840277b0d109, 0x6dc3f54b29250ec, 0x843f54b292502c, 0x100275566465fbe8dcebaaefaa00ec,
0x1082d4b29250d4, 0x43f54b293210eb, 0x448e5952bae20ec, 0x177599594cadae82f7db597b50f0, 0x6d3200b5742ad0fb, 0x5dc249c259477ae20f0, 0x43f54b292502c, 0x401aa6e503eef7318c36a6002f,
0x2a35666541e81a12067, 0x2a001d5955d1ad4f5df291deaebf0eb, 0x82d4b2a42502d, 0x16802556675f4d18dccaba1d575067, 0x1000001001c01aafe1553595374b1da20eb, 0x1000001001c01b7e1553595d074b1d52120eb, 0x2ee05775741e8174200ec, 0x82d4b292502c,
0x83cb292502c, 0x4b292502d, 0xa9ac637c802030, 0x83cb1a5054, 0x4b1a5056, 0x3ab37cc172a6c0067, 0x21205591cbc27b9643763082, 0x108a09aa5343210d4,
0x100c72a425067, 0x666d7a559cb3fae50d4, 0xcc9c9d74a04b3fae50d4, 0xcc9aaaf4d497af210df, 0x943c729250d4, 0x4240bafaaa1a172da400df, 0x10ac80a51a50eb, 0x100c72c8250ec,
0x4240beb25828599950f0, 0x100c7293210f0, 0xea42c729250f4, 0x1054007777d6c0ea05a1500f5, 0x8205d0740004d52120fb, 0x9e68056450f49b206100, 0xac4c94000616806109, 0x3a0154dc7e01eaa58110e,
0x20f15a1eac80603114, 0x11e00210003d74011a, 0x14aa80d59d0a402da2123, 0x2900d5d0a4f40b6d6b2bba2128, 0x20032f70b50c9532e030d8, 0x4008554eae3caacea864a9971d46100, 0x3a028556ae3aaaacea864a95571d460c9, 0x890014760ea928060d8,
0x1d00c729250c9, 0x52d4a4903aa950d8, 0x100c72925067, 0xeaded57b9657e1082, 0x11bd56a60040c9, 0x1050529321082, 0x829e72c8250d4, 0x964736620ed,
0x105052c8250f5, 0x7404f461294975d100, 0x20000000000000000061a254b08a06030c4, 0x8ba017667400e4b81109, 0x10c30529250d7, 0xa4d052925109, 0x8690a40f320210e, 0xa82035674293e859915a210e,
0x200000000000000003800b3a14876570aaca5643aa0029, 0xa8aa02924006a2a8410e, 0x1000caeaa4fcfc217b98d4c3aee2029, 0x4990586b3baa9b95d1b250007d, 0xa6406aceeaa6e5740ec9575a207d, 0x4000000000000000003c04b0c82cdb2dd4028, 0x8a08201d5043c2004049, 0x5c00410b0c835b2dd410e,
0x10a1052925029, 0x49dd0a402da2049, 0x532035674293e85935a207d, 0x86165514795590ae85971da204b, 0x80254b50a86aa060c2, 0x1252d004854bab5075a210e, 0xb401504b50d942bae155075a2120, 0x103468a6aaaae76fe7e13aabaf5a202b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x830096b41e4a00004b, 0x105052925029, 0x2ab55ab86543a3c02b, 0x100928ab2102b, 0x80a2b56f2104b, 0xcbca4a8707d, 0x10092932104b, 0x81033965aa505f,
0x8033965aa505f, 0x8052953aa5082, 0x112a08082087e9549901d4086, 0x212b9e5c3094b25597d4086, 0xa55202f76850c2, 0x10a400965aa50d4, 0x10804965aa500e, 0x804965aa500e,
0x200000000000000000017a197953f865095ceb2502d, 0x52191542b6e054105f, 0x21480128aa50c2, 0xcaaca528a7085, 0x1480128aa5082, 0x100928aa502b, 0x25d1c8ff0b9657662085, 0x15d48012c825086,
0x2148012c825086, 0x13ac0e51a2b0c2, 0x10092c825085, 0x1d4801292502d, 0xa6c072925086, 0xfd80129250c4, 0x14801292502d, 0x17abdcae57f5d05f,
0x8005d39d56bc372b9d41082, 0x10092925028, 0xd80f6825029, 0x804b5aa500e, 0x100c7682502b, 0x10096825003, 0x10091a500e, 0x10027682502b,
0x25007682502c, 0x1007682500c, 0x23007292500d, 0x1007292500d, 0x10071a500c, 0x5ba96a8003800000d, 0x9c0c71a500d, 0xe85d28400f0c02b,
0x1500c3cbbddad8cc5483e1f4c02b, 0x82471a500d, 0x106555eb570e7e7b9c02b, 0x8b051a502b, 0x80f1a500d, 0x20091a502b, 0x134091a502c, 0x10c837b00402d,
0x148051a504b, 0x20071a504b, 0x11a500c, 0x10091e402c, 0x8008f769144dbec7054, 0xc980f685029, 0x10067586054, 0x86d75c27032741056,
0xaec9a8c09907056, 0x21935180aa03056, 0x2193012e70002a, 0x219338120302a, 0xeac980f90c6056, 0xac06534a305f, 0x219301e03056, 0x42802c7d064e108ad900067,
0x8001d8ed4638f55a9c1067, 0x9fb9453ca501028, 0x640c9cb9307c, 0x1935181203067, 0x2e648a060307c, 0x9f99cc53ca501028, 0x193381203028, 0x19301e0300d,
0x1001358a3028, 0x152941252523029, 0x21972a80c20302a, 0xa5e1e534a3067, 0x219748060302a, 0x14821a531e305f, 0x2d700030a54350c8b2d4404e, 0x1680ad096478b2c606a,
0x43200203029, 0x12aaa98d08ca504104e, 0x320020300d, 0x4200ce03028, 0x100a568504e, 0x211c03345056, 0x202a37f719b323bea4605f, 0xa492aa870e03067,
0xabbfa4686a08305f, 0x2baee152a83bf07c7061, 0x1577f480608305f, 0x575af24e1484706a, 0x3a00308f4107c, 0x575af2477184706a, 0xacaf81472c606a, 0x15df480608302a,
0x80adfb6c032c605f, 0x27e380608304b, 0x42380608302a, 0x152468a083204b, 0x21009074505f, 0x17b681a08306a, 0x15d6b40208307d, 0x1b7f01608306a,
0xe892ce538f4107c, 0x2ba01208306a, 0x4201208307c, 0x42380603056, 0x2100934507d, 0x4201203029, 0x1009074504b, 0x2380608302a,
0x2a6e01208305a, 0x2ee01208305a, 0x3a01208305a, 0x2012083040, 0x238060302a, 0x3a0120304b, 0x5a00ce03056, 0x200ce03003,
0x201203003, 0x208300d, 0x40120300e, 0x203002, 0x82003, 0x8500c, 0x80700d, 0x8000000200e,
0x4000028, 0x10000000000000000003029, 0x400000000000000000000302a, 0x100000000000000000000000302b, 0x40000000000000000000000000302c, 0x4000000000000000402f, 0xe02f, 0x10000000000000000005029,
0x400000000000000000000502a, 0x100000000000000000000000502b, 0x40000000000000000000000000502c, 0x15295252c3820b02c, 0xa9201eef6040, 0x14c82c0204b, 0x92a0d55094d2b04e, 0x55652abadb04383051,
0xae9cb432c383054, 0x5764c6b2ad2c383056, 0x576c6b2ad2c383056, 0x56564c7aad2c38305a, 0xae9c8f2c383054, 0x15d39024383056, 0x9dac98d5641c38305a, 0x9dad8d5641c38305f,
0x21373024383067, 0x213902438306a, 0x15d95081c383071, 0x15d3702c383075, 0x15d33aa852182f67dff07c, 0xabb9ad4a52c38307c, 0x6576652151a438307d, 0xae9ad4a52c38307c,
0x21771c040607e, 0xbac70f0507f, 0x15d3780c38307c, 0x565766523c38307d, 0x1d0d141a3080, 0x5543c3ca497ae80ce40081, 0x1d2401096f40082, 0x2ba6004383056,
0x29685debd95aa0b07d, 0x4c2ea0ea9bd7b29c0083, 0x201aaacc802084, 0x213780c38307e, 0x42600438307e, 0x4200c383083, 0x21928014d1085, 0x252a801491086,
0x16a800e71088, 0x4000000000000000000007b423c0ea1910c1, 0x3b255d3c3e05cf10c2, 0x20000000000000014a51eb1fddc50c3, 0x15db18406830c1, 0x4ed5aab20495e40c4, 0x3a040421a30c6, 0x4ed64aab209095270c9,
0xeac98d56412128307d, 0xeac98d5640928305a, 0x756c6ba039de407d, 0x2955146b3201799550d4, 0x805d93656439508020d7, 0xeac98d564068305a, 0xead8d564068305a, 0x2289550d54e854d52bae7aac80605f,
0x109c824195e405f, 0x109c80595e407d, 0x1dd68a280210c4, 0x109c803de40c6, 0xb560ab970d4, 0x130b952a1dd4082e00df, 0x84e4127695270e7, 0xaa838795498e643952da54be394b0cd,
0x109b9824ed283067, 0x155282c030cd, 0x109c81ed283067, 0x213900b28307d, 0x23a429909e15f16463cb0eb, 0x8765564670cb0eb, 0xaa81aab323e81950020ec, 0x24aa83db6665d7757649950020ed,
0x21390078305a, 0x4000000000000001d490080106a, 0x136d8121282510cd, 0x15dd084092830f0, 0x1000fd87ec0412b800f2, 0x574dd43ef20b40720f4, 0x100d5773728092830f5, 0x100d5773580928307c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0x15d37283832830f5, 0x10bb8eb38060f9, 0x15d35838328307c, 0x15d3580928430f2, 0x15d358092830f2, 0x159534064050fb, 0x56577ee409283082, 0x3aba2a87718caebd50fc,
0x100d5d379005283100, 0x100d5d3700d283100, 0x5655dca50e595d630fc, 0x2ba60083283100, 0x2aa002aaaabb94a05ca3528230fc, 0x2ba6003283082, 0xaee85ec073830fc, 0x15d3728438383101,
0x15d358438383104, 0x15d3584068306a, 0xb8e0864037dd50fc, 0x15d3580683109, 0x15950364050fb, 0x10000000000000003d643f723ed40310e, 0x14c940f3823110, 0x2a9550055d5d550eb4ca4c9dce5113,
0xa8012b2baaa11e4c9da5113, 0x2ba600383056, 0x21302c6830fb, 0x1d095ce2b10e, 0xeae842ba10e06113, 0x255507b28665d775764995002114, 0x21372843832830df, 0x109a9d74092b800ed,
0x2135843832b80118, 0x17b7137b33fa0511a, 0x755dc2150725b6c2120, 0x1f3b0a8158042121, 0x2135843832830df, 0x213584092830ed, 0x8184dd3a1e962830d7, 0x213728406830d7,
0x9dabb8421964f030eb, 0xb5649dd630ec, 0x213584383830d7, 0x21358406830d7, 0x1d08099ee060df, 0x213728092830ec, 0x1d5d0130a06104, 0x21358092b80113,
0x21358092830ec, 0x101e9542c3a2810114, 0x85ddd0e80050e6, 0x2135806b80113, 0x213580683114, 0x2137143072b80118, 0x213714092b80120, 0x2132c3072b800ed,
0x1b1c34700118, 0x2132c092b80120, 0x4260032b80123, 0xd8e1aa905126, 0x2132c3072830ed, 0x2132c09283120, 0xbdbfd83659fd06397128, 0x655532a12b96254a312b,
0x2130d0728312b, 0x42600328312c, 0x130b8c1eb3820b110, 0x6edfdd41b2cfef9c194b12f, 0x2130f04b80130, 0x426003b80123, 0x2132c3058307e, 0xb5601f970ed,
0x2132c068e0133, 0x2132c0683133, 0x2130d058307e, 0x4260038307e, 0x250904164110, 0x215530306405114, 0x21b0304683114, 0x210d046830fb,
0x15db0c3408312b, 0x2a7b23a8200512f, 0x100000000000000167f67d0f23d27135, 0x109a0835e40c9, 0x86740d28312b, 0x2ba2764ca3569ea4135, 0x255505015535755bf96c9c6a1d24137, 0x10044ea9adadabacbe833214a15d920ee,
0xabb869c195e40ee, 0xabb869c1de4137, 0xdb869c1de4137, 0x8012b2aaa5555b92642860f13b, 0x16800eeac96546084a044c0f1, 0x8500487564b2a30664a0452c0f1, 0xae869c195e413b, 0xae869c1de413d,
0x10c9642975d9b51bba113d, 0x10869c195e405f, 0x10869c1de405f, 0x10865835e413f, 0x1086835e40c6, 0xbc351aa16e30c9, 0xabbb409c19527140, 0x15d68409283143,
0x2aa6f377a0a9c6a0aeea114e, 0x1577b18138328314e, 0x2aefaf0c25437722b082, 0x295010b2ad4c83c10014f, 0xabbb529383283082, 0x1577681383283070, 0x5755ded6a15240a307c, 0x15770d38328307c,
0xcd9209e7c023082, 0xdbd8c09ced283067, 0x42d4a6f66cc040ee, 0x42aaa14a95d767c0230f0, 0x9cbaaa8409e6c0a3100, 0x40093fdd5539f2de8328307f, 0x216b56bb3ea06ea30f0, 0x1b7681383283070,
0xdbd819ced283067, 0x1937595550ae19bf0bea307f, 0x272eb3f259e6d402307f, 0x43a28bf534e15b0ec, 0xdb86b84ed2830ee, 0x10acacebf964fed02a3100, 0xdb869ced2830ee, 0x42ae0baa5f691a3100,
0x1b70d38328307c, 0x215a0324864ab32aa4f9a50607c, 0x400fb593b553924325282b29407c, 0xb9cd95a500ca6105, 0x10dca841c70aa0b12f, 0x2e6ab65020180105, 0x3200264412f, 0x5dde5556408077a5137,
0x2e6be5020180105, 0x2e6be500180137, 0x1bf509e002140, 0x2bb2a155d92e8c1644150, 0x576542aaef2a1d182800f4, 0x4d7d4fe402c370f4, 0x15d372b800e30fc, 0xa9dca854cb7802150,
0x135f53f00180152, 0x25500d577955d25e793aa3155, 0x55fd576400baa0b155, 0x55fd576402ce5155, 0xabfaaec80580155, 0x26bea100180140, 0x1750bbe800e3150, 0x153be80680150,
0x1d28e40a4159, 0x9674949e415d, 0x2b7ae7f84352415b, 0x54ee7f84352415b, 0x10bc0615f, 0x54ee7bc352415b, 0xa9dcf02d2415b, 0x2992a80023169,
0x2a7700480137, 0x421a08010fb, 0x4d5e4ab2282e524105, 0x40d2bbd8ed200000dc, 0xe954092803c000e1, 0x4d7dff4505c80105, 0x9afbfe8a0180105, 0x2ad00480105,
0x2a65f008180114, 0xa9fbf84092b80137, 0x3b2551554294ba5d50f2, 0x3b2551554294aebd50f2, 0x152403c56140, 0xa9fbf8092b800f2, 0x15095520ca71c80137, 0x7554a1e72d847514e,
0x2b3255bf0672d845b150, 0x2b32fea28d2eb84152, 0xa9fbf8095800f2, 0x153f7f001800f2, 0x2a480306114, 0xabdc8406b0abc8014e, 0xb6c0e5f80152, 0xb6c06acb80155,
0x400000000000001a4800415b, 0x2000000000000007b5eacaa84d5542e1548de1172, 0xb6c06af80155, 0x16d800f80152, 0xa84aa9d03941f155, 0x15155dc02092b173, 0x16db80480137, 0x150c864c04141cb150,
0x150c864c04141f175, 0xa867564029844c175, 0x16d80780137, 0xaeace87418280150, 0x153b52ea80180152, 0x575674f7c0380155, 0x2d004800f2, 0x155d9d080801150,
0x155d29f80801152, 0x1555b9f80801152, 0x15f0b9f80180155, 0xa85427f215500d63172, 0x5575427e195500d63172, 0x2aba53f09e6a563175, 0xabdcfc200d6302c, 0x157b9f860080172,
0x5428ab3a969b7177, 0xa85156752c37177, 0x2aba53f1e6a56e017b, 0xabdcfc00d6302c, 0x157b9f8018002c, 0x1067c1b3152, 0x547aeba1a4923155, 0x2abaa148554cb952d63172,
0xabdc2597c380155, 0x157b84b28280155, 0x157b8478280155, 0x2af708018002c, 0x4202550ace510e, 0x21b8404a558010e, 0x248404706155, 0x437080818010e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0x129427ac12b800c3, 0x1370423ca75800c3, 0x4000000000000000282e11e34f91126, 0x1000000000000000067af6b1e3c955155, 0x98f4de419f5ae94e9b591172, 0x97de64f14080101, 0x12fb84f140800c2, 0x4f54e1feb22b80101,
0x437080c0800c2, 0x9be949528aa050c3, 0x2e6fa50a4ef93cf1101, 0x2a6fab3211ff207109, 0xaeca842990a0706a, 0x54df54211ff20d106a, 0x97dc21a1cf106a, 0x12fb8400cf106a,
0x25f708018006a, 0x43708018002c, 0x2e1070a3840c2, 0xbceca410a070c3, 0x200000f750cc847822800cd, 0xc842c04101, 0x1000007ba866756c283180109, 0x1d494141215080,
0x200000f750ccea801180080, 0x1000007ba866423d65800cd, 0x200000f750ccea80180080, 0x217080180080, 0x1ddd0a828010cd, 0x3bbb32aa069d233109, 0x400001bbbb32aa069d24109, 0x14a40b0410e,
0x1708018002c, 0x8ddfe54c01e30cd, 0x7776654c015630cd, 0x6f76654c01563109, 0x3eb2ef3a07e1cae3126, 0xfeece9755c70e57554b155, 0x1f502c06c172, 0x1f555d9d2d3e1d63126,
0x3eaabb3a5a41563126, 0x854d281d0a92f155, 0xa4a5a6e5dfe5795517c, 0x152ce9932b917caea117c, 0x2000034000000000000038d0c3a4b408415617d, 0x8008bbe0ceac082017e, 0x248d5375d5259990450425dd20e0, 0x9fdc092d630c7,
0x193fb800d630e3, 0x100000000000000000772c6a9ba555d9d30a64556cc8200fd, 0x46a89751ecbb9841155b325dd20e0, 0x846a35430fd, 0x13fb800d630c7, 0x64aa01bba52a9552157067d4a10e0, 0x85a4b7290060e3, 0x103b403c084485000e3,
0x2b5040c12a4108, 0x5a1e03096c1485000d2, 0x13fbb8068200e0, 0x13fbb806800e0, 0xbcae809c60a70ff, 0x11b742b8061109, 0x5f4a50c336aa0dd21126, 0x109401d4613f,
0x2f2bb32b21a460d24145, 0x3bb32ee16152417a, 0x3bb32a6e03d2417a, 0x27f7001800c7, 0x231b800ce50e0, 0x4637001800ce, 0x457001800e0, 0xe96555401c5b121,
0xeb5406a8717a, 0x32bb32aa0aa80675db017e, 0x19b0bc9a8074ebdef17f, 0x150b800c75121, 0x2a1700180121, 0x329002a4a12813fb9c517e, 0x21700308017f, 0x21700180080,
0xcac956c03f800ce, 0x94aaaa0827d63121, 0xce956c03f800ce, 0x193b2ad80280121, 0x19d2aaa9802800cd, 0x32004a4147296c840e7, 0x19002642079f1d6b2a0b0e7, 0xbaa805800cd,
0xccb4ddb2aa0b7ffb0f5, 0x1034aef6df575818020c5, 0xc80a596c80180210a, 0x520092975604a613b, 0x5d403d60b0f5, 0x5d403c5b0dc, 0xba80780086, 0xaa81e5395de410ce,
0x2aa00cfb2a595183234254ec0dc, 0x8d5c0495ca60ce, 0x8d5e400aca60cd, 0x15013c060ce, 0x8d5c04aca606a, 0x1524abb2500c000cd, 0x200df7377858725d5920cf, 0x100ccca98a55973ca4d264a6087,
0xab4101568006d000c7, 0x200df737d181b25d592087, 0x9dc04acae30c5, 0x9dc04aca92087, 0x19d35b6d69570c7, 0x400006800000000000003010c3a4b40841560cf, 0xa4001052abaabb3a3045264a60cd, 0x9dc04aca606a,
0x15a80d555087, 0x13b800ca606a, 0x3765f7d241e60c5, 0x6dd4be33807e60c5, 0xc9d94f4600ca60c5, 0xb800ca606a, 0x1700180080, 0x64ed5f602ce640c5,
0x64ed5f602ce50c5, 0x1595954eaada1fa50c7, 0x4df57c3602ce50cd, 0x17da9ad9e70e7b72b0cf, 0x565655215b414e50c7, 0x97cb602ce50c5, 0x1492900ca60c7, 0x65764f602dca30cd,
0xa80055df75d502e79d46a620cf, 0x1500365765dd421c154e620cf, 0x1d51d95e193cebd50dc, 0x87ef602da20cd, 0x10cb602da20cd, 0x2196c05800c5, 0x13818c1547210cd, 0xe9ec248c14f21086,
0x105a2414ea700cf, 0x40028c37616585c50d3, 0x4ece50b16f6e50d3, 0x956e03a2b0dc, 0xe9ca00af6e5086, 0x5555a0202007596840d3, 0x740400494a97c0834200d3, 0x13b3940a042e50d3,
0x13b3940142e50d3, 0x1d3940142e5086, 0xaa809551af40cd, 0xb87ec948050d3, 0x1d394014e5086, 0x2e76bf6b6b00ce50cd, 0x2194014e50cd, 0x9c06aa8b90010cf,
0x800d5650aa80ca606a, 0x74e1e3eebea646e703260cf, 0x157fb802800cf, 0x8003d25d43a05400e5, 0x2af2802800cf, 0x4328028006a, 0x6cfe5c2582de10cd, 0x5fda7e024ac20cf,
0x13f97f3f0127f420cf, 0x6cfe5fcc015e10cf, 0xd9fcbf9802800cf, 0x1b5d2aab555c1b7a50e5, 0x36bbfe64835a20e7, 0x1d6c80040b0ef, 0x1296664a01b4b260f1, 0xaaaccecffaa81f3610f1,
0x5d57674dc0c15e10f1, 0x155599bb030b4cef0f5, 0x200002c0092485685e5ca77d72ab652a60fa, 0x1b0cbcb9802800d2, 0x128028006a, 0x6d765dd554706800cf, 0xaeca490050d2, 0xdaecbdaa801800cf,
0x3e7004800cf, 0xcaacf8d320010e0, 0x9ba9da964347000e3, 0x2aa590d27d60b0e5, 0x1b387782800e3, 0x1387782800e0, 0x270e01800e0, 0x27004800e0,
0x10a02800e3, 0x2101041a30e5, 0x43e30541eb97087, 0xa87c60ac801531f0e7, 0x2a6d18b2304fd571cb0dc, 0x54ffc60ac81d630dc, 0x4ffc60ac81d630e7, 0x104583d630e7,
0x7d7e950070f5, 0x4583d63087, 0x400000000000000000006a9a06749c1b0b0dc, 0x542084204010e7, 0xbc7a1851560b0fa, 0x40000000000000003000000000000781ed65a7d3aacad55fce995f9fccb0fe, 0xbc7a182560b0fa, 0xbc7a1825630fa,
0x67ffc01d63105, 0x47a02d630fa, 0x8c01d630fa, 0xa955aa630ee07105, 0x5542b635d9906b800e7, 0x802563087, 0x80000000000000000000002dcffc1e09d240e7, 0x1004800e3,
0x101c270e7, 0x2000002a9ff8c014e4106, 0x1b384293107, 0x10000016ec105e17b1c27107, 0x4fd36f0076310a, 0x150dfaaab478f9710c, 0x153fbf90478f9710a, 0x2a7f7f208f1e310a,
0x10f01d2310c, 0xa9fda8c1e0210f, 0x5666fe4011a311d, 0x157b94abd43211856be62121, 0x5437eaa19271a51125, 0x2a1b5f50b38d97125, 0x54fed46160b7125, 0x40000000000001feb71e7d55025126]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0xa9fda8c2c04125, 0x40000000000000002af7291c728b7e3121, 0x80000000000000005437eaa1a51a30fa, 0x153fb518001106, 0x2fe1b705fe6e0526210f, 0x5436faa38e51a30fa, 0x54fece1a51a30fa, 0xa9fd9c011a30f5,
0x153fb3802010f5, 0x10000015fc10f7b1ce40fa, 0x153fb3800102c, 0x153fb000402c, 0x1535b50f80020f5, 0x27eaad5099535230fa, 0xa8557420962d23106, 0xa9faae84015230fa,
0x17fb000404e, 0x101c70f5, 0xa855742a122523105, 0x82aa003f63106, 0xacca86dd40047071, 0x10ad9d403c0071, 0x12d9d403c0071, 0x1939c00a7075,
0x25b38001071, 0x4003ab2ce861740081, 0x542edb4aa8ae0360b081, 0xb9c03520b0c3, 0x151aaecdb564531a5b0c5, 0x25b4800400c5, 0x25b480000c5, 0x56452895b1f41105,
0x15d367420aaf8e76157107, 0xacca9b5c0047081, 0xacaaaa822c1c7107, 0x5d665543624e616510a, 0x2a2526ae9521553f310d, 0xaccabdc0047081, 0x2a5b0004081, 0x5d54edef2024170ae,
0x155597bb5c21cd597107, 0x2ba2b5c327338155710a, 0xbaaec94dc007c00ae, 0x25b00040c5, 0x1001baaa177781d1ce422107, 0xed95c0027107, 0xe9bac9dc007c010a, 0x5edc590b94fa02a6210d,
0x2a003b9ba9ab8a003ee510f, 0xe9dd95c007056, 0x9dd95c007056, 0xbbaa9b81943c7086, 0xbbaa9bb64007c0086, 0xca859500170f9, 0x2000000000002d2aa00b6eab2abb26b9503c004a, 0xcbaacc94a1780c10f9,
0xcbaab40d2f0c210a, 0x159556b4cafbf0310f, 0x17ccaa8b503202115, 0x17a84785aa0611d, 0x155955d91d42b359027b115, 0xbaa9bb4dc007c0030, 0xfed95c007030, 0x86b7a84ebe0c1086,
0xed95de0000f9, 0xed95c007056, 0x4ef652ad51806061, 0xedac1007061, 0xfedac007030, 0x10edac00706a, 0xedac007030, 0x255550c8001056,
0x94555280e02061, 0x19d49677402c2c06a, 0x14dac0a10a3071, 0x14dac050a3071, 0x14dac0123071, 0x9beaa974004e4093, 0xa855425939641ce40cf, 0x42aaab32a12cb81a40d2,
0x215555995992f81a40d2, 0x1b1c3ce40e8, 0x14dac007071, 0x755566564004e402d, 0x76d5566564004702d, 0x76d5542b20c3d2303b, 0xdac00702d, 0x2bb0004030,
0x1b0004030, 0x134c8f005069, 0x26990004069, 0x32700024071, 0xefc8d006085, 0x170cad20023093, 0x15c8d00604e, 0x2a0190064085,
0x3619000402c, 0x191cbc005080, 0x32390004080, 0x2b90001b0c3, 0x402e5775a608a0410ba920cf, 0x20054f0a8ea060cf, 0x20b5410410015907a1000cf, 0x2b9000402c,
0xb847e15a0c9a304e, 0x1000abda2520604e, 0x2d00ce4069, 0xae8da25605080, 0x2b650318020a8, 0x157b4480204e, 0x157815206080, 0xe8d720d6050b1,
0x2af0280204e, 0x2af000404e, 0x2d6827b3a729e4080, 0x219c30124081, 0xce941d3427086, 0x426bf64334e406c, 0x21890124062, 0x4300024062,
0x43000402c, 0x57a00763062, 0x65463cbc1e7069, 0x57a01a305d, 0xac012302d, 0x1380172305d, 0x80172305d, 0x10006302d,
0x129e00505d, 0xca7c1f006062, 0x178d00604e, 0x4ff00604e, 0x9e00504e, 0x1000402c, 0x2e70e300502d, 0x270e300502d,
0x21a300502d, 0x2300502d, 0x20b0102d, 0x22402030, 0x200602d, 0x203cf02030, 0x4f02030, 0x2602f403047,
0x2037403047, 0x2017403048, 0x7403048, 0x406801047, 0x21e0801030, 0x2180104e, 0x801030, 0x2002047,
0x8000004048, 0x1000000004e, 0x200405d, 0x15140460b93060, 0x2a2808c033060, 0x22808c033060, 0x17140448593062, 0x1714040d93062,
0x177b80805063, 0x2e2808053064, 0xbad4040bb3065, 0x175a808053062, 0x177808053062, 0x362808053065, 0x22808053062, 0x159680805064,
0x2aa2809403065, 0x2ea280805069, 0x3aa28080506c, 0x2a280805071, 0x22808c04060, 0x1503c103072, 0x296808034075, 0x2116c3805076,
0x42280805077, 0x1d4808143078, 0x1d480805078, 0x2280805060, 0x1950041ea4062, 0xaaa8234d04320b063, 0x2006aaaa8234a124b063, 0x1f593059403044,
0x2393059403044, 0x23b059403044, 0x366ea0095401065, 0x193b38006071, 0x3720829403065, 0x372029403065, 0x11a8e2ca166071, 0x5a017eab2aba0c7b36ce007d,
0x11a8fa79403069, 0x2351c59403069, 0x46a00940307d, 0x149403ca6081, 0x46029403044, 0x15309dee401c80036, 0x150a1a784065, 0x2f660180a3036,
0x26019403078, 0xaeabec3403081, 0x557a3243c6083, 0xeaa955a4805085, 0x276029403081, 0xa812550fb63083, 0x3a0295401085, 0x3a029403085,
0x5fa2ca1e4064, 0x8e9280da102086, 0x14812055666439a3540087, 0x93a391ceb092, 0x82fcbaaefaa6f20d54903aaa6093, 0x6409285dd5554de41a9a07540093, 0xdbf45941c0087, 0xdbf459403081,
0x5fa2ca127087, 0xbf459403064, 0x13b0e816f40cfaceb081, 0x80accca83006087, 0x103755640395002093, 0x100d7b55d95b1541b2aaab102e, 0xb962ca0ea6081, 0x5be2ca0ea602e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x962ca0ea602e, 0x2006aac8234aa0a7063, 0x962ca166063, 0xb7c5940306c, 0x12c59403064, 0x32029403062, 0x2029403044, 0x16844805046,
0x11ac4805054, 0x9a243c6017, 0x1344805017, 0x202805017, 0x32ae0bbd403f797046, 0xab82e1834ae3046, 0xab82e03cae3046, 0xa4266802e3054,
0xb4014c01ad02060, 0x4a1dd54972b2dd0965540060, 0x8028df7555552017b2606c, 0x1002a5d5555c6161032b2606c, 0x803d4b6bf601b4b3a6081, 0xa8ee282cae3054, 0x4e5d64535a01557060, 0xa8ee03cae3023,
0x2000002beb212ca8278fa15702e, 0x2925f6e35147f7054, 0xebac8ba7b3c7d779702e, 0x8d6c3d0f1f41054, 0x1d759174e247d779702e, 0x8d6556f2a1e0a006c, 0x3aeb2f7d0f06ee302e, 0xebad80d182e3b054,
0x75d65ee0b06ee302e, 0xfaacaadc1004704a, 0x8d65ee0b06ee302e, 0x11a8ee0b06ee302e, 0x10e80800b4001c26046, 0x21796a0050f26aae80426046, 0x10bcb0048793557403aa6046, 0x11a8e28f02ee3046,
0xbacadae41d02104104a, 0x32ad990745ff01054, 0x11a8ee01aee302e, 0x2351dc006e302e, 0x151dc006e3023, 0x845bb50168baa102e, 0xa8e043696e302e, 0x10aa824ac80a6ee0046,
0x10a8e0c6926e3046, 0x4bed7038f55704a, 0x10a8e03f12e302e, 0xa8e05d12e302e, 0x151c0112e302e, 0x151c012e3023, 0x3a296ba75037537b02e, 0x2359002112a302e,
0x11aea9c01ee0046, 0x11aea9c01e3046, 0x23509c01e3046, 0x2351c01e302e, 0x2480306046, 0x4e5d645341639704a, 0x10acbf800aa3054, 0xccacc81212a304a,
0x85654a5a9612a3055, 0x151c01e3023, 0x40050aa974b002a402e, 0x2a3800202e, 0xd96581a7031, 0x1b2cb004e2033, 0x1b2cb00e2033, 0x1b2cb005031,
0x2f6580061033, 0x17b584007704a, 0x2f6b080050054, 0x2f6580050036, 0x85be48093f054, 0x410202a93ef61480aa284055, 0x2f658002033, 0x67435423550d3d4036,
0x33b693c27509597049, 0x3658002031, 0xd8651aa24293033, 0xd8651aaa1a6a0033, 0x8c0e40593d401a, 0x25800a001a, 0x12f4004033, 0x152954a729c1023036,
0x25800201a, 0x32601c03033, 0x320240302e, 0x10121e4033, 0x2a01403023, 0x11202381f036, 0x42b0520204f013, 0x24e9412480f046,
0x2b0520204f013, 0x2b120204f013, 0x29782c03035, 0x10401c5f046, 0x1120204f013, 0x2024070035, 0x202403013, 0x460000f023,
0x15be4402e, 0x4201007031, 0x420007031, 0x20007013, 0x1f01c82b1c90017, 0x100a48aa301a, 0x1b501c8b1c90017, 0x2a04340301a,
0x10064158e1cf023, 0x1b501c8b1c33017, 0x36a03031c33017, 0x36a052403023, 0x5c01e0b031, 0x1f19c2d01210b033, 0x36a0051c33017, 0x200000000000000034380c033035,
0x400000000000000006a509b9ead0dfa75100e, 0x36a02c043300e, 0x36a002c3300e, 0x2a0340413017, 0xdad86a011ef3036, 0x36a4a80013033, 0x36a480053033, 0xd96a03caec10b035,
0x36a001253032, 0x36a000d300e, 0xba8150c2daa72e3017, 0x1b51dc0166017, 0x5c008ef75fe5032, 0x36a3b8003017, 0x36a38006017, 0x36a5b8001033,
0x17550327806034, 0x2eaa064005034, 0x5d5408001032, 0xde8aae1e903034, 0x2a1c01c0db00f, 0x36a04002f012, 0x6d40800100e, 0x6d4000100e,
0x106f21204700f, 0x150cafc00300f, 0x1d05c012, 0x10605d0a7016, 0x6c00062017, 0x6c000300e, 0x47800100f, 0x4001a2016,
0x4000ea3017, 0x400163017, 0x4000c7023, 0x8000000e, 0xcaa84071a400f, 0xea854031b20016, 0x1084b2a1f202017, 0xea854031a1b016,
0xea84071a1b00f, 0xba8c3c064016, 0xafc0164017, 0x1d5080061b00f, 0x7d6c658f164016, 0x64104602023, 0x4b259491a401d, 0x1552972b2339fe4023,
0xe95401e1b00f, 0x20980021b015, 0x2080061b00f, 0x5d401e1b015, 0xb80061b015, 0x80061b00f, 0x1000025d2a1c387464015, 0x10a80064016,
0xa80064004, 0x100124016, 0x248006400b, 0x800614004, 0x80064006, 0x4002fc008, 0x8001c000, 0x1d50201ed4001,
0x1380034001, 0x80034001, 0x278005004, 0x128005008, 0x80304009, 0x8005000, 0x40006001, 0x40004004,
0x8002006, 0x8000000000000000000000008, 0x400009, 0x20200a, 0x806008, 0x2400b, 0xc00f, 0x5600303012,
0x1480b03012, 0x80903010, 0x9a5014, 0x103010, 0x402012, 0x106014, 0x400000000000000002015, 0x14015,
0x1005016, 0x8000017, 0x4000000000000000019, 0x100000000000000000001a, 0x4701a, 0x29000501b, 0xc800ad701b, 0x15001a501b,
0x20340301b, 0x8d55501b, 0x219501b, 0x1d9501b, 0x115a1501b, 0x3a101b, 0x11aa501b, 0xe85d5501b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x420601b, 0x290201b, 0x29000201b, 0x2600000000000000401b, 0x2000000000001000601b, 0x214100301b, 0x4a000001b, 0x14800401b,
0x3a000401b, 0x114003a501b, 0x1000ba501b, 0x82490101b, 0x134004501b, 0x21001b, 0x41601b, 0x42601b,
0x40124f01b, 0x20140701b, 0x190006a4f01b, 0x201c20601b, 0x23400401b, 0x9401f2601b, 0xac801ae601b, 0x234024001b,
0x26801c2001b, 0x20140301b, 0x116c601b, 0x80e0601b, 0x128058401b, 0x1f7f000101b, 0x2b1c401b, 0x228100a1002,
0x1040166002, 0x208003002, 0x1001a500d, 0x20003002, 0x40002007, 0x403008, 0x10005009, 0x40700a,
0x10200b, 0x200000000000000600c, 0x10000002, 0x200009, 0x200000000000000400a, 0x1600a, 0x44008, 0xf00c,
0x20005002, 0x26004, 0x20005, 0x10002000, 0x205002, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet58.map decode) state58.val = true := by decide +kernel

private structure Good (s : Snap) : Prop where
  valid : ∀ a : Nat → Bool, (∀ c ∈ baseF ++ cube1, OMA.R45Rup.Sat a c) → Valid a s.store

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
    (OMA.R45Chronology.loadFiltered_valid oracle a keepMask (baseF ++ cube1) 0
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

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H1 := by
  intro a hF hU
  apply finalPacket oracle a state58.val packet58
  · apply good58.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := RamseyCubeCopy.cube_closed
