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

private def keepMask : Nat := 0x300000052000000000000000a00000000000019520002a95203520000a9520000000000000000000000000000000000000000035203121b5abdba0000005a00000000000000520000000000000000000a0052d892d9520000191219520062000000000000000000000000000000000000031a1b7a17fadb5219121b52197202f3000200000312034002000312000000001ff21ff21bf21ff2bfe2fff216a20000004002a20000004018a202a2000000001ffa1ffadffabffadffadffadee2195200520352000003400000000000000000fff21bf2dff2dff2dbf21ae202000077000002a20000020000001aa200a20000fbfafffa1bfadffadbfadbfadafaff7efffc9ff11428fdf34002d971809e9cbb0013000000080c7ff77f51749fffbf00fffbefdffff00dfffff731dfdb0000ffffaf57fffff00ffffcd5feff0000ffffffff7ff000082fd7e197ffffffffffff7df000dfff9ef9fffffffffffffffff000b5ff57fdffffffffffffffffffffffffffff000fffffffffff000fffffffffffffffffffffffff000f26fffffffffff000ffffffff000000fffffffffff000a7fefffafffff8077fcffffe1ef9feffdefffffffff8567e46c6ffbf7f8726206e4ee9a79b767e56f6ff9fffb7557f87579fffe7e310ee34e006407effffffffffdc67efffffffffefee7e0eece8fff9e79ff2000e6ce600007fffecfffff9e79ffffecfffff9e79fffffffffffffffce0ff3f930f95fffffffffffffeffffffffffffffffffffffffffffff390d3fbfbffe37ffffffffffffffe5ff7bc70e95ff

private def start : Snap := loadFiltered oracle keepMask (baseF ++ cube1) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x98f7, 0x200000000000000000000000000078f8, 0x800000000000000000000000000000000007952, 0x1d28e4998, 0x104d6a080020b999, 0x55404c5a98000299a, 0x150530ba7d78080299b, 0x541c046a8002351,
0x200000000000000000000000000000000000000068004800299a, 0xad4a02aace8000399b, 0x11c04aa8000399c, 0x800180838299d, 0xa86452f80000699e, 0x4007a8d1c16599f, 0x412000480b08000800019a0, 0x14b43c2e039a1,
0x8000000b080080800019a2, 0x5c05b80750049a3, 0x94a00ff3d49a4, 0x16c9a5, 0x24c9a5, 0x20e9a5, 0x22e9a5, 0x2909a5,
0x2d09a5, 0x2a29a5, 0x3229a5, 0x3249a5, 0x208029a5, 0x268029a5, 0x1d0049a5, 0x450049a5,
0x420009a5, 0x820009a5, 0x5a0029a5, 0x740009a5, 0x540069a5, 0x1680000049a5, 0x2480000049a5, 0x2080000069a5,
0x2280000069a5, 0x2900000009a5, 0x2d00000009a5, 0x2a00000029a5, 0x3200000029a5, 0x3200000049a5, 0x540006c9a5, 0x640004e9a5,
0xe8000509a5, 0x208000229a5, 0x114001a49a5, 0x124001269a5, 0x268001409a5, 0x5400006c9a5, 0x6400004e9a5, 0xe80000509a5,
0x2080000229a5, 0x1140001a49a5, 0x1240001269a5, 0x2680001409a5, 0x8000000c9a5, 0x8000000e9a5, 0x1000000109a5, 0x2000000229a5,
0x2000000249a5, 0x2000000269a5, 0x4000000409a5, 0x540000006c9a5, 0x640000004e9a5, 0xe8000000509a5, 0x208000000229a5, 0x114000001a49a5,
0x124000001269a5, 0x268000001409a5, 0x800000c829a5, 0x800000e829a5, 0x20000020829a6, 0x20000022829a6, 0x20000024829a6, 0x20000026829a6,
0xa8008029a6, 0x108010049a6, 0x148120009a6, 0x1680a0029a6, 0x248240009a6, 0x214340069a6, 0x448480009a6, 0x800028029a6,
0x80000c8029a6, 0x80000e8029a6, 0x20000228029a7, 0x20000248029a7, 0x10800010049a7, 0x14800120009a7, 0x168000a0029a7, 0x21400340069a7,
0x44800480009a7, 0xa8000008029a7, 0x108000010049a7, 0x148000120009a7, 0x1680000a0029a7, 0x248000240009a7, 0x214000340069a7, 0x448000480009a7,
0x8000c80029a7, 0x8000e80029a7, 0x20002080029a7, 0x20002280029a7, 0x20002480029a7, 0x20002680029a7, 0x400000005c9a7, 0x80000038019a7,
0x980000028029a7, 0x800000005e9a7, 0x200000000b09a7, 0x400000000b29a7, 0x800000000b49a7, 0x1000000000b69a7, 0x4000000001609a7, 0x100000000005c9a7,
0x260000000028029a7, 0x200000000005e9a7, 0x400000000000b69a7, 0x8000000000580019a7, 0x80000000000005e9a7, 0x20000000000000b09a7, 0x40000000000000b29a7, 0x80000000000000b49a7,
0x100000000000000b69a7, 0x400000000000001609a7, 0x40000000000000000b69a7, 0x100000000000000001609a7, 0x200000000000000005829a7, 0x2600000000000000006829a7, 0x400000000000000005849a7, 0x800000000000000038019a7,
0x9800000000000000028029a7, 0x800000000000000005869a7, 0x200000000000000000b009a7, 0x400000000000000000b029a7, 0x800000000000000000b049a7, 0x1000000000000000000b069a7, 0x40000000000000000016009a7, 0x200000000000000000005869a7,
0x80000000000000000000b009a7, 0x400000000000000000000b069a7, 0x40000000000000000000005849a7, 0x80000000000000000000580019a7, 0x980000000000000000000480029a7, 0x80000000000000000000005869a7, 0x20000000000000000000000b009a7, 0x40000000000000000000000b029a7,
0x80000000000000000000000b049a7, 0x100000000000000000000000b069a7, 0x4000000000000000000000016009a7, 0x20000000000000000000000005869a7, 0x20000000000000000000000000b049a7, 0x1000000000000000000000000016009a7, 0x8000001819a7, 0x20000000000000000000078000000829a7,
0x40000000000000000000008000000819a8, 0x4000000000000000000000580000049a9, 0x8000000000000000000000007800019a9, 0x8000000000000000000000580000069a9, 0x20000000000000000000000b00000009a9, 0x40000000000000000000000b00000029a9, 0x80000000000000000000000b00000049a9, 0x100000000000000000000000b00000069a9,
0x400000000000000000000001600000009a9, 0x400000000000000000000000000580000049a9, 0x800000000000000000000000000580000069a9, 0x2000000000000000000000000000b00000009a9, 0x8000000000000000000000000000b00000049a9, 0x10000000000000000000000000000b00000069a9, 0x40000000000000000000000000001600000009a9, 0x2000000000000000000000000000000b00000049a9,
0x40000000000000000000000000000005800000049a9, 0x20000000000000000000000000000000b000000009a9, 0x40000000000000000000000000000000b000000029a9, 0x80000000000000000000000000000000b000000049a9, 0x100000000000000000000000000000000b000000069a9, 0x4000000000000000000000000000000000005800000049a9, 0x10000000000000000000000000000000000000018000019a9, 0x2000000000000000000000000000000000000b000000009a9,
0x4000000000000000000000000000000000000b000000029a9, 0x8000000000000000000000000000000000000b000000049a9, 0x10000000000000000000000000000000000000b000000069a9, 0x2000000000000000000000000000000000000005800000069a9, 0x4000000000000000000000000000000000000000b000000069a9, 0x10003aa80655569a9, 0xb5e96d9aa, 0xeb85d28079ab,
0x1b020ba05e29ac, 0x292aca29ad, 0x40000000000000000781b9ae, 0x1f5c80009af, 0x1d280e49b0, 0xe832eb9b1, 0x5201e875908019b2, 0x4000000000000009680049b3,
0x54d09d03a33f9b4, 0x13f83528059b5, 0x4a5dd2a8059b6, 0x26281d40819b7, 0x10431cd9b8, 0x203c05a2b40044859b9, 0x404f29ba, 0x15780b405e29bb,
0x4105aa35e29bb, 0x4006c04c8029bc, 0x1073f41d239bd, 0x1156433f9be, 0x80e404c80e10009bf, 0x1df02148059c0, 0x9c655025629c1, 0x4000000000010955e29c2,
0x10000000000000003b455480019c3, 0x2000000f68080819c4, 0x400001a4554800019c5, 0x412a28029c6, 0x16aaca009c7, 0x6d638229c8, 0x1003e95fa08509c9, 0x74002ece803d09ca]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x1681fa2839cb, 0x20060d1404e9cc, 0x400ba08509cd, 0x102da2b400034c9ce, 0x400000ba08509cf, 0x105e4e80000059d0, 0x292aca000029d1, 0x152802e4000029d2,
0x800012751a79d3, 0x32000ea5000039d4, 0x400000000000000006a0820b9d5, 0x4000000000000000000000000000819d6, 0x2041ea159d7, 0x55563b9d8, 0x11416a28402448019d9, 0x205ea1000059da,
0x1707e95000079db, 0x192c24908000019dc, 0xeac14c80000079dd, 0x10000000000000000594d2ad9de, 0x10a4017e3800049df, 0x2a09403428019e0, 0xa55ef5800049e1, 0x32000755000059e2,
0xbf836a8000079e3, 0x2b2003cc7b9e4, 0x8a00b14c7b9e5, 0x20401ea1000059e6, 0x546c9e7, 0x40003406c9e8, 0x400404ac9e9, 0x158a00b246c9ea,
0xfbedb2dd0ab00210009eb, 0xfbab55743a590aa86de412a70009ec, 0x832d24aa6f5504a9c5240ce9ec, 0x6fdd5a5ff68554fc320007ce9ed, 0x42ad406a800fb280bc9ee, 0x9540dafb4aa6f50034d945b9ac9ef, 0x11e0d1400d24829f0, 0x12a8b515caa6f50034d945b9ac9f1,
0x279540ffb4aa6f50034d945b9ac9ed, 0x22d84ade55080003ce9f2, 0x3252cfb8fc2ba6b0854b6f209538031e9f3, 0x12a81f15caa6f50034d945b9ac9ed, 0x12a8f15caa6f50034d945b9ac9ed, 0x926feead569ac215537c800019f1, 0x204dfdd7fd43a6b08554fc32008c1f01f29f1, 0x2a6f50034dbc0b9ac9ec,
0x204dd42be1921099c00e1945b9ac9ed, 0x1950af87a658e5ea0061945b9ac9ee, 0x52d7a47aa94800019ef, 0x1950af87eb08e5ea0061945b9ac9ee, 0x25503e58dcdea0061945b9ac9ee, 0x12a8f2c6e6f50034d945b9ac9f1, 0x43950af862472f50034d945b9ac9ed, 0x52d06b73aa94800019f2,
0x25502246e6f50034d945b9ac9eb, 0x26f50034dbc0b9ac9eb, 0x102b2a94800019ed, 0x2487db60d4a407d0009f1, 0x113eead5d9c3486412aafa0f80fce9f1, 0x9dc954b2a1775482948355d641f01f22d8, 0x4ee7dd5aa1775482948355d641f01f22d8, 0x1125502f6485c6150034d945b9ac2d8,
0x10f50f670b0055460f80fce9f1, 0x40dfba817b48294800019f3, 0x2550212754d46150034d945b9ac9f4, 0x2e095ddaa004ad8e101f29f5, 0x89f70ae1ae9c30071bd945b9ac9f6, 0x10970aeed50900fa30893ec9f5, 0x81bf7502528294800019f7, 0x255022754d46150034d945b9ac9f4,
0x10f20001f404e9f8, 0x6410b502843d945b9ac9f9, 0x150246aaf50034d945b9ac9f4, 0x115ea042485c6150034d945b9ac9fa, 0x49375dbf0c800019fa, 0x1502138ceaf50034d945b9ac9f1, 0x107eead2eb574a000079fb, 0xb80b57784f6370074ba945b9ac9fc,
0x175032084a6a970074ba945b9ac9fb, 0x1502124eaf50034ba945b9ac2d8, 0xaad235dbf0aa800019f1, 0x150224eaf50034ba945b9ac2d8, 0xa9e338d4ef50034d945b9ac9f1, 0x1b02ba94800019f3, 0xa9e32542ef50034d945b9ac9f1, 0x15024eaf50034ba945b9ac2d8,
0x22d40005ac9f1, 0x7c6b70d40006c6101f29f4, 0x5e6c37958012db4d893ec9f4, 0x55aab48c3210aa800019f5, 0xa942265450800019f6, 0x552aa35543212a800019f7, 0x413a82b552a59f9, 0x2b659baa85c72eeaf78202039fb,
0xa7c294800019fc, 0x87766a85c7eebbe380019fd, 0x5415b35d542e397757bd5a02039fd, 0x5320bd5800079fe, 0x86743b280039ff, 0x8d4014aa83a00, 0x1b2642384004cea01, 0x1b906420007cea02,
0x54150a6eaa71cbbabdea3de039fb, 0x12432a85a03, 0x32b2f3e8003a04, 0x4f0ea71fb80ab430def1cac752, 0x42c00002aac9fd, 0x10647d4802a05, 0x10416a083a06, 0x2684f218001a07,
0x92a354014aa83a08, 0x2a529a5001a09, 0x400078eb51a5a0a, 0xf820d52e80003a0b, 0x87755486755ef68eb505ea0c, 0xe8000825e023a0d, 0x4191aaa90ceabde06b505ea0c, 0x20002b505aca0e,
0x2ab5ad4fa51fa805a0f, 0x3690ceabde00a5541cea10, 0x2e30034fdf80001a11, 0x4aad9d2754aa19d53aab5c78082a12, 0x24eabfa8675e09a94dbc0caca12, 0xa43a4877524211ca13, 0x5d499770034dbc0caca14, 0x1b92a82a5956a19d53aab5c78082a15,
0x41eb2b95433af04d4a6df63caca16, 0x6c99770034dbc0caca17, 0x6e53a632851b864de4eaa18001a18, 0x545d57186655e09a94dbc0caca12, 0x1b50b0acdd55468001a18, 0x2d378e9751211ca13, 0x2ea4ce8f054dbc0cac9ee, 0x8c71a960726eaa7550c78082a12,
0x1b77186655e09a94dbc0caca12, 0x1b770e655e09a94dbc0caca12, 0x364ce8f054dbc0caca12, 0x6c99d0034dbc0cac39b, 0x741c6a59697b55d5b1c78082a16, 0x2b346a581bdaaebc8fdc78082a16, 0xce859aafa148012b50a18, 0x80deddc9fd26ba33054dbc0caca18,
0x42eaf7212ad41054dbc0caca16, 0x2be350b9b3aba80003a18, 0x5d5c612ad41054dbc0caca16, 0x2b5f1844c84155d3dc0e02ca19, 0x5d5212bc1054dbc0cac9ee, 0x52beb56b95640dd3eca16, 0x95415d7d843217b55d5b1c78082a19, 0xa4aa05450864fdc7f20006a1a,
0x9543edec3217b50da8e3c044ac94d, 0x8d45919d2f6abab63800194e, 0xc8c21f700002a1a, 0x12a8485d5c3217b50da8e3c044ac94d, 0xa82a2d5fec2eaeaa6fb8001a18, 0x6c92bc1054dbc0cac94d, 0x2d378e975281ac9ee, 0x108f4128001a13,
0x6d3225450bab852f6abb6728001a1a, 0x2550542bda42eaeaa794ab8001a18, 0x11a4b6ae5500b2a72a1a, 0x4550af690babaa9e52ae3d2482a18, 0x6c928f054dbc0caca18, 0x1482a15ec3332150dcbc014aa839da, 0xaf8d407675755df1854061c8432a1b, 0x25507da42fef57b472da5541caca1c,
0x29055a97b0c85ed576e5ea0d4aa839da, 0x203d20a857b485d5d54ee6f51ef4aa9829da, 0xda4250034dbc0cac9da, 0xe813aabd400ac83a1c, 0xbdaea5fd56a9752a8256432a72a1d, 0xd9250034dbc0caca1d, 0x2e000000000000000000000000000380109a7e4fc078082a1e, 0x2905418f564255db5d58001a1f,
0x290034fc9f80001a20, 0x2e00000000000000000000000000038009a7e4fc078082a1e, 0x4aa7f0b3290cbba9d55ae3c040cea15, 0x955aaa0ee432195375db53db8001a1f, 0x4aad91b290cbba9d55ae3c040cea15, 0x29141432193b55db1c78082a1f, 0x148a0a90c9daaec9db478082a21, 0x4502c87dd55556c7b0d74a85a22,
0x290cbbbc1054dbc0caca22, 0xe8000825e03a23, 0x10000000000000000000000000003527f143327f219d57b414040cea24, 0x2a77900ca9ae574128001a25, 0xab4158ead0afb94077487a26, 0x80000000000000000000000000000832364fd57567567dce4a0a970c0cea26, 0x20c8d94865dd4ee69571e970c0cea26, 0xe801611406ca27,
0x15680ca4376a37536bdf8ef0f0ca28, 0x290cbb8f054dbc0caca22, 0x238d4149937553c863de182a26, 0x148a0a90c9daafb9db478082a21, 0x290ce8f054dbc0caca21, 0x2aa0b1cea9e5ae077685a22, 0x106e57565b61432a85a28, 0x17aceda1b8f7a954a5aca29,
0x24ce8f054dbc0caca12, 0x17b2a84a4dd26f36f2b2f20b8001a29, 0x2349cbc6fa102c0ef0a2a, 0x5212ad41054dbc0cac94d, 0x5e6c9958012db4d893ec9f4, 0x10143212ac5054dbc0cac9f5, 0x1000300de03a2a, 0x5212ac5054dbc0cac94d,
0x52128f054dbc0cac9f5, 0x4928f054dbc0caca16, 0x148a0a90cea9d55ea3de182a18, 0x52d91b290954eaaf51e50e4c0ce94e, 0x12aab4066ed43276a1bd5df8e026aeca19, 0x148203376a19d50de9d6fc70de6aeca19, 0x5212bc054dbc0cac94e, 0x1020112e952a85a19,
0x14b6415219d53b9bd478f54aaa7e5ea19, 0x5212ac094dbc0cac94d, 0x271e577dca01ba60c9da, 0x9cef72baf2b00df6ac9da, 0xa4250034dbc0cac94d, 0x11cea9e5ea0d6a839da, 0x320b1954f2f503ba5541ce9eb, 0x101aa4cbb8021a6def1cac20b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0x24c9abbc054dbc0cac752, 0x24c9dbc054dbc0cac752, 0x13ef54cb5b3813f2aa854219ec, 0x24cebc054dbc0cac20b, 0xa803271cca827854ba945cac752, 0x499d0034dbc0cac20b, 0xd80b75d4b8c6e6a9b00dd3ec39b, 0x9250034dbc0cac20b,
0x11fbbc3034ba95541b9ac2d8, 0x250034dbc0cac20b, 0x10dbbbc3034ba95541cac2d8, 0x10debc3034ba95541cac2d8, 0x10db80d8f4ba9547ac39b, 0x21bd01034ba95541cac2d8, 0xfdbbbd5ea3c04ac752, 0xfdebc351e19543cac94d,
0x10247bd01034ba95541cac94d, 0x1b738dae91c04ac94e, 0x10debd5ae91c04ac9eb, 0x86f47b8f4ba9547ac39b, 0xde846d748e1e5ac9eb, 0x10247bd0034ba95541cac94d, 0x2f5092ed554e3280019eb, 0x19f0034ba95541cac9f4,
0x10034dbc0cac2d8, 0x408d4550b5aa954a5e39b, 0x2000e42384004ce94d, 0x10000000000000000000000000001416aa8299cfe4ed40780829ea, 0x2ef4aa800018029f4, 0x8000000000000000000000000000b25055414c6a7f276baa04780829f5, 0x1281a5529521a08, 0x33a0206196c0caca10,
0x52aa355429480001a12, 0x8ad0190955203c050cca14, 0x2a02aa2a5400030cca16, 0x2ad50199f1c9da82875205caacca17, 0x67404c0000990ca19, 0x540938e5dc37aa857783caaaac9fb, 0xa8133e393b090ae02caaaaca17, 0x4a02695400074ca1a,
0x10031cebc3035aaa541caca1b, 0x40000000000000000000000000000c1a99d59d01030de2eaaaca1c, 0x193b6986061bc0caca1c, 0x2d905486754eaaf51ef0c4ea1d, 0x40d955d5900f5ac85aaaca21, 0x20000000000000000000000000000606b84326af3367508f2baf40caca21, 0xb80000000000001a046758a3bfbcbec3230a22, 0x19357786061bc0caca28,
0x1977786061bc0caca1b, 0x19d786061bc0caca1b, 0x400000000000000000000000000059282aa0a6353f93b5db2c780829f5, 0x2a3d5574103ba83a157ca1c, 0x33a02061bc0caca10, 0xacfd468f5aaa4ba1ca1c, 0x42c215a60b8f5aaa43caca29, 0x8e75e0b8f5aaa43caca29,
0xa806b51a5a2b, 0x1550595285655c2128004a2c, 0x1937f5643a3b09685a2d, 0x8e747b8f5aaa43caca2d, 0x7d260b8f5aaa4ba1ca2e, 0x815c82e08a187caca2f, 0x20c9abbc050ded2caca21, 0x419357780a1bc0caca15,
0x1535455bbcc55cbc0cac39b, 0x2047367557050b5f2eca21, 0x1535455bbc75cbc0cac39b, 0x80000000000000000000000000002b6414ce193b51c12f0c4e9ea, 0x19357780a1bc0cac39b, 0x193b780a1bc0cac39b, 0x2b02c3a6ea9305c7ad5525d3eca15, 0xa6434295375db3aabb8001a21,
0x2aa379071ab6575333ab5807a22, 0x20c839d2b2bb6a3557748eb5025ea28, 0x1551ea01c1d43a30, 0x19d780a1bc0caca15, 0x811853238a1945eca21, 0x408c321550b7a945eca21, 0x54064c0daba5abd001cca22, 0x203096c2128004a25,
0x10864d5c136ba475ab43caca29, 0x54d285de0af54841ca31, 0x54d1a40faf52521a32, 0x64d5c17ba475aaa43caca29, 0x17a640000c04ea33, 0x32760061bc0cac39b, 0x800c8433aa75db80019ea, 0xa8085de0af548521a1c,
0x10a57e007a26, 0x15796aeaae985d4251e3845a29, 0xa819641eb52521a34, 0x5ddb2b2b77b8f7aa43caca27, 0x15509d4fd74c2ea28fb68543a35, 0x33a0061bc0cac39b, 0x10019990955c22b8001a1c, 0x95546c8aa1557aaec8004a27,
0x159364212aa4348004a2d, 0xbe4142550aabd5764002cea27, 0x1f386ae8ab2f58001a2d, 0x5c17fd2dddb8f53aaa43caca27, 0x2e0974b7760a1bc0caca27, 0x5c12adde0a1bc0caca1c, 0x854ea528b004a21, 0x412adde0a1bc0caca1c,
0x54d285de0af5481ca27, 0xa9a729a1d56a01a2d, 0x2e00002a69f64b60a1bc6ca31, 0x152957ceef71e1bc0eca27, 0x12adde0a1bc0caca1c, 0x43071eed574991eb554825a27, 0x324ac924353aaa4ba5a31, 0x23856c2a0b8f5aaa43caca2f,
0xc8a70b576007a31, 0x2edb1aaa82b6e50127ca35, 0x214802c2ca36, 0x2a4afaaac99d4250121eca37, 0x15524ea487800a38, 0x11dfd6a0b8f5aaa43caca2f, 0x2558a0a1bc0caca15, 0x251e0a1bc0caca2f,
0x297f5509addd4ba157ffbc83a39, 0x365f3856f02bc3a3a, 0x8e55b8061bc0caca1c, 0x1071edd554c23a8f5aaa47ea27, 0x26afaaac99d4250121eca2d, 0xc92b2641c583a34, 0xc9235524a341543a39, 0x6491aa9250ee125aca3a,
0x6491aa932063c25aca3b, 0x1d07e740f5aaa43caca3c, 0x8e558121bc0caca1b, 0x25daab865ea0d6a83a27, 0x11c72a968001a3c, 0x12c6a494d03012a3d, 0x15286002aa50004a3e, 0xc82a97eaabee5d51e52cc0cea3f,
0x2558121bc0caca10, 0x2e2c94000390ca15, 0x4a0061bc0cac20b, 0xa5540b1a8000339b, 0x9d6e618f7b541caca10, 0x6f4373fee3c04ac94e, 0x640b9f5538ca007ce9eb, 0x10019d7218f2db541cac94e,
0x9da1b8f5aaa4a5aca27, 0x843357aa8b5add45aca2e, 0x20061bc0cac20b, 0x112ea1dca003c2d8, 0xb9e5a0a0b3eca0f, 0x1000000000000005136a52ea8f2b7c25aca27, 0x128195d91dd6c7d57ca2e, 0x11b7ae085f5aaa543a1ca2e,
0x8eb5b72eaacfe5b0425aca2f, 0x4ab209400e404a40, 0x228dae05f5aaa541caca41, 0x1d75869f4ba953a1ca42, 0x3ad7042fa6dfe5aca42, 0xb8061bc0caca2e, 0x1956c84fd5ac833a72a40, 0x832b042b555502a3a41,
0x225d641d9ff2f86d54dd57ca42, 0x89753e8d547ad552a1d3eca40, 0x1243648007ca41, 0x6d7ab5907a42, 0x811a5164a0001caeca43, 0x113673caa8f5aaa541caca40, 0x44b54055aaa541caca40, 0x10ee7550e002b2a44,
0x8121bc0caca40, 0x225d7dd4c3281ba95543a1ca45, 0xa80d50a8000b54a46, 0x23e4000003aaeca47, 0x1502c4bd42037a95541cac9ec, 0x1502c4bd4037a95541cac9ec, 0x10ef57ba477a9525ac9ee, 0x43bace94a01ba1ca45,
0x148061bc0caca48, 0x1f74ec9520021ca49, 0x43c9d42037a95541cac9ee, 0x12cea4c6003a4a, 0x84dca53fb3db6c201a4b, 0x6dcdd4250d8251ea954a7ca4b, 0x800000000000000d7375d5284b28f54aa5d3eca4b, 0x4fcdca53f930b361025ca4c,
0x540136e6ea1286c28ddd4aa57aeca4c, 0x4aa0027d975d529fa53e06acaca4d, 0x8061bc0cac9ec, 0x225d4a62f405ffa1c9ee, 0x40f93ac83a5908b2bab43caca48, 0x1001a1bc0cac9ee, 0x2f7ebf48521a48, 0x54659081572baa8dd65521a4b,
0xa8ab21c21202eaaaca4c, 0x3a1a0ced820000a4d, 0x801064f72a528f5aaa541caca4e, 0x16caa8a555fa57521a4f, 0x10355ec32a305421202aaaaaaca50, 0xa8641c1a508006a51, 0x206abd864e17b2848e664a3cacaca52, 0x1002f6193bdbd97c58e5552a3cacaca52,
0x10355ec32a3054250a02caaaaca50, 0x128045553f41202caaaaca53, 0xb4025d5553f41202caaaaca53, 0x103542193a564250a02caaaaca50, 0x20043bcc055aaa541caca4b, 0x940141929820000a4e, 0x21e1aeb938249b206aeca4f, 0x2a507da4bab2148f0caa5d5cca52,
0x540d0864e73928dd4baa8543caca50, 0xa40701503ca52, 0x21bc0caca49, 0x525255c3a99fa5a4b, 0x12caae30a841e95d4cfd2fca4f, 0x25955c61f706b743213a50, 0x12caae30fb9746b450bcca50, 0xb85fa53a52,
0x965571856dc795d4d65d2fca4f, 0x4cf632841efea964b2a53a53, 0x85278a07bcca54, 0x4733ab8c2b6e3ff54b25d2fca55, 0x8b97d73f28f5a9ad409caca4f, 0x40dc6a17469ad425aca50, 0x5c61503d5a9acba30ca55, 0x2e002c943480010ca56]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x20022c8543480010ca57, 0x1d2aa82e942b2a70ddb8001a58, 0x8008b21537dc00b0ca59, 0x10572faef71e2dc0caca5a, 0x974a1a6f99d5509b9b5eef4359a51aaaca22, 0x23cec84dcffdc7a8db9d1aaaca1c, 0x1172fae1f71e2dc0caca1c, 0x22e5f5c251e2dc0caca1c,
0x81beb84062dc0caca1c, 0x1017d73f28f5a9ad41caca53, 0x4c53aafb8a0df701a55, 0x5a72397d750847fea96429caca5a, 0x11c72faea08f16e79caca5a, 0x2fae128f16e79caca5b, 0x5f5c251e2dc0caca1c, 0xbeb84062dc0caca5b,
0x23d54b3a1069a51eca5c, 0x106742e805a5d, 0xaa43c7abebccacc9ed2280dccaca5e, 0x154806abeb9bcec9ed2280dccaca5e, 0xda43212a805a5f, 0x17d7080c040caca5b, 0x40df5cd5e3c040caca5e, 0x1000000000000005037d7374a8f5a9ad41caca27,
0x5200ce0095780aca60, 0xa4255908001a61, 0x81beb9863c040caca27, 0x2f66e5d0bfe108ec1ca5e, 0xbeb9863c040caca27, 0x4a0aa82a9deaabea5380013df, 0x10be901005ca5e, 0x1794ab41005ca62,
0x2505541542aaafabffc8001a63, 0x6491c8546800fcea64, 0x5f5c51e51dc0caca5a, 0x5f5c51e2dc0caca63, 0x21482c2ca65, 0x14804a84aa55f2835780aca60, 0x44baa5554320555015aca66, 0xbeb8a3c040caca60,
0xb8602b50d61ca63, 0x19b72c84a195d4d615d9f2a67, 0x740131da1373ff7b08aab300caca5a, 0x426e7fa0e2dc0caca67, 0x542504aea99fa1ca68, 0x8f96b40d5a00a69, 0x46e7fa0e2dc0caca6a, 0x3a0098ed559373ff71eab300caca5a,
0x556dcabbd17654cb5d3eca6b, 0x3a0082aac9b9ffb8f559ad41caca10, 0x84dcfc062dc0caca10, 0x4a1e3d555410d856b6a9fddd7cea5a, 0x40055575735b28f5a9ad41caca5a, 0x1132a9d08001a67, 0xa81a84a033a99fa1ca6c, 0x47aaadbce847ad4cfd3eca6d,
0x8dcfc062dc0caca10, 0x3addd3bc3741a1c, 0x47a9bbab85664aee9054de1d3acca21, 0x47acbab856644bad4de1d51acca5a, 0xcbab9fec85575a9bc1caca6a, 0x203209b0faaaeae618f5a9bc11aaaca6e, 0x11b9f80c040caca10, 0x2b326e6f03041fd3eca6a,
0x4a1ef7000010ea6b, 0xa5decafaa1a1f83a6e, 0x20181cbabfbea8f3aa9bc1caca6f, 0x11b9ac1c040caca70, 0x20181aababfbea8f5a9bc1caca71, 0x11b98025340caca2f, 0x4b1aca9aa1a1f83a3f, 0x2373004040caca2f,
0x11ea6eeae150f041fd3eca5a, 0x8f59b75d50f041fd3eca5a, 0x47a9baeaeec8f5a87fa1ca6a, 0x23d5542aa59069aca5ea72, 0x8f55553b5dd371e083f21ea73, 0x20637080c040caca5a, 0x23565d5c2a104a99fa72a55, 0x20005b566ebabba0e083e5aca6a,
0x2009ec32bb2505e83fa72a73, 0xb9ceaab6eab601041fd3eca73, 0x237080c040caca10, 0x10330b943c040caca6a, 0x1031b943c040caca6f, 0x5207daa9a5eaa70a71, 0x9e5ad715564a81e10a74, 0x40cdc2b6b723c040caca66,
0x206aabaa9371e083e5aca72, 0x2063700c040caca66, 0x46a9bbab9420d3783a72, 0x5a9550550aaabea538001a75, 0x5a90d51ab2eaeb6e10469bc1caca76, 0x9d4a0190acac85c255538aaaa05acaaea77, 0x261700c040caca70, 0x11bc82c040caca73,
0x23700c040caca2f, 0x2101406ca60, 0xab64b32a685675ba72a71, 0x5552aa5997cd85675ba72a73, 0x474acaab8d42197c86d65ddba72a31, 0x20024955755e7edfec70dacb9e1ca76, 0x100131caabaaf3f26e91f7d4d65d3eca76, 0x2173afdf2b51a1ca77,
0x8e9595b1accdbc82e575685a78, 0xa897b5efbba9aa5f2a79, 0x472ceabcfc9ba475a9ac3caca76, 0xf8faad28001a7a, 0x98e555d57939b9c9d282b3eca1f, 0x838b55956ecdbb925b685a7b, 0x11cb3aaf3f26e3c040caca1f, 0x29555d8eb5907a7c,
0x19550caaa823ecba9acba72a73, 0x23a5755ef66523ad4d65d3eca73, 0x40cfcd76e3c040caca1f, 0x81e2e754d4faa97c86d7de541caca31, 0x226c202003ca79, 0x207819f9a9f552f95a9ad41caca31, 0x11d2b2b635990c82e57569541a77, 0x476eab9e5553a575ac943caca78,
0x40f033f353eaa475a9ad41caca78, 0x819f9ac23c040caca18, 0x4b32b6beba5955f95675ba72a1f, 0x8e555db5f59550cbe756d4dca5d3eca1f, 0x2aa54854cf95f6a78, 0x11caabb6beb2aa197cd854dcaa1d3eca0c, 0x8206954299d5fd002cea1f, 0x8b55956eaad8bb2f47a7c,
0x103c5c98557d7552f92ba9ad41caca0c, 0x3a018198557d7552f92ba9ad41caca0c, 0x8e9595b1acc864172bac94ba72a31, 0x2078b930aafaeaa4172bab541caca31, 0x74030330aafaeaa472ba9ad41caca0c, 0x2550a675403c12a31, 0x290095d5b7d5d5084e1ac85caca77, 0x5320e3955656c6b2abfab25ab25cea7d,
0x22e76df565552f95ac9541caca77, 0x45c9d9cbeacca475ac9541caca77, 0x209434e4eb250852bf6b27d70a9b9541caca7e, 0xe806067aaa350a472ba9ad41caca0c, 0x4a54854cfd57ca77, 0x1d6ee850854c795957ca7f, 0x81984ea11e5340caca0c, 0x22839c55d5694fc975ac94baa32a7d,
0xb6414ce12aeabaadaaea9f9ef0c0cea80, 0x45c984ea109e2dc0caca7d, 0x640dd979f4001cea81, 0x2d90531caae1551ea815b3cb54c0cea82, 0x22e4c33ea11e2dc0caca82, 0xc81a550dfccaa95aa0cb541cea83, 0x45c984ea11e2dc0caca82, 0x954026728f40000a84,
0x81984ea11e2dc0caca85, 0xb6414ce12abbdaafaea9f9ef0c0cea80, 0x8b9309d4213c040cac752, 0x10095b2d9e5749f5a9a5c11caca7d, 0x40b1cb6153eac92aae2640caca1d, 0x8b9309d423c040cac752, 0x103309d423c040caca0c, 0x14a802a843332aa10807eca7d,
0x250cccaaa475ac85caca7d, 0x1bb3f99991e5340caca7d, 0x8e5b0afceac93e72c0caca1b, 0x8b930ac23c040cac752, 0x21908dc2001a18, 0x44e8542e1bf1c2040caca1b, 0x10330ac23c040cac752, 0x15140406ca0c,
0x4f3a9b0fa8ed3e024ccaca1b, 0xd83690dd565c7b2e83e5aca1d, 0x100000007c82fadee56173b502b61724c90ea6a, 0x1548540a683a7d, 0x130ac3c040cac752, 0x150640124bca6a, 0x11dbaae793748e2dc0caca73, 0x2a6faaaa96674015543a39,
0x40f035975b955778eb501caca28, 0x40f1dbae759378e2dc0caca39, 0x103d79f59339e5340cac94e, 0x23d566c6b26e13cea021ca73, 0x40f5ceb2673c040cac94e, 0x23b5555c6ab6e3c00caca37, 0xc838a755518d42007cea39, 0x40f5ceb6791c040caca73,
0x2aaaa95568b6506eca76, 0x40b0359bd75b708b65340caca76, 0x55491aa92161e3aaca3a, 0x40f5ceb673c040cac94e, 0x11cb2b36355951e3c1caca24, 0x4031dab363559548eb5041caca76, 0x4031dab3635d50c8eb5041caca7b, 0x22ae5428001a80,
0x40f5ceb6f1c040caca28, 0x81eb9d6c14040cac94e, 0x4030359b1aeaa475a9bc1caca28, 0x80606b36355951e3c1caca24, 0x19172a02016541a37, 0x1d0556a6a5abe3b783a39, 0x1d05472a6a5aa0dbe741a3b, 0x15007ebabaa153749f2ba9bc215aca41,
0x81eb9d43c040cac94e, 0x47aaaca5576fc75a8d3acca24, 0x10319d43c040cac94e, 0x1031ac3c040caca1e, 0x258d57d46035a81d3eca24, 0x11ac3c040caca24, 0x1f03aa948001a28, 0xca943c7acda8cc61993d5d4cfd3eca2d,
0x7c0ea853366806a41, 0x74a1e3d656dddf5541d97d9ad647a41, 0xe943c6600006a54, 0x4106a82b48000cea6f, 0x10319c2d1c040caca73, 0x817b66eb742e1cbd854c795957ca76, 0x12a85bbe8eeea6b28001a7b, 0x4c300e8aba09400754a7e,
0x3250d377b1554ddd4e63f76aadefc23aaaaaaca7b, 0x20661380c040caca39, 0x1952878f555b5b931aeaac895300caca2d, 0x3a01f8559b759d91e1e5aca3a, 0x4fd52ecacfd8eb5025aca76, 0x10319cd1c040caca2d, 0x2063380c040cac94e, 0x81ca864c2e3c00caca39]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x203ed9b36370e644a9b85caca3a, 0x2063031c040caca3a, 0x102f6c7a56e1f854d74dccaca5a, 0xc9434f6cc35709556e1bdd54c7baccaca64, 0x4dca1a6ef612aa9ba996376aadefc23caaaaca73, 0x6403db1666cabfae1ad85d54de5ccaca64, 0x15776bdd54c79d50fca73, 0x2063024040cac9ee,
0xa9feca842395d5aa1dd93a1e, 0x2d5edbeea4f041fd3eca1e, 0x119e451c040caca2d, 0x119e42c040caca39, 0x5695ff95d37f1e83521a5a, 0x5ab950caecfd8eb5041caca5a, 0x23380c040cac94e, 0x194c80de42bab2a8000cea10,
0xa80d50a80b5004a1e, 0x52aa3541e90000a39, 0x11aa4a84b50002a5a, 0x46002c940395002a64, 0x4b290d5b06b363350d5644a9ac3caca66, 0x10a4eeb2254d6a13b3eca73, 0x46002c940003952a76, 0x462c940003952a7b,
0x4d3dbdfcfd8e3ac0caca1b, 0x23031c2040caca10, 0x23031c040caca1b, 0x360861baacb8f65340caca1d, 0x206dd890dd565c35570a9b63caca1d, 0x1000000035482ec93aa7e5c35b0bd836b2a53a3a, 0x2d486f9aeb486d55b87aaaaaaca66, 0x801230242040caca1d,
0x4b21b210ddc55592a07caacca3a, 0x152817ecabaa0001caeca66, 0x152835ed3a1ffc7b0ba462accaca66, 0x230242040caca10, 0x23024040cac9ee, 0x41ca94ba16a129642a2f, 0xa433c040caca3a, 0x657dc2ba5593ed4cf33cdaca66,
0x11b8574786d4cf33cdaca66, 0x107248401e412a7f, 0x46e15d48e3950460caca82, 0x1f570ab4f5a9bc1caca66, 0x5caa150b5a9bc60caca83, 0x12c816b603a85, 0x5caa1055640f9ea51aca86, 0xbcbaaea66471cb8f2b25a87,
0xa554065a80003a88, 0x6520b3d4caf3a1033a984aacaca89, 0x532059c000b0ea8a, 0x14c81a5515642001ecea8b, 0x8533a0ddac81bdaa3eaaaca8c, 0x10909361480f0ca8d, 0x841d70ddda8491bdaa3aaaaaaca8c, 0x8b91c040caca86,
0x459e5340caca8e, 0xa437f4353d5572bda85273a984ccac3b2, 0x8b3c040cac3b2, 0x4ba50d16f2aa14c825aae940cacaca66, 0x1d282cf09321eaba500a89, 0x259528680caadb95554129d5756a3cacaca8f, 0x406410119e790ba15400a90, 0x3a001bcdb9567ec70da9ad41caca8f,
0x80ca5540467acabc8ef3a004a90, 0xa94b1c040caca90, 0x1495724802a91, 0x14804040caca3a, 0x2094345bca942104b282caaaaca73, 0xb947140691ca90, 0xca802494b675375fd1cdeaae940ecaca92, 0xe8006e370aef810da9ad41caca8f,
0x14c80cf59242f2000cea92, 0x101429296ceb2bfa39b192a3ecaca1f, 0x1d000caa77815a9ad41caca1f, 0x376507aba99fa1ca82, 0x74003755d50aef815a9ad41caca8f, 0x7400379d50aef815a9ad41caca83, 0x1295ed004a83, 0x800b8753b7b2aeb8cc639483fa11ca90,
0x1b024040caca1f, 0x1024040caca3a, 0x1286c899553973775f05c52aa920aaaca8c, 0x102b2a948001a8f, 0x1286f8395537373d5f05c1baac60aaaca90, 0x10caa800951ea92, 0x42aaad908001a93, 0x4dd9529742ca02a94,
0x943405654dcdc084aa0a9bc11aaaca90, 0x80000001b641a4a9ba9b9a7e5c355777f52e982a95, 0x1683c040caca8c, 0x2a6ea6e152db93aeb6283a90, 0xbacca94a5013a1ca96, 0x4c657f09ee55041caca39, 0xbace94a6017a1ca45, 0x4f55956eaad8bb2f47a7c,
0x99e1d6c8003a97, 0xb554067aacacfbcaaa84f771932a754a98, 0x2766e59d09ee55042a3aca90, 0x521bf23aad41855405aaaaaaca98, 0x5521be7a954d4185547500aaaaaaca99, 0x4ee5c19ee55041caca90, 0x200002d2b3baaa52cabd582a9a, 0x200249556ecfd674e4af562caeca9a,
0x130b3c040caca39, 0x942d7bd4ebfa8d5cca90, 0x5521bfe0aad41855405aaaaaaca9a, 0x5c2a064a3f599083a9b, 0x2b6ef649ee55041caca9c, 0xcab64325dd6d4d559d3ca9d, 0x19007cf959b59584fd1982caaaaca9e, 0x800ab6ee0cf5a9bc1caca9c,
0x11ab76529655eacd52a9d, 0x10d3c040caca9c, 0xae9b95ffc0b954bfeb21ca90, 0x554067875b21ea2a86a95, 0x806a9ba9b9677df4aa0a99ea3aca95, 0x3ba12bfa95215557a9d, 0x150eeeed91afcea543a9e, 0x74dca5f02083ea3aca90,
0x764a5f02083ea3aca90, 0x202c040caca90, 0x22655433ba16592450a95, 0x276b26e0574aa0bbc1caca9f, 0x5f533b22467830caa0, 0x56754dd286ed4d559d3caa1, 0x4beea1a5a022ecacaa2, 0x5a2aa9400754aa3,
0xf95c6142040cacaa2, 0x863d3c040cac9fb, 0x982f3c040cacaa1, 0x12868b735753df2891a86740cacacaa0, 0x2154accaa857d5095ddc1acaa2, 0xd98f3c040cacaa0, 0x545d9d9575d6d4d559d3caa2, 0x21c0000b042aeaa4,
0x86f3c040caca99, 0x839d1e022ecacaa5, 0x1021596c8003aa6, 0x83032170a022ecaca17, 0x809e5340cacaa7, 0x295486aba9ea69553f555423183aaaaaaca98, 0x2a60552472b095a2accacaa8, 0x818cfd0c040caca98,
0x4c3c8764a17e503aa8, 0x103013c040caca98, 0x1905b735426e50fdcca8476ab32ba5caaea9a, 0x17701f52472b095a4ccacaa9, 0x4097b2ace96109783eaaaca14, 0x2267ce7186172c0caca14, 0x1013c040caca14, 0x40ae9ad665400355550a4c,
0x7401afb6639c9b31982ecaca98, 0xb5402054ececb32ab080955550a9a, 0xa957ecfcaa53780354a9f, 0x13c040caca98, 0xaa83ba12bfa94d551ea9a, 0x15814040caca9a, 0x2e2c9400390ca9f, 0x9821b61c0cacaa1,
0x861a025bcacaa1, 0x10c34040caca99, 0xfc966749f72a9743a11caa2, 0x41a864255f90be283aa7, 0x96563bc82aa8, 0x360c3d656d602accacaa9, 0x103c040caca0e, 0x4040caca17,
0x6c29f53405caa2, 0x200001ee54fa952d0c4acaa5, 0xb840aea805ecaa9, 0x5cb2f5090c0cacaaa, 0x5b2b20f62e83aab, 0x157b9d0e8414a8261fceaac, 0x216ad200aad, 0x1908901916e0001aaaaccaae,
0x40002aacaaf, 0x45b98219a13506caecab0, 0x92b24edac9322aaaaaacab1, 0x854555971877e7e562aaaaaacab2, 0x42ae3d99718567e7e54e2aaaaaacab3, 0x157b9d0ea87f50c0cacab4, 0x5d542504ea83a1957ab5, 0x36af73b32e335fb9f862caaaacab6,
0x100596a97802aeaacab7, 0x3250015a2aa400754ab8, 0x10254380822aaaaaacab9, 0xaba84750550c0cacaa2, 0x255285ef469a2fcaac, 0x33aa50bbae9630c0cacaac, 0x4aa50bdd8f07cab4, 0x55dd4a1d50550c0cacaac,
0x200001ee54cba9ad0c4acab6, 0xab94750550c0cacaa2, 0x1715a2aa4003550caac, 0x10000004dd74a1d502c0cacaac, 0x14aa800951eab7, 0x1000000ddeca1d50550c0cacaac, 0x1000000ddecad50550c0cacaba, 0xb94750550c0cacaa5,
0x1041084aab24ec9ac8f264acaeaaa, 0x45bcaabd96431cc9ac8f264acaeaba, 0x1557b9d94b643140cacabb, 0x55c64ab4b140cacabb, 0x8159553541e402abc, 0x2aee155b218a3dcacabd, 0xdabbb9251cdace8a2cacacabe, 0x41406555dd4b3e51cc9ace8664aaaaeabf,
0xbcb5ae00d4cac0, 0x101015054a0320aac4eac1, 0x2495a990152532b7e61b035906aceac2, 0xab9475305140cacabd, 0xb9475051c0cacabe, 0x17550942f7a2541d0ecbccabf, 0x2af62eae8d0c0cacabf, 0x5d5425085a4a83a1957ac2,
0x40000000001c0ecd6f67a06c5ac3, 0x21a174c1f509a13506cacacac4, 0x6ece92566f6dc1b5caaaacac5, 0xb8aa9315e4940390cac6, 0xdabe86e30acfcf862aaaaaacab3, 0x5d54a6f332e30efcf862aaaaaacac4, 0x55ec5d50550c0cacab3, 0x55ec5d5090c0cacac4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x80003feca1adec12d82ac5, 0x2af62ea98123dcacabd, 0x6d5ecd5ee55dcae8a2cacacaba, 0x3e7eb3ba14edac8d6462acaaacab1, 0x55ec5d5051c0cacab1, 0x55ec5d502c0cacab1, 0xabd81502c0cacaba, 0x5ec5d50550c0cacaac,
0x1494172482ab3, 0x5ec5d502c0cacabb, 0xbd81502c0cacaa9, 0x57547b09aa5abd, 0x2ea1494a0070cabe, 0x20027fa9bee001caecac1, 0x10b9ff86f4a49822accaca22, 0x2f6e72ed3bd2aed4cf62accaca21,
0x230563283ca6b, 0x1b99770cd8bb50c0caca21, 0x10d926d21ac7, 0x2e755146002b2ac8, 0x1007c800a8155513a254c0ceac9, 0x6dd5c5a8fb3040cacaca, 0x5d5c5a8fb3040cacaca, 0x11a002a1055544ef9e64caaeacb,
0xbab8b5093040cacaa2, 0x23163241caca, 0xab8b5090c0caca21, 0xab8b502c0cacab6, 0x6dc5a8498324cacaa2, 0x6dc5a848724cacaa2, 0x9cb36301553040cacab6, 0xdb8b5090c0caca22,
0xb8b5090c0cacaa2, 0xb8b502c0cacaa5, 0x11475907aa9, 0x4a06fb85afa1c95d970fc5d50acc, 0x20108028b213684eaeacd, 0x206fb9aa7aa7babf8f65fcc170cbacaaeace, 0x100004802babbdb4daeb70facaaeacf, 0x26eaf76b0e83b0c0cacace,
0x4dd5ec50e83b0c0cacace, 0x4dd5ec50e8d0c0cacacf, 0x4edec50e8d0c0cacacf, 0x54fcf18c17504557ad0, 0x55422dbe83750491acad1, 0x555422dbe8375041cacad2, 0x40000000000d522dbe8252d61cad3, 0x4aaa0dbe8d093cad4,
0x75ec50e8d0c0caca50, 0x4326a64072ecad2, 0x40000002aacad3, 0x940df7354f41ab947b2e045d50ad4, 0x1375353d5c215d43b2daacacad5, 0x104010cce96a73426040caecad6, 0x4100d5951b9c8ce4aff5040aaacacad7, 0x6546e6b37328d6befb5aaab9acad7,
0x2100596c840754ad8, 0x472d6beaa4752807952ad9, 0x4dd5ec508f750c0cacad5, 0x55a1b2eeadd0f0402aaacacad6, 0x46002c9403952ad7, 0x5403ba9a3d08edeff3ef33a15aaaaaacad6, 0x25037dcd53d086aef9d970d6c59550ad4, 0x1001d5296a5003ad9,
0x4dd5ec508fb0c0cacace, 0x46e4b8ce56d685ad4, 0x2aaaf62dbd97c76d2eedecad5, 0xaaabd986bb67d1db5421ecad6, 0x2a514c70d6c3a15dd70cada, 0x5555ec5b7b0c761feedecad5, 0x1293692fad6, 0x2a00612d41ada,
0x14806526d21adb, 0x150807e35421adc, 0x655ec508fb0c0cacace, 0x5de19675d7ad5, 0x3675baa895597add, 0x8000000000000002dd5eecbb38321feedecade, 0x40000000000c04367d2aa8675d7adf, 0x655ec5b7b0cb21feedecade,
0x655ec50bcb0c0cacae0, 0x4200aa484d406ae1, 0x2001744acae2, 0x2b2a96abbd426b205952ae3, 0x2307841b540fd2ae4, 0x654fe5aaef63524fa2accacae4, 0xcabd8a1090c0cacac4, 0xdbdd8ae91ec3b6decace,
0x776477283a5ade, 0x4000012eef76bb7b0b61feedecace, 0x5ddec5b7b0da1feedecace, 0x1000001e37552edbd8661b0d630cadf, 0xc94ef628d5423b5cacacae0, 0xebd8a1090c0cacace, 0x5e422dbe83b0c71acad1, 0x5e42507ba83a1957adf,
0x2f62847d863dcacad1, 0x2f2671ba9cbf800aeaacae0, 0x157bb5874e95b0c0caca66, 0x2f269f95397f3f64aa3aeaacae0, 0x157bb5874edb0c0caca66, 0x15508061d2d5421a73, 0x2af76b0e83b0c0caca66, 0x99c16b84fb1ea006bbaf55eaeae4,
0x1b573a42a51f74a2acaaacab1, 0xa879e548eb3802cae4, 0x55ec50e83b0c0caca66, 0x5ec50e83b0c0caca50, 0x128194f995296e400ab1, 0x210053715ec0aa34abf, 0x81dabd8a72f618dd43f591aecae5, 0x321280648c21ae6,
0x81dabd8b6f618ec379593ecae5, 0xfbdaab55c214db5cacacae7, 0x5ec508fb0c0cacad1, 0x5255be852d61cae5, 0x6425054a496b3ecae6, 0xbd8a1090c0cacad1, 0xb9e1090c0cacae5, 0x17508634940291cae6,
0x4007c1be813d77d5fe2eacca89, 0x200202a6ea10f5d33bea6fedd9eca89, 0x2000002000003590e594b282acc, 0x4edec28fb0c0caca89, 0x148633403acae7, 0x92bbbabaa3f550491acae8, 0x32a1002165421ae9, 0x40000000002dab3c2f087c3aea,
0x5a02b7eca57d52a47801aeb, 0x80080a9ba9aa853ae653fbd83e7d50aeb, 0x656df76c6d51cb8ae37cacaec, 0xcabd853830c0cacae8, 0x152577757541550491acaeb, 0xae83e87d6ae801aec, 0x322741f408d2aba01eceaed, 0xcabd85090c0cacaba,
0x10000067d2a2ab5a0982ae6, 0xbd85090c0cacae8, 0x438c7d87e91acaed, 0x55c3548f750c0caca21, 0x400600267eaa84ceb273ae7bd4ab5ec25a7c, 0x5d5c78f750c0caca21, 0x5d5c78fb0c0caca21, 0x250000000000fe908daba5b07c3a7c,
0xbab8f090c0caca3b, 0x23ebbcb0f0ca7c, 0x200000203ca0020268094b282aba, 0x3a02a14267ed8459d92c0b52325, 0x42e6d9d7090c0cac325, 0xdb8f090c0cac325, 0xac852d61cab6, 0xb8f090c0cacac8,
0x200202eeae25cd58ab3ecad9, 0x1000000000030b7390ca0d82aee, 0x210aa7fe893ecaef, 0x1909ee6974b6b3ecaf0, 0x20020217b3dcd58ab3ecad9, 0xb8f02c0cacad9, 0xabd8ba7e0a55aa1d9f2af1, 0x4dd490a54f09d421ecaf2,
0x2eae36d41d9ad421ecaf3, 0x55ec5683b0c0caca66, 0x13570a77de411bab543a5af4, 0x6dec5683b0c0cacacf, 0x5ec5683b0c0caca50, 0x800007bc8e35a0982af4, 0x173f4fc168261fceaf1, 0x800000000000000000000f92a77fc11fe74caf5,
0x192a76d5e412c87e5acaf5, 0x655c3d68d0c0caca66, 0x655cf68d0c0cacaf5, 0x4000000000000000000007b53bef208ffdb4caf6, 0x173a76d5e41687fa1caf6, 0x4ed450ff505642a53af7, 0x2315a2aa40035552af8, 0x4edcf68d0c0caca66,
0x75cf68d0c0cacacf, 0x5cf68d0c0caca50, 0x1b06b603af1, 0x10c80037b52af5, 0x219042a6e5baa81d3ecaf6, 0x32a196a94dcb7550c0cacaf8, 0x32a190acfe8f0c0cacaf8, 0x92a7b0f60982af9,
0x2190ae854dc0aa821d3ecaf6, 0x200000000400004acafa, 0x82e8642b2a537695543fd3ecaf6, 0x9db9e090c0caca66, 0x1000000001e0bafa1a9665421d6b82af6, 0x82ebd9876ba18ec3fd9f2af6, 0x400000000782bc3fb0a85a182afb, 0xeb9e090c0cacaf6,
0xb9e090c0cacafc, 0x4ec949da83b0c0ecafd, 0xe85293ff19552dd9f2afe, 0x800000000000000000000f33856576a99697c6caff, 0x26ebb949baac8652a5ffd3ecaff, 0xfc80951eb00, 0xbcfca8d539322aaaaaacb01, 0x4dd5c5e8cb50c0cacb02,
0x4edc5e8cb50c0cacafe, 0x4ec2949da84950c0cacb03, 0x26eae2f46a97c0cacaff, 0x4dd5c5e8d50c0cacaff, 0x36f22f822a9c2d19cacb02, 0x4edc5e8d50c0cacafe, 0x9db8bd010c0cacafd, 0x17bd342be5ab4ba11caff,
0x5641f9d87750c0cacaff, 0x6421f9d8a55501cacb02, 0x65c2be89550c0cac3b2, 0x75c5e8d50c0cac3b2, 0x20fcec6184aa4fceb02, 0xeb8bd010c0cac3b2, 0x9ab84990a805cacb02, 0x13bd685542a7d87e1ecb03,
0xa470c8b550291acb04, 0x2a50dc054a1b05, 0x3a7219d92ca3b5aaacacb06, 0x77556708ba5b07, 0x23414084f2d7329aa00eaeb08, 0x4c2e62864a0baa8763cacb06, 0x523baa82aa92aab211cb09, 0x473ff219d69ca3b5aaacacb0a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x130b98a190b6a5fb5accaca70, 0x1000001000000deffdbaad8184c363cacb0b, 0xbecfedf9cedbed423b5aaacaca5b, 0x4edc584a8763caca5b, 0x9db8b0950c0caca70, 0x9db8b0d0c0caca22, 0x4dd7409cbf800cacafe, 0x8e5b219257d764761acacb02,
0xeb8b0d0c0cac3b2, 0xb8b0d0c0cacafe, 0x26140342cb03, 0x27649d7c6983e91acb04, 0x2000002c555d35a25c954b06, 0x42a2c84c5006b09, 0x1775d95d3977f912d7b5ecacb0b, 0x4edec01d8763caca89,
0x40000000000172b0d8b250ed21b0c, 0x20022ca840003952b0d, 0x19d52a8e92ea9406aaaaaac326, 0x2f6368542a0abc201aaaaaacb0e, 0x800000000000000000000000000240759a50011e4acaeb0f, 0x3aa549bd954baa5b5d2d82aaaaaacb10, 0x2f669bdabda9755ea0962aaaaaacb10, 0x4000003e742840e982b11,
0x4dd5eec018763cacaea, 0x200000000000386a7fbc983f2a53b12, 0x2000004800000f1ec5fff282b13, 0x800000000000e1a9f2fe182b13, 0x800000000000e1fcd8d2a182b14, 0x4ec290ff528b211cb15, 0x41ac83b7660dfe3f3ceacb16, 0x10f25d3bbd57ae9a3f3aacaacb17,
0x2056543bb260df043b18, 0x4dd5ec068763cacb17, 0x11215b752eaa8419022aaaaaac326, 0x13577bb504cf866aaaac326, 0x4edeec018763cac326, 0x80003567d24ab5a0982a74, 0x10140000f67953b255a3c954aea, 0x9ab8776f546bc8763cacb0e,
0xd8eea13543b0e, 0x4edec068763cac326, 0x9dbd80d0c0caca74, 0x4dd5c06d8763caca21, 0x4edc06d8763caca89, 0x40000153ae3728ad04ed21af2, 0x80000000000f956846a7964de6f2aaa53af3, 0x1956acaebfaab5fd543b96dacb10,
0x9bab564ebe09643b556dacaf3, 0x56552ab37a185fe3f3ceacb10, 0x12743c1703b19, 0xbcfca8d59322aaaaaacb01, 0x4dd5c04f98363cacb10, 0x9bab80398363cacb12, 0x1000001d4dd53233c3ee52982b1a, 0x2ea494c0090cb1b,
0x4dd5c04f8763cacb01, 0x1001015954aacc98a59a3caecb1c, 0x803e400540aa895db3644eb1d, 0x9bab8038763caca21, 0x566f541ff790ec21caf3, 0x9db8038763cacaf2, 0x134ebcabac4c8679cacaf3, 0x86be0fff9561cb01,
0x86be0fbc86e52fcb01, 0x13b70070c0cac325, 0xacb9aeff2d68763eca74, 0x400000000000000002d7c9297d61caf3, 0x1000000000000002fe6cb50d653839, 0x11be4ea1583a, 0x56421ea8586e49cacb10, 0x1d70070c0cac3b2,
0x170070c0caca74, 0x1000001e7425f7d719867fa5afe, 0x276b74c87198a2ecaca43, 0xa402ceab85ce4fad69ace84ecacb12, 0x52aa0354a4a8003b1c, 0x276e39740bf63cacb1d, 0x276e2f40bf63cacb1d, 0x4edc5e80763cacb1d,
0x9db8bd00c0cacafd, 0x4edc27281f63cacb1e, 0xa640d2aaea6410207ceb1f, 0x4edc581f63cacb0a, 0x9db8b03c0caca22, 0x10841fa53afd, 0x1007e283213ae872ee955bf3abdacb1d, 0x85eca7283a5b1e,
0x420e12ad5c2ed37095553a5b1f, 0x44dbddaec2b93e2ecacb1f, 0x20234f0812b20, 0x4edec50162ecacae3, 0x4edcf0162ecacb1f, 0x9db9e02c0cacb1f, 0xbfaa81772811acb21, 0x86e8b612fcb22,
0x1b580e9283b23, 0x276e68f728aea2dacb24, 0x1000000000003b4ead1ee947fa5b25, 0x15ddd99bd53dc67ae370feceb25, 0x7776655f546e8c763cacb25, 0x2000000000073b5bcdea848b63cacb26, 0x1000000000001c33d8d25182b27, 0xa402554edba12a148dc1acb28,
0x6edc770159022accaca34, 0x9db8090363caca10, 0x2990015092a0a134c4ea34, 0x9db801363caca19, 0x13b700240cacacb, 0x23551ec1801b12, 0x82acb9fe795dc95d51ecb24, 0xeb9e02c0cacb24,
0x1990ab507b26, 0xeb801363cacb29, 0x1d700240cacb2a, 0x1700240cacb2b, 0x557e5e4a5a955a00b2c, 0x1539596b96a553b42d1acb2d, 0x2fb23caaea7ddec3b6dcacb2e, 0x17527dca7000c2d8,
0x80f6804a932a6e570c804cb2f, 0x119eb2ba3c1b6dcacb2e, 0x6c32ac34a98dba5b2f, 0x176b8ba34bbad3cb30, 0x467842c1b6dcacb31, 0xafab9be840aaa5774cfaceb32, 0x5ee7ca861004b33, 0x467ae858363cacb32,
0x8cf0858363cacb31, 0x875c0d2e83b33, 0x4c2bbdcafd41b34, 0x219f91840d406b35, 0x8cf058363cacb36, 0x233d77468763cacb2d, 0x467ae848763cacb32, 0x467aa468763cacacf,
0x8cf5028763cacacf, 0x8cf048763cacb2d, 0xac759121cb32, 0x8cf01763cacb37, 0x803e4005567590503a64cceb38, 0x8d46481763cac94e, 0x80aae9cfadb94f506eecb39, 0x8c7858363cacb31,
0x11a8028363cacb08, 0x1000000000001c351d8d2a182b3a, 0x118048363cacb08, 0x8c7848763caca7c, 0x118038763cacb02, 0x11801363cacb08, 0x1570caba6b4c7f2fa11cb31, 0x119ea053040cacb3b,
0x1570caba6b543f2fa11cb3c, 0x841fa53b3d, 0x119ea050c0cacacf, 0x4c0042cb3c, 0x119e02c0cacb24, 0x6e4a905975a15b3e, 0x2300240cac9ee, 0x65554f482f2aaa5b3e,
0x4f500f63cacb3f, 0x853ba48dc27b40, 0x190000bbddc826dd1b9cfc7ea30aaca82, 0x8432672946f32a5ab8, 0x104deb250541b41, 0x124a007546a9ba5742b75932abbb947eab52b42, 0x8009059e6bf49cfc62eaaaca82, 0x200000203ca002020694b282ab8,
0x200f5009374aea84cae10a98ebefa5cae4, 0xab468012a9d285dc2135482eaaacacd, 0x13da34c7f63caca82, 0x400001b86a317252f82acd, 0x10000374bea316d2e982ae4, 0x64000ef77209b8c2373983ea30aacb42, 0x40ca79b8a152946f32a72b43, 0x153cd23cc7e2eaaacb42,
0x4004067432aa13486e731ffedeaccb44, 0xccdf9a777c6f2aaa5b3e, 0x27824c7f63cacb3e, 0xfdc82912103aa0001eaccb42, 0x4f0498363cacb36, 0x4054dfff542648d4f7f46f2a3acb44, 0x400907d55f04dc318fdf6aa3acb45, 0x80120faabe09b86305f6aa3acb45,
0x81956a137f38575abef2aaa72b43, 0x4040d01975f5d6a817df49541b46, 0x8012a027aabe09bf9c23fd5fb5d3ecb46, 0x2a7824bf63cacb45, 0x149fca4295ac3e2eaaaca16, 0x4dfff542648d4f7f47ea32acb44, 0xecfbacdc318fdf6aa3acade, 0x27824bf63caca16,
0x13c24c84cf08001ac5, 0x1013724a62cf0812ade, 0x4f01763caca16, 0x801363cacb3e, 0x2eebe14894a97d611cb43, 0x2000003b20c48ffd0afcb43, 0x100240caca3a, 0x74de477361e63ffd3ecb43,
0x5c1518427827fa5b44, 0xba40952cfb45, 0x17192950fb46, 0x2f607d5f61590bcadd, 0x32b33259b717eafb5d3bbcadd, 0x8000000000182bb9c8c3e1ad82b47, 0x1000000000032b3321595d685aafb5d3ecb48, 0x156a8020982b49,
0x4ecfc635028763cacb43, 0x9daacf9c26a55aad3ecb4a, 0x4ec3ea350298363cacb4b, 0x276ab3e75db0dad7b5d3ecb4c, 0x4ec3ea35028763caca99, 0x13b08a6aedfa98c93ecb4d, 0x2b2e002a083b4e, 0x4ec3e750298363cacb4a,
0x2767fe75028763cacaec, 0x4ec3e75028763caca99, 0x829dcc8aba6ac5fd3ecaec, 0xe870841fa5b43, 0xe84a0d30c3a5b48, 0x4ec3e7500f63caca99, 0x4d7e7500f63caca99, 0x13b99095448d3b5d9f2aec]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0xd8b35b3543b1d, 0x9ac5500f63caca99, 0x2571ec1bc7ffa5b4a, 0x92a17a5982b4b, 0x9d9835028763cacb4f, 0xeaab8eba6b54295d3ecb50, 0x1075286aa5004b51, 0x9daab8eb7e0b55baa5acb52,
0x9d855028763cacb4f, 0x200000000006571edcd2e96d61cb52, 0x9d85500f63cacb1f, 0x6dfcc057283a5b4f, 0x9fa941fea7fad5d7b53, 0x4fd4ad90f96a7fa1559d3cb54, 0x139b71d44bc7f6ab21cb54, 0x1b757f48d71ce82b21cb55,
0x98f500f63cacb37, 0x2a190a420801b54, 0x54321d548b76b77f63cacb55, 0x6cfc55038363cacb55, 0x2a5292a736dd57ca77, 0x6c22ae858363cacb56, 0xd8455038363cacb57, 0x552dd02a9685b58,
0xd855038363caca9d, 0x1b90b740a56ce7f2a5b59, 0x5d422ae82a8763cacad2, 0x6cfc5500a8763cacb55, 0xcb87c05f485b5a, 0xd845500a8763cacb5b, 0xd8455008f63cacb5c, 0x15b37915449dd5a76bb21b5d,
0x2000001c320bec2775782b5e, 0x55665aba69dd5eb3ecb5f, 0x92000003e192ecf8635756982b60, 0xadcc8aa24eeafb5d3ecb5d, 0x4206a3d490801b5f, 0x6c22ae8c1363cacb60, 0x2d0715ed92801b61, 0x6c22ac81f63cacb62,
0x6c22ae81763cacb56, 0xd845500f63cacb57, 0x2eb212ce8148a7f2a5b5d, 0x552d5902770ed21b60, 0x6c2aca81763cacb63, 0x15b92a55df452aaaaec21cb64, 0x80000000000adcb8eaee6a65f6ba1cb64, 0x36157741f63cacb65,
0x565d6ba7184ee0982b66, 0x92ab9787b67, 0x1000000000057597b2cabbd8c27704cea5b68, 0x6c2ae81763cacb56, 0x81abac9ab26782fb5d3ecb60, 0xd855008f63cacb68, 0x1d355d7c3baa42ba1cb69, 0x7edaf768543b6a,
0x1d71d5d4f3baa42ba1cb69, 0x154940b6183b6b, 0xd85500f63caca9d, 0x802eb32528214a86f5acb60, 0x2fa2a945b9a5b2cb6c, 0x562aca81763cacb6d, 0x17599294ad48ef5acb6e, 0x562ac81f63cacb6f,
0x10359b9155dcd1eb3ecb70, 0x2eb32595280832a5b2cb6c, 0xac5500f63cacb6c, 0x4000004000000436b325496fb2be2ecacb70, 0x8000000001a000000000002bd929554a07c4acb71, 0xac847595057040cacb72, 0x47aca828f63cacb72, 0x19087b26421b73,
0x47aca81763cacb74, 0x3af76a19d3071c0cacb70, 0x47ac81f63cacb70, 0x3aeaf6a19b705505a1cb75, 0x940d7efd2aefa5d3ba925576b76, 0x10359b71d5dcd1f613ecb75, 0x277b2ca468b33aa3b76, 0x2003ac8757f5b2f4aae2ecacb77,
0x40075730eaebe174aae2ecacb77, 0x8f500f63cacb69, 0x64259d02e3504cea5b75, 0x6432d590e350c0cacb77, 0x422aca82a8763cacaac, 0x6f664009baa943a5b77, 0x25acb67d2000b78, 0x422aca828f63cacb79,
0x422aca81763cacb7a, 0x2a1574ecbb0aaa5cb7b, 0x42aca82a8763cacaa2, 0x42aca828f63cacb75, 0x42aca81763cacaa5, 0x361c721801b63, 0x10e8032e83b7a, 0x2aa7a5843fa9aba1cb7c,
0xaa9db8faa6a543b5d3ecb7d, 0xe8b146cb7e, 0x5ed42d12950cea53b7f, 0xabd9ab2a6a47b5d3ecb80, 0x22aca828f63cacb6d, 0xaca82a8763cacb81, 0xaca828f63cacb80, 0x2af722ae9a121d3cb82,
0x1b706ba0421f5edecb83, 0xabd9ab2a6ae85f613ecb82, 0xe85d01eecb84, 0x5eec7d0ec0aa5b85, 0xaca81763cacb74, 0x22ac848f63cacb6d, 0x2ab7a7971aa97d56d6562caaaacb6f, 0x2ab7a7971aa97d56f562caaaacb6f,
0x42ac848f63cacb68, 0xac848f63cacb34, 0xac81f63cacb70, 0x2e935654d5d7b82, 0x65422ae82a8763cacb47, 0x7422ae82a8763caca99, 0x7422ae828f63cacb83, 0x325140c2006aaaaaacb85,
0x742ae828f63cacb4a, 0x5422ae82a8763cacad2, 0x422ae82a8763cacaac, 0x422ae828f63cacad2, 0x840154190801ad2, 0xff84ea6aeee151e9a2eaaacad8, 0x2157744a8763cacb50, 0x42ae82a8763cacaa2,
0xb5473f82b4a, 0x2000000af72b2dd04550ed21b5b, 0xae828f63cacb5b, 0x1500a8763cacb5c, 0x1003556f4f2e3552f8e5562acaaacaae, 0x15008f63cacaae, 0x21355dd6354a954b2a5b6f, 0x21575dc21f63cacad8,
0x42ae848763cacaa2, 0x855028763cacaa5, 0x52baee7e1f63cacb50, 0xae848763cacaa2, 0x15028763cacb50, 0x108132bbc2ccb56, 0x1500f63cacb65, 0x3726e814a827f2a5b6f,
0x800000500000d72accd846e348e6eacb71, 0x40108430a403ceb74, 0x800000000000ba4ced093e9b7ccacb75, 0x2eb32528214a86f5acb60, 0x8f02a8763cacb71, 0x6452ad846d04cea5b75, 0x1f914aa39b96a955d61cb79, 0x6ca4a80c550002b80,
0x259507664006bf6000b83, 0x5aa24206a50aa8cd7ed6c265d0550cb83, 0x10292aa324a03aaaaacb85, 0x1bb7b59abca465240aaacb83, 0xccaa80019972b86, 0x3206674d28061000b87, 0x19032aba02018402aaceb87, 0x16fb84760385aad00150cb88,
0x15bb7b5519ab6c65240aaacb85, 0x203096c21006b87, 0x234014c321801b88, 0x376f6b3570465240aaacb83, 0x3aa15557865f1c8f54b89, 0x5d422e868763cacb83, 0x6c22e868763cacb62, 0x25d4c96d2000b83,
0x4ef7215081d9f925630cb89, 0x1f0bdf43b290055527b8a, 0x6c2e868763cacb89, 0x11a00a4a840b52b8a, 0x499706fa135ffdf2482b8b, 0x1f393e0df432a99f287e5c37daaceb80, 0x21a02a6ea7f2e739f287e5c37daaceac4, 0x10d017b37914e419dc137adaceac4,
0xd85048763cacac4, 0x80bb3b9950c984b3b87655acadd, 0xa8500555b2aad08fdfeb552b44, 0xac5048763caca81, 0xb43048763cacadd, 0x7495a93692fb44, 0x8f048763cacb6c, 0x1b916740a47fd3ecb80,
0x400000000000000006b2515b23d6a3b8b, 0x77d5d677a62bdef1aaacaa0, 0x8f3b0b140cacaa0, 0x546812ba73ed0a94bf2a04abb, 0x8f01763cacaa0, 0x3212cbb9337ea083b62, 0x2a16ce84a8763cacab0, 0xccaab527fac82db52ab2,
0x5422e84a8763cacab2, 0x52dd7f50ceab0ac2, 0x400407564a19d549dca9543fd3accb80, 0x400407565c7d54eca9543fd3accb80, 0xac8a555dca55557eb21cb85, 0x202a8d69ba9c1e01cacacb8b, 0x2063824dd54639f0c062cacacb8b, 0x542e84a8763cacb80,
0x42e84a8763cacb85, 0x14ceb5522b41c0010eb8c, 0x27acb67ca002b8d, 0x11eda0b755992cc9a95726b2799bb7eaacaaa, 0x17559914d43fd98b6a5acaaa, 0x5a9fb2c824ed4639972aedeb23b7aacacab0, 0x542e848f63cacaaa, 0x42e848f63cacaaa,
0xaacc8baa69dc3b5d3ecb68, 0x2002eaa372daa54122caaaacad9, 0x5cf2d548001b85, 0x2a96e868763cacb79, 0x809b92b3262c2c9812b8d, 0xc8b3aa6dafa9b561cb75, 0x1917dd5636aa954cea5b8e, 0x542e868763cacb68,
0x5cc5e839363ecb89, 0x148a103516c1cb8e, 0x296e81f63cacad9, 0x42e81f63caca14, 0xaa9d9baa92a543b5d3ecab0, 0x1531a83aa9d9548763ecac6, 0x2ea6314ec99b19836a1ecb7c, 0xd9943048763cacb89]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x4a2e84a8763cacab0, 0x44e84a8763cacac6, 0x2f7229d8393613ecb34, 0x1b08e495a09812b6d, 0xdbbbacec28ddaad3ecb7c, 0x17bd04ec7f1ba94a11aecb7d, 0x44e8548763cacb7c, 0x1595375d55995b48035b9550b7d,
0x3212dc32a3c70801b8f, 0x1548ad96b5c1006b90, 0x44e868763cacac6, 0x1535b914267d94a8763ecb7c, 0xdea9ac29d94a86eab2a5b7d, 0x22e868763caca81, 0xe868763cacab9, 0x2a772298b58b6a5acb60,
0x754c2398d398a6acac20b, 0x64ed495860b3aa3aba, 0x14c829255376eec98b0b262eceb77, 0x32bbaaa1575dd500154b7c, 0x44e81f63cac20b, 0x22e81f63caca81, 0x4687b57ad2801a8b, 0x850f686ad2801b56,
0xe81f63caca81, 0x190807b26421b60, 0x158e495a09812b70, 0x212bafab350e770c0ecb77, 0x1013b59bb0cbabee95aa5bf0cbaecb7c, 0x1013b59bb0cbaba4a772fdaeacbaecb7c, 0x809dacdd865cfb3a0955cd52b7d, 0x809dacdd864d5460d8d542aee9f52b7d,
0x212d6809dacdb955d54a000b89, 0xa8c3048763cacadd, 0x4ed4b2b5506155cea5b7c, 0xa85048763cacaa5, 0xa8501763cacaf0, 0x8501763cacb68, 0xdf92495521812b7d, 0x2a498d494b5aa5b89,
0x89048763cacb77, 0x1048763cacb50, 0x101763cacb52, 0x4004054dd666c6fad3a53a64acaeb8f, 0x4dd42167a8763cacb16, 0x6c360668f63cacb8f, 0x9ba8404a8763caca8c, 0x10a012aa6eb639548529462accaca22,
0x4dd6c628494763caca22, 0x1937593186d3a9af8e31ccaacb8f, 0x46aeb4bed004b91, 0x4dd4167a8763cacb16, 0x9ba804a8763caca21, 0x9d804a8763caca22, 0x9d8068763caca8c, 0x200000200000000000000380843255dab6c198c21af2,
0x154afc0801b0b, 0xc9671e01caaaacb0c, 0x36b7e5068f63cacaa7, 0xd804a8763cacaf2, 0x32a59cf5a932a5b16, 0xd8068763cacac4, 0x524c8402554801b8f, 0x2b361c5f8f63cacaaa,
0x56a3575ad73e8403952b92, 0xe804a8763cacaaa, 0xe8068763cacb92, 0x2000000000000000000000000000d1a0a6aea804aa91e2aaaaaeb0f, 0x800000000000000000000000000341682a9baa6d990caa91e2aaaaaeb0f, 0x100152c6608000cacacb93, 0x9a34acfc9521ad761aaaac946, 0x804a8763cac946,
0x8068763cac947, 0x26eb258f7198af25aca34, 0x1d060a125d6421a74, 0x9d8081f63caca43, 0x9d801f63caca43, 0xe801f63caca74, 0x564257048676bb21a98, 0x801f63caca98,
0xac871e594d4acc, 0x10015d3df55d05b0662aaaaaeb0a, 0x26fff20b0b63aaacb0f, 0x9b806a8763caca21, 0x4009537ff02fcaaf63caca45, 0x9bb4028763caca45, 0x1370008763caca45, 0xbacc9752a1d48f67aca7e,
0x102ce0005eaeac9, 0x13001a8763caca7e, 0x130038763caca8c, 0x13001363caca8c, 0xc806a8763caca96, 0x10eff582aea, 0x19000763cacb0f, 0x12a9460a72a4321b22,
0x1001763caca74, 0xb806a8763caca21, 0x1956f849ca55d6bcb22, 0x10015d3b3f50b8f38e62aaaaaeb0a, 0x5fc069363cacb0a, 0x170008763caca21, 0x17000763caca21, 0x1001363caca45,
0x363caca4c, 0x13700d1c0cacac4, 0xcaa42a00abc0cacaeb, 0x8eb5719292852a1af8, 0x7526b1bf3651beaebecaf8, 0x26e000c0cacaeb, 0xaf8a0d5052a15b04, 0x57c5068eb0afcb04,
0x12bc012e83b0c, 0x26a2c69dc397d3ecb22, 0x11bc01ea15b25, 0x5c5b45b96c0cacb28, 0x131e02c0cacb22, 0x2600240cacb04, 0xbaccc8746aa854bf2fa1cb2b, 0x2afa04a4797d0becb2b,
0x1928e4000b38, 0x2afa048f97d0becb2b, 0x200240cacb2b, 0xcf80f50c0cacb48, 0x1000000001e0aaab2aa28cbbf50e42cb68, 0x19500950c0cacaff, 0xd8c519762da1b10, 0x1900d50c0cacaff,
0x15508186772c2cb68, 0x5543e3053b8724ecb6c, 0x10555d301daaf97d0becb6e, 0x320010c0cacb68, 0xce980fa52cdbeaebecaf8, 0x149e501d23b6c, 0x32000c0cacaf8, 0x1f30016a15b68,
0xa98b579b04164b6e, 0x157184ad05a5f97d0ebcb31, 0x153f35a0a54397d0becb31, 0x2a7e120a54397d0becb31, 0x15302860efa1cb6e, 0xa94a51a770dcb2b8b, 0x2a7e04b4397d0becb31, 0x2002c0caca74,
0x130adce5fa8d995af8, 0x2eba35b41bf506c611caf8, 0x5d7461c1bf506c611caf8, 0x400000000005d74094a872fa11caf8, 0x40042cb28, 0x800000b9f5e25a0982b31, 0x4000004000005d74096872fa11caf8, 0x4000004000005d74091f2fa11caf8,
0x40cacaf8, 0x400000001c0546a800081b31, 0x5c0000040000008c7802b6e, 0xaaae4000004b92, 0x1528c5000002b93, 0x1040fa0840146801b94, 0x104030cc8400194801b95, 0x15164027580003b96,
0xeda7dec080001b97, 0x3200ea500003151, 0x41e9d93f2e00007b98, 0x479d93f2e00007b98, 0x92e12d6800001b99, 0x14abc480004b9a, 0x113e9500007b9b, 0x77c0056a80003b9c,
0x14c945698000004b9d, 0x987eb2800007b9e, 0x1140075900007b9f, 0x6406c80002ba0, 0x41140016025ba1, 0x64368a180002ba2, 0x2027400580dba3, 0x816d27400004ba4,
0x4b24800002ba5, 0x102da4800002ba6, 0x5a48000029d6, 0x1040000145dba7, 0x80000000000000000000038080000282ba8, 0x4040c2400478290a, 0x17514d417280000790b, 0x22b8d356d9494800e282938,
0x450376d95454800582938, 0x212d74080001939, 0x176d9432a040500793a, 0x2376d9435580007ba9, 0x2b20171caa7b35800582baa, 0x2d50bd50e754080001bab, 0x450376d9546800582938, 0x80000381900,
0x40776d954680007902, 0x216371a85aab4aba80001903, 0xb75cd4172800007903, 0x2b251a6ad57292700000903, 0x56402ed572a8b00000903, 0x8a06edb2a800005903, 0x1b6855935ff0f8015600090b, 0x80eedb2a800005902,
0x11a492a93a012b7801903, 0xbb8c04d472bb800001903, 0x149295550e400000090b, 0x5dc06edb2a9800004903, 0x5c12edb2a9800004903, 0x744a8000004932, 0xcaca9addcabaaaae35157400007933, 0x800000000eeb2a6a777285555c6a2a8b01aec9645b80d934,
0x412e3bb2a9800004314, 0xea82c7b0000075b, 0x412edb2a9800004314, 0xa554152aaeaea9fe1239d002831, 0x22faf9557574181c6004831, 0x2e59b2a9800004903, 0x11ec7d50000005933, 0x1b487f5f90ab4024005934,
0x2edb2a9800004903, 0x101d4e4a8280001934, 0x42e77b2a800005938, 0x2edb2a8016000831, 0x2e59b28001007938, 0x2edb2a800005831, 0x1156433c80003902, 0x17f528574280007903]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x852d5142f68000493a, 0x148469740352805ba5, 0x21fd541595b2bd424b000ba9, 0x42faa9f8575e50000093a, 0x9217d45595d3b594a80001ba9, 0x8c350a5aa0574080003baa, 0x134b6c290000003bac, 0x1242faa82b2ba3d80003ba9,
0x128e4ffa8baa07434005baa, 0x42b9efeaa108411d80003bad, 0x17f5508574680003ba9, 0x25d1a90800f52805baa, 0x103617d54fcba08c0f52805bad, 0xeab42a4cbfaad9d74024005bae, 0xb8c155265fd541595fb5381c005baf, 0x9acd8a2ce043a700000bb0,
0x10b42a4cbfaad9d74024005bae, 0x17182aa4cbfaa82b2a95381c005baf, 0x20402056900000bb1, 0x2edb2800007903, 0xaa8000004938, 0x64000007dba9, 0x80ca7cc7a000a946748595d, 0x3b3aa05bea800001960,
0x12955d45fabad98e4009280595d, 0x95fed45fabad98e400900795d, 0x767541cffdaa4009007962, 0x12ba545fabad96400900795d, 0x95c76957fadd80018f2a85962, 0x2a04209f9554a60805ce8052ff, 0x109402c0b80003964, 0x2a1296413f48b701c006965,
0x212ce921f72280003baa, 0x2574a8bf575b28000072ff, 0x15d2cecab42a146e0000595d, 0x268400f200002bad, 0x852fbf000002bae, 0x10aacacea8bf593b2800007baf, 0x2574a8bf5bb28000072ff, 0x33af69555284c3800001baf,
0x532b2f608dc27b60800001baf, 0x7e657d44cfa4a03cf5007bb0, 0x25768bffb28000072ff, 0x12fe4e2a800005962, 0x4325d517e4e148380002baf, 0xa4948c500002bb0, 0x12eb5554a1550a65a0a80001bb2, 0x29fd5289518d4fa1a80001bb3,
0x8dff552b253f55095646a80001bb2, 0x29fd512635098d6436380001bb3, 0x1497c1b80004bb4, 0x174feaa413f55098d6560b80001bb3, 0x7c1be300002bb5, 0x26845f3a4abf7b80001bb6, 0x250c53ffdfb800007baf, 0x20000020000000000000000000000001c00280f910,
0x171bfea8bf3e90aac80000193f, 0x29f08a53f4aebd800001bb2, 0x276ad0bf3e9280ba800029df, 0x9dab749f99749fa80d800029df, 0x171bfea8bf3e90ae80000193f, 0x8ab22643c50029df, 0x4a18a7ffb2800007baf, 0x4a18bffb28000072ff,
0x10967490b5a3735700007965, 0x15096755410965a97700007965, 0x21b042148490800001baf, 0x2a12caaaaa82150cb52e00002bb3, 0x159f02148000005bb4, 0x15096565555ce150ce852e00002bb3, 0x150955565555ce154bb852e00002bb6, 0xab5e968000005bb7,
0x1d242484f200002bb8, 0x4e08655ce7e95d0800001bb6, 0x4250590ef600e79590012c9, 0x6d664b3a1cfa4fd740050072c9, 0xb5e968000005bb9, 0x3e2a869ffb2800007bb6, 0x1b042148490800001baf, 0x43869ffb2800007bb6,
0x1f05c80a080002bba, 0xa9473e000001bbb, 0x42592ac942a146ea280001bbc, 0x1b5994a9564a7e90852480001bbd, 0x13f83528000005bbe, 0x3f27b17e7d210800001bbd, 0x3f208bf3e90ae80000193f, 0x542590aac942a18d2e180001bbc,
0x15503b6580001bbf, 0x3e48bffb280000793f, 0x3f6108a7ffb2800007bbc, 0x406462ac8600002bc0, 0x438bffb28000072ff, 0x2a74a8e19f49fae8000012c9, 0x272aa879f49fae8000012c9, 0x4e934a7e95680000193f,
0x4e507ffb296000022c9, 0x40645868000190d, 0x5ab203fa80000790e, 0x1502b52f8000190f, 0x801ffb296000022c9, 0x801ffb28000072c9, 0x2a1462d800012ff, 0x203ffdfb8680001910,
0x253fbf5d080000193b, 0x14b406558000593c, 0x46f94b42a146ee18000193d, 0x10c8fa4849080000193e, 0x1590a429084e0000693f, 0x237caceaa42a5046e48000193d, 0x66c6073e90ae808000193d, 0xc8521483f4800059a5,
0x3a50caceaa42906e0800059df, 0xca943867d2108080001ba5, 0x80000000000000000000000000000005ebfa56764a7e908467800019df, 0x10764c273f000001bb2, 0x40000000000000000000000000000002f5fe42997f3f4857467800019df, 0x12640e11800007bb3, 0x12641c11800007bb6, 0x360dffb2868000193d,
0x980000000000000000000000000018019df, 0x151755aa4ae81080001bb7, 0x15280c500002bbc, 0x23f000461180001bc1, 0x495d07fba0200001bc2, 0x23f559095257746180001bc3, 0x17df55283f49fae8080001bc3, 0x8000000000000000000006befb4b9f49fae8080001bc3,
0xe82000001ece0fbc4, 0x17ddbd6aa9424ae8080001bc5, 0x17d2dbf3e90ae8080001bc6, 0xbefb4b9f49fae8080001bc3, 0x2000000000000000000001e37aaa5a12429241c5801918, 0x250c320bab4041c006919, 0x17df6973e90ae8080001918, 0x10000000000000000000000000000000000007ea9d84332ae73f4bab84f180001919,
0x16c94005680195d, 0x2fa5973e90ae8080001918, 0x2e1e82370fdfbe800001919, 0x156ccaab8cd51574024480193f, 0x8000000000000000000006b76555333a61519fae80000198a, 0x1748a53f33ae84024005ab8, 0x2000000000000000000000eefbf32aa5599d3f4857402400593f, 0x5f4faa5599d3f48574042400593f,
0x20dffb28680001918, 0x54ba686ca18000193d, 0x806b5143a034480193f, 0x2684f218000198a, 0x17f28c6b253f49fae8080001bc3, 0x2fe39b3e90ae8080001ab8, 0x4a39b3e90ae8080001bc3, 0xffdfb8680001910,
0x9a16fcfa942baf0c24005919, 0x2fe039f485740424005919, 0x8000000000000000000003bb8d166c3b32f6f0c0a007bc3, 0x5fc073e90ae8080001919, 0xb9b87867d2108080001ab8, 0x1ffb28680001910, 0x6741073e9084aa00005918, 0x3e1b556f2e00000919,
0x2a7ed05a7e9024a80003965, 0xa9e2f9c90800001ab8, 0x1000000000000000000001beb787e90a82a280003ba5, 0x2000000000000000000000d2243f48556ea000050f9, 0x2a1041cfa42ba5556a800030f9, 0x4a039f485747800020f9, 0x4d41d5fe9084aa380002622, 0x2a7a1839f484255948000590c,
0x17537241cfa42ba55535a80003918, 0xc86dabbb58000593a, 0xa9bbf945f98e1dd53780003965, 0x153770c1cfa42ba5556a80003918, 0x1d24b0c8000004965, 0x5c019f48574aa380002622, 0x8200706ce0f90c, 0x26b21839f2423756a80003918,
0x1753705cfa4af7554a80003b92, 0x3a50e19f33843f480005ba5, 0x153d0c1cfa42ba37554a80003918, 0x5c019f485752380002622, 0x8c273800006918, 0x5c019f48574780002622, 0x5c13f23252a2c80003ab8, 0x179b140cfee854d780002b92,
0x5c3819f485741780002b92, 0xf9c8e196849080000193e, 0x2a021802280002bc3, 0xa4be5b780002bc5, 0x5c079f485741780002b92, 0x4079f4857417800029a5, 0x4079f485747800020f9, 0x1ffb28000070f9,
0xd8d7806aa00003622, 0x209f9b37518d64b6080002910, 0x2e93b6437b2cb618000193e, 0x81e3bb283600002910, 0x4d1663a40006809e9a5, 0x24aaa829d358556746180001b92, 0x926e1e6cff6dd532ae00002ba5, 0x852bfb680004bb2,
0x203cd9dae85564b618000175b, 0x81edb28360000275b, 0x417f2718d5b6080002910, 0x212c30f80001919, 0x196aaa97f56cbaf7a8000172c, 0x190b92800000593a, 0x2db28360000272c, 0x2d558d4950263d70d8000175b,
0x2db2820000772c, 0x1283fcde8c6b32afe08000175b, 0x234b8c59b78f654280001910, 0xbdc20a9431e5428000193d, 0x19b3b095647e00001910, 0x4d173b612ac8c0000093d, 0xc94073a00002b92, 0x49909d03ae1780001ba5,
0x2057c59bd1747a180001bb2, 0xe82001ece0fbc5, 0x80f367612ac8c0000093d, 0x6c1551a767612ac80000175b, 0x2db280000775b, 0x966e165a800007910, 0x1056c91b800000593d, 0x4099b32d5646780001bb2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x278b9b53ae46780001bc6, 0x4099b58d5646780001bb2, 0x2598d9b52574a00007bc6, 0x4099b59f1aac8080001bc7, 0x4099bdf1aac8080001bc7, 0x1724b0c8000004965, 0x8132d7a848000193d, 0x5ab212aa31ae8000801bb2,
0x135f19efb5b7bd800001bc6, 0x2aa7d0a5f6a4a9d8080001bc6, 0x2e5d087b5d6ae8080001baa, 0x4f2c336a71a9d8080001baa, 0x2283528000005bc6, 0x25c93f36a71a9d800001bc7, 0x8132d7868000193d, 0x8a1873e484780002baa,
0x259e19b538d74780002bc8, 0x258f9b538d74780002bc7, 0x642590e180002bc8, 0x19161ed54150800001bc9, 0x36d039b538d74780002bba, 0x8a0b3e484780002bc7, 0x4099b538d74780002bba, 0x8132d780000793d,
0x1d6a840146801bba, 0x276760c9b800001bc8, 0x224f9bdf3aa800003bca, 0x4079b3b3d1aac800001bcb, 0x203cd9df8d564780002bcc, 0x33a17800007bca, 0x20000000000000000000000e4a5dace955554014007bcb, 0x203cdace955554014007962,
0xfa7c023d800001bcb, 0xa87e0ba3d800001bcc, 0x2380cdace95654014007bcd, 0x2a0f6a71a9ba800001bce, 0x21b92fb52954dc140f002bcf, 0x4b76bb25000001bd0, 0x212ca82d00001bd1, 0x203cdacf8d74014007962,
0x27cdaec98c37f80002bcd, 0x27cdaec9dcae8100001bcf, 0x15097676b2b772a76000eb2820fbd2, 0x13e6d4dfc6a7601295007bd2, 0x805a76ab2d08018000bd3, 0x4079f55f1847828000bd4, 0x4079b555f1ae800001bb3, 0x4079b59f1ae800001bd2,
0x19b5d931aac8080001bd4, 0x19b57f31aac800001bd4, 0x20db9f5364780002bd5, 0x80f36a71aac800001bd2, 0x2095b9b5505574040b5002bd4, 0xeb649298e5322edc0d5002bd5, 0x4079b55f51ae800001bd4, 0x1240dd9daa842aba065c1c007730,
0x9206eced5664c6ba065c1c007730, 0x43819b5518d740f80002962, 0x43819b5518d74780002962, 0x209f9b5518d74f080002ab8, 0x14b406d180005bc0, 0x4079b5518d74f080002ab8, 0x22523b3b5537a84005007bd5, 0x2e48523b3b55308d74005007bd6,
0x1242969daa9f98d740cb80002730, 0x64fea19d0800001bd6, 0x27cdaec98d46ad80002bd7, 0x4079b5518d74780002730, 0x5fea19950800001962, 0x80f36aa31ae800001730, 0x2000000000000000000001605c3f9b5d2aaae8080001962, 0x2049f9b53faae80800012d9,
0x84154190800001962, 0x2049f9b53faae8000012d9, 0x400000000000000000000002cdaec9dcaca800001981, 0xcdaec9dca9ba800001981, 0x32d78000072d9, 0x2bba52be56c3207008000730, 0x4204203848400074d, 0x15040062d8000393d,
0x22ad8c57b5d92a8078000730, 0x9e8cbb5d9d9000001981, 0x262d412801982, 0x85fe9beac800007730, 0x10bfd31ac800007730, 0x10bb5b3aaae801800070f, 0x10bff1ac80000770f, 0x10bff1e80000770f,
0x27a3432e800003730, 0x1684b5a78c2471801981, 0x200000000000000000000000000000004ddaa4f77b0ca543b680001ab8, 0x4ede459ba9da952a69cb804b002bb3, 0x1040001e05bb7, 0x5a76a5684a00003bcd, 0x4ede459ba9da952a2c9c81cb002bb3, 0x233bff3654ed764aaa2c9c8c14b002bb3,
0x81092c94016055e180dbce, 0x40849aa00b265416a80dbcf, 0x81092a540164ca82080dbcf, 0x800000000000000000000000002c677fe154ed764aaa2c9c8c14b002bb3, 0xa953e2ff4c2b6a6d8c14007bb3, 0x4bf35f2a554b3a80001bd2, 0xfa9da952a5fd00006bd4, 0xa953e2fcf7556c58c14007bb3,
0x203dbdef2081cb002bd4, 0x152a7c5ff856c58c154005981, 0x14a4e7aff856c34149003bce, 0x5a76992800005bcf, 0x54295175e9b5f00d32419547ebd5, 0x152a7c5f9e856c58c14007bb3, 0x152a7c5ff856c58c14007981, 0x8f0950a78c0cd1801bb3,
0xaa540a9da52a1c600fb807bce, 0x12aa40097180001bd4, 0xfdf95429afeca554759180001bd5, 0x1309ff2d868000190d, 0x14b46d900002981, 0xb54f6180002ab8, 0x13b52b45b0c80002bb3, 0x153b52a545b480002bd2,
0xb802280002bd5, 0x1f93b52897b5295554b9080002bd2, 0x1156433d80002902, 0x1000000000000000000000000026ed224d462ac83080002bd7, 0x2a6315644d80002bd8, 0x202740005dbd9, 0x200000000000000000000000000001ba0850d2ece800382954, 0x400000000000000000000000000001675234fca55992aaa9cda80003955,
0x64207a8a100912a96859e3, 0x321481d4508000a8652ad50ef338, 0x80000000000000000000000000000739a6c69fa84ab2abeeb736e001c2e9e955, 0xdc8a3ed5425d55d5556a800039e3, 0xcbca4a800007bd6, 0x3b2d71ca52a800007bda, 0xdc9da44a9daa84ab2abaa5800029e3, 0x400500000000000000000000000000000ea5481bda96ed65479080002955,
0x153401ab700002bd2, 0x400500000000000000000000000000000ea5481bda96ed654f080002955, 0x1309ff2d80000790d, 0x10bff2d80000790d, 0x100000000000000000000000000000001eea55503b550557409f80001955, 0x10000000000000000000000000000000132ad03f504a90bada800019e3, 0x100000000000000000000000000000001b2ad03b55054266af800019e3, 0x2000000000000000000000000000000005635017b53faae800001955,
0x2000000000000000000000000000000004d5017b53faae800001955, 0x4d39ef6aa0aae8000019e3, 0x2000000000000000000000000000000004d057b53faae800001955, 0x9a155157402c38019e3, 0x4f057b51afaae800001715, 0x9e0af6aa10aae800001bb2, 0x4f7b5319cbaae800001bd2, 0x8b2fe630cac800001bd6,
0x4000000000000000000000a78f735b515556400d003bd7, 0x15912a15faa800005620, 0x10bff7800007620, 0x83a9da52b63414d00290e, 0x2680bbda432b63414b3002955, 0x20000000000000000000005126a1a5a4a980002bb2, 0x809f3b33c800007908, 0x21b6ad950800001909,
0x4ecd239d15d608c32980002955, 0x10c25725519f674c0005d55b, 0x1f3d3c80000755b, 0x1502c6a6a800001908, 0x640005808382955, 0x400000000000000180800d955, 0x1ff3c80000755b, 0x202ef6a52e8003002909,
0x1077b529565402c5002623, 0x5490800108019e0, 0x1ff7800007623, 0x3a04003d1801753, 0x41d06f7676554014b0029e3, 0x4e6db5e43201af9002bb2, 0x136f55ef765655554014b002bd2, 0x81db5e57640347002bb2,
0x10db95485540343002bd6, 0x86b5e57640347002bb2, 0x86b5f76403543002bd7, 0x292e825018000bd8, 0x1077b4955540c14d00290e, 0x83bdee855555400f002bda, 0x41deddf76555540414b0029e3, 0x21ad74c80043002bd2,
0x20ef7bbb2aaaa3c34500290e, 0x10c1def776555540414b0029e3, 0x21ad74c800300290e, 0x10db954855400cd0029e3, 0x1569403431801bb2, 0x21ad7c800300290e, 0x21ad7800b00290e, 0x21ea8b59e8c03c0803d620,
0x112ad3c800f000bd2, 0x2d7b8005002620, 0x25597b0af7bfeaab202066b807715, 0x2054ef5aaab2007b807bce, 0x104215ef7fd5555400cd002715, 0x10415ef7fd5555400cd002715, 0x82a9deb5556400cd002bce, 0x4c0def7fd5555400cd002715,
0x415ef7fd5555400cd002715, 0x2a02e1d6400006dbce, 0x20a6b62caca800001bd2, 0x16bc03cd002715, 0x1309b4ecea800001730, 0x2d7800b002620, 0x6c06cd08018000715, 0x202f6760aa9b800100161a,
0x26d74800007730, 0x191ed7800007611, 0x20ed780000761a, 0x12c60bad2800001757, 0x5fe3c6a4aa80000190e, 0xa81bdcab5555547828000943, 0xa81bd9bab555647803001943, 0x171ca55564000a807944,
0x832a1640e6806945, 0x206cf0dcab65555a1828000945, 0x81bd9dda8d5647803001902, 0x11a1bbdeac855546d80002564, 0x2d78580002564, 0x2613a854680001902, 0xa82015165740a80001943, 0x103353f8d5554c5a80001943]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x26d3c800007944, 0x206c01a1280003945, 0x11a0bad50800001bce, 0xa921f6b00006bd2, 0x81bd5243ec080003bd6, 0x2d3c80000755b, 0x2d7800007943, 0x6ced051643eb480001bd7,
0x2000000000000000000000000000000000001e0a819a8f2bd3aee80001bda, 0x8000008000000000000000000000000000000176282ab6e473aeca80001bda, 0x22d8b56dc94d2a8000198e, 0x10000000000000000000000592aa8bd0dcbbd408000198f, 0x2000000000000000000001f64a5ae12ee51e80001990, 0x8000000000000000000000716c5ae86e5caea4e80001990, 0x362d8b5d0dc82ab580001bd7, 0x1f952a829dbddb8475800801960,
0x362d742501a8000172b, 0x8a05097e2f8000198e, 0xa82120840051e806d98f, 0x81055d7b508666b80001bd7, 0x85619080242001bda, 0x1042005eec802dbdb, 0x2a484007590e04bdc, 0x800000000000000000000181055d7b508a92b80001bd7,
0x1020aba150a892b80001bd7, 0x1b16ba12a89580001990, 0x1b16ba128d580001960, 0x362d7425038000172b, 0x5c05ba80002960, 0x1596d540654d5ff93380003990, 0x362d74250e00001990, 0x87e0ba94800001bd7,
0x362d742500000472b, 0x200000000000000000000000002daca5ad7f908d0c0005d990, 0x6c9487e90652080001bdd, 0xeda7dc2580001bde, 0x8b62d5a330600003990, 0x400000000000000000000033b4319affdc8a7a30000398f, 0x800000000000000000000062d8b5ffb906a00002bdf, 0x200000000000000000000019da18cd7fee5e5d0000698f,
0x800000000000000000000062d8b5ffb9060000498f, 0x13000000000000000000000000000380191e, 0x5c0bae00001bdf, 0x1b09552d7ffb16e00001be0, 0x116c5affdb8ebe180001be1, 0x800000000000000000000062d8b5ffb160000498f, 0x1065297ff9d000004be0, 0x8b62d5a500000498f,
0x9d297ff72e800003990, 0x4d126a7d6a8200003be1, 0x1b4faa54c3d7753d800001be2, 0x1f90947d95f9d50d600003be3, 0x109417f9555a6b009007be4, 0x10ee5e55ffb1a00003be2, 0x21dc835ffb1a00003933, 0x109401d400006be2,
0x80000000000000000000000000f2128fff72ce080c002be3, 0x4494959d2855200c1801be5, 0x21d8b5ffb1a00003933, 0x362d5a50600003933, 0x362d5a500000472b, 0x1b5369e16ae80001933, 0x20000000000000000000000000000000041aa6d3ce00004be3, 0x20000000000000000000000000000000042512a613aee00004be6,
0x10dd803faa99cfc00782be7, 0x21bb1ed296e700001be7, 0x21bb02813f5534800682be8, 0x267b751e1d28e6a80001be9, 0x21bb1ed296e00004be6, 0x4ad578421d2bc00005be7, 0x13f53750a89530e95ea0c80007be7, 0x82c6e1d046a0c80007be8,
0xcb86ec7b4af556cca80001be9, 0x5aa01ef800005bea, 0xadaca8544a9874be15d2c80007be7, 0x5ca0d77706cc5005801beb, 0x373b3a3d6657000001bec, 0x1b9df71e1d2bc84e180001bed, 0xba86ec7874a9b1fce80001be7, 0x40000580adbed,
0xb921ba14800005bee, 0x43763da502a00002be7, 0x3ba150f7fd000004bef, 0x10b4afa0800006bf0, 0xc86ecc26874af52ec80007bf1, 0xaedb86bb87e7e1f80001bf2, 0x64376635a50200004bef, 0x259d950f1ff800005bf1,
0x21bb31ad2f8600004bf1, 0x4376635a50200004bef, 0x5690577706cdc4800801beb, 0xa9560cda1800005bf1, 0x1d50058100000bf2, 0xcd9e0cda1800005bf3, 0x43763da50200004be6, 0xbf54143d4280001be9,
0x29d073695e37280007be9, 0x53a0e6d2a5c6e00001be9, 0x362be85368355b18004827be8, 0x553a0e6d06ab6300003be8, 0x36bb1ed2bc600004be8, 0x1f75571a8cb3f16eb2a6a00002be9, 0xecad9c4a9b4d7597000580fbe9, 0x15d8f695ebe00004be8,
0x4000000000000000000000000000000000000016ed364200004be9, 0x29686e87eeea9480001bef, 0x5fd43a0fcc16a1500003b9d, 0x5763da50200004b9d, 0x1680f40800001bf4, 0x150401d4e00003bf5, 0x8076aca340f002bf6, 0x54109d027be30011801bf7,
0xab540011f80003bf8, 0x4aa165bf00002bf9, 0xe87634da0e00003bfa, 0xdaec01cea00003bfb, 0x255d52426fe580001bfc, 0x362839ff9afee280001bfd, 0x6c507369afee280001bfd, 0x4fb1a6d35ca00003bfd,
0x14940be480002bfe, 0x5209769ebee00003bff, 0x6c507369e197780001c00, 0x4fb1ed2bc00005bfd, 0x9f634da046a00003bfa, 0x9f63da5000004b9d, 0x9541e480002bfa, 0x11c73631d80001bfd,
0xdd856957ea080006c00, 0xdd85695455f180006c01, 0xdd8569495f180006c01, 0x942756e1379d2ea800801c02, 0xd8f694db280007c01, 0xd8f694957980006c00, 0xd8f69495780007c00, 0xd8f694d780007be7,
0x1b1ed29a00006be7, 0x800000000000000000000000000006e814ffdc953f593580001c00, 0x200000000000000000000000000001c0839ff9ea159680001c00, 0xd8f69567f80001c01, 0x75402605663d280005c02, 0x2bb2852901956b80002c03, 0x1687ca5000001c04, 0xa8207c32c6a00003c05,
0xe82c342a80002c06, 0x1b1ed0aaccd0000093b, 0x1b1ed2accd0000093b, 0x103fe6ffa85d3ba00001c03, 0x27b1ed2acf00000c03, 0x1d05800a80002c05, 0x3214839fa8a1052e001c2e9e2d6, 0x1b1ed2acf000002d6,
0x10d7ffb929b000062da, 0x1b1ed2ac580002338, 0x29b1ed2acb0000293b, 0x100000000000000000000000000000e041cffcf2adda9d80001bcb, 0x29b1ed2ac0000793b, 0x1b1ed2ac000072d6, 0x157f893ff061b1e8000193b, 0xe83fa9ffb8caea1b3980002bcb,
0x363da5120000093b, 0x2102a9fcea847bd80002bcc, 0x363da50280002bcb, 0x363da5000004b9d, 0x225cbbffdf000001bcc, 0x21c8f3ff58cd00002bcd, 0x41e16ed820980002be5, 0xc8f3ff58ce700002bcd,
0x8a13fe9f7bd3f980002be5, 0xc8f3ff34e700002bcd, 0x20e6d2a4e700002bcd, 0x1254e15980002be5, 0x2a02bf695f82a00003be6, 0x13839e84a1edfa80007be8, 0x9c1cda5f2edfa8000793b, 0x8a0e6d2a4e0000593b,
0x20e6d2a4e0000593b, 0x20000000000000000000038416d71f82080003bb3, 0x212d2a4e0000593b, 0x425a5480000093b, 0x2355a0200006bcd, 0x4155a5000004be8, 0x250ad2800007dc00, 0x8a12d2800007dc01,
0x212d2800007dc03, 0x10ce0da5000004c02, 0x1f7b82ebb82aa96a802801c06, 0xa545026db14280005c07, 0x21593f8136dcb4280005c07, 0x7554fb3800000464e, 0x1020b71c16aadd33ae3807c08, 0x4e0da50000045c6,
0x425a500000464e, 0x4bd0ad50ac00007c06, 0x64bd066d724280005c07, 0x106b6924580002c08, 0x64bd0ad2ac00007c07, 0xc9602d2ac00007c07, 0xc8542506d1dc59804002c09, 0x642a19ae6d042478c002bc7,
0xc9625cda5000004bc7, 0x1083d505a28003c09, 0x202743c8003c0a, 0x1486ca9874beae1d4c78003c0b, 0x148e7a9874beae2cc78c002c0b, 0xc963cda5000004bc7, 0x8954a5da5d70ea822dc6e007c0c, 0x10248daa1000004c0d,
0x192c05a5000004c07, 0x225c0affb943c78003c0c, 0x400000000000000000000000000000004c897093d6c4b8003c0e, 0x455509d0a43bc80003c0f, 0x545950087ee4c1aa80003c10, 0x3205c0ab5ffc1c78003c11, 0x640b8156bf81478003c0c, 0x89702ad758028004990,
0x8370907ed6801c11, 0x32107550000005c12, 0xc81702ad7f0280002990, 0x15282e400002c0c, 0xc81702ad7f000004990, 0x101d74250380001c11, 0xc810ead7f0380001c13, 0x15165641975ff72c480002c14]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0xc810ead7f000004990, 0x7454a8553a05ca380001c13, 0x75b3295face8b36e6380001c14, 0x75b3219d5bf59d1526380001c14, 0x32ed1e6a380001c15, 0x4e79312bfee000003c13, 0xc80ead7f000004be0, 0xa4a02e3bb16380001c13,
0x774bb255dd7f5bb906380001c14, 0x4df437d5a502380001c14, 0x9be82d5a502380001c14, 0x4000000000000000000000000000000052405c0ba00004c15, 0xce82d5a502380001c14, 0x81ebfeae04080001c16, 0x19d48aa976a9b3e280001c17, 0x322c82ff575066b2e28000190e,
0xce82d5a5038000190e, 0xaec3b8000004c14, 0x19021d5a5000004c16, 0x1901d5a5000004c17, 0x2ab2a4a952ed508f480001c18, 0x2ab2a6bfddaa1038000190e, 0xb9a176e33000004c19, 0x200000000000000000000005ce05ffb91c180001c1a,
0x33a1dbfddaa1000004c1b, 0x80000000000000000000001734dc9fff571c000062c9, 0xbec32a8000005c1c, 0x27280a98000004c1d, 0x2ee3b9b840acdfa64480001c1e, 0x4df4327ddaa10000042c9, 0x155d2f877ff19a5d40000370f, 0x155d2f877ff50a5c00005bfc,
0xce97c9f7ff50bc00005bfc, 0x92a176e5000004c06, 0x3aa0c932ed50b4580001c1f, 0x33674ca8000005c20, 0x33a5f27ddaa10000042c9, 0x96c3a98000004bfc, 0xce8c21ddaa100000490e, 0x92ab6db8000004c18,
0x24a95dd32159b4f8080001c1b, 0x1254d7df5bb9000c004c21, 0x2fe39d34baf6000001c22, 0x675ae1ddaa1000004c1b, 0xce861ddaa1000004c1b, 0x3a63d25426d759000005c1f, 0x19d2f97aedb93000004c1f, 0x42592aaf75c09ad80001c21,
0x190564cb9553ff75f000002c21, 0x800000000000000000000000000000002151a5953ff724680001c22, 0x4a342b2fe51c600007731, 0x19d2f97aedbb0000042ff, 0xceddf877ff2a6c0000370f, 0x19d2f877ff2a6c0000370f, 0x674be1dda50c8000002ff, 0x674be1dda508000042ff,
0x674be1dda50000042ff, 0x67430efaba500000470f, 0xce861dc3a500000470f, 0xce861dda50000042ff, 0x1141fa948004080170f, 0x81f04fa9908000801731, 0x81f075a3000005731, 0x9c12dd43a35300000275e,
0x5e4fe35d43a3700000275e, 0x5e4fe35d43a300000575e, 0x1142ec3a39001800090d, 0x4e7196619519800a7007918, 0x5e4feb0ec3a39000001964, 0x4e702bfb9c00530d801c1a, 0x134a90a80016100233d, 0x3a2ca5524a415680005c1f,
0x151fa0e87dfc00e72805c21, 0x6c6f92a85554c748a180002c22, 0xbaa8ab2fc9876d5fc50c020d80533d, 0x2d48000800433d, 0x155095653986ced5fc50c025805c0b, 0x6d7df2721aa9b6d5fc50c0272805c21, 0x81f35a33000004918, 0x81f35a3000005731,
0x1021d5a300000575e, 0x14a8292e82500001918, 0x1022da30800005964, 0x212c9e4300001c07, 0x9da7e765374bae65c1bdef2c156fc0b, 0x8a09ae7e6f3771b87e0def0032da, 0x1022da30000052da, 0xc87b2d661800005731,
0x5545696b30dc8400005986, 0x1356675000001987, 0x4eb16b35a5c300001986, 0x839ab30da5c300001988, 0x64084bfd35a4900001989, 0xa94a14952680007c0b, 0x6408b59ad2eb900001731, 0x190956549356ae42eb900001988,
0x1909564d356ae42eb900001988, 0xd80926b30dc85c300001c0d, 0x20664b59ae42eb900001988, 0xd81096b35b8dc300001bb4, 0x4084b59ad2eb90000172b, 0x9ab30da5c300001731, 0x2045fe9ad2fa700001986, 0x408b59ad2fa700001986,
0x8116b35a5c30000172b, 0xe9ddd864a5000801731, 0x404bdd50d9600004986, 0x4084b4aad3a9500001988, 0x26f94a197d3a80007989, 0x9f3696800005bb4, 0x8116d5a5c300001988, 0x408bdd558ad00001986,
0x8117a15bc300001989, 0x19505a8557409b002b98, 0x32580a98000004c0d, 0x810aeb35bc3018000c1a, 0x810aed5bc3018000c1a, 0xb810aed2b9cb00001990, 0x810aed5bc300001711, 0xcdb8eecfea900001990,
0x8116d5bc300001988, 0x67421b000001990, 0x5e6554b205ed764ad375f00006b98, 0x5c08bff5bc00002981, 0x10aaa4bb70e9d642590000772b, 0xb81161d5bd40000072b, 0x8529275aa500003b98, 0xb81161d5bc0000272b,
0xb8116d5bc0000272b, 0x40a932e1d3a9a00003981, 0x1341b9a9f7fc500a1f002989, 0x40a93ed5bd400000981, 0x8e1ff72c84a00003b98, 0x8150ed5bd400000981, 0x6c0ea92f6928c60c80003baf, 0x2a0547b769d455d900003baf,
0x8151c2d5bc00002989, 0x8150ed5bc00002981, 0x8116d5bc00002981, 0x8130e6d48f300002989, 0x102625a24100002989, 0x1026155a55000002baf, 0x170228d5a9000002760, 0x86640c86f00003712,
0x1026155a2400002711, 0x102625a2400002705, 0x10224da240000257c, 0x8116d28ba00004711, 0x8116d28a007007712, 0x17022da2400002714, 0x1022da38c0000272b, 0x10822da2400002988,
0x4b7b516df000007989, 0x1022da24080002baf, 0x22e8b69ba3c80003bb3, 0x5a575516d792800005989, 0x8116d123c80003988, 0x8116d3ec00002711, 0x8116d12380007711, 0x1022da2400002711,
0x8150ed3d800006712, 0x102a1da7070000072b, 0x102a385a7000003981, 0x2043aa54fb6b6a8000375e, 0x6c075a09d680007989, 0x102a1da7380000072b, 0x32580b86018000275e, 0x1702a1da500000413f,
0x9f6f26ffac00077015e760, 0x94efc753f3d000017015e981, 0x153434ddd377e480005986, 0x1902a14da6800000760, 0x102a14da680000057c, 0x102a1da680000057c, 0x80000000000000000000000000000000000000024d24e132e68000372b, 0x4000000000000000000000000000000000000002fcd71213e680003760,
0x113e950000007981, 0x1022da680000057c, 0x102625a0800006338, 0x1702625a000006714, 0x102625a000006338, 0x43b5dbba780002705, 0x1022da00000613f, 0x2000000000000000000000240bf24272e3d800012da,
0x173400a90a80003705, 0x5cd901d0427e15508071801711, 0xd9ad056433b80001712, 0x850ed7b0ac00001711, 0x850ed75ac00001711, 0x214bdff72b5400001712, 0x4287ff72b5400001712, 0x85bd07421800005714,
0x1970f69680000575e, 0x10a14dae504000012da, 0xfa56e6e66d80001760, 0x10a14dae14000012da, 0x850ffee05400001712, 0x10a1dae05400001712, 0x10a1dae14000012da, 0x1b343667000003711,
0x1f79b840acbafb8e554080001712, 0x10a1da2c000012da, 0x225aa0d4080001712, 0x6dcdf3d77000c007324, 0x6dce7f3d70024007324, 0x102da50d400001324, 0x14a83c48000472e, 0x102da1d400001324,
0x102da2c0000172b, 0x1143b8000004730, 0x1512132a780003964, 0x1b1c2e05f3d80003986, 0xbbeed250eb96ae5e80001989, 0x8be0dda146080003989, 0x8be0dda14180003989, 0x40bf2d3dc00004993,
0x10625a14180003964, 0x54e495404d0801989, 0x84b61dce14800005994, 0x10625a14001004995, 0x1f2da356ddf81c80000602, 0x4000000000140000000000000000000005f395c77687a928c1e0019e1, 0x8312d4b44800002ff, 0x8312d4b4000042ff]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0x10625a14000042ff, 0x1d043e081c6801338, 0x814ed3dc500002602, 0x850fa12ac280005964, 0x20000000000000000000000000000090db8530b2acce80005954, 0x25043b4f2acce80005954, 0x816d595c00004602, 0x816d3dc500002954,
0x2351e47e5900007956, 0x105ab6d276a592c80001314, 0x2143b6d3a92c80005314, 0x40b69ee780005314, 0x4bd6a4eeaee00004956, 0x8126d3dc000042d6, 0x816d3dc00004314, 0x826f529972bdf5900005954,
0x101d5a1400004954, 0x4137b777c67e73ea2800801956, 0x40576c9be00005956, 0x80aed93400004956, 0x816d934700001964, 0x816d93400004956, 0xb45680d5400000964, 0x100e5a1400004964,
0xa80ed0b6000072ff, 0x2a084eb8367be2800801619, 0x102da14000042ff, 0x54109590427be2800801314, 0x3e0b3ffb0d6a000010f9, 0x3a0cb3d5d4d8a00003760, 0x42a4b263b3e84a00003944, 0x74194e7af6184a00003714,
0xe83c761a8200003908, 0x3a0d3d7bb484aa00001714, 0x7c166db0d6a000010f9, 0x7c166db0de000010f9, 0x2efa5915a6db0a4800032c9, 0x323416080007618, 0xf82cdb618000000f9, 0x7c682d58d2000042c9,
0x150f4128000163d, 0x1f185b653a5c8000772c, 0x7c166d352000042c9, 0xf82cda68000000f9, 0x7c1ad594000072c9, 0x1d069b6fc5b5500007314, 0x1d00e9b6fce5509e80a002314, 0x740172095e1800157c,
0x107dccb012801602, 0x15940125284cf0800172c, 0x4a37c0a9e4fd755d5cc0b003602, 0xaf82cda06a100003314, 0xaf82cda0e100003314, 0xf82cda0e100003314, 0x13f4f8e54a1080001602, 0x3a0d36dfacaa100001602,
0xf82cda0e00003314, 0xf82cda0000060f9, 0xaf835a0a3000032d6, 0xaf835a07000032d6, 0xb80eadb4800005314, 0xf8c2da08000062c9, 0xbf835a0000062c9, 0xf835a0000062c9,
0x101d5a90000022d6, 0x101d5b6010000157c, 0x1129255f66b7a0344801602, 0x1501d5b6000001618, 0x5419081080001619, 0x1501d5a0900002618, 0x4a5914a1f6480007629, 0x1501d5a0000062d6,
0x15015da1b0100001618, 0x1502da1b0100001618, 0x224f9686da034005629, 0x1502da1b000001618, 0xe8a124974c11818000714, 0x150c25ab000001714, 0x932122c87450818000740, 0x1502dab00180002da,
0x1502dab0000012d6, 0x1502da0000062da, 0x102da9000002618, 0x10c25a1800005613, 0x10c25a000006613, 0x1024da0000060f9, 0x817eb6a00000461c, 0x817eb600000661c,
0x102da0800006714, 0x817fe0000062ff, 0x102da0000062da, 0x1d7d92ea92eb3c580003314, 0x5d2dd52943dc280003618, 0x3a36ea92eb3dc280003618, 0xb4553d5667500000161c, 0x3a36ea92eb3dc058000618,
0xb6555475df33aa400005618, 0x1194a6b8000004714, 0x22aaa8ebbe6b000001618, 0x8d6475df33a9400007740, 0x11aaa8ebbe675000001740, 0x425d4943dcc180003747, 0x2773ceaec943dc280003747, 0x40854f5599d66dc0000561c,
0x138554b5599d66dc0000561c, 0xc80fad50800001760, 0x159c2abaa97599d66d400006908, 0x270aa96ab33acd80000061c, 0xaaa8ebbe67500000161c, 0x9d64e1568cdcbef00001740, 0x40000000000000000000005a3aaa8eab319be800003760, 0x8eb2bbe6b0000012c9,
0x1000000000000000000000000000000012b4aaaea5da337000001618, 0xa8e255a30170000261c, 0x200000000000000000000035ff2a96ad1c89700002760, 0x153e7549900001908, 0x200000000000000000000031f954b568e74d00005760, 0x1901cd080000190e, 0x15243c500006934, 0x4000000000000000000000574aaa8ead19be800003618,
0x4000000000000000000000476aaa8ead19be800003740, 0x11d657425700000161c, 0x2b1d54971d9d7403c004740, 0x42aa4bebd9d7403c004740, 0x11d65742b0000012c9, 0xb46a552a842ce80000361c, 0x565742b0000012c9, 0x13415dae5000001740,
0xe84e832aa34241d801902, 0x5a1536c8e5402400793b, 0xe8332a581c1d80193d, 0x41c3a76c8e54024007902, 0x57742b0000012c9, 0x4a94a8292e80000393b, 0x5a76b9654181c00772e, 0x86a5d6a8000007944,
0x4b96b9654181c007954, 0x43a158014007954, 0x14936d53ca8038000956, 0x114058ad92801964, 0x8a0037e7ae801965, 0x8400e44c80e4986, 0x400004963987, 0x20b941e942017f60aa807965,
0x4000051e3986, 0xeeaa840b529c18123989, 0x775540794f60c807989, 0x8742a7000001956, 0x8742b0000012c9, 0x4f42e50018000956, 0x214a4c2800004965, 0x416b696a8038000989,
0x742e50018000956, 0x86a265c32ca8000038fe, 0x742e50000018fe, 0xac0cfb55d2007bd0078ff, 0x12a5bf3a1bb00141002901, 0x113a15801400761c, 0x4043f3568e74024007760, 0x3a29ab6e674024007618,
0x10a46ef00002760, 0x26ba158014007618, 0x27a15801400761c, 0x3a15801400761c, 0x202afa1b0800004d8ff, 0x2e3b1c2a00004d901, 0x80000000000000000000000000000000164cbb55d2a5780005d831, 0x20a6ba1b08f00002902,
0x414d74361000001902, 0x4d74361010000157c, 0x4d7436100000157c, 0x43929954a85400c55801902, 0x171d8e0c1aa0805d903, 0x4d742b00000157c, 0x2fa158009005618, 0x20afa15800003e75d,
0xbebdac780004e903, 0x10400bd900003908, 0x17d7b58f000028ff, 0x217a15808070068ff, 0x1d08003dd2807901, 0x1005f42b00000175d, 0x5f42b000001618, 0xa85c9400162806333,
0x3a1580027006333, 0x3a158007006333, 0x742b000001333, 0x16a9c01e3900561c, 0xb80fdab00000175d, 0x16ec93ed77f000001831, 0x157824a50000018ff, 0x105715661b0018000618,
0x11aaeec9f6eb37bb00180002ff, 0x2355dbb68d5ddae1c008000602, 0x2355d29f6eb37bb0018000747, 0x20f6ac007ab005747, 0x32a48400759b002903, 0x15986c007ab005618, 0x159ac007ab005618, 0x451a48002759280590d,
0x40ce859534181654100293b, 0x16ac007ab005618, 0x14956db00001747, 0x1b17664f4abbf89900001731, 0x231c0432e8a10000193b, 0x6c50b4abbf808240052d6, 0xcd80f692ac700001731, 0x1295eaf00001747,
0x404a577c0412eb005731, 0x16af4281e400276a, 0xa577c041eb005731, 0x11dac178c3c00276a, 0xa577c01eb005731, 0x10d7e97da980410082918, 0x2b32b82f0804002918, 0x2305cab7555c178c3c00257c,
0x2305eb756c78c16c00257c, 0x2305eacf7c781ec00257c, 0x206eb77c7802b005623, 0x406d66b00000172e, 0xb77c7802b00561c, 0xbc2d66b0100001623, 0x42da39010000177c, 0x4f0b6ac37f80002918]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0xb77c01eb00561c, 0x16ac01eb005618, 0x16fe803c002156, 0x871ad72803c00261c, 0x54c6109d02e2c3638001731, 0x451ad72803c002154, 0x11ad728f0040022c9, 0x11ad72803c002154,
0x41ed728043c0022ff, 0x41ed72803c0022ff, 0x2b372878040023dd, 0x4048ed7a734354002602, 0x23b728f0040022c9, 0x2d72878040022c9, 0x2d72803c002154, 0x2d5803c002156,
0xeda7c2040c50062c9, 0x12cc99d6dcc8ce5300002155, 0x25981d59dccbc100002155, 0x2161b3538f0000211f, 0x2161b372bc00002155, 0xb40baa590800408012c9, 0x2286a480000072ff, 0x2161b358f0000211f,
0x216b358f0000211f, 0x42d66b00000111f, 0x13c2dab000001155, 0x42dab00000111f, 0x2101d2ab000001155, 0x80e9572b400003155, 0x101d2ae5000001155, 0x52ae5000001155,
0x10065ae50000012c9, 0x1025ae50000012c9, 0x5ae5000001155, 0x212ea494862cc1450062c9, 0x4252d577cdc3215aa60be790022c9, 0x101dab0000012d6, 0x191ed5865800032ff, 0x108109645680c5006314,
0x23dab0000012c9, 0x5ab0000012ff, 0x405aa001c001314, 0x405a002c001314, 0x202d71207800031b, 0x41716ed1f2038000333, 0x82e02d1f2038000333, 0x8e02d1f2038000333,
0x106405a006800032e, 0x11aad1f2038000312, 0x10168f901c003d31b, 0x16974140682338, 0x202d1f203800032e, 0x5a0a28000232e, 0x2265a000006333, 0xaa475043d8003338,
0x8f368fb58700023dd, 0x8f368fb5800053dd, 0xbc7768f52c80400755b, 0xdf81368fb038007571, 0x1075368f573804007572, 0x8f368fb038007571, 0x11e6d1f60000231b, 0x10ded71200007154,
0x9a82ef6e44c80033dd, 0x202d1f600002154, 0x202d1e00007154, 0x23cda000006312, 0xa5605199e449b800331b, 0x405a000006314, 0x40000000000000000000002c2cbe1e15900002d31b, 0x10f40012ac80003338,
0x1685bc0005d31b, 0x297689b52ac8000333d, 0x15d580b80000043dd, 0x764aa0e033f08c0005d559, 0xec868407a5086000255b, 0x2d12040005d559, 0x5404be10ea83d505ce02005571, 0x4d0c2d0240005d34b,
0x4d06d0240005d34b, 0x41ed0240005d34b, 0x2d0240005d31b, 0x416ed07d8000233d, 0x2ed07d80002338, 0x825da048000233d, 0x5da0480002559, 0x564006558000355b,
0x5a048000232e, 0x92ab1d4c01ca80005564, 0x92a0ed0e10caa80003564, 0x4950253687d509b980006571, 0x4c75053687d509b980006571, 0x2f06156a83d29b98000613b, 0x56a0ed0733c80003564, 0x170d652993fd02d32aba80001571,
0x56a06ad0734b80003571, 0x2e1aadd4b202accd80006572, 0x86ab737800000714f, 0x56a02ed0734b80003571, 0x2b213a0430da80001572, 0x1d02792f8000157c, 0x15174ed0732d800035c6, 0x2b55946ed0737800035d2,
0x2b53c6ed073780003571, 0x2b53d2d073780003571, 0x54315a0000065d2, 0xe8020514001c5bd602, 0x4cea02ed092d80003611, 0x2a0ed0732d80003571, 0x2a0ed073780003564, 0x54a6f3a95d9dd02d33ca80001571,
0x560a6d0733c80003571, 0xb9e7369e6ac800035c6, 0x155369ea63a80007611, 0x20a6d0733c80003571, 0xb540e53980006611, 0x20ed0733c80003571, 0x206ad073780003613, 0x202ed073780003618,
0x20ed073780003571, 0x11ee6d097800035be, 0x43558ee0b52c80007618, 0x150153687d31cc80003618, 0x2a0a6d037780003564, 0x20a6d037780003564, 0x20a6d09780003312, 0x20ed019780003564,
0x1715aed0fa50800035be, 0xa921db4f840800015c6, 0x3ed29ead0fa63080003613, 0x8ea302ad0fa6300003618, 0x9606ad0fa6308000313b, 0x174a8d76f86ea90000533d, 0x20ed0978000313b, 0x55602ed3c00007312,
0x2fea515ae05b2f8000433d, 0x5e2b5da06e00002312, 0xa404d5a06e0000217e, 0x404d5a06e0000213f, 0xba9c00b2f8000417e, 0xab405da06e0000217e, 0xa9b4f7df8000431b, 0x405da06e0000213f,
0x470170f7d58000714f, 0x470170fd4c8000717e, 0x15000e5900007312, 0xbb8202e1e4a8000731b, 0x405da120000213f, 0xf820ed067708000714f, 0x20000000000000000000000000000000dd045d2987beafc8000717e, 0x820ed067708000714f,
0x820ed09708000714f, 0x2b20e81f0bff8000117e, 0x20ed0970000714f, 0x2142c290000317e, 0x150e590000007312, 0x41da120000213b, 0x6ce00b7fb0000314f, 0x41264ed3c290000314f,
0x824c85da2540000017e, 0x41264ed3fc00000312, 0x41264ed3c10000731b, 0x41264ed3c0000714f, 0x8204ed347e00000312, 0x4071d9beba0000131b, 0x561ced12350000733d, 0x5aa01fae60000634b,
0x41264ed1e00007312, 0x824c9da240000217e, 0x824c9da00000614f, 0x94a0d50237bd8000117e, 0x2528aa500c3300000312, 0x10409da00000614f, 0x820ed16a0000717e, 0x56e02ed1e00007312,
0x8202ed1e00007154, 0x40000000000000000000000000002b2ca8aed1af20000111f, 0x75602e1ee3000480d11f, 0x82d2da00000611f, 0x82b2a85416be00001154, 0x1041da00000611f, 0x1bb90074bef33260f8000114f, 0x405da2cc0000013f,
0x2a003540000014f, 0x41da340000013f, 0x23e5a0000060f9, 0x41da240000214f, 0x41da0000060f9, 0x11ad16ba0000111f, 0x235a2c20000111f, 0x2d167e0000111f,
0x5a2c20000111f, 0x20c9400d2801136, 0x5a2c0000111f, 0x43a0068000137, 0x43a000006138, 0x1078086002d00413b, 0x2df000007136, 0x7f42006800013f,
0x7da0068000137, 0x7da000006137, 0x4a0b209400e400413b, 0x8ad55280113f, 0x2d00208780714f, 0x2d0012ad002154, 0x5a00241002154, 0x5a0024002154,
0x5a0000060f9, 0x12743c106137, 0xcaa80d55138, 0xba92a009bbfc8314f, 0x804ba92be1c920a3154, 0x2012d016025156, 0x100000000d002c0674d285157, 0x3e10315fa99080116f,
0x100457ea64201eaae16f, 0x64056000d144e172, 0x10036f6ed32bf0855e174, 0x2006dedda657e10a317e, 0x2006d9ed32bf0851ce16f, 0x201e95049d2e8745dd172, 0x403d2a093a5d0e8b2172, 0x200003245bf174]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x200003d03ce17e, 0x10648401c292182, 0x20025d6187, 0x15246005d6205, 0x20120c0d28e42c9, 0x804b9a3b0701ef2d6, 0x1009b19c216812a8722d9, 0xd9756fd42ba152512da,
0x2006d9754aaa5d08dbb12ff, 0x20d06481c2902312, 0x40000000000000300059656d0e51314, 0x92a5494000e53450231b, 0x4014000ba50333, 0x10000000b2800808000133d, 0xa64a0929401c6005348, 0x40245b592fdc98a0b131b,
0x40245b56fdc98a0b131b, 0x8048b6ad4c98a0b131b, 0x804ba42a2a471ad2348, 0x8048b6ad4c98a0631b, 0x10c837b0434b, 0x16ab42aa7dce873dd, 0x10a64001fb355b, 0x801b6ad4c98a06564,
0xa555a190064569, 0x1005a555a190205571, 0x10035d5554a19020a3572, 0x806836ad4c9205571, 0x15246b90064572, 0x100f50647619020557c, 0x10036cf7bb2bf35235be, 0x2006dab77657e0a35be,
0x152403c565c6, 0x801aeaad4c920a3172, 0x2012e68ce074b1ecbbf57c, 0x804bbfc673193ed1ecbbf5be, 0x804bbfc673b924b1ecef5be, 0x4025b3e15faafd64a4fbad5c8, 0x5d4a502a54a4fbaab5cb, 0x4025dfe10c9daaafc24aecef5cd,
0x2012eff1de9dcafc4aecef5cd, 0x1085700f528549296fe410efbad5d1, 0x2e00a005d05d5d2, 0x801aeaad4c9205172, 0x1007950fb83e36bd8972dd310, 0x100f50adbab7c6d71815bad310, 0x100f50adbab532d4812bbad310, 0x100f50adbab532d092bbad310,
0x100f52421483a01b05be, 0x201ea1f756a65ba0172310, 0x200001f16755d1, 0x200001f6850d5da, 0x80794a7b17e0210d602, 0x10000000000001c00db56a64900bdd612, 0x20000000000003801b6ad4c920172612, 0x20000000000003801b6ad4c92015612,
0x2529755b21a9bb1613, 0x75ba1a5dd618, 0x10036d5a99300016f, 0xb80ac921ba5571, 0x2001b426e1550104a3612, 0x800060166e10acdfc8407cce61a, 0x10000c02cdc2159bf90803ce61a, 0x10005ec80856d61c,
0x805865ad59550100d620, 0x100000000000000c02c32d4aacaa803dd620, 0x1007ac80034dd622, 0x20000000000200018059b842a6f7f21007261a, 0x805a5a0ea81e6620, 0xcaa8d5382623, 0x100000000000000c02cce1590cccaa8db031624, 0x80599cb20caa8170b5431626,
0x802bdaa0d582e627, 0x402ccf76999955027031626, 0x20019654052a891629, 0x80585a0d2479f163e, 0x10036c14c980f1624, 0x100000000000000c02c9d0cccaa9e9012629, 0x100000000000000c037d22ccaa92e0672644, 0x20000000000000000001402c321d0c9fc82a017d5064c,
0x2000000000000018058642b2990c8e0e32629, 0x40003000da190aa82a021b0e612, 0x20000000000000000000200ee0861d5005644, 0x10036c14c98a0e3612, 0x10036c14c98a06564, 0x100000000000000c02c9d0cccaa81d0a72612, 0x402f74a084ba87bd261a, 0x93a10caa803b7629,
0x2017ba1590cccaa81b125261a, 0x402ccf763f90810bd2612, 0x1f9354a6edce61a, 0x2006d8299300016f, 0x200120c3c51d612, 0x100b4876c18031d61a, 0x100b33876fcaba0a80eddd620, 0x10001d543f01d55624,
0x2016670edf95741501db2620, 0x402d21db0d7407b7624, 0x2016670edf957450db2620, 0x201690edfa7450aa4d624, 0x802bdaa0d05ae644, 0x100b33ddc8642aba282bece64c, 0x402d377292ac92072620, 0x800777292ac92072624,
0x100076c14c920564c, 0xa4a94aea81521164e, 0x2016672c92514ee69daa9e63e, 0x400d759495649093e63e, 0x400d75949564907e63e, 0x80593a1494507b5654, 0x801aeb292ac9205620, 0x801b7292ac9205154,
0x807a84aad4ca8a091620, 0x80000000000007807a923b4e8a0750624, 0x10036c12ac9205154, 0x100f5155a082e09231b, 0x800776eb2ea8606348, 0x10036dd6559001348, 0x228c092aa8363e, 0x2006d82559001154,
0x80000000000000601364b576655a128d1348, 0x801b60a65b60664e, 0xcaa65436914504654, 0x12420059c01c550270f, 0x10036c14c9c2062b4, 0x10036c14c8e062b4, 0x2006d8299001154, 0x200000001a006aba875aaa3414ef16f,
0x100000000d0036d5bfeaa3414ef16f, 0x8048be3bd3f5916e94bbf172, 0x100915e477f2eaa0d4bbf2b4, 0x20000f3c8922c7, 0x801b6ad54aa800f16f, 0x400002c8922b4, 0x100496c636a828a32d7, 0x801b6ad54aa80b22da,
0x2abb50ea8dd55405bb12ff, 0x20000f18fb0310, 0x8048b6ad54aa8285312, 0x8048b6ad54aa8072da, 0x801b6ad54aa80716f, 0x801b6ad56a80716f, 0x201ba5b56e9479e32d7, 0x100b0b404bc8652da,
0x802c7699d282482a1512ff, 0x100b3f4edb9642d241509dd312, 0x801b6ad5ba81232d7, 0x210210b522ff, 0x20167e9d487b25a9350312, 0x40163bb39ad4f61f01502b4, 0x26b848172a1e2a5a50314, 0x4d700b255542950c5528410348,
0x1007b4d82907014564, 0x10036d5a0a81230c1, 0x100b49643520322b4, 0x80586eaaa54cc8702522d7, 0x80587ea524064b9e314, 0x52a58d54dd95348, 0xa94173605564, 0x250b49699280157c,
0x8005b6a569da80e42b4, 0x10036d5a0a8070c1, 0x115a416f, 0x8007a94be0d492f2b4, 0x20000f0bc0e2d7, 0x805a42ef764828642b4, 0x402d2177b3d41456d314, 0x201663bb85baa30bd5a75cd,
0x402cc7d4847b0a5ab50312, 0x853be38001d4065d2, 0x112012a9d08015fc, 0x20a000b306e612, 0x54c30404c01605559, 0x32267741040007d2613, 0x3e7834ef5cf7e65b1aaad984aaaaae613, 0x2006d820a82852b4,
0x6674d31c801312, 0x21f4078642b21550947686314, 0x7407eac8564aa0a8186314, 0x2006d820a8070c1, 0x2001a554168085314, 0x403ca555594949306e5cd, 0x80794aaab292c805314, 0x2012ea14cc9deb4568255cd,
0x201ea17f50ee96407e310, 0x403d42fea1dd2c8604602, 0x400375b041001310, 0x4025d432109deb45680d5cd, 0x807a9210a4d6850d5be, 0x403d433aa1dd2c8080d5da, 0x100f5155a09c209231b, 0x642e0e06e4acc980da7ece602,
0x52f181030059f05ae613, 0x1000eec104b785157, 0x2001dd82084852b4, 0x803986777661990060f9, 0x400393b2a6ed255862c7, 0x400393b2a6ed27862c7, 0x4003bb0410012b4, 0x1002cec104e5686156,
0x807a9210c8741307d2c7, 0x13802af9dfecec9f19ba47e310, 0x1002ceece09c66e01310, 0x20059d8209c66e012c7, 0x20059d8209cae01156, 0x14b7c2e1822c7, 0x403c950a5be751b815314, 0x20059d8209d601156,
0x10090ceca6a95072357ecef0f9, 0x801676571bada42aa0117e, 0x801676571bada4aa0117e, 0x400b3b0410201156, 0x807a921ed38c617e, 0x4025d490e936d0b517e, 0x804ba9213bd2c8e0217e, 0x115640049bb314,
0x2003156405865be, 0x1d27c21855c8, 0x200001f015d55cd, 0x100975266749256eed635cd, 0x403d4fea1dd2c80a331b, 0x400db0410010c1, 0x5410428010c1, 0x16c896801154]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x1d2800e4172, 0x205ea10517e, 0x8996e843d0022b4, 0x890b48ea968012c9, 0x1060034cb4d3e9243d59902d6, 0x1060167ebb214dcf579602d6, 0x805a5a034973d31b, 0x803c00012ae333,
0x200000000000ee086d548015cd, 0x201beab2364f57852d6, 0x402c2ab33a4b9e618a331b, 0x200000bf5558caaa6798e6b572bb5d1, 0x4037d5646a99e618a331b, 0x40366d64687578531b, 0x169e78015d1, 0x2000000ee28c3a094ecaab216eb5da,
0x5c51874129ab9575d20602, 0x5c51874129ab9575c4602, 0x5c51874129aad75c4602, 0x2346aaa0261a, 0x2000000000000000025561f620, 0xac800b77624, 0x5c5187413aad75c4602, 0x20000000000000000000000e90064c,
0x1778c269d5fae5f64e, 0x45187413abf5c4602, 0x3228d52ad12eee4ae64e, 0x99e4105ce0a96d70f, 0x3228d52ad3bd75c9064e, 0x7d56652ad69d56aeee5f711, 0x451b413abf5c4602, 0x1b593fc1592f5764e,
0xcdac82134ebfaa4aaef711, 0x17146914ef594caaef712, 0x10000000000000000e28c3229d5f20aaef711, 0x228c3a09d5e4aaef711, 0x8a36827578c4602, 0x36b2f782b264464e, 0x32f1eba80b7711, 0x8a11e820ae757712,
0x10813560520714, 0x11423d056044712, 0x100000000000c8fead3aad64157714, 0x80000000002acc8fead3aad4957714, 0x2351c0a1bbeaaaadfd715, 0x8a7827578ce1714, 0x8a7827578c4602, 0x1b597bc129bd336264e,
0x336b234129bd3362712, 0x27fa15dcc6aa19b3f714, 0x229ead3abdb625da, 0x10ac82d379d56bb336264e, 0x942eab81b9d5576edf722, 0x453c13abdb6264e, 0x200000061593dbc3f29ddd95950ed712, 0x20000006e2cd9ff29ddd95950ed72b,
0x17146d56974aba92cd72c, 0x4000ba5072d, 0x65c51b419ddd95d95f5d72b, 0x7c51b419ddd95d95f5d72b, 0x8a7827578e272b, 0x20000000000c6b2355ce77aac072c, 0xa8ef7e4a4ad9553e72e, 0x19142fb2ccf2aefaaaaa1715,
0xc8a3f4b7cce37d5555e72f, 0x179146d5694c97d55553e72f, 0x5e453d5a7578b070f, 0x8000012a503dcaadd2f715, 0x8000012a502d56a59d2f715, 0x6453d5a7578531b, 0x20000001000000000015d9484d3aad5ba170f, 0xc8a7827578570f,
0x2000000000142b23413aad4afe1712, 0xe87514fa1715, 0x1592c500072f, 0x420adcab25d2f730, 0x8a78275785602, 0x1d27c2670f, 0x529007e1e9d0000730, 0x402ac802731,
0x2702ce1e950004740, 0x552000fc035d000747, 0x4be00072a03eac818174a, 0x19b1aa500374d, 0x10816a683756, 0x80000000000000480280275b, 0x1503e802275c, 0x155058e00b6a8675d,
0x96563b8675e, 0x2e02c940b09200075f, 0x1f902f408176a, 0x5fb3a5c9a08677c, 0x402a0026e01aac878177d, 0x8029ba541d565652086784, 0x80c077aa8f1556565209615d6, 0x4077aa8f155656520961621,
0x1066b5500f605aca8581786, 0xc83d15565652086831, 0x1d0ba1c268fe, 0x12432ad8ff, 0x2d3c000901, 0x1705e0b902, 0x77d20c87903, 0x3aaa5fb824a37904,
0x4d62c8e5006905, 0x54b282c57906, 0x2aa5fb81a37904, 0x26000000000000000000381907, 0x2000000000000000d40046ab909, 0xb556fe090a, 0xbbc003aa0b90b, 0x171f420fca8bfa2b712,
0x171da0fca8bfa2b90d, 0x1000000000000000000000197de42b2a92a66d6a390f, 0x800000000013f55937298ff9256a7072c, 0x237147fca8bfa2b72c, 0x17147fca8bfa2b72c, 0x2e01fca8bfa2b72c, 0x5b2d5528000172e, 0x2b50016a28290f,
0x2d96aa5c1006911, 0x4c0000000000000000001a0912, 0x6cde0b913, 0xe95492d82914, 0x1b046002915, 0x1000000614c87c1002916, 0x2a52566c006917, 0xa82918,
0x800000000000014b491c, 0x2a519af6a74bc7f091f, 0xe80032eb920, 0x54a335eca538ed5091f, 0x54a359f47297850922, 0xa946684a51ad5091f, 0xa94668491ad5091f, 0x100000000000000003764f08ccae5923,
0x2328761009410926, 0x151cd080ad5091f, 0x8eff080ad50923, 0x36b7f84d12d2923, 0x10000006f32aa2e94f14a1d2926, 0x2b7f84d12d2923, 0x17f84d12d2926, 0x454af87d2a85928,
0x192c01d2a85929, 0x105f080a1d292a, 0x10ff080ad292b, 0x1f080ad2926, 0x940d286692a, 0x150cbba8ee46e856ce792c, 0xa9a0ab87786b292f, 0x6491dcb8768ab292c,
0x800000000000000354a506c2fd1ab292f, 0x10a5e92930, 0x1925be1001292c, 0x74a3b84eb3ce92f, 0x1d29d77d56b9f2931, 0x800000000000000003a53aad56759f2932, 0x800000000000000003a53aade759f2932, 0x55b6281b87cea5933,
0x40000000000000012eadb4e94287cea72935, 0x272800266936, 0x876c06f82937, 0x205be1001292c, 0xe8eb3ce935, 0xa4a01ef76938, 0xea8131faa793b, 0x16a8d1d80193e,
0x14aa800957493f, 0x105e0b940, 0x24a9c20941, 0xb980f6af942, 0x4a0696c00a682943, 0x40012ac82944, 0x10fc07d50594f, 0x75c0f59505950,
0x472543ba283951, 0xe8b4cf954, 0x2d59af6d956, 0x10c7a94801957, 0x10a7749182958, 0x10665402ed959, 0x17900064af95a, 0xa8b32168358395d,
0x40000000000000000784965, 0x21be30801968, 0x1d1eeb003969, 0x201aa7a300196a, 0x11eeb200296b, 0x1040bd90396c, 0x2ad043180196d, 0x546002128396e,
0x20aef00196f, 0x214ac2c970, 0x1d2403c22c971, 0x800003b8f700a7bc972, 0x40000347bc81a7bc973, 0x1782fa002974, 0x1280036af975, 0x15282e402976,
0x29000c2d1977, 0x5d4a01da9b82bb251978, 0xc8f71a02cc978, 0x42d5174390fd6a3979, 0x200000000000000177fea2e87204ef097a, 0x10515202cc97a, 0x6454bb8170e7cc97b, 0xc818a30a927cc97c,
0x42c51bf966cc97d, 0x14972900097e, 0x858a37126cc97b, 0x858a9126cc97b, 0x4ec28544a8f7aaaa197f, 0x10b15202cc980, 0x1020f51aa5981, 0xfd964025cc983,
0xceac05cc984, 0xa46bd80ea53985, 0x1057d16021c989, 0x21090dec0198a, 0x6e4d95021905cc98b, 0x22f569905cc98b, 0x7569905cc98b, 0x109e4942148598c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x13b9365d7a925af098d, 0xd81eac3201cc98e, 0x191efa00298f, 0x86ead201cc98d, 0xead201cc98b, 0xa40fa40d3c98e, 0x7c70ddd6d990, 0x82bfa405cc993,
0x7d555cbd5850994, 0x20000000040004c850995, 0x15152a002c940b4c99d, 0x83a8e901eacc994, 0xaa94d2b829a5, 0x206abe92556faba1309a7, 0x10751d2030cc994, 0x10751d201cc994,
0x2a274ec28fe2abcc9d1, 0x1908f408019d2, 0x858e902fcc9d1, 0x10b1d201cc9d1, 0x1000001e1e76d4e9a5cc9d6, 0x20000001a76d4e96d0cc9d9, 0x413ceda9d03cc9d6, 0x8279db5201cc9d6,
0xa858529b0cceb219d9, 0x1000002d643fdb4503cc9dc, 0x109731d201cc9d6, 0x8b731d201cc9d9, 0x1731d201cc9d6, 0x4fd43adaa41503cc9d9, 0x4fd43adaa4503cc9d9, 0x941c8e9d03cc9dc,
0x4ecc73ada81d03cc9df, 0x3aaef5fa403acc9e0, 0x13b577afd290e5dc9e1, 0x83c8e9d03cc9dc, 0x1f00c4c9e1, 0x856b4863d121c9e2, 0x27e3fd2dd01cc9e3, 0x749254a1ad1bd9e4,
0x3be3d02dacde52519fe, 0x10791d201cc9dc, 0x15d01f4a401a21, 0x8000013e929ed5293dd2a1a8c, 0xa803e4ea5ab8, 0x191d201cc994, 0x100db5201cc9dc, 0x2011d201cc9dc,
0x5d4498e9245cca21, 0x54498e9245cc9d6, 0x108b2524859eb, 0x1d01e4a83a21, 0x4fc7fa4304cca8c, 0x458e9245cc9d6, 0x8e9245cc9d6, 0x8f1d201cc9d9,
0x75c7140db5cdd2a11a19, 0x4f473af81d03cc9df, 0x8d1d201cca19, 0x26e154084030b21, 0x11d201cc98b, 0x2000000000000003818e902d979dc, 0x54cd9b7e9df, 0x3a023a4030b21,
0x9da80d914c10aabbb2f, 0x1b0131d23c850b65, 0x2763d478f23fdbb69, 0x100000000001e14e9d470dcf2e2daeb94, 0x3aa6705ed521abb251b95, 0x8000000000b008ec1356a46382b98, 0x14ae8f6aa00ef2a805b9d, 0x16e8fea00eb550a81610b9d,
0x13d1c00e4a540612e, 0x16a801ba5b60714c4bb5d2, 0x4000000000007b7c7d509dd0edeb4e6a31c4bbba0, 0xd830fa523c850b95, 0x84cfbb6a3b749d9f4b9d, 0x1b031d23c850b65, 0x1b031d238d0b69, 0x1031d24c830b94,
0x49061801b95, 0x36063a40610b9d, 0xda5212a85ba0, 0x1b03b6a4030ba1, 0x36063a4030b69, 0xc82cbd248a0bba2, 0x868e9f58b0ba3, 0x8000005a6414c81ba4,
0x86fa5248b09d6, 0x10d1d248b098d, 0x1905d04862b9d6, 0xa803dcd62bba5, 0x21a3a4030558, 0x1000006e0a02d819d6, 0x17050146db9d9, 0xe82f01642dbba6,
0x9808e95505ae9d1, 0xac818e1b9e422aeb21, 0x1090535071c2abbba7, 0x176a55474ccaa85aea19, 0x11d23c8a10ba7, 0x11d23c8509d1, 0x11d238d09dc, 0x23a40830b21,
0x858e90a4592abba8, 0x5461ef8e6423385ba9, 0x2eab22c368e6c50fbbbaa, 0x8b00524ae2a546bab, 0xbf4feb5539ce6c66aebac, 0x11201e8af001bad, 0x476db52303f0baa, 0xc81cbd21485bab,
0x1031d2303f0baa, 0xfa5205f0bac, 0x10a01a90e86104baf, 0x5418161833be12ac7bb2, 0xdb5205f0bb2, 0x11d205f0ba8, 0x42e55690a7427bab, 0x200000000000000000000b057d004ea5bb2,
0x23a403098b, 0x10bd06529610a19, 0x10bd06528b0a19, 0x292d624d2f936bab, 0x10fdc01a15bb3, 0x6c294c6efa14dbb4, 0x81d06528b0a9d, 0x1d06528b0a19,
0x82376801a9d, 0x10dd0648b098d, 0x1d0648b0a19, 0xb8f7d048d09d9, 0x10bd4808d09d9, 0x2e0000000000000000780bbab, 0x83aa65ea992801bb5, 0xd94016412801bb8,
0x3a0c030bb9, 0x1900264ea5bba, 0x150d1e3c850bbb, 0x10d1e3c850bbb, 0x3aad92bbc855481b9cbbd, 0x3207e77aa5c6b9cbbd, 0x11e3c850bbd, 0x11e38d0bc1,
0x6c7501ab2a96dbc2, 0x5c15c000bc3, 0xe8f703d25bc4, 0x82404766cf, 0x19051e054f0bc5, 0x1051e054f0bc5, 0x5c77f94c12b930bc7, 0xe810b367e85d7976abc000104,
0x1d021644e85d797f1a5c000104, 0x20a3c0830104, 0x10c0b601fc2781efe193385, 0x23c0830385, 0x7c1ec083fa40172f707fd, 0x87e0eae041c71c789dbf70bc5, 0x19060edb05fc09e1f97bc8, 0x1b020fff628652577287bc9,
0x3e0e2c1db638f1ef707fd, 0x7c0041db638f1ef707fd, 0x21f8489076db556dd47609d7bc5, 0x21f83d8100990ca421287bca, 0xf80080bb6c71e3c50213, 0x1f0010176811e3c507fd, 0x80bb64939205f07fd, 0x29076d82a7f249e1f97bc5,
0x1483b6c73923c50bc5, 0x41ec763de923c50ba1, 0x83d8ec73923c50ba1, 0xbd60ed1d542abf609d7bca, 0x10000000001ac1fd6fd4aaa155fb1ebd7bca, 0x10176813923c507fd, 0x11aaad2801bc5, 0x10000a02eaafe3a9566747850bca,
0x4505854ad494154cb63bcb, 0x228355d56eda95082a98450bcb, 0x130be950013cbcc, 0x8000501768190e3c50bca, 0x4ec9585b054bdbbcb, 0x32e0002a53bcd, 0x100000000000001dac0e125d65bcf, 0xb40dd963c50bd0,
0x10176811e3c50213, 0x83aa6c71e25c507fd, 0x83b6c71e25c50213, 0x1076811e25c50213, 0x41ec7248f0eff07fd, 0x1076811e3c50213, 0xb40975e3c507fd, 0xb6c71e1e4507fd,
0x16811e1e4507fd, 0x16811e3c50213, 0x10a0f22d5408017fd, 0x8760a5a594d4ba1, 0xb408f12df0bc8, 0x47772f1e1ea10bc9, 0x5b72f1e1ea10bc9, 0xb6c71e24e50b2f,
0x16811e24e50bc9, 0xb6491e24b0bca, 0x476d508a0abb251bcb, 0xd8c08f125cca98, 0x4091bad9edad9b61355b2c59550bd0, 0x4025d6ce56ffd52761355b2c5955012e, 0x56ce56f4fd5276135508a2caaabb12e, 0x40101305019f304ae38d,
0x36149c2900438e, 0x800272165d53a139f304ae38d, 0xda9cade98cd4b635508a2caaabb559, 0x1b1811e24b055d, 0x251ffe426e4230960, 0x9d4aaa0f524d550a98, 0x119555e3dfc1595db90a98, 0x46550ec2ce8b213990a45,
0x2a03eb77d1eecb27, 0x16811e24b0960, 0xcb80282a73ef0a45, 0x24a94c0a98, 0xb408f905dbb98, 0xfa4017ea1cba1, 0x16811f20b0a45, 0x805852b7721cb98]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x20401ea15bc8, 0x363023c03055d, 0x2d023c030213, 0x1000005c9ca0355c7f0960, 0xc96b1ee10d0a45, 0x19051ee10d0bc9, 0x114b504e18a3bca, 0x2f5096a08010e2e8,
0xa8d50a800b542e9, 0xb9e7215d6ff427249549f3, 0xc92d1ee1a102e8, 0xc92d1ee0d09f3, 0x19051ee0d0960, 0xdabf82f35a85dd5e9f3, 0xdf95d60ad406109f3, 0x2a0803f0b51,
0x106b1ee05909f3, 0x4fc33abf1803970bd0, 0x106b1ee0d09f3, 0x10d1ee1a10bd0, 0x10d1ee0d0bd3, 0x1000003fd75414a8514c7f0bd5, 0x205a3c030bd6, 0x3ea766335a905cea5bd9,
0x23163c0610b06, 0x21a3c0610bda, 0x211a3c0430bdb, 0x1f79d2b80df92dbdc, 0x211a3c03055d, 0x3ebaa0a55a91c7f09f3, 0x21a3c0309f3, 0x8000000000000002a9a47908170d4cb63bd3,
0x130e63c030bd5, 0x190721c030bdb, 0xd8b1e0c3f0bdc, 0xd8b1e05f0bdc, 0x1755707276d092d5d93bdd, 0x8b1e05f0bd3, 0x4066555210bc77bd5, 0xe871e105f0bdb,
0xe871e05f097c, 0x10a5a950013cbdd, 0x851e141f0bde, 0x851e05f0bc7, 0x1051e105f0bdf, 0x1051e05f0be0, 0x11e05f097c, 0x2a060850ba8,
0x2063c030be1, 0x36d525408432a63d5f2be2, 0x36142030be2, 0x23c2030933, 0x23c030be3, 0x1080b2524dbe4, 0x98fd53050459550b39, 0x8f0987f045d50b39,
0x3a7b852f2524dbe5, 0x2b2b15aa4b456dbe6, 0xeac52cab75a9d6dbe7, 0xea4032524dbe8, 0x87987f045d50b39, 0x1480614dbe9, 0x4004f1aefda4dd43f9a3caecbea, 0x3a0ab6fadc5d50be6,
0x7c0c3fadc5d50be7, 0x8043fadc5d50be5, 0xc9673000be6, 0x10087f045d50b39, 0x19d05a80129cbe5, 0x76c2e3d6805cbe7, 0x3b614eb541a529cbe7, 0x46d684867992dbea,
0x1d5a74de2a863d929cbe7, 0x1d4800352dbeb, 0x1d1e6f6ca863d929cbe7, 0x3a785aad1ac1929cbec, 0x27b75228679552dbee, 0xe810aadbe08150bef, 0x859a940823cbbdbee, 0xe80aadbe08150be7,
0x86aadbe08150bd3, 0x268a73000be7, 0x42dce658679552dbef, 0x10d50fe08150bd3, 0x1768ba6ea976413cbee, 0x19000b92dbf0, 0x1d0d2ab1b433caadddbf1, 0x42d4caa3a863daccbf1,
0x4054d4e9d1cea5bf2, 0x10000037b34aa6fe36863fccbf3, 0x764ee4a5306be08150bf4, 0x1345287e08150bf3, 0x201287e08150bf1, 0x2010fe08150bd3, 0x94382a8670e9bdbe5, 0x37a778281dd5d30bec,
0x8582a863e9b9cbe5, 0x100a83f042bdbec, 0xd80e80a6dcbf1, 0x10087f042bdbe5, 0x5ca2bb80a92bacbec, 0x676d277d28042d1bf3, 0x262a65f433a9269aacbf4, 0x26282fba73a9269aacbf4,
0x805c0ca862f9aacbf4, 0x2331d251bf5, 0x2010fe08a10bf4, 0x2b0a6a71bac8f7a1f0bf6, 0x81e987f05cf0bf6, 0x87987f05cf0bf7, 0x42cd5c4a920e9aacbf8, 0x10087f05cf0bf7,
0x5458169555bfb, 0x216722ed7a9555bfc, 0x290c2d001bfe, 0x640792ba597bff, 0x207032a5fbdd55930c00, 0x85e8bbad5dd955591c01, 0x201703e0850c00, 0x2010fe0850be5,
0x10000000654a6db4ea5bf7, 0x541f836d5b0ba9, 0x230e6babd5f5682c02, 0x85d35495ddd57c03, 0xacbe87b6794a92ba597c04, 0x8524ee8093cc05, 0x15772cf56f6df0c06, 0x170335771d7d4ef6597c02,
0x5461ed96d2e83c07, 0x1087ba485c08, 0x10d35771ee8d46f6957c09, 0x2a1fd6f6d5b0c02, 0x80000000000617412801c06, 0x75c0d2e83c09, 0x21fd6f6d5b0ba9, 0x9a601e4a9d91c0a,
0xc8fcfd1f57dd2b7b0c0b, 0x47e4b83d5f7dddd37b0c0b, 0x12addd23c0d, 0x8c3b83d5f7dddd37b0c0b, 0x1b700f1cc0e, 0x1703764dd91c0f, 0x12ab865fb2acaec89930c0f, 0xac075d01b0c10,
0x2537dcd595d99595dd9930a1c, 0x21ff7dec1b0a1c, 0x16803ca51c0b, 0x17080f1cc0f, 0x20d7ff5ec1930c11, 0x4323d005cc12, 0x20d7ff5cb930c11, 0x43fadd47b0ba9,
0x21fff5cbb0c02, 0x8d504a1255a15c11, 0x17a5f414aca9747cc13, 0x43fadcbb0a1c, 0x177016a683aa1, 0x87f04bb0a1c, 0x55c60ca925512fd0ba9, 0x5d4668520a8765ccc02,
0x250eb60850c14, 0x150aa6e195daadd9ecb0c15, 0x42b841aadd9ecb0a3d, 0x45841afa66cb0ad8, 0xa8387556830b9cc15, 0x2d6cfda80d52dc16, 0x8b0835f4c850ad8, 0x252aef643a6641d0c17,
0x10835f4c850ad8, 0x2a3542801c17, 0x2a080ea070c18, 0x2a01dd2aad8326bdc19, 0x835f4c850ad8, 0x2a254aa0ec84b2a9f50c15, 0xa861bf2f52597d9accc19, 0xa86bb52f54b3ee49accc19,
0xa895f2f55433ee5accc15, 0x46af97b2bb2f2e5accc15, 0x87f4c850ad8, 0xedf8031bdc15, 0x2a96cfdaeb5644ccfddc19, 0x10875bb38150a3d, 0x210eb608150a3d, 0x1548bba16cab8e54dcc19,
0x210eb60850a3d, 0x3e0e42a4ac8b2bba130c1a, 0xcab8f0a6d5d655af61cccc02, 0x747edfbd655aeeaa29cc994, 0xe8fdb35655ae4d9aac994, 0x2fa331cd6c2d2524dc1a, 0x10055555553194e55cd4dd49492cc1b, 0x89954b402d20c1d,
0x802ca8fd506a6ead7b7d9ccc1b, 0x4ab2094e4004c1e, 0xb47d50fe08330c13, 0x103d50fe08330c13, 0x130001800aa9ba813a870ba4dc1b, 0x1d50fe08330c13, 0x45a9250359ebca51c1b, 0x25d4c9402d20c1f,
0x45aaaaddc96fc22ac9a1ff30c20, 0x9a10fe08c130c21, 0x116b3e350ddb5a33842d1c22, 0xaaaa654376e4b54eee993b1c22, 0x9a10fe08330c21, 0x12543610fe08330c20, 0xbadfb6f4d53642d1c22, 0xb4b610fe08330c20,
0x4b610fe08330c23, 0x4907b547cc24, 0x14abb9d6f641a92dcc25, 0x210fe08330c13, 0x5214c84003c12c22, 0x6edc32610fe08509c9, 0x6ecf2610fe08509c9, 0x131e57521551d956125a02760,
0xe83ad4fca155f57b96dc73ed09590760, 0x100155296a50039fa, 0x25d02054fca155f54e95d5c73ed09590c26, 0x25d02054fca155f54edabbab8d46d095550c26, 0x4000ba0850c27, 0x12e8102a7e50aafaa76d5dd5c67684aaabdc26, 0x12e8102a7e50aafaa76dd6dc9684aaabd760, 0x12e8102a7e52afaa76dd6dc9684aaabd760]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x1081e5ddc26, 0x6ecf610fe0850760, 0x2e002c94000390c9c9, 0x1d5494d5056c7a6aab7b0357532cb590a47, 0x10b54f7b2354ee1d1bdc28, 0x94f610fe0850a47, 0x1d196ef22ea8325ab9cc28, 0x8210fe0850c28,
0x1501aa03d50c29, 0xbd83610fe0850c20, 0xb8b955790ec24d8cf73299505f4, 0x5cbb087f064d05f4, 0x17812957a68, 0x10b17aa06d76d616952dc2a, 0x100559579f2ddb8ab6a2aacacec9cd9cc2a, 0xb97610fe08505f4,
0x4bb087f047f0c20, 0xa921f6b06c21, 0x12576f540b6fabdc2a, 0x92bb23380a87c2b, 0x200203f27f793b53255d41592cded9cac1, 0x8d0059575aaea8527b51ac790cc2b, 0x8d0501d39396ed4c9b59755cecded9cac1, 0x40874dd1643a1c2b,
0x12e96415424a9849b0a4ea92890cc2c, 0x96ea10fe0850c2d, 0x97610fe08505f4, 0x774c6593bd306d66ceb253eca47, 0x3610fe0850a3d, 0x210fe0850a3d, 0xb47ab543ccac1, 0x1f758e4d5cd52547cb39,
0x200177350e57c9b590543ccbd3, 0x10015555f198e564d6c2952524dc13, 0x10015537569656d5d4950a7b9c301, 0x1023703e0850301, 0x103703e0850301, 0x1030fe0850301, 0x430feee807cb39, 0x101f50fe0850ba9,
0x5ec03a92b27b9cbd3, 0x150fe0850ba9, 0x1755f0014c63be4, 0x19557f6bb94bf6b2ad5ddd5f0c13, 0x250fe0850c13, 0x116a4940d4504c14, 0x10fe0850a1c, 0x53fb2a192a9ee97ca3d,
0x16b67dd520eee31ecad8, 0x546a94d5f05cf0a3d, 0x19549e675d4d53750c19ccad8, 0xcaa4fe7aea6a9ba86e69ccad8, 0xfd800352dba9, 0x2d96aa401c16bd3, 0xcaa4fe7aea6a9ba86e7cca47, 0xaf87a7b66ac8ee7cc94e,
0x15548a7aea6aaaa86e5accad8, 0x6546e2a4d5f05cf0c13, 0x65522a4d5f05cf0a47, 0x5522a4d5f05cf0a47, 0x4f2a35015d654377caaccad8, 0x546a4d5f05cf094e, 0xaf96beefaf5d7385994, 0xa8d49abe085094e,
0x860f590bd50994, 0x151a0abe085094e, 0x2e3764cf5950417c994, 0x800000000000000000000000ca9401d1cea5a3d, 0x2f2ea1a84ddd1cea5a47, 0x26f7207a9ee7ccad8, 0x17f1e7dd4177591c2cca47, 0x11a0abe085094e,
0xca9a190e9460850994, 0x1d00abe0850994, 0xa6542cd829cf, 0xaaa65437aea1acf5e49cca47, 0x17016be0850a47, 0x10b9be003a30a59, 0x2002be0850a47, 0x200fe0850a82,
0x33a0850ab0, 0x109b92e37385ab5, 0x4dc97b551c0ccad8, 0x540061283b5b, 0xa859d304a3b86be5, 0x36b639942bca5dc1ab9cc02, 0x3e0850a47, 0x2d285a3c02,
0x277f7a15085b9cc19, 0x40256eacea955213c1a, 0x118097412e87c20, 0x6dca1a542055dd4bc23, 0x1b70f2155d6a4154fdbc27, 0x1052857755575542a0dababc1a, 0xea87dd2a82a070c27, 0x1d0d3ba556aaeca8f0c28,
0x217e3bcba7cf0c1a, 0x14850a74aa5030c28, 0x8658abbaaaa50830c2c, 0x42fc779748d0c1a, 0x1b586a4807c20, 0x42724376a995d4830c23, 0x6c054376a9555d4830c23, 0x858579748d0c1a,
0x80f79748d0c1a, 0xa964155338f0c23, 0x5d54c005d65ba3dbc2c, 0x8695ef2e050ae0, 0x19069284d081c23, 0x10d06f2e050ae0, 0x250692807c2d, 0x1b50816f2e050c2c,
0xfcaed4bfddd6c830b94, 0x20bfddd6c8610c2e, 0x74a0f2af6c50c2f, 0x5ee00edb5c30, 0x1b50582f2e050b94, 0x1b0782f2e050b4f, 0x106ddaebbcab654f0b94, 0x10782f2e050b4f,
0x1b4ebbcab6c0ccb94, 0x100000057f0af2bef2aa2faec27, 0x101ef2e050ac1, 0x876b9241a87ae0, 0x1507f2eee9655564e10ae0, 0x4eef4a892e83b4f, 0x1314fa10aea6765556470b94, 0x217540ea800081c27,
0x85d51aa00021caecc28, 0x173c60001caecc2c, 0x10036e020001caecc2c, 0x3f6ef32d0dfbe47aa1caaaeb74, 0x217e51bfad65e10ae0, 0x420aeeea565427b94, 0x42c31bfaf5e10ae0, 0x20930feee96655e10b74,
0x26f1bfaf5e10b74, 0x40d1bfaf5e10ae0, 0x834943a085741b74, 0x200005f9235929f9d82ab2b2aaa5c2e, 0x200005e992350ff9d8333b2a5c31, 0xab834a83a155541c32, 0xbf8be95007c33, 0x100aff74b32afd50c2e,
0x100000228006c34, 0x100002c38d64a7fbb3aab2b2aaa5b74, 0x85d5a09d92c830c31, 0x200000de80bd7b33b3b2f0c31, 0x100000132101c081c35, 0x407bfaf5e10ae0, 0x4360dd6e0c986b23bdb74, 0x36069badb832a1bdb74,
0x840f7f1de10b74, 0xa41e9481c2e, 0x92a590523c31, 0x80f7f1de10c36, 0x1000000458215952cae81c37, 0x4000027f45099dd9081c38, 0x20000035303042b2b3b2baa992dc38, 0x4000006e01856567642a0fbdc38,
0x400003c090bbbb95ed41f0c38, 0x55ddc04933ba5c39, 0x1198fd2807c3a, 0x11432807c3b, 0x6e5c5836eefa9595995d7c3c, 0x175d6f8f4a4c9295b0c3d, 0xbaeb406df764b2b295b0c3d, 0x6f4d602773d1cf0c3d,
0x6f4c16773d1cf0c3d, 0x215517a50eea56542a5c3e, 0xb852a5494687470c3f, 0x6fc1677f1cf0c3c, 0x40012048900705013fd478181c3d, 0x6f41a77f1cf07dc, 0xd81277f1cf07dc, 0x81277f1cf07dd,
0x80f7f1cf07de, 0x5ad4aa80d55f280aea806b74, 0x43daabbffa9ebaa5902b20aaec2f, 0x2d4aa80d55f280acaa82412c36, 0x2d6a8280aabbfdaaa96aaaaa5902b20aaec2f, 0x132e74b9004c38, 0x2aa034959d2e64dd04c3c, 0x1901d2fe050a0c,
0x19b0192dc2f, 0x2e199005aba9d7c3d, 0x100000a08006c3e, 0x99c3d4afe050c40, 0x19064265fd061495deff4150c22, 0x1db93f027952974e7aef061e, 0x1db93f027952ece9cf45061e, 0x1db93f02f52ece9cf45061e,
0x4fe640e1ce81c22, 0x4e004c840755002c41, 0x840b3c832190ec01da87c42, 0x21320b20aa8643b3e5542dae81c42, 0x13075503dc201aaaaa8581c43, 0x3b6aa7e05ea5d90cf45061e, 0x76d54205ea5d90cf45061e, 0x800000f53255096ef6681c42,
0x2766ea999d5990ca50cf5410c44, 0xaa81a6eba01aaaaa8581c45, 0x2a06caeea64a1aaaaa859810c46, 0x76d26b2bd4a50cf450c44, 0x13a43d4afe05061e, 0x4ee69b358001c44, 0x801600327f76d08da3f075b0c46, 0x155012b201aaaa8781c47,
0x15501a6e01aaaa8781c48, 0x376a5539dea5d90cf450c49, 0x95a76b3361a53e81c22, 0xacaca932a6a4afbd7c4a, 0xa43d4afe05061e, 0x32039ecd73f5525486c22, 0x472d132b2772bebd91c40, 0x95ed0a424a87c49,
0xa43d2fe05061e, 0x36753ff54f2b2772ba6b955c40, 0x255972575c3952cae81c4a, 0x80e97f48d0c40, 0xc800fa115555564187c212c4b, 0x14aa80e3aa84aaa38525240ec4c, 0xb54094a852151d555542fc50c4d, 0x5a16737fb0b0c4a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x6d6fcbaaaba29deec85215c4e, 0x5a1697fb0b0c4e, 0x3b2394a8329d4df0c4f, 0x801600ab2aa19dd0b2c8322aec50, 0xeaa8675547559529656f22aec50, 0xb42ce6e7a050c50, 0x1001c7a55aacd95b3e75b0c51, 0xb42ce6fe050c4a,
0xa949528a92a45c50, 0x150952a00215c51, 0x64a3f52fe050c52, 0xc942d2fe050c52, 0xb42d2fe050c4a, 0x5e5540133a85c4e, 0x96c32cbdb2d97c52, 0x101d2fe05061e,
0x8322eac075b0c4a, 0x13dc9d954774b6455b0c4f, 0xc8729284d081c53, 0x1dbfbdd249555c54, 0x3f2a70f7f58b0c4f, 0x1d3c13bbc9cecd63c37, 0xcc9b807aeba9d7c55, 0x7f4e1efe050c4f,
0x254ca5deec26849b0c54, 0x21b7994821498e649b0c55, 0x54905c721d1565211cc56, 0x2bf90f7f58b0c55, 0x437f294c9764cfebd5c57, 0x57f21efe050c54, 0x234a80f4081c55, 0x9befbe411802c57,
0xace1efe050c4f, 0xe85d005cc58, 0x2199b383a9d2dc59, 0x1000000000000b28008080001c5a, 0x41928295015342a3aa835208102a8, 0x3b22ceef2284102a8, 0x2ad5052ce1cac8a10381c5b, 0x81e3342a1cac96afe298cd37bc5c,
0x9ad502a1342a1aaaca8210381c5d, 0x4d6a8509a150d556541082d581c5d, 0x16849a150d556541b7f19657e12dbc5d, 0x8c4869252d64035a150c5e, 0x15089505524a3aace800810c5f, 0x2d002d5565554aa10766567a12dbc5d, 0x8013b36b32a0841779147650301, 0x8c4848216b204ea5a150c5d,
0x2107f9407d0dade4e515a12c5f, 0x1081a5041f423d7793ceea5a150c5f, 0x20000000e000821aaceabeebbc9e776fda150c5f, 0x11212f0cb592caa3ea5a150c5e, 0x20000000e000821aaceabeeec9e776fda150c5f, 0x4a005dd2a805c60, 0x420082085aaf74aa3ea5a502ca, 0x3b22ceef228102a8,
0x26bfa4a1d0429d7301, 0xac0637f58b0c56, 0xf8652acd5b0c5f, 0xac057f58b0c61, 0x1580afe050c37, 0x4e303a6429d55c62, 0x1b1bf8a56a52d6dc63, 0xba8f6452b532bad6dc64,
0x16e9a56a96422adbdc64, 0x5b7625bbb3aa2adbdc63, 0x80f7f48d0c1a, 0x2118b3bfacd5b0c40, 0x22ac1b7d5b3a984c62, 0x115609dfceb2d92dc62, 0x4f3bfada15b0c63, 0x118b3bfacd5b0c40,
0x4f3bfacd5b0c62, 0x20f3bfacd5b0c63, 0x101efe050c1a, 0x109fa485c40, 0xa821bc0016aa02c62, 0x10035d3eeaaea805c63, 0x2a9550c300d565541aaa181c64, 0x640052c943c0ec65,
0x292802c662c66, 0x40075294b509546c67, 0x1f006cfa94b2b93740c68, 0x10000000000000000070050eafa9c0abbefaccbf0735, 0x74086af9e3dbc69, 0x80dbc6a, 0x2e590046509c10c6b, 0x321a93aefa509c10c6c,
0x277f60ff5284b212bc6d, 0x657ec570a24a3f0c6d, 0xf81952579410c6c, 0x554bf00637904, 0x2e792c50adefe3d30c6d, 0x644952579410904, 0x80952579410904, 0x114007597c6d,
0x270400ee5c6e, 0x27224006c6f, 0xa520b4f81c70, 0x292a8496564fc637c71, 0xe940c72, 0x100000000000000000b3547ad64d3f2fc73, 0x209d4a9ac250fba6826c74, 0x292a943dccf8237177,
0x292a85dccf8237177, 0x200000000000000001c7bc71, 0x800000000000000005a4aaa90c2740c75, 0x292a815dcc9e37c76, 0x171bfa9e13cca8d237c77, 0x800000000000000005a4aa3f6e7747af1c78, 0x33212a96ad1c8b637c74, 0x292a85dcc9e37177,
0xb667413f57c74, 0x26a85dcc9a637c74, 0x9209d4a99211bba6826c76, 0x540d085a60d9435555d3cbed4c77, 0x26a85dcc9e37c22, 0x1341f6a15bd7777c74, 0x11dca170aeaa15d6dddc77, 0x89951565402c83c78,
0x22d4950a854e9f5347c79, 0x40000ba50c7a, 0x815d4a4c50006c7b, 0x86000002a990c7c, 0x1480abbbb21316c21fa502c7d, 0x2dd481086523840099590c7e, 0x139d47edaeaca37279, 0x40eaa52016d6c7d,
0x10724841e4102c7e, 0x13547edaeaca37177, 0x5410ff080f50420640279, 0xbe93ab2528001c7f, 0x2a0801417750ccbea7556abb7a31c80, 0x8595592941c206c81, 0x1504002b27a1b955997d4ea9e73a50c82, 0x26a8fdb0aca37177,
0x105e28c15285c80, 0x1514322415285c83, 0x17dbba809565543bfa2c84, 0x529716553f51940c85, 0x4d5012a9baa9ca37c84, 0x2abbd5012eaa8473a2c85, 0x270dea80dd9adacaf111f, 0x26dac2bbaa9ca3b2c86,
0x27bd5012bbaa9ca3b2b8d, 0x27bd50bb0aca3711f, 0x41d50bb0aca3711f, 0x108bd905b8d, 0x3fa10b2eaa8754a51c85, 0x20e80fc0c86, 0xaaa52033aef2abeeb6f1c87, 0x4d50bb0aca37c88,
0x32e5c874d832777c89, 0x6f53a6769da54ef1c8a, 0x13deab893bbaa8554637c8a, 0x13dea8f3bbaa8554637c89, 0x273a8f3bbaa8554637c89, 0x4e7502bbaa8554637c89, 0xdea84faf546e5c8a, 0x3279f51d37f6add7d793c8b,
0x139d479f5565dd4637c8b, 0x4e750bb0a4e37c89, 0x8000000307a1a855546336c8b, 0x8000000000000006aa97f51f435d955959bd736c8c, 0xaaa5fd47d0c32aa6ea3d736c8c, 0x10000000000000006d2551f435d5555959bd77c8d, 0x4000000000800712124864070806c8e, 0x8000000012000c001edf5dfd4279cd5e74dcfa257a,
0x149540aeeab3aa3d7757a, 0x4d50bb0a4e3757a, 0x8000000000000005bd51e7d047a31c8b, 0x6f5473f54a6e3d77c8c, 0x65c33e0bb4ac0c8d, 0x655afd01dd035fd7d1c8f, 0xec9e7c0f6cd5f23d77c8d, 0x4e750bb095637c8c,
0x7c33e1a92bc0c8d, 0xeaa9e7c0ecedd7a3d77c8d, 0x64e750bb09e37c8d, 0x4e750bb09e37c89, 0xca642a7a6c2abee3d77c90, 0x2aae37f29c5954d3a2c91, 0x5552fe5eb46b32a69d77c91, 0x1000000000000000e5c6fea3e9eaa379bd77c92,
0x326a85d84fd77c8d, 0x10e423eeeab8554a37d7c90, 0x42b212a8fba5a47a2c91, 0x6dd3ea392fab32a6e3d77c92, 0x11a91abb2aaef2770fc93, 0x8df39640a16807a2570, 0x26a85d84fd77570, 0x4d50bb09e37b31,
0x4d50b59e37b6e, 0x42e01264eee2c8d, 0x41d51e70a9ca37c74, 0x6fca5081b7683c77, 0x41d51e70aca37c77, 0x86fba1fbd9d19d676552f25571c90, 0x10000137ad0c86d6d74fbb6356c0c92, 0x4d51e70aca37177,
0x83aa050a9ca37c74, 0x83aa050aca3711f, 0x93ab212a80ce967ca9712e3, 0xcb838c6b597c74, 0x5c5b752dd1c84, 0x9aa050aca3711f, 0x6f561be381c87, 0x273a82eda3d77c90,
0x4e75015a3d77c92, 0x46752c87c93, 0x273a8f3bd9e37c94, 0xac363fcfe5a3f57c95, 0x2a73a8f7cb4637c95, 0x2d3801c0c96, 0x4e7502bd9e37c97, 0x9cea0509e37c98,
0x9763fcdd33a3d774c99, 0x2286a487c9a, 0x5beea3fcdc333a3d77c99, 0x4e3cebb33a9d7c9b, 0x271f7a955d9bdd4c9c, 0x2000000000000003a864320f6d455d9bd77c9d, 0x1535479c332fd77c92, 0x151dd479d7665e37c99]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x800001aa1039cfe6564152dc9c, 0x1769ebc857f065ee5c9d, 0x2a3ba8f38665e37c9c, 0x1535479d7665e37c99, 0x2a6a8f38665e37a31, 0x54d502bd9e37c92, 0x11dd4785d4ecfd77c9c, 0x11dd4785decfd77c9d,
0x40000000012000000c9908001c9e, 0x1354785d4ecfd77c9f, 0x1354785decfd77570, 0xca4ba2c558c0c9d, 0xbb6dd4b29d7647f57c9f, 0x23ba8f0ba9d9e37c9c, 0x23ba8f0bbd9e37c9c, 0x832aa3ccc9d76427795757a,
0x26a8f0bbd9e37570, 0x2ff750164bea35557a, 0xbcaa3cebb33af752bc77, 0x26a8f3a9d9e37c77, 0x26a8f3bd9e37c94, 0x4d502bd9e37c97, 0x1000a00000000000000000b3ba8f3a81bf0afc9c, 0x2a6a8f3ae9e37c99,
0x54d51e709e37177, 0x9415a28c0c22, 0x1000000000000000000d9dd479d4a59bf0afc9c, 0x4d502ae9e37c99, 0x9aa0509e37177, 0x2190976fbfa503c98, 0x13547acecfd77c9c, 0x26a8f59d9e37c77,
0x1000000000000000034cea86832fdb5c9f, 0x13547b6cfd77c90, 0x26a8f6d9e3757a, 0x4d505d9e37c77, 0x4d504e9e37c73, 0x400000000000000002d2551d36a484f40c90, 0x800000000000000005a4aaa2c1cf40c99, 0xa9aa029e37c90,
0x9aa029e37177, 0x1bd90748e647c73, 0x2bbd94838e6523c95, 0x459dbe0f21546c9c, 0x54e750dab396940c9c, 0x4d0938b3a56ca0, 0x2790f20022940ca1, 0x15d52a4c5002540ca2,
0x9203737954ae5642caa9228450ca3, 0x19537954986555646a9a28540ca4, 0x20878cc7df9b875002ca5, 0x2a73a86d6cb4a56c82, 0xaa9a1d016ee12ca6, 0x87ad5261955590aaaaa55d5175540ca4, 0xca541b32760f44ea806ca7, 0x54e751fa1142a37158,
0x2d96c9401c54ca2, 0x2001d295e813a282ca3, 0x21ef48e74054159517640279, 0x42eac96654b004ca1, 0x36bf2752f6756565bb2d2ca4, 0x10ea68400e452ca5, 0x804aca9a84ea3aaaaa654feaab2d211f, 0x54e751fa114a3711f,
0x54e751ed14a37158, 0x2ae32aae9ed3f940279, 0xb437e5550e8aa318ca56c82, 0x432a15506ca5c02c806c95, 0x10ca8640f6b2773bd3fb5b2efcbf4bfd3d0c9c, 0xa5ce00ac9df564fed6c2b2a60f4b97773d0c9c, 0x16a7554a009d36ca4, 0x54d51ed14a37279,
0x15021bed200c82, 0x1539e46a9bfb3a2c9c, 0xdcc85d55aa3bb48e455f0c73, 0x2b0baab55b77a6fb27795f0c73, 0x2a73aa8db0a5d77c9c, 0x577aaab0c0f94091f, 0x2a73aa8dbb29ca37c73, 0xa9cea16114a37c73,
0x54e7551ba0ca3791f, 0xa9cea0b14a3791f, 0x15495407dcb3e5dd42e3, 0x263c2903c89, 0x540a82d50a5a5557c9c, 0xa9aa16114a372e3, 0x55295787c17c0c73, 0x2a94abdeb18dfc0c73,
0xa52b4f801c88, 0x2012a41940904, 0xa52b1f411940c6c, 0x2a9bb557bd62940c73, 0x2a92ab65be04a37c9c, 0xa9aa0b14a372e3, 0x810b8efc0c506c73, 0x42a2c840c506c9c,
0x4d51ed14a37ca4, 0x33a1e19583ca8, 0x14941e1183ca9, 0x10153e31940caa, 0x175295437adcc6aebd7cab, 0x9aa0b14a37c6c, 0x10000012a2caa8b6b98e546bc97, 0x1539d436b5cb277d7c97,
0x1539d436b57277d7c8d, 0x2a73a86d6ae4e37cab, 0x54e750dad0ce37cac, 0x2000000000000007553deaee8e7d046ee2cad, 0x4000000000000016a53bd5591f5def53237d7c8c, 0xa5c0d2a85cae, 0x5272f2aa2ddef4ab237d55caf, 0x1000000000000005a94ceab20ddef4ab237d55c8c,
0x1000000000000005a9ef5774770e85ec6e5cad, 0x55fce7d5743d77b34637caf, 0x1539d436e85caf7d7c8c, 0x1539d436b5caf7d7c8c, 0x1539d436b56f7d7c8d, 0x8d400e1fc97, 0x2a73a86d6b95e37c8c, 0x2a73a86d6ade37c8c,
0x2bbb33aa2ddef419397d0fcab, 0x800000000000002c064a1aaaaac8181cad, 0x200000000000058012aa8b27361aaaa8781cb0, 0x2000000000000026c290ee9b9b9d86b2bba7046a6cb1, 0x54e750dad1237cac, 0x3fa0b597cb2, 0x15340f3200cb3, 0x100000000000000002d521aaaaac8181cb4,
0x1748614805cb5, 0x400000000000000006a552a86dd0b9bc6e5cb6, 0x8000000000d52a98d5521f94b2a37d7cb7, 0x1571ceaeec8ad0846e5ca6, 0x20000000000000000357f531a872abaed0846e5ca6, 0x2a6a86d6b837d7c91, 0x1bf539b50d14237957ca6, 0x552550c3bf37f32a37d7cb6,
0x40000000000000000e1554872aba077237cb7, 0x552550c3bf37f3a37d7a31, 0x100000000000000001a954c6aaaaa2df8cf2a37d7cb6, 0x6fd4e6d555250c8a1b97d7cb8, 0x2a6a86d6897d7a31, 0x20000000000000000f2d5528001cb6, 0x450eeaa84b505200cb8, 0x54d50dad70637c91,
0xa67540084e3bcb9, 0x195501dcb2ab55f7cba, 0x54d50dad1237c91, 0x95e6e280965cbcbb, 0x13a8ab3e974637cbc, 0x1dff924d2057d7cbd, 0x54e751fa1123711f, 0x82a2ae5e54aaba37d93cbe,
0x54e751ed1237cbf, 0x292a8abdb71237c75, 0x656057d7cc0, 0xa4c6a2afe52aba37d7c9d, 0x15503f6aab55f7cc1, 0x200000000000000000006a4a0cacff6aba35f7cc1, 0x54d51ed1237279, 0x10000000000000009b0cbc6bc75,
0xa9cea0b1237cc2, 0xa9aa0b1237cc3, 0x6ca91fa19781cc4, 0x12bd400846e5cc5, 0x14cea8e9f055747a2c9f, 0x80000000000000001c2aa1550d77410c6bcc6, 0x100000000000000000ba852a1b7cdfee746ee2cc7, 0x26a86d0bb897d7570,
0x200000000000000001750a5436fca4df4675cc7, 0x26a86d3b897d7570, 0x800000000000000005d42950da779d18c0c9f, 0x4d50da771237570, 0x2b4aa8bf04de546355c94, 0x168000000000000000fd5548ff1564e355c9f, 0x4d50dad1237570, 0x4d51ed28a37c94,
0x4d5059c35f7cc7, 0x4d51ed123757a, 0x9aa0b1237c6c, 0x21940c94, 0x2a0403d181ca4, 0x2bb0ca837bf2852a3cc8, 0xda85e7d656dd097d7caf, 0x150b9d436eabc77d7caf,
0xd841549081cc9, 0x150b9d436ea8ef7d7caf, 0x150b9d436e96f7d7c54, 0x8dcceab2a7bbabc85437d7caf, 0x8dcceab2a7bbabc9437d7cc8, 0x1539d436e96f7d7c54, 0xc854d0803f57c8d, 0x5277aab2a7bbdc8555ea6cc8,
0x2a73a86dd0e5e37cc8, 0x800000000016b1eea5284ee3cca, 0x2a73a86dd2de37c54, 0x6f74d6b20ddee4af57d7c8c, 0x2000000000001e01a9d6c9430ac8181caf, 0x54e750dba1237c54, 0x526b0d369c52dc76, 0xa9cea1b40a37c8c,
0x20ac149281cac, 0x3b6129286e5cb0, 0x23c2903cb1, 0x159d455e8ded437d7cc8, 0x13a8a1bd52cb84637ccb, 0x5e1b05ecedccc, 0x2a73a8fd097d7cb0, 0x54e751fa123711f,
0xacea2afcdd2aba37d7cbd, 0x159c0214c9c0cbe, 0xa9cea3c0a3711f, 0x149654bd7bf0ee5cbc, 0x200000000001dd52a8f749437d7cbd, 0x1719555656a17bf286e5cbe, 0x2ae32aacabc2e190a86e5cc8, 0x100000000002b8caaaa1dede7dd5ee5ccb,
0xfaa56417d749437d93ccd, 0x80000000001a91fa33d70c0cce, 0x17195436eab5c37d7ccf, 0x2a6a86dd097d7cc8, 0x4fd4d0803f57ccf, 0x200000000000000007abbaaa1595782904a6cd0, 0x2a6a86ddf1637cd0, 0x54d50dba1237c54]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0x5e3143b0bf86e5cd0, 0x2a6a86d3c77d7cd1, 0x5f2006ecedcd2, 0x54d50da057d7a31, 0xbf836a87ca6, 0xccaa9213ddaba35f7cba, 0x40000000000000000034f7974ea6cbd, 0xa9aa1b40a37c54,
0x2a6a8fd5057d7c8c, 0x2a6a8fd097d7c8c, 0x2a6a8f3c77d7c91, 0x54d51e057d7a31, 0x1000000000000000000034d037497aa6c8c, 0x292a8abd1c35f7c99, 0x54d51e78e37c91, 0x1000000000000000000034d037974ea6c9d,
0xa9aa3c0a3711f, 0x153540063711f, 0x4d50c3457d7a31, 0x1495555556a7bf28c2e5c54, 0x40000000000000000ebaaa550c91bf86e5c91, 0x2b3502e5c99, 0x400000000000000027caa550d5e190a86e5c54, 0x40000000000000000ebaaa550c1cbf86e5c54,
0x9aa18017d7c54, 0xb954aa01e8c154bc91, 0x1354300237c9d, 0x4d503c57d7a31, 0x20d457adfc37d7c9f, 0x5376a0ba0522bcb0, 0x9aa0037d7c9f, 0xba4aa01e8c154bc91,
0x135400637c91, 0x9800940cba, 0xdb9cc0ee240cbc, 0x5ce607728ae5cbe, 0xbcc00ae5cc1, 0x55c2700abc57d7a31, 0x54e7079457d7a31, 0x2ae3825eec57d7cbe,
0x2a6825eec57d7cc6, 0xaa42a015037d7cc8, 0x2a683eec57d7ccb, 0x54d026c57d7ccd, 0x54e704b9c37d7cce, 0x2ae3825ecf7d7cbe, 0x9cd90d34a001ea990c7c, 0x14aa80d90a4a3aaaa8781cd0,
0x2a6825ecf7d7c92, 0x55c2700ad897d7cbe, 0x2a7386aad897d7cbe, 0x2a683ecf7d7c92, 0x52aa0354a928003cbe, 0x54d024f7d7cc6, 0x54e707897d7ccd, 0x54d079457d7a31,
0x5aa06954290a8eaaaaa92bfc50cc8, 0x55c70e4897d7ccb, 0x54d0e4897d7a31, 0x104c00ae5c92, 0x100001a0000000000000000353b77991f54368637cce, 0x54e7048f7d7cce, 0x36af6d3f53bd250c0cd1, 0x54d048f7d7cce,
0xa9a0077d7cc6, 0x36e0429501cd1, 0x2aaab2d0eb948e37cd3, 0xa85ce0971237cbc, 0x11cc00a1fcd4, 0x25980140cd5, 0xa85a1c371237cd6, 0xa85a0971237cce,
0xa9a1c3728a37cd7, 0xd9c014aa87cd8, 0x11e8c3d04157cd9, 0xeaa98755006aa6cda, 0x15b97eae853570826a6cdb, 0x367948e5b302a6cdc, 0x3f270e1bb8435f7cdb, 0x3ef28611bb8435f7cc7,
0x19d2fd9400726cdc, 0x42aa8287b0fdbcb8eaab216864b26cdc, 0xafd9675ea2ab9ea37cdc, 0xa9a50c3770637cdc, 0xa9a1c3770637cdc, 0x21b01c29501cdd, 0xa9ce1c371237cdb, 0xa899d1bed4ef55f7cde,
0x800708aaaaaa2c372d2cdf, 0xa9a1c371237cd7, 0x13aaea840c0aa6ce0, 0x84901d602000eb2a16ce1, 0xa9a09770637cdc, 0x6d61e826f7382fce2, 0xa9a0971237ce3, 0x233c854ff57ce4,
0x542e70e49f637ce5, 0x25255664a01b4b26ce6, 0x2955038f4940e2a84ce7, 0x45acb640e48640ce8, 0x55566767dba0eb4aaa6ce9, 0xa85a1c730aa37cea, 0x1fbd3b75363d1ceb, 0x10000000000002d540e00022aa40cec,
0x82aa2410401e2a84ced, 0xa85a1c90aa37ce9, 0xa85ce1c9123716e, 0xa85a1c9123795e, 0xa9a1c90aa3795f, 0x54e70e49f637961, 0xa9ce1c9123716e, 0xa9a1c9123756a,
0x102159140072695e, 0x1000752806aa54963, 0x21554e7caa5a185290248640cbc, 0x85552812877ab36ab3726b7e569332aaa6c90, 0x2a035455dd5b51fa941fed4cd6, 0x8080a80d4e14a80ca6cdb, 0x2aa0b541929610000cde, 0x2aa1082d59296b2abe9280ca6ce5,
0x2aa0a55067755d566e4d55e5c0c82e7aaa54ce9, 0x40000007552829bab2aeab3726aaf2e56c8e7aaa54ce9, 0x2016b5045c8140cea, 0x52aa0a55067755d566e4d55de40c82e7aaa54c77, 0x2000000380225655d566e4d54a592c8e7aaa54349, 0x45ac8a07242aaa6c77, 0xa9be010aa37349, 0xa9a0f0aa3795f,
0x1000001000000000000eb295049a0035552aa84c77, 0x5459079f637c90, 0x21554e7a5f7bb61bb5495a48640cd6, 0x54105a0a875472f2e380ca6ce9, 0x2a00ed4eda3a8a50781ceb, 0x434aa1755d5556e4d54a592c82e732a6cd6, 0x2053764d2d4e14a80e640ce5, 0x2155414a1dea8e556e4d55fcad266640ce9,
0x7401f43ed802ceb, 0x44b4d298723aaa8dd4aeb365956864074f, 0x21554e5a9c350abe5ed54a00073a, 0x2155416aadacb21aea8006cde, 0x434a25655d5556e4d54a3b2ca8772a673a, 0x43435655d5556e4d54a3b2ca8772a6349, 0x1010101aaa8c5555b4aa965a673a, 0x2d90168ad50416a90074f,
0x5406aeac843d00181cbc, 0x156aa9ec1593b5d686aaaaa9283ec52cbc, 0xab5542f60a95494abaaaaabdc942aa965ec52cbc, 0x434a0aaeaaab727251d95554b2f72a673a, 0x54e7079f637349, 0x2a0b08d40373a, 0x40000040000008000003120d3479929ad14b2592961, 0x2136e7e7a6b66d4c1735fb2c90,
0x20142b3aa84232640aa6cbc, 0x2a7f9d5891237cd6, 0x54ff3a0312375b8, 0x54ff20f12375b8, 0xa9ce0f1237349, 0x10000010000002000000c4834d7020d5043aa65c7, 0x200000200000040000018900f75555dd9032a82bab2a6cd6, 0xa9a0f123795f,
0x15534004e37cd6, 0x26d83dfe552fce3, 0xa9ce1c0ba3716e, 0x80000080000010000006254126859a954ea8640185, 0x2b505e28140cd3, 0x54ff3e01237185, 0xa9fe400e37185, 0xa9ce017a3716e,
0x1539c00e3716e, 0xa8d53c0865b8, 0x1534004a637cd6, 0x1534004e37cd6, 0xa9ba580237ce3, 0x1534380237ce6, 0x1516400e37185, 0x674e4f0a6f2a3bff57c8c,
0x5576c3590b3a3bff593c8c, 0x153400e37185, 0x4002a4c676b55950b97ff4c8c, 0x4cf5d013948c5cc6, 0x16a8293210a94ed547555554bf8f7c50cc8, 0xaaa5541320a852151d555542fc50ce8, 0x1554aa824d0aec854755555d4aabfc50ce9, 0x552aa00a15d90a8eaaaaba95578c10ce9,
0x171f4b0dc3dbd77cc6, 0x171f4b243dbd77cc6, 0x2e3e96487b637cc6, 0x216ce8298e75f7cc8, 0x4d1c219a8675f7cc7, 0xc8a384370ce37cc7, 0x26e96487b637cc6, 0x1734d606194c0cc8,
0xb8f6680237cd6, 0x9a1c90ce37cc7, 0x9a0f0ce37cc8, 0x20ca52ab2b2384d684ce9, 0x1550a19064201aaaaa8581cee, 0x29550501990aa9daae95d56549ff7b9df70ce9, 0xaa55400542bb3aaa3aaaaa8aa18c10ce8, 0xb8e1c371237cd7,
0xb8e1c91237cd6, 0x4d0e1b897d7cd7, 0x2002857674dcc9d56ea55c4dce8, 0x14aa81a52a6741c806ce9, 0x295503495d99d072dd684cef, 0x14aa8165aecec97aadd684cf0, 0x400284a6e5e83bff76a37cef, 0x4002cca864382b3ff76a37177,
0x4a6acc81f202cef, 0x4d0e4897d7177, 0x37b3250e85315c157cd7, 0x376386448ed797cf1, 0x36a168555428ee35f7cd7, 0x3a60057afcf2, 0x197b875a9695f7cf3, 0x9a1c9123756a,
0x85a0f1237cd6, 0x9a0f1237cf3, 0x33a0b7d29c0cf4, 0x76645d0a6305cf5, 0x8ee1c017d7ce8, 0x1f4a80695484cf6, 0x9a1c017d7c4d, 0x134380237cf7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x13400e37cf8, 0x43ba95e813a282cf9, 0x17172ab6eeb50aa83770ccae5cfa, 0x6dc0a152a4dda6b0e5533afd3d7d361fd, 0x521eb48e908004cfb, 0xaa9fbd8417d593b86657d71fd, 0x155d9d075ce17527a2cfc, 0x1553b57bb704c3bf2b2ef2ab7aee2cfd,
0x1553f7b0823d3b86657d71fd, 0x336eeb085e770d5e2cfa, 0x12421f2581cfd, 0xa9fbdbd823d3b8677d71fd, 0x153f70d823d3b8677d71fd, 0x8b55556cea8543ba9ae7422bcfe, 0x2aaa5955d5d555573d4dcaabb6ee50c79, 0x5554b2aba0bee9d4c33bb7d7c79,
0x20cb5764d77287cfe, 0x15552caae823d3a986657d7c79, 0x92a0b9787cff, 0x15552caae823d3b86657d7c79, 0x155f73b0823d3b86657d7c79, 0x2a999085b9aacad7d00, 0x15552cc8742e79ab9542d7d00, 0x2a650d823d3b86657d7d01,
0xb5a073a581d02, 0x1d69414e381d03, 0x1000000ad682f59b70d522bd04, 0x2a650d823d3b8677d7d05, 0xcaafbb665471badee5d06, 0x1555533ceea847aa3772aac0d07, 0x2aaa35823d3b86657d7d06, 0x8000000000000000000006aaeb86c32aaf3b86a37d7d07,
0x1957d72cc85ea370d46e5d08, 0x2a70d823d3b8677d7d05, 0x155b7537b47e570ccae5d07, 0x155d9d5b84295465d77cfc, 0x2aaeeaba15d082548ca37cfc, 0x11407597d08, 0x2a7ee1b0461b86657d71fd, 0x3200237cfc,
0x542e1b0461b86657d71fd, 0x54e1b0461b86657d71fd, 0x54e1b0461b8677d7d09, 0x2e335e852ca37d09, 0x2a655823d3b86657d7c79, 0x4ab20940e404d00, 0xacaadfcacaecc9e4eee5575efbdd01, 0xcae86657d534d0a,
0x4ab209400e44d0b, 0x200aeebb6eb332939550ee86657d7d0c, 0x2a75823d3b86657d7158, 0x54eb0461b86657d71fd, 0x2000000000000000000001aa71c8f3ba8637d7c79, 0x2171c842f3bbb54637cfa, 0x2651c82f51b86a37d7d01, 0x159557d7283653bbb5522bd06,
0x1953ba8413955590bbbb5522bd0c, 0x2a75823d3b8677d7158, 0x54eb0461b8677d7158, 0x2a040722401fd, 0x98000000000000000004c79, 0x5542b33aa190a87f57657d7cbf, 0x20000000000000005954cddda4514abd7cfa, 0x55b276bba150ad7657d7c85,
0xa9d6bba150ad7657d791f, 0x54eb064897d7158, 0x2aabe91cab837516a391f, 0x191fa9d8449bb8c277d7c85, 0x532ad928a90d40cbf, 0x2a748e55c1b8677d7c85, 0x270cbeca941037d7cc2, 0x7f466ae92b410d40cfa,
0x2a748e55c48677d7d01, 0x2a748e55c1b897d791f, 0x54e1a4897d791f, 0xaa8557ecab264aebb4ee5c85, 0xaa85574ed4fd5b31964ee5cbf, 0x57755a55b6d98f277777cc2, 0xaaa855642a7ef9bace84ee5cfa, 0x2a19fb07ab66fbb2f7d7cbf,
0x2a13d83d0eb837d7c85, 0x2a13d83d0e897d7cb7, 0x1952aa95741c9e565e37cbf, 0xcaa54aba0e5472a6ef7d7b6e, 0x3a500aab3add52bcfa, 0xcaaa854aba759d59593fc0d01, 0x32a95bb07ab2afb2b2f7d7d05, 0x151ec1eeaeb837d7d05,
0x5554ab215590f420a5d0d06, 0x5554ab2107ab66eb3bab7df0d06, 0xabfaabad8fbb6a54ac10d0c, 0x15952aaa840c506d0d, 0xabf8ec1eaeeb837d7d06, 0x15706c1eaeeb837d7ccb, 0x32a6e15283db7057df0d06, 0x32aabaaa507a1057df0d0c,
0xa80132aaa152ae87a1952fc0d0e, 0x565556dd7dc32aedf3d70c2e5d0f, 0x151ec1eaeeb837d7ccb, 0x2aaa5555083d0d3727dd06, 0x2a3d83d0eb837d7d06, 0x2a3d83d0e897d7cb7, 0x2a3d83dd0b837d7d0c, 0x56552ab6ea168c506d10,
0x2a3d83d6b837d7d0c, 0x2a3d83d6897d7d11, 0x6460a7d5505d11, 0x5521907ab2afb2b2f7d7b6e, 0x40000000000000001ea90d5555640c57cbf, 0x2190cc873aeeafb3af7d7d01, 0x2a041eeaeb837d7b6e, 0x2a1909b843d5b37d122bd01,
0x106f7509b81eb8a0ebfdd05, 0x107b2736a50f7295a31bd11, 0x15009595539b5d92e9ceed9beb4ee390d11, 0x2a041eaeeb837d7ccb, 0x542083d0eb837d714f, 0x54083d0eb837d714f, 0x54083d0e897d7b6e, 0xeafd86575541bdb837d7c85,
0x54083d6b837d7c85, 0x54083d6897d7cb4, 0xa855521bec2e01cb7, 0x1265c53bccb, 0x174aab42d69bb86e7d4bd01, 0x2a94846f5b8617d7c54, 0xa81064897d7c54, 0xae815d16e01d01,
0x2a19c000840755002d05, 0x802995425155564394b4d05, 0xaa5540ab384322d5555754aa181d06, 0xa45050a55427ef726ba6aa95a02d0c, 0xaa816b00d555542c7d0d0e, 0x154aa8285293f7b935d255555754aa181d06, 0x36a50f0ee897d7cc2, 0x29550074dc201aaaaa8581d06,
0xa55417577642b089555554e8f6d6d0f, 0x14aa8285290dbc989555554ea876596d0f, 0x552aa0a032ab6eaa767aaaaaa7555caa977bd11, 0x52aa059c0b0806d12, 0xb5a01e0c01e4a00d13, 0x36a50f54e897d7cc2, 0x36a50f6e897d7cc2, 0x2a50f6e897d7cc2,
0x15502d601aaaaa8581d11, 0x54036e897d7cc2, 0xa8064897d7a31, 0x8018eab6ee08d95002d0f, 0x217583d0e897d7d09, 0x8c2a91f567e54b32a37777d13, 0x7d755520d67cdd32f7d7d13, 0x1590aaa423995951f7237d14,
0x5755520d67cdd32f7d7d13, 0xb855520f7cdd32f7d7d13, 0x4204268ab27dcbd14, 0x20000000000000000e421aaaaac8181d15, 0x42083d0e897d7d13, 0x13ac1fad6f7d7d16, 0x10000000000000002c7aaa06e945d7d17, 0x420836e897d7d18,
0xe85cae866a17d7d0a, 0x10000039975992d55656575dae17d7d19, 0x219f918400d46d1a, 0x554018ecbe52d643554190d1b, 0xc804aab2b3e950006d1c, 0x2f480001c802d1c, 0x215543552b2b2a01caa80644d1d, 0x42aa802deccb965272aabb7b3baae17d5b0c6b,
0xa8071a9252d6435a50d1b, 0x2155401546e7376f2b959d751461db390d1d, 0x82aa00c76550cb86aab3a551554590d1e, 0x8018f36ee08d95002d1f, 0x215541c3595d7046aaaaa806d20, 0x250554016f655765c355555d2acb554590d1e, 0x12c95c1e875de57d7c6b, 0x2592b83d0eb837d7d0a,
0x2592b83d0e897d7d19, 0x4b20b5d0dc2e5d1d, 0x1500950ceaa84b59db3725c2ee50d1e, 0x2000f2a07aca806d21, 0x2041ac875de57d7c6b, 0x4083590eb837d714f, 0x6403dd4e6c6f33aa72b67d12e5c6b, 0x4083d0e897d714f,
0x40836e897d7b6e, 0x80000000037e93bba0e7ce9810c6b, 0x40000000500d5d5957b990cdeccaa56b57d7c6b, 0x21c0000e5a04d0a, 0x8555005530cc95c35559d93cac23f0a58, 0x4c333726e5aaacac857e17d7a58, 0x2a1da12bd18, 0x80ec83593e741bdd19,
0x13ac1eb56f7d7a58, 0x27583d6897d7158, 0x5d2aa3f436bf9db7d55c6b, 0x400000000000000059baeaaee861d70de42b7a2d1d, 0x3e041eb56f7d7c6b, 0x80000000000000007d53b91ba87baae71ed40d1d, 0x742083d6897d7d13, 0x54025754e6e4215acecbdb97c237b31,
0x150095d5373b90caa86d677edcbe17d7b31, 0x2041eb56f7d7a58, 0x4083d6897d7b31, 0x81064897d7c6b, 0x3ab2af6a1d5d366fe5ee5d16, 0x134a192807204d17, 0x80f4aa161d4e810d1d, 0x3ab2af6abb2aaaabf22adee5d16,
0x2e748e55c4897d7d16, 0x52aa0be184b50aaaaaa9d9781d1e, 0xaa55414084fdee4d74955555ddd55781d0c, 0x3e0187756f7d7d0c, 0x4d6395871c5597d1e, 0x100537d353ffeabaae9cdd33a95377d22, 0x14aa81ee105545aaaaa8581d23, 0x14aa8281082aa6ba4aaaaa8581d24,
0x14aa828082aa6ba4aaaaa8aa181d25, 0xcba9af8d428ef57a95377d22, 0x3e01b756f7d7b6e, 0x41955955953f54bab20540cc2, 0x3e38d256f7d7d0c, 0x2955006305545aaaaa8aa181d22, 0x532a1e3c87d26, 0x104142dd5dd56554a759559552a9d6ae5cc6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x104142dd5dd56554a759559919a9d6ae5a58, 0x1f57f37b51555555aaaa0540d27, 0xa5540bb4eb541ea806d28, 0x8201532baab2b62acaab55554d5dd4cc2, 0x8201b2baab2aae2acaab55554d5dd90cc2, 0x3e08f5256f7d7a58, 0x2a95500a1995d99506b2ad55553540cc2, 0x7c103256f7d7a58,
0x820a010aa9ad98cebab2b350d2a62cc6, 0x6495d9001d40d27, 0x102bb3aa7ea82540d29, 0x426acaa816b2a00d2a, 0x2955006dca01aea8581d2b, 0x4100c59bd553508aae6aa0aaabeca2d2c, 0x20062cd94d757ceb2aa0aaa9aaee50d25, 0x7c03256f7d7b6e,
0x125565540b5953540cc6, 0x52aa01b2ab2ab2a0afea9dd67c35d7b2d25, 0x7c71a4897d7cc6, 0xf82064897d7a58, 0xf80639897d7cc2, 0x554aaa0098601aea832181ce8, 0x2955004e5601aea8581d0c, 0xf8064897d7b6e,
0x1d503aa04e04cc6, 0x5dcabaae3184903237d0c, 0x1d0a4006e4dd25, 0x14aa82e84a1b0844aaaaa8581d2c, 0x2955005b201aaaa8781d2d, 0xa55415522a85a0d555542fd40d2e, 0x8064897d7177, 0x4750ee5d0c,
0x11201aa5637d16, 0xf8067837d7d16, 0x2aa16564d48177d7d2f, 0x106e792e50c0d30, 0x2005f8206a0957d7d31, 0x2005f8206a0d7d7d32, 0x2005f806a0957d79f7, 0x6495d550005d29,
0x12a8120575547ea806d31, 0xa54240841557b37dacaa85eeecedd33, 0x401ee4722e9baa39857777d34, 0x200f6b9174dd54f98577779ef, 0x20072035754730aee2d34, 0xf8206a0d7d7a58, 0x2005f806a0d7d79ef, 0xf806a0d7d79ef,
0x1f00c017d79f7, 0x54cae1c170e37a58, 0xaaeacc965743ba837d7d2f, 0x1955d532d654c2b877d7d32, 0x854d214017d7d32, 0x854c34017d7d32, 0x85d60c017d7c6b, 0x19093210f601d35,
0x2aaaba50acae8770e37d36, 0x32aba90caca985750637d37, 0x85c34017d7d37, 0x1549dd4206e1c0d38, 0x150ab575743b877d7d39, 0x5542a1fa057d7d36, 0x542a1fa057d7ce6, 0x54dcb75ddb02e1c0d2f,
0x210210e902d39, 0x32baa169e9750637d3a, 0x9290a7416286d3b, 0x52a12f0c1557b37dacaa85eebbdddd33, 0x642a1fa057d7d1e, 0x42a1fa1837d7d2f, 0x42a1fa057d7ce6, 0x6557410aca98570a637d1e,
0x3a1374875da970e37c9d, 0x19095a10f601d1e, 0x200003400000000000580176137f55155555640cda2d32, 0x6495d901d400d33, 0x40000040000000000038012761371a8ab2ab21516cda2d32, 0x9540902bb3a0f5aa286d36, 0x52a1abb90abdf80aaaa822d81d3a, 0x2950955db5feefc955556aab95c3ba2d3a,
0x8407a1837d7d16, 0x8407a057d7c9d, 0x101027715a3ce6, 0x3299f75081b877d7d16, 0x100c017d7c4d, 0x42a1fab31237ccf, 0x2a1759564499f7e1d16, 0x255141ee543217568d95002d2f,
0x3a1355abc3aa730aaa6570, 0x2a15b9564499f7e1d16, 0x40000000000000012f0a45aa45340d32, 0x2134bae8c3ab312a6570, 0x1680548eaaab2264a2d8c0d16, 0x8b5555555142b2590d46a6d3c, 0x150a1554e3c8990d754a90320640cde, 0x401ac35d59954967de572a7aaa6119,
0x2914a0aa45d2ebfe85b867f432a02766, 0xa743546e82ffa3a82eab32b7a19502aa54766, 0x40d65555655c615950ca8155f7cde, 0xf810a4162a540d3d, 0x225414ba7b2d4e6b7e156cb76640d3e, 0x820436b7a6a90ac96572faaa660e, 0xa65435544e825d0d55742eab26eb7a19502aa54766, 0x9321354eb8c2b259123760e,
0x15955559548567de572a7aaa6119, 0xa41d65655cd5c615950ca9d6aa6119, 0x5209909498d74b50018161b, 0x321354eb8c2b2591237119, 0x1029b32a5483faf812aa660e, 0x4001e85361d4a540766, 0x134a548eaa70a954027aaa6cde, 0x2a35492523a96a50281d3c,
0x134948eaa70a954027aaa6cde, 0x26975d65a9c29518753b2aaa6d3e, 0x55415aa5590f56491a1181d3f, 0xa807a96a15003d40, 0x5552682086aaab3615bb530865433b2aaa6d3e, 0x1029a51ac7553bda954072aaa6d41, 0x82aa9355635591d5475281ca6d42, 0x2aa0a021aaaacdbbaac9dbbd8654ffaaa6cde,
0x4900dd0a6da02d3e, 0x150d9127601acca80381d41, 0x10d5555555ddc76eeea19502aa6cde, 0x642e58c3ab31237119, 0x99faad90f21bb26cde, 0x20f7552161954a540d3d, 0x5dd5555dd641acca8657faaa6d2f, 0xaa4a0aa8293baa6b73760e545924a6d3d,
0x224101047e1d5550ac8359d0ca8bb26d42, 0x2b950aead0006d43, 0x1d6eeeaa42da02d44, 0x42e58c3ab31237119, 0x2537d496a73575593568654ffaaa65b6, 0x3769294d575cd5c6bbaa19502aa65b6, 0x11d9da4b5db3b5594ddbe9d6aa655e, 0x290aec9aacab9ab8c3aa1912a655e,
0x27ca8505d0a6da05405b6, 0x11320e96abafad537750ca8baaa6208, 0x55526caa9da74395595add9edf4fa655eb5ce, 0x2a68409f3faba19b68baaa622a, 0xcaaaec9eaabbb8c3aa1912a6208, 0x321371abe8c3ab312a6208, 0x5aaa12930d42df15555542fd4022a, 0xab47ea126a0255e,
0x400dd5d99f1555556552a05405ce, 0x1095a12aa8b500260e, 0x4157cff6010bafd877c355f761b, 0xa6dc26ea318c3a59123761b, 0xa52152801ca6cdb, 0x22dcd34a0003f254ce5, 0x6dc26ea318c3a59123761b, 0x8408c3ab31237119,
0x84087ab31237119, 0x21d32f855542e7d2a523208, 0x42173ab3123755e, 0x100908d4b64a9efbccbc6a16570, 0x8407ab31237119, 0xd977aa04e0455e, 0x4205745389f5755e, 0x46bbaf62efbc8ca7aa37570,
0x4229fad1237570, 0x8407ad1237119, 0x4aa65ce, 0x37ab1ea3770415761b, 0x56eda3d46eed594aeacb61b, 0x263928f5486355f7963, 0x36ae0b68555f761b, 0x80000000000000000001bee0b68555f761b,
0x56c395caaacabd5b2952dc85, 0xaeccd8435555591ea655ebccf, 0x2b7736195caaaca8d4c3537f5ebccf, 0x1356d8435555591ea655ebd2f, 0x2d35b1b9439555968dfcca1dd2f, 0xb756e5d421ccacfbc8c2faaa6d3d, 0x8035ab956f6439599569e5c2ab1d3f, 0x5a055d52acabab4a4ea92a1181d42,
0x6743ad9073fbac1055002bd2, 0xfaa94999596a8baaa6d3d, 0x429eb2d0aa3761b, 0x57ee06594637d3d, 0x214f590eb93637d3f, 0x964d6ee572b9555951a986a73a3bccf, 0x42e86b2d1237ccf, 0x26b28f5486355f7963,
0x7d2b956bb5c9b5f7963, 0x4e7508016a6d3f, 0x42e87ad1237963, 0x8087ad1237ccf, 0x807ad0aa37d32, 0x24fbbf85e3c637d44, 0x807ad123756a, 0x21cc00752dd32,
0x113e035f7d44, 0x3e0180237d45, 0x10820d41a37d46, 0x13f02180237d47, 0x9f86ab550158ca3d48, 0x2104180237119, 0xfaf4dc004637d49, 0x168b3b25940c52dd4a,
0x1020d407637c85, 0x1020d41a37c85, 0x204180237119, 0x10e95d6aaa34dbf50fc85, 0x10ac9ddfdbaaa9c6531d23208, 0x2159319addbaaa9c7350fc0208, 0x9af7c0c99, 0x20180237208,
0x11b814e4eee0c0c85, 0x5d56dc10a72d12e5d48, 0xd80940d4b, 0x3e043cb4fb7d7d4c, 0x6d408796897d7279, 0x7c08796897d7279, 0xf810f2057d79ef, 0x3e67c876897d79ef,
0x33677587a58, 0x3e678f6897d79ef, 0x7c08f6897d7cc4, 0x1092e50370e37d48, 0xf811e057d7d4c, 0x1f023c0a37d4d, 0xae815d0a2c26d4e, 0x2155faa9db47524273d4f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x1f03c0a37d50, 0x80000000000000000001a76a08f6897d7d51, 0x27e08796897d7c85, 0x276a084f6897d7d47, 0x276a08f6897d7d47, 0x2b3766b1e770d522bd51, 0x27e08f6897d79ef, 0x215358f6897d7d13,
0x1d900c204d47, 0x1d5354204e381d51, 0x321568796897d7d52, 0x321569656897d7d53, 0x321568f6897d7d53, 0xd855532f0cad92f7d7d14, 0x21568f6897d7d14, 0xe83f4204d53,
0xa4685d14eee2d54, 0xade1a72581d55, 0x2b3aa266c3d14ee5d56, 0x2b3aa6f4cd860546e5d57, 0x56754d566cdffae4ee5d58, 0xedac7ffa417d7d59, 0x75c3e3fe54b2f7777d5a, 0x321758f0e897d7d09,
0x321758f6897d7d56, 0x21758f6897d7d13, 0x64208790e897d7d52, 0x64208796897d7279, 0x4208f1d897d7279, 0xa80d537d5d95d3d45d0aba2c85, 0x4208f6897d7279, 0x8000000036b210d522b9ef,
0x995ca07614637c85, 0x764dca1a14637c76, 0x32758f0e897d7d09, 0x32758f6897d7d27, 0x2758f6897d7158, 0x37a1587c76, 0x4d6503bf1c637c6c, 0x1b755281d9e8e37d7d46,
0x2568f6897d7c6c, 0x53b21035726546e5d14, 0x6408f0e897d7d09, 0x52d1b7caa0c87d46, 0x408f0e897d714f, 0x327001555d09, 0x408f6897d714f, 0x1d02076f81279,
0x400000000009585bb31955e37c6c, 0x14bddfc49aab8ad97cc4, 0x42eb1e1837d7c6b, 0x1000007d395c2dbaadb942d97d13, 0x4eb1e057d7c6b, 0x400000b485bd1954da37c6c, 0x130bbe007c85, 0x400001f4b70b6eab6b081d13,
0x811e057d7c6c, 0x4000000e810b7a11c1577e6, 0x2758f6ade377e7, 0x4eb1ed12377e6, 0x86420e055f77e7, 0x811ed123757a, 0x1023c06637c9f, 0x93a6ea14814637d49,
0x1023c0a37c91, 0x5f72b287c9f, 0x406656ab0cabd9ddf7d3d0d49, 0x400001400000000000078009a50d555555456802616, 0x8000000000001829a134a1ca84d50a8200d4c, 0x414d09a50d5567f574336d5d0540d4d, 0x8f4a8204c940caa1482002cf, 0x52a0c9a1164a1ca94aa1482002cf,
0x3270c3a9cd42eaa777736d49, 0x4055646aaabb7e5bb54a84fe5590d52, 0x20211aaac8fd42556ae8a372cf, 0xa404307f7d7d4c, 0x3270c3aa94af2777772cf, 0x100b2a5ec96902d49, 0x5a001d764708dd4d4d, 0x10025abb73a105d0d52,
0x5a01f432ca807d56, 0x29500d7aaaa9cfc2aab6e7aaafa67b5777f0d49, 0xa55418c0439592abadd8eaa5181d57, 0x29000bd555557df576e6f6afa6eb5777f0d49, 0x193861e4afef277777d49, 0x156a84261808472b22ba85767c66eb2ab72dd57, 0x5aa92842a134a1ca9a1004d58, 0x3270c3c94af2777772cf,
0x10b7bb4aeab3a637d59, 0xab541405746aaaaa3d7793b50d423b79777d5a, 0x2555063010f64aa51a1181d5b, 0xaa955414043555555f357f755555ca866d4d640d5c, 0x3270c3b4af277777d59, 0x23925a0216a50781d5a, 0x52aa0c6021cac955fec791cda2d5c, 0x2955050150faaca8ddde46137791de50bc6,
0x3e60174bd9003d5d, 0x3270c3c95cb277777d49, 0x14aa8280aeaadaea8f54e46137f1de50bc6, 0xa55437bb901f433faa7aa86fd4d5e, 0x14aa831806b2abb2f32aa7aa86f9590d5f, 0x400aebe6554f909d0d60, 0x15007a7d2ca8f400d61, 0x329905ed540f481514200d62,
0x29550aba01aeaaf9dacaa9d8f5555723d774d62, 0x80051ac95c27e6590aa815d73590d5f, 0x100b2ab0cacac206d63, 0x3270c23c957277777bc6, 0x116334a5acfe8536d0fd410d64, 0x26943555555515a2bc57616, 0x8120213aa8592aca9f7df0616, 0x32af25587d64,
0x1554acc84a134a1aaae8210381d65, 0x5aa950842534a1cac8a1004d58, 0x80093861fbacd4f27777f0616, 0x3270c3c9572777772cf, 0x14aa82617d02d67640381bc6, 0x8214259c16150181d49, 0xa8555d34a3aac80581d66, 0x4019c5f385aa359bd7777d60,
0x3270c3b57277777616, 0x15535edb7fea79bd7d7301, 0x21926c75792ae4a6eb0d59, 0x10000000000000b54c92b7e0216a50781d60, 0x149aab7e03a7567552dd58c0d60, 0x1559f1d8c0439592a967eda11815ed, 0xa55656fd552021cac954b3f695991815ed, 0x491a0a1f55959b359d9bb6acca7405ed,
0x10faacacd9acecddb543f7aeb0d5b, 0x53eb3ebb2baaaab950a7410d60, 0x1494f000152a102d67, 0x52a482021ae9cd4afaae596d81d67, 0x3270c3b57277d7301, 0x1d243c206616, 0xeeaa426dfdaac5d55d59, 0x270c3b57277d7301,
0x270c23c956f7777d59, 0x270c3c956f7777d59, 0x17bae8151c23d5d5042c0bbf, 0x64ab7a70b6ed7d6e97777bbf, 0x4b63ef8c2aa338ae2d5b, 0x270c3b56f7777bbf, 0x21163db85d6f7d7d5f, 0x43eab2b366b2ee3b2cacc9574105ed,
0x10cab6e51db56e979575ed, 0x270c3b56f7d75ed, 0x200e0d6c802735, 0x255b7a943f534eee2c68, 0x2708d659928677777d5f, 0x19550b2be34fa6ceee2d60, 0x2708d6d928677777d5f, 0x270d6d928677777d67,
0xeaaf846391ddafa6ceee2d68, 0x270d6d68677777c68, 0x5552a1084a021cac8a10381d67, 0x1387d64f928677777d68, 0x8000001601a5575d55f1da9ddfe9abceee2d69, 0x40274fabab2a3d5951a12d6a, 0x3a735ae9cc866d5ae170add6b, 0x52aa1c80d59555973b59553b1eaaa863d774d62,
0x52aa1802acaaacb9dacaa9d8f55555e3d774d62, 0x14aa86100ab2abb3faa7aa86fd4d5e, 0x53210bf80348450a100d6c, 0x29550c070cbaeaacb9dacaa9d8c2aaa1f939d77d6d, 0x820aa403ac86a135002d6e, 0x52aa180e15575b355fd5d53b0985555fa6aee25f6, 0x2993dbf80348450a100d6c, 0x29550c070facaaacb9dacaa9d8c2aaa1f9bd774d5e,
0x52aad5308c0355555d9fd50481bc6, 0xeca555aa5006aaaaaa1b5d5350a100d62, 0x29550c070aadeaacb9dacaa9d8c2aaa1ff577775f6, 0x40000007500d0aadeaacb9adeee5fd4b63577775f6, 0x1300bb27ce805d5e, 0x10590542025a9645002350, 0x4000000003955d7575cc37337fa6afdb773fd62, 0xca555aa7ea102adacaaaccdaeaa9850f81d6a,
0x2708e4f9286777775f6, 0x1003f4b21b525d4d62, 0x196ab554c00433e92807d68, 0xb80016cb2900d6b, 0xd8012928c2d00d6c, 0x195483210806ab33e1d99b9d94f81d6d, 0x4007cb41550804352adbdec9bd8181143, 0x89006a55b7b3b09cc855367dd4143,
0x32ad14200d4ab7ab2b32be154f81d68, 0x8016ba590da73edfd6d, 0x652aad7f5081564d6555666d65554cd90f81d6a, 0x2155b7bd0dc953677777143, 0x4e1187928677777143, 0x4e187928677777143, 0xbd4ab63b0dd84fca7773f2cf, 0x7402ca9a5f7b5f6,
0x16a860483b3fabab2af555529212d5f, 0x80053866e553bacba855d77d5f, 0x4e187686777772cf, 0x420420c284301, 0x25970faa495d0dee2c68, 0x1d5555357a87fd0d2ee2c68, 0xaa6404066566d74faeea15d9d35282ee2d5f, 0x925078600006dd4d68,
0x4e187919897777d69, 0xaa6404067664d7547aeea150ae9a652ee2d5f, 0x4e18759897777c68, 0x52aa183c75555550d0aab5de2d5f, 0x32a9515a020161552c84b9e, 0x4e18792897777143, 0xe9c231aaaa07a2d5f, 0x112b6bacd8377d0fd69,
0x10eaff75415183ed766e, 0x81a92f764b901d4d6a, 0x2ad055a0200f5684d6f, 0x4e18768977772cf, 0x14a894aa863d500d555554342aa18166e, 0x14aa80a8d550faacaafeacec9842aa5977d7d7143, 0x652aa1bd468eab2aa095552f812aa, 0x4e1876897d7143,
0x803eafea755d5a05402aa, 0x1d50ddad5d6fd4eb5dd466e, 0x1d5d74c9f6b312ee22aa, 0x479415092103e403a05a50166, 0x82419dd2840b08038166e, 0x2704c956f7777166, 0x6c02564350aaa8075f3, 0x8c20355fa5003b9e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x4602c94039500023c8, 0x21a0a840355555e967ca06d3c, 0x29550bd98601aaaaaaebeb7ca581d59, 0x29550463010f64aa50781d5f, 0x14aae94baa03ea840581d69, 0x5ab7b6000003d70, 0x52a518601aaaaaaecd9c8ce542aa381d59, 0xa547005555555d9b391daddaacf3a2d59,
0x155012aa35c0d71, 0x52a3802aaaaaaecd9aed6ed56797777d4d, 0xa4a5f00b2b273bbb003bae, 0x152a920806aaaaabae7763b5bb5585e40bae, 0xa5576be300f64abb2df70f47a2d3c, 0x21c14a84b2d00755d92c8181327, 0xa5490403555555d9b391daddaacf3a2bae, 0x541c06a8002d3c,
0x150904adaaaaaecdb6d6ed56797777bae, 0x27084b56f7777bae, 0x75745d5d0ea04d4d, 0x2704b56f7777166, 0x14ae96300e567dd766c6591cda2bbf, 0xa5470c03555555d55d91dcec93aba2bbf, 0x29487c02eca4a000d59, 0x9eba1642add72,
0xa542403555555d55d919cceca43aba2bbf, 0x52aa186021aaaaaaecb856547aaa9ff5dd4d5c, 0x12a93e0156554b55005d73, 0x4e1096897777bae, 0x10027c558badd4bbf, 0x5aa7b0000e2a84d5c, 0x32a950541a3aa854eb2b32f56aab81d73, 0x1504138019997ec96d00d74,
0x4e0968977772aa, 0x21003a9c295001d75, 0x4e0496897d7d76, 0xb5766009a1b38c6feb03d77, 0x42042b2aaa093e7954bd78, 0x21ecc3057aeaaacaaecb5c9281d77, 0x20603e8d765657ce5ce951c7e1d77, 0xa54251403555555d55d92c8181327,
0x87b50403555955955d91dbfaca6f4dd5f, 0x2704b56f7d7166, 0x2d1c07d1aeaaac8ce5ced1c6f215ed, 0x2955d282a03caa840581d5f, 0x200ce1096897d75ed, 0x200ce096897d791f, 0x14bec5050adaeaaecd9c8ce4282e5bae, 0x1500270866c7f50c1795716e,
0x4e096897d7158, 0x80000080000000000060a9141433eb752641de40166, 0x4019c30eb3123716e, 0xe892543551f41bae, 0x2000002000000000002da52a8fc1433eb5352640d5e40166, 0x9c30ed1237166, 0x3a0b5674ecdda03acc8754be9e546ab113d, 0x3a095640001e900ccd,
0x52ab3a7a1806aaaaabadf54bcabd46ab1d27, 0x5ad161ad6802d76, 0x74f1cada06aa800cc56d77, 0x200ce158dab31237d27, 0x200ce159eb31237d27, 0x2e302d1a1ea52c8181d78, 0xa5f66184a5d55557554a59199e3f57d79, 0x1b36740b950002d7a,
0xa4d6aa184601aaaaaa92000d7b, 0x5f66182a55d55557554a59199e35f7d79, 0x552aa7b376806aaaaaba3d0681186, 0x4019c212b31237186, 0x16ace9dbbc039559d1a12d4e3b349, 0xa554a7ae5900d555649f5fb7950c6ab15ed, 0xb84b5a01a740065ef, 0xa5be1806aaab3adf5b5b7950aab1349,
0x200ce35aa731237349, 0x14aa94f4300d555649f54bcaa6c6ab113d, 0x2aa39c0b0c80045ed, 0x2b550aec9540b5551dfbf80ca65dd, 0x200ce35ab3123713d, 0x4019c12b3123713d, 0x9bea9a80076a616e, 0x40c72f270ef57186,
0x562a9860b2153555555d92fbcfa99e35f7349, 0x4b0c1642aeaaaabb24cfbaa8e35f7349, 0x4019c12d1237349, 0x9c242d123716e, 0x94c12d12375dd, 0x42aa9cab00d555557400691f, 0x7e4090810c817e1c8d, 0x14bec5054baaaaaaeaa97de40cee3327,
0x5727b77017ab369280ca6d27, 0x25354aaa016a52c8181d5d, 0x95fea9500d3aaa52c8181d5d, 0x452aa8aaabb201aaaa80781d5f, 0xbed41054baaaaaaeaa97de40cee3327, 0x5f6a082eea9aaaaaaea8ef2572946a6c8d, 0x2aa708f403d59d0d90d4e3b614, 0xe8955266540b55550000617,
0x13dd2a15993b00e540ad284a6d5d, 0x150aaa53f599d00d55540219514a3b5f1, 0x4e59eb31237ccd, 0x155385e0ba3d573d0d950ce3b614, 0x14bee4b200eaa52c8181d5d, 0xb4ed54b200eaa52c8181d5d, 0x742eaa80b50004d77, 0xb4fc105d1aaaab9eaa94b25950cca3b5f1,
0x9c12b3123713d, 0x155dbba40359555d2fc0cca65f1, 0x80af50aacc86b65938c2a6327, 0x9c12d1237166, 0x4014bdd994dc94dd416e, 0x404796897d716e, 0x5204a5fa94327, 0x154aa5642100e5567f56566474f81349,
0xaa9fcc00433e92807502, 0x225a3968977775dd, 0x224f968977775dd, 0x224f96897d75f1, 0x22646d59897777614, 0x2264f59897777614, 0x42aae9b574fabfe98977777e6, 0x4487598977777e6,
0x2264f6897777614, 0x125572a04963, 0x32b2afb5295aa06ee2c68, 0x2256d6897777c68, 0x448768977772cf, 0x2264f6897d7349, 0x15504d601a9685810352, 0xaa8604933ea52c86a2810352,
0x52012aa403ca000346, 0xb84b5a0ed480047e6, 0x43612a141c08006c68, 0x2ad559db75ff076eca95fc5d551ec52346, 0x44876897d7143, 0x404f6897777346, 0x40cbbe9b2d42d352, 0x40f68977772aa,
0x40f6897d714f, 0xc800a15900c26158, 0xaa8e02aa42abea48075f1, 0x8686b3123713d, 0x744a98e9b551f415f1, 0x81ed123713d, 0x1d0d1c9da1ddd7166, 0x2a264a6938977d75f1,
0xaa8495508a92b5c0766, 0x93230c14bd5d0ae7e6e28c07e6, 0xaa555aeaf34a1aaaaaa803817e7, 0x2aa950ea8a021caca8210381bae, 0xaaa56675c3010e565664210381c68, 0x6654a0909bba5c8d, 0x2264fd0977775f1, 0x574995d287601ccd,
0x12557206ccf, 0x44c8f205777716e, 0x5a35c300f75774aa1798c3dd4d27, 0x1554ab54dda021caca8210381d5d, 0x2495c017555577542a1798c3aeee2d60, 0x42ac9e057777d62, 0xa8ab0c15fbaba1642e618c0d69, 0x44c9e0577775f1,
0x44c9e057d7349, 0x40000000001a000000c0069e197f55aba64b32dd4614, 0x21d6c59bd18777777e6, 0x3aae1c0d62, 0x21595f8a34ba83d77d6d, 0x449f205777716e, 0x2a25cad79b0ee37185, 0x890e05777716e,
0xdb5637185, 0x52aa186021aaaac855d6dd65e2d812cf, 0x44ada057d75dd, 0x2d50c300d55567d74b27d90dc54150, 0xaa8a600219fdd28075f1, 0x402479d5b0eccde8cc9d7d55150, 0x15568a6854b0802d005f1, 0xaab4535fcb5957a6436a6405f1,
0x890e057d7150, 0x10e8a1d0a606349, 0x2a38601aaaace8edf6fcd6caa7abba25f1, 0x195d59b18ce7cd6caa7abba25f1, 0x1007d7a755c2a286604, 0x4046d0ef7777346, 0x200003400000000000001eba5a89979436e7a25f1, 0x4794b20577775f1,
0xe9b3a595293a975d7e6, 0x200c06d0e7977779d0, 0xa54700555559d552beabf9ad954c3ba2d69, 0x200c06d0ef77779d0, 0x406d0ef7777346, 0x5406db94dfe25dd, 0x81e05777716e, 0xa5a9558da2643555555d6b42740346,
0x40000140000000000038003aaacaac8ce7d4e42740346, 0x7402d4e4aad828105f1, 0x1524100e55675beaae517574107e6, 0x207e8d53d794dc9dee59d0, 0x1000755595599d91dfba83abaf217e6, 0x81e057d716e, 0xaa925914b216a507817e6, 0x1003527555094b2a75146377e6,
0x15294125155239d0, 0x890eb1637d69, 0x81eb16377e6, 0x103c0a37858, 0x946b282a61240d16, 0x7dd5c2e8931237d16, 0x154ea44801d6c, 0x1f041fb03d6d,
0x65e64045897d7d77, 0x2a013010237d78, 0x3f6e17449897d7cc3, 0x2aee1744989d77d16, 0x76dc53f34aa604d79, 0x36e17449897777cc3, 0x20000000000000001a0ab2aa6a9897d7d16, 0x155b3a77449897d7d16,
0x1d7551c6801d7b, 0x1d2825940d7c, 0x5f225a029d2dd7d, 0x2ea2f449897777d16, 0x26a2d22bd7e, 0xe8255309de2d7f, 0x362f449897777d80, 0x11aa4840522bd81]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x1557b276c6897d7d82, 0x428a1801d83, 0x2aaeaea105278a5d77cce, 0x6c25a674ae381d84, 0x55d5c2829897777d16, 0x36b3216c59897777caa, 0x56dc2829897777caa, 0x1d2805940cc2,
0x764d4c8e2940d16, 0x6dc2829897777caa, 0x6c5829897777caa, 0x741bb531de2cc3, 0x54217449897777d16, 0x1d285940d79, 0x27907498e37777d82, 0x5417449897777d16,
0x417449897777d16, 0x3a26c598a57d7d7f, 0xa656ee04d84, 0x54152698e3d77d85, 0x82829897777caa, 0x6c4a4498a337d7d85, 0x540fc49897d7d85, 0xdb80bd905d86,
0x65c4a45897d7d87, 0x804498a57777bdb, 0x6c1c49897777d80, 0x9d81848e37d7d88, 0x80449897777bdb, 0x8049897777bdb, 0x152a8a9040522bd16, 0x6d41743a897d7d80,
0x541743a897d7d82, 0x65c1745897d7d77, 0x80000000000000002def7afd89, 0x41743a897d7d8a, 0xa8182a897d7d8b, 0x1f28639940d8c, 0x8043a897d7d8b, 0xda82838a57777cce,
0x10b2aa05e4002d80, 0x2180eaafd0aa842ca2b9e, 0xa82838a577771e8, 0xa8283897777836, 0x82838a577771e8, 0xe87892c637a31, 0x8283897777836, 0x8058977772aa,
0x7416c4a89f57b9e, 0xa657a04bdb, 0x7c16c689f57c75, 0x416c68a57d71e8, 0x416c6897d7a31, 0x564b1c10c98e996bb9e, 0xac8283897d755e, 0x14b77767646381caa,
0xe8283897d755e, 0x8283897d71fd, 0x4b1be860959755e, 0xbb8054165f57836, 0x805897d72aa, 0x82d8d123755e, 0x8e5d5895f7836, 0x100b1237a31,
0x2000637b9e, 0x2baa63b5bf73c63b01c75, 0x2b2af0eca17591d86ee50c75, 0x74b5d8d14ae5c75, 0xe82d8d14ae51e8, 0x80860caa, 0x1f2c528a340cce, 0x96bb1a240c75,
0x105b1a2401e8, 0x2b207a014055e, 0x1d0f1a24055e, 0x10f1a24055e, 0xac856bd04e340923, 0x92aeab494a903aec, 0xac96b34ea240aec, 0xe96b34ea240cce,
0x1d1dfa3f2a9be83a2bcdc, 0x1d05356240cdc, 0x2000003448e3ff925fc0cf8, 0x96b356240cf8, 0x105356240d07, 0xe856b950e4940d16, 0x567db67e0e2940d77, 0x1592ec206a2940d10,
0x2a5586ab260bd95d34d16, 0x1590d46155937925d95f4d16, 0x2aaadf79d555550567755556eb0d16, 0x40052a282d77, 0x1592d606a2940d16, 0x1d2d606a2940d78, 0x1d2d60e2940d7f, 0x2bb26bb952b6e01d82,
0x1d2feaabbdfbcba8f43aa0d85, 0x565757610435706e5d82, 0x195d387dd659b1a861fd85, 0x1d2cbecedfbad54f43aa0d87, 0xa80834bd0fb65952c84d88, 0x8007877d4f7efdd5552b2d3add8d, 0x1595d5ecb825b5550ae5d8d, 0x5dd5554ff6fa54ad8c595d5d8e,
0x14bac9ddd66564ab73f2fd51fd8f, 0x4001d4bac9ddd66566ed5d5552dd51fd90, 0xab450c0ae5d91, 0x20000000000000001e094024bd2654325592aaa4205d5, 0x2343079ebb61fb53db21d594d92, 0x40000000000000003c00154dab336baa6eeeab776aaafeab21d5945d5, 0xa99dd666d5dd4ddfeeed554aaae61d5945d5, 0x80000000000000001e00d05a8a955684d93,
0x10000000000000000000b9595d4eaebfe86aa140d94, 0x56575761043512e5327, 0xac85761043512e55d5, 0xc86740b36e015d5, 0xe940700132a500d82, 0x32b2ba7970bc5512e5d8d, 0x4db7f2b5fdb1bae87a2d94, 0x1595d4bb843efb75d0c0570,
0x3bafe577848000e743add45d5, 0x2012a5aacaa96aa1420d94, 0x1d0ab2925a02007555486754, 0x10000000000000000000bf6a47fd2aaaa553aa0d95, 0x410c78200f5684d96, 0x655a0208200795684d97, 0x3a59001953bd49d9faaaa981554a84d98, 0x5657576103512e5327,
0x1b241a58c20570, 0x1590aec206a240327, 0x10000003595b6af5e95b681923, 0x7749dd01584d10, 0x15d958f4955b0e95d8a, 0xac96b1aea240d6a, 0x2a386021aaaaaaccdbf9a852aa18c20bc6, 0xd801a5900f420d66,
0x130d2ab29501e6465928481d73, 0x9ad552aa0a806b2aabe592848610d74, 0x5424136aaaaab337b3b619550df4210bc6, 0xa84826d55555666f64e19550df4210bc6, 0x20000000b12a0023aaccad9deaaeae555a90cdfd74, 0x15505400d7557f5555541faba0d8d, 0x400000000280000002c0068eab2aab677aab6b2735519f420d8d, 0xf80129500f420d90,
0xaa8600abaabfaab2a7aa93aba0d98, 0x5555555547aff39550df420bc6, 0x1592d606a240923, 0x3a973ca96c0ae5aec, 0x1d0aec206a240bc6, 0x1d2ec206a240d16, 0x3a4eea8d5384d74, 0x57656fba52aad936a2fd8d,
0x20000000000000000001776bba357d04b2eaa2840d98, 0xe856b1aea240d6a, 0x1d0ad606a240d98, 0x1d2d606a240923, 0x32baf7085993753c0cce, 0x75757611b6e0c0cce, 0x5dd75ee72fa6eec8a4dd16, 0x3ababb082db3740d71,
0x565757611b6240327, 0x75757611b6240327, 0xeaeaec20e2405d5, 0xe9fac778eedbaa6bcce, 0xab4baf3a9baa5740bd16, 0x74fd6bd7acedbaa6bd71, 0x1ddb71ebe8f4ea503d78, 0x2f7ab9d7d79d4d5ae76e1fd78,
0x40000000000000000002f6574318d373b7840d8a, 0x20000000000000000001776baf5182d3735142e5d8e, 0x20000000000000001e00015d5c8c69b9dbc2e5143, 0xe856b1b6240143, 0x1d6c840b327, 0x1953c3f5a959b3dcce, 0xeab7cfaf3a9bef1d6a, 0x26ebaf5f5d2dfcab7c2f1d69,
0xe856b0712e55d5, 0x1d0ad60e240cce, 0x10251b61a8c0d69, 0x100f015a2e840003d2d6a, 0x1d51d60e240218, 0x1d2d60e240d6a, 0xe85d07940d71, 0x400000bd5d990975ed1f40bd78,
0x57b3a0f41d684d8a, 0x2955002aeccac972aadd684d8e, 0x45004aa9bcce9bb5dcc255552c84d8e, 0x6646a3543d92, 0x4000000000000755004ac9bdead64f415552aaa40d99, 0x1d08a11aea240bc6, 0xaecac7a4aad936a2fcd6, 0x1d0851b6240143,
0x3a10a0e240bc6, 0x5dcdc13611dcd6, 0x800000800000000000582aa09340062a84d78, 0x20000340000000000006900054f66174a2aa40d8d, 0x5e1a847e8ad00d8e, 0x2ad550016a8207554aa84d99, 0xa401aabb3a6bd3dd2aaa5552ba0d9a, 0x19d4dd95e92d9b,
0x36549469d000d9c, 0x94d50c800e92d9d, 0x10035a86541ee96432aa95dd2d9e, 0x1d0a11b6240d8d, 0x1d051b6240d9f, 0x1240000079080081da0, 0x3a04c60e240ca0, 0x3a04a0e240cdc,
0x3a0a0e240da1, 0x10251b619c0da2, 0x1f3f5f185554e970433ae2da3, 0x96b17a19940da3, 0x12dca0e240da2, 0x204a0e240da4, 0xc8150bebcee0a40da5, 0x10000000000000000030092caaa4ffbf7956a40da6,
0x2159d7a7d20c8aa3da7, 0xa5752e324901da8, 0x4b582db386e5d85, 0x4b582db12e514f, 0x96b05b624014f, 0x96b1b624014f, 0x158d272a04d85, 0x2fbaab3e96c3a2420da5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0x426acaa81f21420da6, 0x10015d1f9647aa83740da9, 0xbf560e19c0945, 0xbf5606a240923, 0xbf560e240923, 0x1790aef863d0b9cfcb41945, 0x12d60e24014f, 0x2baee617d7fb7f553d8dc0945,
0x652aa025abb3b207952aa84d6a, 0x820d92ca74a0f95684d6a, 0x20a0e2403b5, 0x109dc000945, 0x24a4000d6a, 0x100000100000160c8d3e7eb96fc0bda2, 0x215802240da2, 0x12c58e240da3,
0x80000000000252df3e55dffa2b72c, 0x25802240da9, 0x8000014000005ec82956fbbb96fc0bdaa, 0x201624055e, 0x200000a001894868d50dbaa52c818172c, 0xb40f3c02001f40dab, 0x200000000000000000e1234a35599d5f6980740dac, 0x1d5d70a81c20c0dad,
0x2a281480cc8909d6470aa81f40dae, 0x4174eb2a107352cfa2dae, 0x400000000000000001c246946ab33aa680740daf, 0x13c69469d0d277405ef, 0x801d3ac943d5707df5d4ff, 0x3a355955d0735f07a24ff, 0x1d5d70a80e0c04ff, 0xe856e15fe0c0dad,
0x152ac25df2adb8ba73d352, 0x56754e07deb60c0352, 0xeae9d459a0c0352, 0x52aa059c00b086dae, 0x400b2bb3eaaf1760c0db0, 0x800000000000000016d091b3abb2aa0e5554b06d2db1, 0xeae9d4075a40db0, 0x1d5d3a80e0c0db0,
0x80000000000000000005946ab32b2a680740daf, 0x7575cba79a0c0daf, 0xeaeaff5dca5fb507db1, 0xeaeac59a0c0dad, 0xe96e0351a1fdaf, 0x2059469d0d277401c1, 0x14804ec8e5ef46086d43aba1dd41c1, 0x14aa80d59d0a402da226f,
0xa5540067576665f5a6a87575a25ef, 0x9eb210aafc824b575a2db1, 0xeaeaf4160c01c1, 0x1d5d580e0c0db2, 0x15d580e0c0db3, 0xea9a1413979c0db4, 0x9541e1ddb5, 0x1d50d5c296140d13,
0x4009f423e80f40db6, 0x3aba751663d31ba2db7, 0x7574ea2cc7a6340db7, 0xac018d555555547d57cbce1fd60, 0x11aaaaaaaa8faaf915740150, 0x2b33615517d5a722840d60, 0x7574ea2cba6340d6e, 0x1680684f18574930acc1a1fdb7,
0xeae9d45826340d63, 0xeae9d45823c0d6e, 0x41323af4e1fdb7, 0x1d5f5d959534177401c1, 0x2004fa76ae80f40dac, 0x7574ea2cc11ae51c1, 0x2aa7d287abbeab18405f3, 0x5400d57a7d3f72c,
0x2aa11557dfbeb50c0d72, 0x21a34a355559b53f0eaad64efba1fdac, 0x150a77efab854dfe2db8, 0x2175555552f556b22840150, 0x2aa1257dfbeb50c0766, 0x868d9d1aecf987cedeb2d95ddd4d27, 0x3abae153f431ae5150, 0x7575c2a2c31ae5150,
0x7574ea2c31ae51c1, 0xeae9d45863401c1, 0x3b61c04ff, 0x8682aaaeae4248c2e1402cf, 0xeae9d4583c02cf, 0x1592dc2826b0c0346, 0x1d5dd3d66f390a1f352, 0x757562cde6340346,
0x2b20d33bac85d3f352, 0xeaeac5982340352, 0xeaeac5826340346, 0x32aaabf61ad436b22840502, 0xeaeac586340346, 0xeaeac583c0352, 0x1d5d018672140502, 0x2a2826dcad5f3f5dd,
0x8b14a34e83a0ac9653a125f3, 0xf801029562b40614, 0x80834ab0972eeb592ca40614, 0x10d68e18dd91bcabe83a0aca553a2652, 0x56574eba011ba2652, 0xacae9d7402340652, 0xacae9d41a340652, 0xeae9d41a3401c1,
0x21771c0c802766, 0x565752e154190ae57e6, 0xacaeac1a3405ef, 0xeaeac1a340346, 0x1d5d580240502, 0xb4694a596815f3, 0x4000004000c2459df2101abba12652, 0x100614bb25cea43a27e6,
0x1500e13d55675e086923, 0x2aba75d0f31ba2652, 0x2ba75d0f31ba2652, 0x574eba1e634066e, 0x5757a1e63407e6, 0x15db5d2756192e5923, 0xaed841663405ef, 0xaeac1663405ef,
0x574eba011ba25d3, 0xae9d74023401c1, 0x10a9491b8055d3, 0xaeaf4023401c1, 0xaeac1a3401c1, 0x21018e2c05dd, 0x15d5802405ef, 0x21580240614,
0x1d50286340652, 0x21028634066e, 0xfc980a348172c, 0x9401419280018207e6, 0x211c023405d0, 0x2100e340923, 0x76767401d2c0a5d, 0x1b71c03405c1,
0x3210006e5aec, 0x642000c0c9d, 0x3aa000c0ce6, 0x42000c0cf4, 0x97e686340d13, 0x97e683c0d13, 0x12c583c0d27, 0xa8929c57919d41d34,
0x12fc02c0d41, 0x2580240d60, 0x4000c0a5d, 0x1d0a086a2940d63, 0x12801b63d1d6e, 0x1280b32e58c0d72, 0xbb8b4c807d7c, 0x8ebb386a38c0d72,
0x323975638c0d87, 0x3ba174b6951237d8f, 0x1b95f52febfd40c20d9c, 0x765403baddab, 0xadfd208e1d2dac, 0x16a803f154a1e45505d2dad, 0x1dd5ef825f53ec0dad, 0x29df0cfe96d2aa14205d0,
0xf8000a9562b420d9c, 0x36b2aab3fbee9b550c6f60150, 0x654b20202007952c84daf, 0x20000000000000001e3400bd959295ce7ed55baee1fceb, 0x3ae559f0435527420150, 0xc9437952f8d4a7af1ceb, 0x3babdf04bea240150, 0x52ba9492aa0b5415d0,
0x2000000000000000000160b577fbfb556a40ceb, 0x19680b65a00b9684da8, 0x80000000000000000005eee93bbb377ea240ceb, 0xa9a1b9b2aad9c6aeba3dad, 0xeee93bb76737ea240dae, 0x56b250007a1549592c84db0, 0x400000000000000000e4007766ddcfba736af6b6aa1420661, 0x52d550151a1c2a92aaa5995ddd4db0,
0x7756b04bea240150, 0xeead6086a240150, 0xa546749431a37652, 0x13fdd274b6d75254c0661, 0xc800837a749cd9cfbca8c76a61fceb, 0x400000000000000000e40064cf7a369cddfbaaa9ea61fc97, 0x54d5aad9cdaad9c76ba3ceb, 0x10aaad6d765c751abaa62d88,
0x421fccf96a3541d8f, 0x75761f186a240c97, 0x400000000000000003064005ab22a55ece7de547736a2fceb, 0x21555adaec9412baa62d88, 0x7576104353ec0dad, 0x100000000000000000090004eb53a2dae, 0x14b5540546c852ebeba3b50d55baeeee2db0, 0xeaec2086a240c97,
0x2000000000000000007200327fa1755ece4b2a30c20ceb, 0x54041c00b2c835527420767, 0xead6086a240767, 0x7569d123401c1, 0xeac586a2401c1, 0x840c20bc4, 0x4e1eb1237c97, 0x742dfc8a6240ceb,
0x3a3f836b31237d63, 0x75ea3541d66, 0x40000000000000000002e57747f06d66240d72, 0x40000000000000000002f7747f06d66240d72, 0x757be08e240d63, 0xe85b38a6240d72, 0x2b215336b31237d9c, 0xdb8415d482a538d41dac,
0x32a7f4a853b07dad, 0x756b4c8e240ceb, 0x10aaa9c7ab2721acbfa74c0d9c, 0x756b0471237dac, 0x21d277c76393b254c0661, 0x21d277c76b3b254c0661, 0xead608e240661, 0xead3a01405ef,
0x7562c71237ceb, 0xeac58e2401c1, 0x4906002d63, 0x8eb0756240d72, 0xfca4b6d0d4637da5, 0x24840e0d81dad, 0xa4a95294aa36c0db0, 0x1497ca06db1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x436b652836950ce37db2, 0x4000000000000000014d2a4b6fa04e1ddb3, 0x15db799d2836371ce37db4, 0x437e52836950ce37db2, 0x2a71aec9a59b0d5f40db4, 0xa94aa7729f7fb02b27237d14, 0x15dbf50941b5487b637d14, 0x15dbf50941b5fb0ce37db6,
0x9ce528dc0b63d1db7, 0x2bb7ea128363b0ce37db4, 0x1041057a04db7, 0x1029b57bb0985f637db8, 0x10abfa864357bb0986b3637db0, 0x14940be6db8, 0x100000000001ea4842979b93f304db9, 0x855fd4321abdafc986bea37dba,
0x21bf50941b5487b637d14, 0x2243651c984776637dba, 0x437ea12836a90ce37d14, 0x10abfa864357b1c9846b3637db0, 0x437ea12836d0ce37d14, 0x33bb2504929d7db0, 0x437e52836d0ce37db0, 0x64a5d7b6d2baa6bdb2,
0x11d608e240661, 0x1000000000000004a47f28e29409ef, 0x64703d20dd7d, 0x11c58e2406af, 0x12c81b38e19c0836, 0x4dbb03ab1237d87, 0x4a6eca86138c0d8c, 0x154b40dc481db6,
0xaa5afe0f9cb6eae3d4bdb9, 0x2000000000000002a95742a7fa5b6877a37d8c, 0xb4362c71237d87, 0x2ad2e8f7261a8c20d87, 0xac58e2420d87, 0x4fd56c608b1c57db9, 0x562f56240dba, 0xac58e240d87,
0xfafc0194637d3d, 0x22c71237d8c, 0x458e240d79, 0xdb576002da3, 0x14941f01fc0dba, 0xee85b29229401e8, 0x8ebb1a2401e8, 0x9fdaa11424a3c75,
0xa540eea494b004b9a, 0x3e93afbd61294027d, 0x4759ab14a3727d, 0x4e4c84755002b9a, 0x8000000000000c000564128ea501d55dd4c7c, 0x20002a7e92accaaaba4042a37c7c, 0x8eb0714a37c7c, 0x2f63b5b4fd2025c91,
0x65424042addbb, 0x4759ab123727d, 0x13794a85435526d42abf2393c91, 0x4de52a150d5495755d95b97d93c91, 0x4de52a15d0da92b6e35b97d7c91, 0xcca6740ea3281cf8, 0x40000000000000000000014fefcabaaaaaf686a37d7c91, 0x10000000000000000d54150aaaa847a37b6a8c0cfa,
0x1550557664272abad08d46e5cfa, 0xaaca54329b55d686a37d7cb4, 0x108ca92bcfa, 0x24840e3a84c0d72, 0x10dfa84ba3d686a37d7c91, 0x10df94ba3d686a37d7b31, 0x9fa5574ba3d684e3f50fd54, 0x9fbafa84ba3d68e3f50fd8b,
0x13f90a84ba3d6846a35f7db0, 0x8000000000000003d43212fcaaac8181dbc, 0x1fbf557b0862bc7237dbc, 0x1010e01724a8004dbd, 0x104b21aa5d55d7552954995002173, 0x250000000004803c2c802baabdabca9a932a50ca8b3a63b4, 0x1fbf557b083bc72373b4, 0x5406e9543212adcaaa8581bbe,
0x1fbf557b0862bd637d2f, 0x250000000004803c2c802baabdabaaa9a932a55d9514a6d42, 0x1fbf557b083bd6373b4, 0x16a8175743201aaaa8781d2f, 0x800000800000000000003cfd2aba5d3d5592c8c2a732a6d42, 0x400000000000000003000157b57b557b56baadd8753b32a6228, 0x3f7eaaf610712373b4, 0x3f7eb761071237228,
0x3f7eb6b071237228, 0x209416a1813b4, 0x4fc3252e8f5aed59b5f7d42, 0x2000000000000000000013216d08d4261fd69, 0x32992aa43686aba61fd8b, 0x3f7feb071237d42, 0xedfa86675458f36a6db0, 0x15dbf50a8655ed0d46a6db0,
0x15dbf509747ad0d4637dbc, 0x8000000000000004aaca94aa15557b4359b5f757a, 0x8000000000000004aacaec9542aaaf686a35f757a, 0x37feb07123757a, 0x4000000000000024ff75574ba61df0aab6e5b31, 0x1d9d2eec8b1cce5d69, 0x24940eaa181d8b, 0x4000000000000024ff755742ba61d68f36e5b31,
0x8000000000000049feeaae8574c3ad1c6e5b31, 0x3e9f7283897d7b31, 0x295091acab32a5506aaaaba1551ed540d19, 0x2a550934ab32a5506aaaaba1551ed540d19, 0x52a00ce01aaaaa8a1381d69, 0x2a002cca9556c613955df7550d55e40d19, 0x52a123596c212aaaaad91ed540d89, 0x2a550934aaf6a630eaaaaad91ed540dbc,
0x14a803394b20d55555b2381dbe, 0x14a82cf00d5554196d81dbf, 0x2159d55bb95d399d686aab6e5dbc, 0x168482ccaccaaa9eaaaab255550ed540dc0, 0x405665641ac8b2500dc1, 0x2f295b58386e17d7dc0, 0x94d59990001dc2, 0xda9b86d6d26aab325550d4dec0dc3,
0x405665641ac8b202dc4, 0x52000accacd8c26aaaaeb551c7e1dc5, 0x1f4adac1c3db7d7dc0, 0x832052a013a0cb4272aaa7f72e81dc6, 0x40000000001a000001e000c854df555aba733a9505d7c02b9, 0x8016f3baab635d3d5d2aa8f73e19fc, 0x1f4adac1cfb7d7703, 0x1f4adac1c1bf7d72b9,
0x1f4adac1cbf7d72b9, 0x3e95b583897d7228, 0x100242b3a63edceb475f7d742b9, 0x472a00f9fd2d703, 0x12941ea94d19, 0x8000000000000000160800dfea8eeba3592ca65237dc0, 0x2d503960079686dc6, 0x4065aa00200796a84dc7,
0x8bdd907ca4dd4dc8, 0x10b04010400f2084dc9, 0x2f29f583897d7dc0, 0x3e9f583897d7d91, 0x4000000000000000a86574bf2aab23d46a6bbe, 0x170a8545a8242a6dc0, 0xa4006b655b570d554a1730d4c2a6dca, 0x100772dddf845821730d4e3bdcb,
0x3ee3f72f891237dcb, 0x1485dbf82eaa52ab86aaabaa94f811dcc, 0x148587c17539d5c35550a864353995fd1dcd, 0x148587c17539d5c35550adbb986a615fd1ceb, 0x1f4cbb97f4d1237394, 0x100000000000000000000eb186ff86e1f57934, 0x3e9f72f891237bbe, 0x7d3ee5071237b31,
0x33a590c80fabd63bceb, 0x2120af6b333e7f5555d6abd57c0173, 0x290d057b59959b0cd55541550d4c2a62ac, 0xc9543774550cbff8aaaaaad91fd4022a, 0x64aa17f2ba19f280aaaa87819f2, 0x2503c7aa6752da400af4d31dd54, 0xad4266cf57b97ff1555555b23d93d55f3622a, 0x2e3ec8708ad0061b,
0x4d6a00ce01aaaaa85819f2, 0x15a848c1bdaaacaaf9d6d55554eeaaaf53d55f722a, 0x561a0a1555959b3adaaaaa9dd555ea615f722a, 0x1f4cbaff4950ce3722a, 0x103aa06cdfd0a6da022ac, 0x2950919eea16a8e6aab6b950fd401c1, 0x4085665543a824a671d, 0x1079eeb6ee7550cd554590d4c2a61c1,
0x52a12306f6a15506aaaaad90d4c2a63de, 0x26b50493201aaaaa8581d2a, 0x135a8484cf7902aaaaa8581d2e, 0x2a123066b655506aaaaa7790d4c2a63de, 0xa542467d9a59aaaabae55ea35f7d54, 0xbf40df7d0aa854bab5b5b98f54ea6dbd, 0x56a092742aab2aa9d5b555572e98c2a615f7bb7, 0x1f4cbaff4d0ce37173,
0x3e9975f890ce37173, 0x3e9f5f890ce37173, 0x1d5020a82cf00d5554196d811c1, 0x295055d72d4a5906aaaaad91cca611d, 0xe81541546c9feca8755551aabc8e35f711d, 0x3e9b55f89123711d, 0x5200b5f7173, 0x150a0033c001d6401c1,
0x7d3eb07123711d, 0x14943ca0622a, 0x42b3337fa7591437b77d7228, 0x2152fad668377d7228, 0x42a5f583897777228, 0x546a9f663cc02ac, 0x42a5f583897d7394, 0xeeeaa83a18dc7eeeb1fd,
0x574ee564f5555d29eaeaaf13de, 0x1000000000000000a080065b6, 0x10000000000000003e421aaaaac81815d5, 0x1001574d7d64ab5555d2b986aba6e9171d, 0x574ee549d1eb475f77773de, 0x8b210d555565c681934, 0x4255f583897777b31, 0x574eddc9d1eb475f7777bb7,
0x429f583897777bb7, 0x1dd955507431b8ca9d4b1fd, 0x574ee549d1eb475f795771d, 0x574ef49d1eb475f7957bbe, 0x15dd955508742b8ca9d4b1fd, 0x574ee564f55555950ca867e6f21143, 0x52a012a12aaa9eaaaaad96d981060e, 0xae9dca93a3d68e37957143,
0x10a642101750692b1fd, 0x5775dd54aaf52dbca8be6f2160e, 0x5ad9dd50202900d5554196d81bc2, 0x1502415ec6fae2aaaaac96743672f52cc, 0x429f583897d71fd, 0x54167ee9baaac8b6aaaaa2a97c6e52cc, 0x12a857d6b97b8557d72cc, 0x2a0133aa6eab2a7aaaaab647f5d95460e,
0x155286aaaab279457bbe, 0xa54027656555645b555553bc8e377d4bc2, 0x150afac1cbf7777bc2, 0x832bb3278456a640bfd, 0xb540fe3bd4a8f092900cb4, 0xa5540fedd4a84f092900cb4, 0x152fac1cbf7777cce, 0x2a15f5838977771b5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x2a5f583897777228, 0x2a5f583897d72cc, 0x522ac843d00261b, 0x3e7e853a47ef1bbe, 0xe9decaee83a8d3ef1bc2, 0x2950099dd55555524d5555451ce81cce, 0xa804ce9daaa853555551475f7777ce5, 0x33f6aaa1dad09c52dceb,
0x2a0133a76aaa4ac9eaa9fc655f7777177, 0x74ed5549d1eb475f7777177, 0xcac9dacaab574c2a7f09c52dce5, 0x5f4ed649d1eb475f7777b6e, 0x9f4a3f40ba2bbe, 0x65aaa50da79457bc2, 0x3e1d46fa56ef1d1d, 0x3a67952ac85f182ee91d1d,
0xcab40407777654031cb84d2e, 0x255f5838977771b5, 0xcac9dacaab574c2bf09c52db31, 0x29f583897777228, 0x29f583897d7b31, 0x856665dfeab3ad50d74c0b6e, 0x1d0b908f41bb7, 0x2a15f5f891237b6e,
0x2a5f5f891237ce5, 0x215ad01918f3610132064037c, 0x542beb07123737c, 0x54beb07123737c, 0x53eb071237b6e, 0x2bb2a1055554cbf12ee2ce5, 0x4a35838977771b5, 0x367dd935325f5f57ceb,
0x642fbb26df04a37957ceb, 0x57742a10e8793b4c0d1d, 0x1253ed28aaab32794b4d42, 0x2129857a3df04a37957c0c, 0x4a3583897d71b5, 0x47583897777c0c, 0x542fab326df04a379555c6b, 0x82875d4a7d1ef825f579575e7,
0x211a857a3df04a37957502, 0x47583897d71b5, 0x954009bf50f502, 0x15d9508ba3df0a35f75e7, 0x800001e2ac843d0025f9, 0x540267555556455b59553e9fa95f40c0c, 0xecaaac8ba3d68e35f75f9, 0x1570f2d1c26a6c0c,
0x92a1d07552426ce5, 0x8eb07123727d, 0x55fc1c90ccaf60502, 0x42afe52e8c90cef605e7, 0x14c80e198cc0c7c, 0x6dab0712e55e7, 0x8777dcba6da8faa6bceb, 0x2a6faddd37edcfab22bd37,
0x20f2a7ac85086d54, 0xb5a063c0000d5a0dac, 0x5e4480819516d65c3d08629e, 0x44b410151b21d959bbd975595baad9faa029e, 0x8017fb2b2eb03513a229e, 0x7d3eb0712ee229e, 0x400bfd959758f5513e1767, 0x7d3eb0712e529e,
0x40000000000000000b0006575665641d18aa31c20d91, 0x100000000000000002c10014eec83e54b29dd4d98, 0x2e1002190ddac, 0x854b2eb0712e5394, 0x8777dcba6f8fab22bceb, 0x1254172a04d91, 0x57775554d4e06a240150, 0x8000000000000000160800eeeeca82e55a9dd4d95,
0x2a52c8c601c0d98, 0x8532eb0712e5150, 0x853eb0712e51fd, 0xa6417a3031fd, 0x54b2eb0712e5394, 0x92a09f0c2b22bceb, 0xeeacacb74595535b2541d2e, 0xeeacaaab74db5b38d4c0daf,
0x532eb01712e5c67, 0x400000000000000002c0077775555f461e55a9dd4d2e, 0x532eb0712e5150, 0x47500ee5b31, 0x10e845d142606c67, 0x774a0ea8c6375384d2e, 0x1f7801a1dbf6e8c5512f6012c, 0x2fa761b5e8b2aa6a0d41763,
0x8eb03512e512c, 0x8eb0712e512c, 0x1f0c2a2cb150, 0xa94953c394c01b5, 0x6ffd60e24057a, 0xfa965d60e2405e7, 0xfa97d60e24011d, 0xabbacedbf6e46aa0a742129e,
0xa965d60e24029e, 0xa97d60e24011d, 0xa7d60e24037c, 0x2105d60e240218, 0xab5d60e240218, 0x864a2cb873e0d41394, 0x150d60e24011d, 0x11d60e24011d,
0xa6417a0412c, 0x800000000000000000002a65e1224014f, 0x1b68022401e8, 0x800000000000000000002a47f1624027d, 0x2380224027d, 0x5da0eb12e5502, 0x1791b4042bc057a, 0x9dc1d624057a,
0x4ee00897d75e7, 0x4ca1f5ef, 0x9dc0112e56af, 0x9dc011237712, 0x13b80224072b, 0xb41d6240502, 0x16802240762, 0xcbe815773ae5763,
0x197075897d76cd, 0x32e0eb12e5763, 0x65c1d6240767, 0x32e008a57d79ef, 0x10000000000000000521c8deeafae5b6e, 0x1970056f7d7ce5, 0x32e00897d76cd, 0x2e0ad14af60ce5,
0x65c0112e5cec, 0xcb802240d2e, 0x17d028a57d79ef, 0x2e0eb14ae5763, 0x2d4aa82809853aa4ea465ddf7d36d71, 0xb54e78529f515401d06d90, 0x290d012f54286466fdf7d7d71, 0x5c0114ae59ef,
0x5c1d638c0767, 0x154e8424481ce5, 0x40000000000000003dad50bf67d4baaaa7ae53d71, 0x2e00897d75e7, 0x5c0112e56af, 0xb8022406cd, 0x8000001865640be3d182767, 0x400000028dbf9515fc0c0c,
0x20eb14ae5502, 0x40114ae5502, 0x40112e5502, 0x41d6240763, 0x802240620, 0xa4e1ab14a371da, 0x159bf55949a49ca379ef, 0x4eefc29786506c06ec,
0x37f21ab142a376ec, 0x9f6e41479409ef, 0x6ce1ab14a376ec, 0x4e1ab14a37c0c, 0x9c356294057a, 0x92716784ba129ef, 0x435629409ef, 0x6c00ee5c6b,
0x75aaa1d408bb2336c9b, 0xfd80d14a371da, 0x7d24a942161da2bc9b, 0xba8c0b14a37c7c, 0x94a085f9ca75c9b, 0x2017434ac10cc2, 0xba80d14a372e3, 0xd80d14a372e3,
0x80d14a376ec, 0x101a294057a, 0x229405ef, 0xb564142046bac5, 0x800000f028081c0c, 0x5321ab12e5c7c, 0x821ab12e59ef, 0x7ec6a0238677d7c9b,
0x7ec6a038677d7c9b, 0x13796ae8326ce197d7cba, 0x20000000000000000ef2d5d06482197d7c54, 0x136c32b84cba, 0x12d74169040cc2, 0x15d99d00aee9d7cc7, 0x7ec6a03897d71da, 0xaca55742399599287f3a2c54,
0x1bf551e48677d7c54, 0x37eaa038677d7c91, 0x6c6a038677d7cf3, 0x800000000000007a815d07ad033a2cf8, 0x157f551e4897d7d14, 0x1bf551e4897d7c54, 0x128c0b12e5762, 0x37eaa03897d7c54,
0x6c6a03897d72e3, 0x115640a6854c0a98, 0x40000000012000c004000fa507a8, 0x332955d1edb254c07a9, 0xd8d40712e5762, 0x40000000000bfdd99086a5d0c85325547a9, 0xd9c0712e57a9, 0x11564020437bc8b,
0x652aba0b12e5cab, 0x3e595d00d8677d7104, 0x2a555d058677d7cb8, 0x9d9de83eb4bf7777177, 0x32b2012654c5b228, 0x2955d0586777773de, 0x2955d058677d7104, 0x3e955d05897d7143,
0x4ef74a5d015b813de, 0x2955d05897d7cdd, 0x652aa038677d7cf8, 0x7d2aa038677d7c9b, 0x54aaa038677d760e, 0x52aa038677d7104, 0x52a01255999d1d55555b20b8171d, 0x400b79dd5568dad758640c91,
0x5e52aa03897d79fc, 0xa848b700d555542cb52c91, 0x10ed50074ca8d50806cb8, 0xa5bbaaa06957cbeb23acaa806d14, 0x295090134cada99aaaaaa28f4d23b2d14, 0x654aaa03897d7d14, 0x652aa03897d7cab, 0x800a55999d1e55564b20b8171d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x400fb590a9f252cbad256218, 0x4782008200f5684cf8, 0x655a008200795684d15, 0x800b76b3aa2e75f6c1bf7d72cc, 0x7d2aa03897d7143, 0x54aaa03897d71da, 0xee941d012b84218, 0x52aa03897d7143,
0x5aa038677d7104, 0x5aa03897d7177, 0x41d058677d72cc, 0xbc82038677d72e3, 0xd82038677d760e, 0x295503dfbaaba0e9c814837471d, 0xb4018f75dd4fcf54b5299d7749fc, 0xa4b7a94b6e,
0x82038677d7104, 0x41d05897d72cc, 0xbc8203897d72b9, 0xd8203897d72e3, 0x2d006f597750b46aa5739ce43237460e, 0x295503c7bbaa13c24a9645d4703, 0x8203897d7177, 0x20000003d9550c874faafb812b9,
0x400fb59d553da9506a65629e, 0x100e584a437d392f4c02e3, 0xa95540712e51da, 0x159dd994e9be08c0b29e, 0x277ba52e8bb3b812b9, 0xa5540712e5143, 0xa640712e5143, 0x1040712e529e,
0x2038677d72b9, 0x6407052e5143, 0x4000000000600000e156541ac9f3a6ed2e3, 0x101d6f7d760e, 0x203897d72aa, 0x40712e55e7, 0x5741619c060e, 0x2baa52556c7b0e6a66af,
0xf87255019090bca9fa39b5f730ab9c0703, 0x195bb0a4b8ece3b271d, 0x2b2d164295594a863772d, 0x800002800000000002d200156bb27bacdabab54b2561e9, 0x46a3c90ce3771d, 0x40000040000008000000d2006f795b193231b986ced2762, 0x4c11a80e19c07a9, 0x46a03bb4e37703,
0x800000800000000000651400cd5d093325504ba155274b, 0x8d4070ce37703, 0xa8a06dea28214d71d, 0x54070ce37740, 0x20000000000000001fa308213f57762, 0x74aaba0c912377a9, 0x74aaba0b123760e, 0x329551e4ade37939,
0x1d2803ad423f41592c849ef, 0x10037542aa3c912377a9, 0x75fd5407123760e, 0x75754abb2586e2407a9, 0xaea9574160a407a9, 0xeb5406ab84939, 0xaafce42e8d765213f577c9, 0x5754aa3c3712376af,
0x8dc12152d72d, 0x66c1e15557c9, 0x746ea3c912371e9, 0xa9e309cee9006af, 0x2a49b2f270fe157186, 0xeb8d407123760e, 0x118d40712376af, 0x6566555653b722cdc9c8640703,
0xea540712371e9, 0x115407123760e, 0x135433a0725a926af, 0x7d20648295fb2703, 0x5e1550aea57cd906c6e32712, 0x7c30a9a15774b, 0x1000001000000000000eb29501e00a55552aa847a9, 0x2000002000000000001d65200820a820655552aab817cd,
0x100000000000000000ea0025d30355664a2a84857, 0x400000000000000005c809f96fabc8d55959caa54e6d2857, 0xa540712371e9, 0x540712371e9, 0x823c372a823760e, 0x411e1bb8c7e37712, 0x25d1eaf7528237857, 0x1595d379b2754f2593fb95f3695f,
0x411eaf7482336712, 0x823c37482336712, 0x823c370ce3760e, 0x656e3dee375fb95f7712, 0x4107aa0aa47e3d195f, 0x56576495559b5a864aa3f579ef, 0xb4360165550f9fc, 0x823d450ce3d195f,
0x823c90ce3d1712, 0x756118c0f5795f, 0x823c90ce3760e, 0x23c90ce37712, 0x1934ba13546a69ef, 0xc81db5eaecc82157a98, 0x19553792564a0ba415f7ac5, 0x22c8400840c50006be0,
0x82d08b0ce37648, 0x400000400000080000000051c8dc1f9cddaab43a5629e, 0x20000020000004000000b0096dcb9d256aaa543a592651, 0x8268b0ce37104, 0x3259c342f648, 0x4070ce37104, 0x41d064ade3714f, 0xa895590212861d2b9,
0x411e4ade37661, 0x83a0c9123714f, 0x823c9706372cc, 0x823c90aa37740, 0x411e49f63774c, 0x823c91237740, 0x23c91237712, 0x41bb0f23b1c214d74c,
0x1040357063729e, 0x104077063729e, 0x104071237177, 0x4071237104, 0x1959079f44cb177, 0x323c95bc029e, 0x647922402aa, 0x27ea037aa751aaee32cc,
0x47922402cc, 0x80e240104, 0x200000000000000000000f0671ade37322, 0x4b2ab3eae66cacb566fa5550f334, 0x800000000000000f2ab3eae66cacb566eb797334, 0x640f24ae4e37334, 0x520e4ae4e37334, 0x41e4ae4e375b5,
0x430701a07aacac81815f9, 0x193d5f480b797651, 0x83c90ce375b5, 0x1079219c060e, 0xa4a0c950a37728, 0xa4a0c91237322, 0x9a0c9123714f, 0x12cf839fe64c32371e9,
0x2a00329d5298aaaaaa0c87f25474c, 0x80d3f3d5baac8aaaaaa10c87f26762, 0x402b39c6979012113267cd, 0x5260aa0aa9caea374728, 0x2900a46f201aaaaa842b8174c, 0x52120fcd6436eaa0555542196b8174c, 0x10a500cf3a6a0021551664022b, 0x5260aa0aad42723d122b,
0x29075057f54272371e9, 0x520ea0aad42723d122b, 0x542405219d1d555542ce552728, 0x29502c00754968474c, 0x109252550ce8f32a2edce5527cd, 0x12a8243326f201aac8781857, 0x116950002f549684961, 0x52004dffdeab85080a929ef,
0x4dd28063dd001acb5ce929fc, 0x6520ea2ad436371e9, 0x6520ea2acb6371e9, 0x3a6cac821ad4290aad22b, 0x6520e4acb6371e9, 0x10a1490523722b, 0x44a400dfa7545aca8b218156a, 0x4d0416574800081703,
0x804eeea9c635595156a6ee1f2d712, 0x520e4ade371e9, 0xe92924c74d334, 0xa41c91237322, 0x83c9123714f, 0x544aac8b0d861d22b, 0x4b3645572bc0334, 0xa8048f3faacafcf9daa6945b5,
0xa41c95bc01e9, 0x14839224029e, 0x7577429b137aaefaa12ad2aa, 0x83c972bc0322, 0x83c95bc02aa, 0x10792240334, 0x54a4a9e91f4c01b5, 0xa495035bc01b5,
0x80af855bc01e9, 0x1015035c9c037c, 0x1015035bc011d, 0x562405b5, 0x1d9bf163fb5a561e8, 0x1481ee0c01e8, 0x1018fee0c0661, 0x809f769c0712,
0x1013ee0c0661, 0x200ee0c0661, 0x12a81e19c0712, 0x12a81e2405c7, 0x25006240712, 0x1481e2401b5, 0x200e19c029e, 0x2040e2402ac,
0x200e2405c7, 0x10372bc0740, 0x153aac07a9, 0x1035bc07cd, 0x2e3040836, 0x290409ef, 0x22409fc, 0x150092a9cb8f55551df9d66ee123ad,
0x1539703eb2a34964ee5a98, 0x153b51eaaaa348564eee2ac5, 0x153f3556a5964ee5926, 0x2a62d56a5964ee5a98, 0x14834c33a2ac5, 0xa9cbc8aab52fddeee25d5, 0x80000d00000000000000697f50aad8d928bfeb3b6e, 0x22ca9cbc936baa2d5d2ee21e9,
0x365d9640555556473c20b6e, 0x1539791556a595eee21e9, 0x153f91556a59556ee23ad, 0x153f91556a595eee21e9, 0x2770cea82954d2ee23ad, 0x75540163d75d5, 0xb400f3c001f420b92, 0x153f3556a595eee21e9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x153f3556a595ee51e9, 0xa834c32ee23ad, 0x2a7a7aa82954d2ee2ac5, 0x5f6c0054d6fc0b93, 0x153d3d556595d2ee2143, 0x2a62d56a595ee5143, 0x400001d4590801081a98, 0x5a0b3d5feefc95596aa83abba50ac5,
0x80accaaa8359000b93, 0x3ba4ca805810bb1, 0x1006cb52aed480381bb7, 0x9c0124a8ca02000bc4, 0x153f03eb27494ddc2ee2926, 0x4002a8cb5706e82a2874055a, 0x153f3556795ee51e9, 0x2a7b609254daee21da,
0x1d2801ae121da, 0xab4072ee255a, 0x2a62d54e795eee2926, 0x2a62d56795eee2926, 0x2a62d56795ee5143, 0x54c5a8495ee5143, 0x4e3401e9, 0x546a8495ee5143,
0xb80f1ae5926, 0x808495ee5941, 0x4055679556ee27a8, 0x1254037986c54, 0x40556795ee5322, 0x80a8495ee5143, 0x406e5322, 0x8495ee5143,
0xca6404c9867a8, 0x10012aa6c77, 0x134aff2fc7c, 0x40000000000000000000037c06a6173, 0x1092bc0c7c, 0xa80ac0d56ee23ad, 0x520f3dd7eee5d4555556aa83abba50346, 0x5405606f7777346,
0x52aa058d4c93f99a, 0xa80ac0deee299a, 0x9bc06abc0ac5, 0x82ac0d56e53ad, 0x14a82cf0c0555555a29640208, 0x541a2ca852aaa5aaaa879810705, 0x32d25606f7df0705, 0xadaa41aacab752d7d7934,
0x2d25606f7d7208, 0x415606f7d714f, 0x82ac0dee5208, 0x82f0c3b2872aa, 0xeaad40801346, 0x1518c06d549213ad, 0x5546a0cac952a921621, 0x55462bb4952a8321621,
0x55462bb4952a825621, 0xac50c13b283a1705, 0x2aa32cd66955aa5705, 0x2aa32da6955aa5621, 0x8ab7055785934, 0x547cac13b283a1941, 0x2a047204b6e, 0x12c6a7a002b74,
0x2aa50e561ab955aa5941, 0x2aa35a3b955aa5bb7, 0x5554a1cac3b282ae2bc4, 0x554a49ac95282ae22e8, 0x74a60ca8976825bc4, 0xf943b29a1c3d, 0x2aa34d66955aa52e8, 0x2aa35a6955aa52e8,
0x2000002dc4cac3b2d82621, 0x2fe2be9c177287705, 0x7ca1d954f6941, 0x5c4e9c3572ab82bb7, 0x5ed21bb4796bc4, 0x5c1b861d955a36bc4, 0x5405a6955aa5621, 0xa80b4d282a5c7a,
0x1000000000000009492abab3321ab955d65c86, 0x40000000000077281525c8e, 0x11b9f366002c8f, 0x75dc3bb9c3b2a825c86, 0x321dda1d955aa52e8, 0x4259784302abdfec86, 0x26a0df4e1ba955aa5c86, 0x23ddce1d955aa5c86,
0x23dda1d955aa52e8, 0x15243c56c90, 0x2a77207baa552534c92, 0x21a400074ec97, 0x755de4dcb2d528d5d436caebb148, 0x40400aa48271b, 0x4a6ecc9e1002c9b, 0x755de65a3b4dcabaa6c155456b,
0xa84fc09ae542901c2d91ad41fa, 0x755de65a3b4dcabaa6c554148, 0x9aa57367d3ba955a74148, 0x13507367d3ba955a74148, 0x13507367d3d955a74148, 0x9aca16ae80131a, 0x171ee7d3d955aa5148, 0x2000001d764dd042178231a,
0x153c1280133f, 0xa9dccb674a60baa5527434f, 0x153553e74ba77a85709, 0x15707add3ba955aa5721, 0xb9a839d2807783, 0x1707add3d955aa5709, 0x98cdd9900191d, 0x171edd3d955aa591e,
0x200ee177397308aa52a920aece921, 0x2b950a0ead06c9b, 0x5556766420eb251212cab, 0x21141ba376bbc9a455004cb4, 0x8503f5c30a455004cbc, 0x100dd5773973973d4a96754956aece921, 0x2f0a4a62a92682a9a, 0x273ec8166822cb4,
0x1771af5a1ba955aa534f, 0xeab40ba14274921, 0xcaa9555b2b3b21d0a5aa5cab, 0x1d52ca56566ec3a10aa34cb4, 0xeab45f0f401cbc, 0x563800864009d2cc2, 0x292546a4029500c0ecc7, 0x4009ce72af73ed5954994aececc2,
0x201baa72aeaf2e6ee73529549554aececc2, 0x1996ac8e02527294eb2041d2361, 0x174af5a1ba955aa513e, 0x174af5a1d955aa534f, 0x2e0f5a1d955aa534f, 0x2e3da1d955aa534f, 0xa94a78970eca3361, 0x23729fed20bb5aa34709,
0x3aa63929253baa5ce534721, 0x1d5372b66ce60da5aa34709, 0x1373ae6ce1d955aa34721, 0x2f1dce1d955aa5721, 0x426e906ce1d955aa34709, 0x13e854b08a6850a9a, 0x54092a8432384000aacecb4, 0x9b97ddfcc99b53b350daa39038c,
0x415ce1d955aa5148, 0x43253fe94ec0aa34709, 0x1372987a5d3d955aa34c86, 0x1698edd3d955aa591e, 0x178edd3d955aa5c86, 0x43253fe94c1ea34c86, 0x23d503e0b4502cb4, 0x2ab2b257bd94c8edef2e39d371cc2,
0x2ab2b257b959d599687de5c674cc2, 0x2d31cb21d955aa5cc2, 0x2d31da1d955aa591e, 0x2f1da1d955aa591e, 0x5c60eeef9f7552a99f90cc7, 0x414b21d955aa5cc7, 0xa44a8d6912aa70cc8, 0x404c8050cd3,
0x415a1d955aa534f, 0x1080ab9c51aaa3cd9, 0x4d526807d95cda, 0x2f0d5ce6955aa5cdd, 0x4055ce6955aa5cdf, 0x20000059feea19d4aa955d65ce0, 0x4d520e9c1772a85ce1, 0x2f1dce6955aa5721,
0x84bbb8b51ab0ce0, 0x42d57bb8b68ab0ce2, 0x415ce6955aa5148, 0x852e6aec721, 0x13713bb3a0955aa30c709, 0x9b43dd9d4aa955aa34709, 0x10b9be1c802ce2, 0x1739ae54b24a955aa513e,
0x7564a959dd9692ba149cc92f, 0x169ae54b24a955aa513e, 0x9a54359d9b5aaa5aa592f, 0x2f0d4b24a955aa513e, 0x2f0d4b26955aa513e, 0x131eb37631aaa5aa5709, 0xab42539c204a7cab, 0x2f0d5a6955aa591e,
0x10000000000000007294010a45f0ccab, 0x4054b26955aa513e, 0x5edabb2b2adb5b5554aa91cc2, 0x4055a6955aa591e, 0x1505ae2cdd, 0x23de764c35528a5a70, 0xa920a9ae5c6ae2cdf, 0x42154a5054dcaaa956fce4,
0x414b20e955aa5cea, 0x414b26955aa513e, 0x415a4a955aa597a, 0x5de4af9728a5a70, 0x5775ec3cea70cc7, 0x754d54f7282b6a6f770adeadb38d, 0x2001ba5aae0714c2abb644, 0x490058012673d79b16c291c2abbb1a,
0x80000080028069532c62d84f082cea, 0x800001676a6e6bbb352aa557cde5caaabbcea, 0x24802c0093f93d79b1565509c2abbcec, 0x1075dd1d56565aeaba04cef, 0x3aa727bb8dbea6fd0aabeadb612, 0x2e60d75520a8f7aaaa197f, 0x98d79bb30fa9ba5aaaa30612, 0x415a6955aa5612,
0x80ab825ea5621, 0x8d770a2865a70, 0x27758e3cf1, 0x4c0dc7a94dea5cf3, 0x42275ce694156f705, 0x844eb9cd282a5705, 0x1082b9cd282a5cf3, 0x82b9cd282a5148,
0x10835b50528aaa70cf5, 0x94bd2bd6ca7a33dfcf8, 0x80ab43b282a5cf8, 0x1527c554d14, 0x159d952bb967c60add16, 0x80ab4d282a591e, 0x2a52e9bca61fffd16, 0x44e964d282a5bc1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x100000000001e1d1b8e7c7fd9382d19, 0x4c2cfec8ee537faffd1d, 0x82964d282a513e, 0x83dbedb57565d46eaba04cef, 0x400000000000001f3bad570db30cc2abbd1d, 0x44eb4d282b2197f, 0x44eb4d282a597f, 0x100000000000f30b3e51dca724ffb07,
0x21b1ae40aaf64e7c0bbbd, 0x2130b3f6d2b94dfa6109dc, 0x82b4d282a513e, 0x21015738082a5612, 0x1015738082a59dc, 0x21df4e9516cea5a5f, 0x21eee77e9c156fb08, 0x10f770116b0ba7,
0x2130efa71dad9ecea5a5f, 0x844eb9c6782a5a5f, 0x1089d738082a5705, 0x2105738082a5612, 0xbb899165705, 0x105738082a5148, 0x20000000000000000000948354a55d69edf705, 0x20000000006802d4146a80001a5f,
0x2d504acb8d6742901cacb65a25b9, 0x3a0b5e8003d684b08, 0x54004df5764fd4b5055565b2d4e5b9, 0x22655a1bc156f0fb, 0x2265477697482a517f, 0x23901cd0815b9, 0x44ca9643782a5625, 0x44cab43782a50fb,
0x32a61b0adda41554f17f, 0xe81d9592bdd4cfa556f625, 0x11879592bddcfa556f625, 0x226566ec5514aa5ba7, 0x44cac945514aab0bb2, 0x11a40fa485bc1, 0x10b4017762c7a, 0x44cab42074aa5c8e,
0x98fd2fada5376ae2ce0, 0x2bd50d54caaaa81cec, 0x9cea1aa4aa81cef, 0x44cab4074c6a5cc2, 0x44cab4074aa5bb2, 0x899568082a5cc2, 0x43a371de8a9685cf3, 0x400000000000000000012483da8c6bba33aabd19,
0x4055a1ba74aa50fb, 0x8405420aeacae82aa3cf5, 0x131fa50955cf255f6d19, 0x4055a14a564aa5cf3, 0x4055a14a74aa5c8e, 0x4055a4a74aa5bb2, 0x42725996529555469cc8e, 0x80ab49482a55f4,
0x4c7e95af2181c8e, 0x23680f4081cf5, 0x4c7e943ad281d19, 0xac7568082a5d2e, 0x21d08ba6eb6527d37, 0x42d06eb65362d3a, 0x11b94376ad2a82abb76aa70d3f, 0x2fb235dab7ec15595bb553dbd3f,
0x2391aed5bff6a35dbb553dbd3f, 0x85abb501aaa530d44, 0x47235dab7fe4d46ba5553dbd3f, 0x42d5dac8067551ccd4b, 0x101568082a59dc, 0x2d2ae81c8e, 0x20c32a1d699f525d3f, 0x847f963304eaa3d4b,
0x1d5d4ade4a179750ceee1d4c, 0x26915e4a17f50cea64d4c, 0x981b4e3482a5d4c, 0x4d22b9b9463095cd4e, 0x10801486e196dd4f, 0x400000c3e7f4042674a9c973, 0x981b49482aa3973, 0x21d4ac34ea99d5aa61bd6e,
0x3afb2b86970ee42cd71, 0x7577ed7e54bd99ecea64d79, 0x21d4afca9099ecea61bd87, 0x4d25b49482a5d79, 0x3a71dc36fcfa85d89, 0x1d5692d4b87675376bd8c, 0x64a55d9280d406d8e, 0x17595950c879d5dd043a52d90,
0x1d5692d4bda6cea64612, 0xeab5bad4c836750ecb97a, 0x981b49482a2b97a, 0x981b49482a5612, 0x46bc9435516597a, 0x7ec5792a7d7b76a597f, 0x130368082a597a, 0x10568082a513e,
0x401b3a13c6ea1adaeafa942aab25573f97f, 0x2000000000003d401095566d5fdc15b59550b35795739bbd2f, 0x2007002909543255b5d1a94aba5573fd3f, 0x4000000000018036742591a475b5d1a942aab263573cb97f, 0x2000012d0000d2f, 0x4000000000d000072a853ab2004ddbd4c, 0x2158eb25eb99ddcaa597f, 0x2158eb25eb99f4aa5d79,
0x4100909d8555ba3d7fd1aa984cf0, 0x154a8480aeaecaaaa96aaaa99590cda12d8c, 0xa54006574292d55543cda2d90, 0x806aeab6d6aaa614eb986553ce59a, 0x14a800cf9405555542fc125eb, 0x4202b264eb99f4aa559a, 0x4202b25eb99f4aa559a, 0x4000000000d0038014852eeb255b5d1a94aba5573cba02,
0x4000000000000000f0ad001550a4e2aaaae8181a0c, 0x200000000000000078500d29526a1155555640dc0ed3f, 0x4000068000000001a0e00025719d475b508fdccfa635739bba02, 0x80000d00000000000600025719d475f0cf5ccfa5574bba02, 0x158eb25eb99ddcaa5a02, 0x3e06342042055b95550b35f57ed4c, 0x158eb25eb99f4aa5a02, 0x29df1e97f3c13d4c,
0x154a84bc32eaaca9eaaaaa159590cda12d8c, 0x202b25eb99f4aa5d8c, 0x2158eb25eba74aa5d94, 0x11a9cc13a581d95, 0x21353a83a3db33aeaac81d96, 0x4202b25eba5dcaaa3d97, 0x1000002b7b047a9b52c81d98, 0x2900991acdd55a1eebb643ed9a,
0x4202b25eba5dcaa5d9a, 0x13b0a83a3d4baa85555a3d9b, 0x109aa8d41d1ee9d755555212bd96, 0x108ad597eeba74aaa3d96, 0x2101597eeba74aaa3d97, 0x84e466edd7eebaa8555412fd9e, 0x2101597eeba74aa559a, 0x4202b25eba74aa5d97,
0x202b25eba74aa5d8c, 0x2ed01d755085575e2d97, 0x10d03dcaa01ea8781d98, 0x3abbeeadd1ebaabd98e4dde2d9a, 0x2100000000000000052fa08f6d4635d3bd75abd9e, 0x10027574aad55acfdb9a55caae226f, 0x2158eb2f4b99ddcaa597f, 0x2158eb2f4b99f4aa5d79,
0x215a86b2f4ba5dcaa5d97, 0x840000000000000014be823d0fa956abd9a, 0x2b1cfc15058afb3aabd9e, 0x2950951aa761557b6adeaa859afabfbbd759, 0x2000001e0049fadc1591acfdba9d5caa5759, 0x2158eb2f4ba5dcaa5759, 0x21357187a3df2654a7a5a, 0x2158eb2f4ba74aa5d3b,
0x42b1d643ba74aa5d94, 0x426ae130f47a915caa5d97, 0x21d0ab2f4b99ddcaa526f, 0x8400000000000001612ac823d0fa956ab97f, 0x100275742aad591acdadbaa8ecaa5cf0, 0x21d0ab2f4ba5dcaa5759, 0x1d5d0ab2f4b99f4aa5d36, 0xa8487b9d2ca9eaaaaa1d3cf4150d90,
0x21d0ab2f4b99f4aa526f, 0x10000000001a50b7a95555a0b5eb, 0x8742ba57acfdba9657420bd9a, 0xea9d8574ba3772aba95555a3d9b, 0xea9d8425d1efdba9654aa5d9a, 0x1d5d0ab2f4ba74aa5cf0, 0x21d0ab2f4ba74aa5759, 0x10ba8cc355efdbbdcaa5d36,
0x2390132181d9a, 0x10000000004956412fd9b, 0x1480684990f2195dc12fd9e, 0x1000aeb083594d95dc12fda5, 0x159a5907da9, 0x21b1986a3fdba5dcaa5d36, 0x426aa7056bb6a190e980daf, 0x21b18aa3fdba5dcaa5da5,
0x21b1986a3fdba74aaa3daf, 0x21751986a3fdba74aa5db0, 0x20403ea64db3, 0x2500d4c96d20000db4, 0x540a99599b0ca3aaa8781db9, 0x40093b53731cb47ab3f6e95552ececb7e3, 0x86c66ed57cfdba74aa2b7e3, 0x86c66ed57cfdba74aa57e3,
0x10d8cc357cfdba74aa57e3, 0x775a2aa5ee28217e4, 0x21786b2f4ba74aa5d36, 0x2175382af9f2654aa5daf, 0x4202b2794ba74aa57e3, 0x4956852fb287da5, 0x109aa8d4d1bbfdbf4aa5db0, 0x4202b2f4ba74aa559a,
0x8405643ba74aa5d94, 0x8efa1ae1bb81dba, 0x95232aaabfdd5caba55537bdbb, 0x2aa001bcaefb9a359f75733bb81dbc, 0x119a421dcacdadb99f5e12dbd, 0x158eb2794b99f4aa5a02, 0x12a405f287dbb, 0x158eb2f4ba74aa5a02,
0x8da2abe5e574aab25577bc3e, 0x202b2794ba74aa55eb, 0x202b2f4ba74aa5c3e, 0x405643ba74aa50fb, 0x15700caa5cf3, 0x11a54f1efa9abf5e2d8c, 0xc800aa6eaeeab3e8d652aa181d90, 0x15d58eaf94c9f4aa5d90,
0x40000000000000001eaad00516a02955684d94, 0x1d5d0ba3d4a8f777dbc, 0x115540073abdbd, 0x200685353aad66ed554e6ae557591b64a, 0x2158eaf94c9f4aa564a, 0x4697074679097435b754, 0x42b1d474bf4aa5d3b, 0x23348cba3592aaaf5e2d79,
0xb54024c6b1d5e0bddcaa5d8c, 0x21d55068a05ea806d90, 0x6452c9403c0ed94, 0x16a8049bcae955cfa351aabaa9e55e2dba, 0x192a804855dd5ca7d30a82aa181dbe, 0xa8049faeabfb9d6c2a0aabd4aab0611, 0x158eaf94bf4aa5d79, 0x2b1d474bf4aa5a02]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x43a30d474bf4aa5d8c, 0x10c942557cda94ba5573fd97, 0x2aba6e630b43b12fe7dba, 0x40343ad90f2195dc12f740, 0x965403c60bdc0, 0x3e73eb321aaaaac86595355bd29edc3, 0x27e6e63990d55556536595355b952fdc5, 0x200149550d55556466a81dc8,
0x10bddab6594bf4aa5dc3, 0x420fc339337ea5dc5, 0x400935706554abf2ab2befa395355b56cbdca, 0x8016b67239371d555654ba395355572e9bbdcb, 0x10bddaaf94bf4aa2b0fc, 0x21786af94bf4aa50fc, 0x219284aa0bda94ba5573f9ea, 0x8d56e1482feb21db9,
0x42f0d474bf4aa5d36, 0x2d501d4e99b3fdc3, 0x1d5d0ba3d7d751ee50dc5, 0x194c9400d280001dca, 0x2005d9dfc555555907aa52cebdcb, 0x10749403d5250dcc, 0x21d0aaf94c9f4aa526f, 0x276150745b95320f64a,
0x15d3b0a83a3594ab974aa5c36, 0x21d0aaf94bf4aa526f, 0x213b0a83a3774aa9f4aa5c36, 0x1dd0a83a372dab953ab0dc5, 0x43a15474bf4aa564a, 0x21b1a82a3f94ba5573f759, 0x15d75382af9f274aa59ea, 0x5574dcc6a48650ddcb23c36,
0x15db1a82af96af4aae50c36, 0x54069255591e35de2d8c, 0x4202af94bf4aae2c36, 0x24a9a377d9752a3d97, 0x8405474bf4aae2dc5, 0x15f9180eb081dcb, 0x2ba02af94bf4aa59ea, 0x9fd8d4157cd8dcba5592fdcd,
0x54069255591e35da3dce, 0x427f2631556b2af04ab2130dcf, 0x2135bbf550556b207eea750dd0, 0x4202af94bf4aa50fc, 0x15d391a9a377bf4aa526f, 0x8405474bf4aa526f, 0xbbdaaf94c9f4aa559a, 0x4000019fabbae842ba659f5b50c5f0611,
0x1716af94c9f4aa559a, 0x295d5357d67d6dea9572db611, 0xa800cb554a5aaaa92a1819ea, 0x24a8742cad865977bbc2, 0x8e4b2d51ecb546ab255d7c36, 0x202af94c9f4aa559a, 0x820eeaa8007c36, 0x1d37ddd55d2f8a1f62c46,
0x202af94bf4aa50fc, 0x85fc21855eb, 0x405474bf4aa5c3e, 0x405fe174a7ceb, 0x14abde001cf8, 0x856a1a83654aa5a5a, 0x856a1a8374aa5a5a, 0x57563a839ddcaa5d36,
0x57563a839f4aa5db0, 0x9baa82ad78e56c73a956ab2cc, 0x4202bfaa7d1aae2db0, 0x26b7aa156acc82a482a0ddc5, 0x8563a839ddcaa52cc, 0x8d57ab24aae2d36, 0x8563a8374aa52cc, 0x563a835dcaa5754,
0x2116c2eabaa5aaaaacacd4fa9d93a5a, 0x98cd5e5aaacc9f3bed4d05, 0x27366a50aaaaab3fa6a795f7577bd2c, 0x32013fac50a1000d3b, 0x2b1d5e3f4aa5d2c, 0x563a8374aa5a02, 0x426b006d4eee5b3fdb0, 0x8742a8374aa52cc,
0x8035652aa25e556410eb81db0, 0x742a839ddcaa5db0, 0x494955754f092a02dc3, 0x64a0925413babdc5, 0x1500992aaeaab56e555576ab5575b553dbdcf, 0x33a155e49f4aa55a2, 0x272ea7692d555564726a7dbf72bda5a, 0x15009977775595525d555451ce81cce,
0x3a155e49f4aa559a, 0x742a839f4aa559a, 0x400003e3d084aab5992bb5542a915a2, 0x742a8374aa5218, 0x19034a1815a2, 0x3af0d5e706654aaa30fc, 0x3b225428332bb2aa3a5a, 0xacac942a1954ddac8ab77a1cce,
0x75e1a8506654aaa30fc, 0x3ef0d42a8b2bb2a5d05, 0x290a964201ee55d0e, 0x7564b3255b0acfe942b76aaa1db0, 0x10b40177e0dcf, 0x5e1a839f4aaa3dd0, 0x64a587d6b81dd1, 0x1d5684aabdf3b24aa64dd2,
0x56c614cf87d654cf2bb2a64dd3, 0x75e1a8299f4aa50fb, 0x1023d6d4dcd4f2ba4fbb2, 0x801eead086aaaab239154aa15dc8, 0x75e1a839f4aa50fb, 0xbab4255bd5591c8aa553f5cce, 0x5e1a839f4aa5cce, 0x80a8709f4aa5dc8,
0x15db1ae83fe5dda3dd3, 0x150c16a181dd4, 0xe80a839f4aaa3a5a, 0xe80a839f4aa5dd5, 0x40541cfbb2aa3dd6, 0x80a839f4aaa3dd7, 0x80a839f4aa559a, 0x64676955edaacb74aaa0bcce,
0x4e3590d5275a0bdd8, 0x80a835dcaaa3759, 0x75e1a8374aaa30fc, 0x5e1a8374aaa3cce, 0x40541bbb2aa3d05, 0x75c5a8374aaa3dcd, 0x4000000000000000000000aed8d747fe9ae54c6a12bdd0, 0xe80a8374aaa30fc,
0x80a8374aaa3a5a, 0x800000000002aeb42d0ecfd65a550efcce, 0x80a832ddcaa5d05, 0x1db18aabdb5282feb21daf, 0x200149906b2195dc12fdb0, 0x80a835dcaa5754, 0x800000000002aeb42d0ecfd5543a55929e759, 0x656c72d55ecafcb54aa64cce,
0xe80a832f4aa5759, 0xd8c551f7c5535f57ecce, 0x80a832f4aa5cce, 0xe80a81374aa5d05, 0x236f8f9752555215daf, 0x202a79fa55f6dcd, 0xe80a8374aa5dcd, 0x80a8374aa2bdd0,
0x80a8374aa559a, 0xae9a4790c04ea5c3e, 0x2bba1547bff082a5dd5, 0x1d5770bdd562baa552a15dd6, 0x800000ebabb3212bf461782dd9, 0x1595d04aabd90facea5c32, 0xa554001b3fdd9, 0x1500955ddd55d50c96124f62dda,
0x577412a8e9f082a564a, 0x100700baf0de0bc32, 0xae9c8c257ed9ebecf23ddb, 0x2017404eddc, 0x46ab2aea30964d3d748255ddd, 0x2a52942aa69eb82953f2bdde, 0x2ba69547b3d782a5ddb, 0x756c650c93ba03ddd,
0xa5be7b6dde, 0x5656c62bd65f75ad55b6ddf, 0xe9aa97bb3e03594cfde0, 0x213cdc8400c56de1, 0x4342c9dbe007bb20de2, 0x5654d2a8f21f082a5ddf, 0x82012aab273eaba3aaaeeb9fbd546de0, 0xaed9f4aabd95d24ea15de0,
0x574d54fa57ec87d675f6a29, 0x2ba69547dd782a564a, 0x5654d546159557ed996aa92efa29, 0x2b2a6b0acaabf6cfd52aa950efa29, 0x2b2a6b0acaabf77d52aa950efa29, 0x400001fe46ba7aed996aeaf2fddb, 0x5a002aa94075004de0, 0x82004adcfa84355555995f15d4615de3,
0x8012aee6aa30857d77655e55aea73f72de3, 0x574d2a8fa582a15a29, 0xb9a17a7382a2e, 0x890367655c3286aaabab22456ddb, 0x574d2a8fa582a564a, 0x9920f4ab82de3, 0xbf83718c0e5cea0bde4, 0xac80a0ac84dc9086aaa19d572c0e591,
0x2b20282a93750557435550ceaba66c0e591, 0x564054e1d2c7ea15591, 0x52723843d0025d4, 0xe80a9c3a582a15591, 0x190c92f600e4ce5d7, 0xaa4e438001643, 0xe80a8fa582a153a7, 0x1dd0a9e1d71ba85b96591,
0x74500e93a094b00494d, 0xe80a8fa582a53a7, 0x82008ec5a8959000591, 0xc94d950037e01aea806591, 0x1b0652004ba3e850e802184, 0x104011d807555000759, 0x563a8fa582a594d, 0xa8090a8b211f5435a2a01,
0x1d5d0cc95fa386cea5a02, 0x1500959552c847d50dd7bb5a23, 0x10007f3551843555559d9023bb5a23, 0x8201ab2aa555097d5555224655a29, 0xeab55407aeaa5571caccebd96, 0x9faa042d5400dcc, 0xb425391ae801810535, 0x3f6309557ba14eaa3535,
0x1162f4585a23, 0x20806acaa9cdaa84beaaaa732fc6e4bb1, 0x4035755d46630ad8e6582a6464a, 0xceaa4008aa1708e423acac802d96, 0xa800854a14a47515400d96, 0xa8012fe72aeaa12faaaaacab9ebfc6e4bb1, 0xa8200ab2af3e52d4b3a06d96, 0x201745f680eac802de5,
0x5400a175d955586aaaab2b3a6820de6, 0x19d6a80e7f7df52c80aaaac8023aa, 0x2f0d6db66582a564a, 0x56452c95cea64bd2, 0x80a8f66582a5535, 0xaad54ae799564a, 0x54ebea7e3aa96404a86, 0x32907729eec21a10005a8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x800aef73e50d55556555404bb1, 0x2512056aaead95546eae802d96, 0x2ba12dae84a6eac8023b0, 0x10b8657ce5c3555559555129d0e3d3, 0x80a8fa582a5785, 0x2691e54d26cea5a25, 0x420235a85a1d53dbcce, 0xeae8551c382a52cc,
0x15950151c7082aa3a02, 0xaaaaa54325edaaea555323dd5, 0x15950151c382aa3dd5, 0xaaaad8daaaa0542083de6, 0x2b2b63155546754acea64de6, 0x15950151c7082a5a02, 0x56540547bf782a5ddf, 0xaaaad8c5935565b6a356fde6,
0x56540547b37c6a5de6, 0xaca80a8f6682a5d05, 0xaca80a8e9782a5ddf, 0x852d4a83c4cde7, 0x157265ce2bde8, 0x9a16ea67382de9, 0x8012a6ea73eb32af5555d550772ae51cdea, 0x20174ba082deb,
0x159502151c382a53da, 0x15950151c382a53a7, 0x1d5b5e85546b50b55cea35bf, 0x54e5f6af2f745, 0x77c056a83a02, 0x945009537579f286aaaba1503210ee9e6, 0x42aa06028640016ead9, 0x320d3750eceabae84a4aeac802dcd,
0x42ebb2abb2e1aaaaacaea64b210eedcd, 0x276a7232bd55577cd5db6b36a61b21d, 0x15d2c804b3b3ed0254009e6, 0x12ea400ceabaecaaac35555d5d5d09642142a1, 0x3a000a9ad9cada84beaaaab2aef6df9b533dc2a1, 0x407b0fbed843757434525bb, 0x40b6a6fb40756434525c0, 0x200450baecaaac3555559515b22ec9e6,
0x150342a9aecaab943555559515b22ec9e6, 0x4d5d4e470faeeda98f7b6a642a1, 0xea810a8f6e382a521d, 0x85d7655765c3555559515aaa16e2a1, 0x26bb33b2e9f55559570ac9cbabacda9dcde5a8, 0x14f80542aa5f680dd02745, 0x9c00b9554dced6da355555645d02132, 0x10002175d997f70d5555655d6b2ff272f745,
0x10001535d997f70d5555655d6b2ff272f745, 0xbaa5676d7425375645d020ef, 0x80010baeccbfb8eaaab2a0ac9554499b, 0xea810a8f61682a2b5a8, 0x2a0029abbcfa9f86aaaab2ae15370adcadeaacbc745, 0x100285d7665fdc355555956ae9640c0ef, 0x54001535b39f5b70d5555655cea3f9b2cabc0ef, 0x200450baba9caf84355555950419572bec132,
0xea810a8f61682a50ef, 0x9aeccecba7d555655caaa57555b53b1e132, 0x5400a175d99728eaaab2a5d06442a1, 0xea810a8f6682a50ef, 0x429d086554152417d6132, 0xea80a8f6682a521d, 0x400a175d992b86aaaab2aad0640c26f, 0x2002a9aeccbfb86aaaab2aad0640c26f,
0x1d502151c382a50ef, 0x1d50151c382a521d, 0x75aa0552555c60f26f, 0x9962a9a54d8502a1, 0x2bad50555467526ce72a1, 0x2d4aa8040ada86f61aaac8062cc, 0x55dd2abaa15fdd9770ed4e6522cc, 0x2bf3aebaa5aece8761fbf3a7,
0x2102151c382a642cc, 0x2aaa0aaeebd52e4f803aa, 0x2102151c382a53b0, 0xa549265c563da, 0x2d504852aedd925a8, 0x210151c382a521d, 0x102151c382a52a1, 0x10151c382a55bb,
0x1099f6f3e7d26cea55bf, 0x564b534ea645c0, 0xeadeb9492eaeb5ce55745, 0x1d568542a52eab4635d95745, 0x1d502150a482a645bf, 0x24cb82099b, 0x1d502150a482a50ef, 0x5e1e501d198200753,
0x56e66d4a1aaa8cd5a00753, 0x2102150a482a6426f, 0x27f3546368d5972cc, 0x15dbf55054ef27c6aa30fc, 0x10d8e150a482a50fc, 0x10a52150a482a521d, 0x2102150a482a50fc, 0x149425501484aa326f,
0xbcaeece95d3fae1d822cc, 0xaa52150a482a52cc, 0x7d4e70aaa8a3cea5313, 0x7d4e5a8527c6a53aa, 0x1502150a482a50ef, 0xa4a09265c563aa, 0x5290a8527c6a55bf, 0xeeec842a60d65552b215f6753,
0x200000000002f40aeca4217829e6, 0xa52150a5282a5753, 0xa52150a482a521d, 0x102150a5282a52cc, 0x102150a482a50ef, 0x131fa6936e17d62cc, 0x10bb0dec3525bf, 0x11ac2675fe85aee55b5525bf,
0x9c86675fe85aee155b6753, 0x10150a482a5932, 0x6fd2150682a649fb, 0xd8e150682a64a25, 0x102150682a64218, 0x4e30c85456c95d6a3a2c, 0x6fd2150682a5a32, 0xd8e150682a5a40,
0x4c27aa47e7b507a5a, 0x21dd2a8557e2aceaa3a79, 0x1d0a5aab225542aae3554cba7c, 0x4000003aec9ba09c9bd9f4ad9, 0x21021550482a5a7c, 0x2102150682a50fc, 0xeeaa80020fa79, 0xa521550482a5ad9,
0x4677a03876a39b6bf6, 0xa52150682a521d, 0x1021550482a5313, 0x8f412a9a7c0c6a5a9a, 0x47bdf4f801bf6, 0x102150682a50ef, 0x5ef212a85c6a90cea6421d, 0x32199d456c98dd6a3931,
0xdbfdc9642a69ea39b69e6, 0xdbfdaa9642a3b92e79b6a9a, 0x10150682a559a, 0x84ce92a8c50ecea64931, 0x84e472a870ecea64931, 0x84e472a826cea64931, 0x84e472836cea64c46, 0x5655a5f682644cce,
0x19f5b573d4955c3525a432e, 0x4fd4a92a826cea6432e, 0x437e92a826cea6432e, 0x86c72a826cea649fb, 0x10a9454a40aa64d05, 0x86c72836cea64a25, 0x4273e92a826cea5a2c, 0x84e472a826cea5d1f,
0xaec855432a672ed36794fd8e, 0x15d90aa8654ce5da6cf23d8f, 0xb99d5ae060827d96, 0x426e152ca99c36cf23d8f, 0x84e472836cea5c46, 0x33a6fbaa8d5528360dcd, 0x332a634fd81b70c82aae0b0e, 0x332a54954057655aaa3b0e,
0x86c72a826cea5dcd, 0x1b752b82e7e64d875d6a3dd2, 0x216b5fc32d93a7dd5, 0x2152c8654ce7beceaa3dd6, 0x10b5aa7f2b2d8a13eedda, 0x36eafee39841a6ceaa3a45, 0x437e92836cea5a25, 0x86c72836cea5a25,
0x6e5453d8296cea614ddf, 0x23534d9ec5b86755f4dea, 0x14c9463685dec, 0x6c72a80a6cea34ddf, 0x23bf719544bb955aaa3ded, 0x37e92a826cea5ddf, 0x6c72a826cea5ded, 0x6c72836cea53dd,
0x2e955285b55ad6ea40, 0x14aa9be95de305ad6edee, 0xa9d8d5d3e0415902def, 0x3aa9dd2a826cea614df0, 0x3ab21dd2a826cea64315, 0x84ce92a826cea64315, 0xe85210a94d0d6a332e, 0x75775df522ad767fb3def,
0x84cee32a826cea5def, 0x84ce92a826cea5a2c, 0x213bb5fd8d512a614def, 0x4000000000000000000000362fba8296d6633a70, 0x4000000000000000000007aeedfefda843cfa1df0, 0x1000000000000000000001e13bb5fda849704ea64df0, 0x213bb5fbaa8c7704ea64df0, 0x42679546b6cea64315,
0x84cf2a826cea64315, 0x214e86840b5290c8ea00554931, 0x520020b8d4ee7ce6a755842d6aaaee931, 0x754ee5bf62dd3679794a70, 0x7dd420435adbdedf1, 0x75764dcbeeaba5b8675b753df2, 0x4267955740a6cea5df2, 0x75ec550a942d0d6a3df3,
0x84cf2a80a6cea5a70, 0x109d84beb24d5caadff1df3, 0x42776bffd2d5767ff1df4, 0x1d7b1525094ecaad97f1df5, 0x5c0d86faebbdf6, 0x84eed7f62d576755794df3, 0x2133caaba5becea5df2, 0x85a5586055bb3df4,
0x2971742b50592dbb985, 0x426795425becea5985, 0x42679545becea5985, 0x4eed7eea134d76f3594daa, 0xeaedafec4a9bd96aa3df2, 0x84cf2a826cea5985, 0x774a9707512a597b, 0x2aefa150cb85a6cea5d1f,
0x84cf2836cea50fc, 0x1504ee3800020bf, 0x200905f6d4dce5da6a755842d1dacee0bf, 0x3aa7729540536755f4181, 0x754ee52a80a6ceaa3181, 0x1d939fdd4b3b5d76034e, 0x754eb2a80a6ceaa3181, 0x754eb2a80a6cea5181]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x84eb2a80a6cea5315, 0x10812a80a6cea534e, 0x10b4ab0c142aea0546, 0x2000000f555423a8d90ad6561, 0x10812a826cea5546, 0x1b7db5cb85a6cea5561, 0x1081282a6cea5561, 0x10812836cea556b,
0x4b62fd8b74a85733, 0x3a0ec5b86796d934, 0x1f559b5fba8b70ceaa3934, 0x2a759545ba6cea5181, 0x2759545ba6cea5181, 0x80000000000d70bb016b82313, 0x409545ba6ceaa3315, 0x409545ba6cea5181,
0x812a80a6cea5181, 0x8f4184aecea5218, 0x812836cea5181, 0x10250682a5315, 0x21357b485c27b8675b2e2e8, 0x2ba6ae185c27b8675b2e733, 0x42762545ba6cea5733, 0x2bba0de640db566e1931,
0x1b5dbfb0bae8150cea5934, 0x17d59559db016a8e4cef20974, 0x84ec4a80a6cea5934, 0x2000000000006a2860a4829e6, 0x84c0d45ba6ceaa3973, 0x2bb63185d74f70cea649e6, 0x84c0d45ba6cea5733, 0x86c630b840ab8353b7973,
0x85a04c98d54cea6e609fb, 0x800002429d04205ceaa7fa614ad9, 0x85b2080ab8d5cea7209fb, 0x10981a80a6cea59fb, 0xbda9b9c86ef32e938675b2e0bf, 0x5756430bae850cea5a70, 0x27eb2721bbaac850cea50bf, 0x8564c10bae850cea50bf,
0x8744a80a6cea50bf, 0x10000000000035047b016b82a70, 0x4df4a70b842c95ceaa3ad9, 0x1082a80a6ceaa3ad9, 0x80000000000f5db142eba7bb5cea649e6, 0x27f7a1e852125aa720b0e, 0x4fd5c50b8492acea720b0e, 0x1082a80a6cea59e6,
0x2bba0de641aecfe0b0e, 0x13b5d4852aa93aaecfe0b6a, 0x842865541d864cfe0bd0, 0x400000000000000df42906a9b98d5aaea0c92, 0x84ec4a826cea5c92, 0x10b4177e00daa, 0x10981a826cea5311, 0x1082a826cea5546,
0x4000000000000000000000055d3b08fcdc27bcaceaae02e8, 0x2ba761da9b842caceaae02e8, 0x2ba76185cd25caceb602e8, 0x200000000000000000000035c6d014dd6797f18ea, 0x84ec482c86ceb602e8, 0x2fbaa94843bb8e4de38ea, 0x5f75537e5ff6b8ed6ae08ea, 0x84ec482a6ceb602e8,
0x109d837379b2e5675d78ea, 0x2ba76104fc3e8ece78eb, 0x574ec482a6cea58eb, 0x84ec482a6cea58ea, 0x8000000000000a97f0e5c62bcace78ec, 0x2a7186e6e32e4d3f2b608ed, 0x11c857379b2e57f2b608ed, 0xeac964aa7f27bb8ecfe08f0,
0x1098182a6ceb602e8, 0x2722cc2c3675d7934, 0xace95ab26eab7e770c77974, 0x574c0c7ba6cea5753, 0x84c0c7ba6cea5733, 0x1098182a6cea5612, 0x200000000003d7741cb8c570ce7753, 0x7f409f87b502a5213,
0x43a186522b8675b2e985, 0x5774482a6cea5753, 0x2ee37d3ea96858eb, 0x874482a6cea50bf, 0x400000000007a9c2cb8c570ce7832, 0x746fa7dc2185833, 0x27ea2dcde6c1acea58ec, 0x108282a6ceb60832,
0xae8282a6cea5753, 0x9daab85979b15d52d5f6132, 0x108282a6cea5132, 0x4276247becea5561, 0x109c9ea6f327aaecfe08ea, 0x84c0c7becea5311, 0x43a247becea5213, 0x84147beceb602d6,
0x159d357d3e70c5b638e, 0x15db0b290cd56ad9b638e, 0x13b5570b2e30cef495f6561, 0x84147becea5311, 0x875c6b7991f5767ff138e, 0x8744836cea50bf, 0x1082836ceb60213, 0x1082836cea50bf,
0x80000000000d70b0b6b82313, 0x8cf0b84f70ceb6038e, 0x3f2792db7546, 0x4147ba6cea534f, 0x8282a6cea538e, 0x80000000000d70bf014b82546, 0x2000000000036f453bcc835ab82561, 0x82836cea5561,
0x1050682a559a, 0x8c06c7e7b287733, 0xa85ad8c5b287833, 0x211f6b362ba6cea58ea, 0x332352954d6e45296472e8ec, 0xb86c22fcd8466e9bdb54be8f0, 0x211ff362ba6ceb602d6, 0x426e632ca99c299ecf2e08ea,
0x2ba61dcf6599eceb608ea, 0x85aa11a506cfe08ec, 0x15d1ff365a6ceb608ea, 0x211ff365a6ceb602d6, 0x15973fd6c6cacea58f0, 0xabb81f0c06cfe0934, 0x100000000001fae6856e743f0d82960, 0x7c6adc8951a1974,
0x57476183a99d5ceb6097a, 0x2ba31ded20c99d323697b, 0x211dac6bee2aa6ceaae0985, 0x2ba3b0ed4a2a99eceb6097b, 0x15d12fe55054cf7f2aa3985, 0x2b2ad0fe40a99eceb6097b, 0x2b2a637e42a6ceb60960, 0x2ba637e42a6ceb60974,
0x100000000001faaa2fca1becea597b, 0x7caff29a19fb, 0x190b9285a45, 0x2ba3fe42a6ceb608ea, 0x3aa61afca4a96ceb60985, 0x1d56c8177d4a99d5ceb60a96, 0x1d54ac95fca499eceaae0a9a, 0x2135b5fe42a55ceb60a96,
0x109adaff2e7a6ceb60aaa, 0x2135b5fe42a6ceb60a9a, 0xa4aa04bffaaa, 0x1d56c8e7ca2acaceb609e0, 0x426b0fe42a6ceb6055b, 0xba49bf0029e0, 0x9dbecafe5492ae7d2bcad9, 0x9daefd95fc2a499d5ceaae0b02,
0x8765ecae7d2d7feee1b0e, 0x4261dfe42a55ceb60a96, 0x13b50a928fcbb29d2bcb0e, 0x13b5d495fc2a499ce4eaae0326, 0x8403daba43ea5b16, 0x4261dfe42a6ceb60a96, 0x42637e42a6ceb6055b, 0x170d2e1a43a9a,
0xeab5aea3d7d99ecfe0a9a, 0x9daa9defe5155373eaa3b0e, 0xdaabda702a6755bf535fb17, 0x9daa894a40aa64b2f, 0x4ed54ef7f9d15536756fb0e, 0x3aa25fe42a6ceb60a96, 0x3aa3fe42a6ceb60a9a, 0x272e3fca1ba55cea5b0e,
0x272e154a5154ceaa956fb17, 0x272e25fca2a99d552a5b17, 0x423fe42a6ceb60b2f, 0x85d4964153056ae0b37, 0x8451c9c2a6ceb609e6, 0x84c69c2a6ceb609e6, 0x8479c2a6ceb60b4d, 0x84c6ad877d82b6a,
0x82bfa41505ab0ba2, 0x2b2a637c6a6ceb60960, 0x10b55eb6fae686cfe0bc9, 0x2ba637c6a6ceb60934, 0x21016f801974, 0x1d56c95d6dfce333d82bc9, 0x1d56c95fca2a99eceb60bd0, 0xeba6c24a9fd4cead5372fbd5,
0x2130efe352ae75b1fad9, 0x2130efe353675b1fad9, 0x4261dfc6a6ceb60326, 0x42637c6a6ceb6055b, 0x574c685a6ceb60985, 0x427fad5437d82ad9, 0x10155065613836b02, 0x84c685a6ceb602e8,
0x2ba3fc6a6ceb608ea, 0x5d2054129deca8597a, 0x2528075719e6, 0x32e34ed43b8655cea5b37, 0x85ad51aa143e0bd0, 0x8000000000000000000000090a9532baaa54caa6ceb60bdf, 0x2000000004000ba082c46, 0xe83c00ba082c92,
0x4225fc65a6ceb6012b, 0x492ac82ebbd2139, 0x423fc65a6ceb602d6, 0x423fc3ba6ceb6034e, 0x37224fcaa925ab21383, 0x9dc8575bf77da55ceb21383, 0x2000000000000013b550afe56cb6ceb21905, 0x3aa25fc6a6ceb6012b,
0x3aa3fc6a6ceb60905, 0x423fc6a6ceb602d6, 0x80000000000185bcd6b8234e, 0x84785a6ceb60832, 0x36ffe1f895052a91905, 0x2ba637c65a6cea597b, 0x1d56b5c3055d46ae750fea96, 0x1d56b54ed4aa0aa55cea5a96,
0x85a95241571a82a15a9a, 0x2b2a61dfc6a55cea5a9a, 0x5654c2cad9401d57acf, 0x2b2a637c6a6cea5960, 0x2ba637c6a6cea5934, 0x9f98d5bf3d2aebd797b, 0x21157e15554aaadd7a9a, 0x27ed0fe6405d57acf]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x108a570c6f2aa73eab7ea5b06, 0x13b56c95fc2a0aaa55cea5b06, 0x9d92bf995055ceaa95957b2f, 0x20000069d92bb2a82aa67b9f5f6b4d, 0x4261dfc2ca55cea5a9a, 0x1160a7e637e6405d57b06, 0x800001a76485497e9d5e416b2f, 0x13b257e3e8eebd55b4d,
0x4261dfc6a55cea597b, 0x42637c6a55cea5a9a, 0x108d5bf2da7275957b06, 0x9f9877f9915553295d7acf, 0x400000d3b2424a82adb9f5f6b2f, 0x4261dfc6a6cea5326, 0x42637c6a6cea597b, 0x429092a4a55d6e2acf,
0x657643bf655252ae75d7983, 0x7ec2aaa0a98361d36acf, 0x574c685a6cea5983, 0x84c685a55cea5985, 0x2130efa1ecf675f60fc, 0x84c685a6cea50fc, 0x542d5a5a6d6e22e8, 0xa85ab457d82612,
0x5747825a6cea52e8, 0x847822ba6cea5612, 0x847825a6cea5983, 0x43e07c3ba6cea5985, 0x2b2a25fc6a6cea5a96, 0x2b2a3fc6a6cea5753, 0x2ba3fc6a6cea52e8, 0x423fc3ba6cea58ea,
0x1160fea2fc24a8675d36934, 0x3aa25fc6a6cea512b, 0x13f5073e57da415957383, 0x423fc6a6cea512b, 0x3aa3794d28957e2d6, 0xcaa8d4ff6155253675d7383, 0xeaec967dea1ba55ce36558, 0x84785a6cea50fc,
0x2ba3fc3becea5132, 0x426356c64aece7383, 0x216a0806558, 0x56544bf816cea565c, 0x20000003aa6167caa1aec556832, 0x56547f816cea565c, 0x5747f816cea52e8, 0x847f8c0ecea5383,
0x9f99fef17675752365c, 0x80000f5096462d84a5382753, 0x56a494c500154833, 0x4fcdcc5b352d8d57cdee2aaaaae8ea, 0x4fe5de66c5b09aaf98a2eaae2da, 0x9f99b6fe138cdeee15b595028e, 0x42637c0aae75b56213, 0x42637c0aae75f6213,
0x84c6f8155cea5213, 0x83f98775b79bf97d0b8628e, 0x20000000000000d2905dd0eaa98a4d98a4acabb2b3, 0x400000000000160320a7e6b6bf867c67f2b6e1f559012e, 0x13f30eeb6395672e1f559012e, 0x84c3bf816cea512e, 0x13f30b3e51d6727f5626e, 0x84c6f816cea512e,
0x847f816cea526e, 0x426166cc6aa1aed6e228e, 0x20000000040012a282295, 0xae8f00ecea52b3, 0x108f00ecea528e, 0x20c82abee31a6cea52d5, 0x747f9406cea52da, 0x747f816cea52da,
0x1000000ea51543f2cabde3326, 0x225fc619ba6cea5326, 0xfa4553f1836a01327, 0x225fc262ba6cea5327, 0x225fc265a6cea538d, 0x225fc62ba6cea5326, 0x225fc65a6cea52d5, 0x3a6aea97ba55c96326,
0x23fc65a6cea52d5, 0x7ca1bd5c96326, 0x23fc6a6cea512b, 0x44bf816cea5326, 0x47f816cea531b, 0xb8df5074aa83326, 0x2000002ca2bac94574d82327, 0x95a12b45b638d,
0x47822ba6cea5327, 0x57c6974291cea54a9, 0x47825a6cea52d5, 0x4607d4eaa1ba6d652aa, 0x7c785a6cea52aa, 0x4785a6cea50fc, 0x5f6c2bc57582712b, 0x6cef0335582712c,
0x8f00ecea512b, 0x2aefe1ea9d87b28712c, 0x2d0655ed2b5752aa83218, 0x5744c9d8c15752aa8312c, 0x76fc5f2a85218, 0x87827594c840c562aa, 0x2000000004000aa482326, 0x43c13acaecc840c674327,
0x5743462becea512c, 0x2f6b5ee94374d824b6, 0x406df42baa90ce0f559, 0x4165554f3ebbb32baa2cea555b, 0x32aaa753ecaaaca8774dd5f65da, 0x102fcaa9f75555575f400612, 0x82caaadea9ddf5565754ef4dd5f65da, 0x20aaaaa15df5565754ef5ad5f665c,
0x41555542bbeaacaea9deb5aa5612, 0x5654343becea555b, 0x574343becea5132, 0x149255087544b6, 0xc87597b4ad5d7655aa34612, 0xcea84775075465c, 0x843462becea5612, 0x75408742baa2ce3665c,
0x4ed543237d6aeae9e75f671b, 0x3aa992bbb543a0a354753, 0x10595550ba9ddf5565754ef4dd5f6832, 0x20b2aaa1532bbbe85754ef4dd5f6753, 0x754343becea531a, 0x20a72e057742a76a2cea555b, 0x5eed1ab4e18a365c, 0x2a354e00423ebad803555071b,
0x13a85407524954753, 0x15249355dd54c73b2aa6aeaf524959071b, 0x13973dddf42bae124ea5290, 0x84343becea5290, 0x270e56747f251c7a131a, 0x2a70e77ea0bc96d46a531a, 0xbf9eb8f18dd4de1df655b, 0xbb99c01aee0f65c,
0x17702b21f1a5cf6a35f62da, 0x1570ead4a29deaa6d4e555b, 0x2ee6751e551b9ed46a538e, 0x17739f5494653b9ed46a538e, 0x20000000000000000000000242a54a5a5d1cea1571b, 0x5742a7d40ecea52da, 0x57437d40ecea52da, 0xae868c0ecea512c,
0x57437c1ecea531a, 0xae8168216cea538e, 0xae868216cea538e, 0xae86816cea512c, 0x855fda9f15d5aae7f542e8, 0x8437d40ecea52da, 0x8437c1ecea52da, 0x4fec39acc71cea5383,
0x10816816cea5383, 0x269d06deb55aa7055b, 0x108682096cea555b, 0x14e9c9908015da, 0x7cc1fa503753, 0x10868216cea538e, 0x1086816cea538e, 0x42a35864abaa2cea555b,
0xae801becea52d6, 0x10801becea5290, 0x2b2aa076c6a31cbcea5311, 0x151abad5d90aa6d46a555b, 0xae80696cea5311, 0x75d201cbadc72725da, 0x15950bb6356cb8275f6832, 0x542a6ed8d7ea602833,
0x41040c001a0c8ea, 0x64a2dc030090c8ec, 0x102e4a05849004c921, 0x15d0006cea52b3, 0x210006cea555b, 0x5400dd47f95b2c5da, 0x2b0235d0cb9ecea5148, 0x15ace35d4b9ecea5832,
0x8d46a64551c6ab0833, 0x400000aa04555164b6756f921, 0x159d4e35d4b6cea5921, 0xaacaf8f408497bd59f2934, 0x46b3e7d5494323deafcbf941, 0xaac8aa49f865cf6a35fb194e, 0x567cea2a9f865cf6a35fb194e, 0x5a3acf8c2953783960,
0x2b3a9c610cb9ed46a594e, 0x2b3a9c610cb9ecea5148, 0x46ab1e814acacea594e, 0x3a50a9c690bb86cea596b, 0x2b3a9c614b9ecea52d5, 0x77cfbe18664b6756f3ad, 0x159d4e30865b6756f832, 0x10a5410a5dc23c941,
0x2b3a9c610cb6cea5148, 0x46084296a4b29d2f960, 0x2b3a9c614b6cea5148, 0x40a9c614b6cea5921, 0x10c1f7ad977bff96b, 0x2a69960cb9ecea596b, 0xb42758c295378397a, 0x2a73ac614b9ecea52d5,
0x1539d630865b6756f3ad, 0x2a73ac610cb6cea53ad, 0x2a73ac614b6cea5148, 0x168d40573c832d5, 0x2a9299614b9ecea52d5, 0x1535630a5b6756f2d5, 0x2a6ac614b6cea5148, 0x9f9ac3dc23c3ad,
0x40ac614b6cea5832, 0x43a134fa9adcea30c960, 0x213b0ae5db6751dbc96b, 0x40b424b6cea531b, 0x409a4b6cea531b, 0x41a4b6cea531b, 0xa4021daec96b, 0x153b48e74f77ba1197b,
0x802b6cea597b, 0x4000001d54138c2ba7e5bf2fb9e983, 0x1b3927e09d3571985, 0x2b2016936a3590af985, 0x2b23c60b67592f983, 0x818d6463590420aad46a5985, 0x15924e305bbd53bf98d, 0x1591e3045bbd53bf98d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x2b23c608b6753bf98d, 0x5e505cbec3cb9d1, 0x2b23c60b6753bf98d, 0x2b249c60b6756f985, 0x178c0f55059d9, 0x2b23c60b6756f985, 0x1240bbc9e2, 0x3a282deaeb3bf9e3,
0x6ce46386e73babca39, 0x541c60b6756f2d5, 0x23578f6c61085e753acca39, 0x2af19c60b6753eca39, 0x2b23c60b6753eca48, 0x8d6467db1843aa954acfadba77, 0x11ac94df635d0844aafcbba7e, 0x80000000000d64a538c16cea15a81,
0x2b249c608b6759f2a7e, 0x2f27e46f55752a85a8c, 0x564938c16cea72a81, 0x11ac8c7a06642973aaafcbb934, 0x2b23c608b6759f2934, 0x11ac8c78652bb2ff2a2b983, 0x2b2014b8f7f2a2b983, 0x56478c16cea72934,
0x56478c16cea5985, 0x5409c608b6753ec98d, 0x745005aad51fb98d, 0xa8138c16cea72921, 0xa838c16cea723dd, 0xa838c16cea5148, 0x1280ac357d822d5, 0x3a0178f7f2a5921,
0x7d56429d8210bcea5a39, 0xe80416cea72921, 0x87dcf8e7610d5d4aaa951bacb327, 0x8d4929adc1ea191934, 0xe80416cea5327, 0x32a2e92109fbceaa32985, 0x83416cea723dd, 0x207af4d5c21085e71daf985,
0x834116cea5985, 0x774297975282771a39, 0x10325642afa48, 0x83416cea5148, 0x8d6467820aacea5a39, 0xac8016cea72a39, 0xa8036cea72a77, 0x742e8d50e851a7e,
0xa8036cea5218, 0x10006cea5a7e, 0xa8db0382a5a81, 0x2684f2181a8c, 0x15082404aa5a96, 0x15070382a5a99, 0x9ea4840525a9a, 0x10b0382a5aa2,
0x15281404aa5ab9, 0x4e5e842174a7ac6, 0x150484282a5ac6, 0x3a0f5b652a72acb, 0x40000968004acc, 0xe8a05977870acf, 0x8557dc53b80aa11cadf, 0x17524a925552a3ae4,
0x10ab80ce371a82a1cacf, 0x10a824e37382a72b02, 0xa824e37382a72ac1, 0x8ef3a6172c85b06, 0x42b249279c153bf10c, 0x200000a00000000000000d4241043d0ea95a06f0ceb07, 0x15090410d55576cd4732aaf3bab2736bdce858, 0x10e0176525034212858,
0x806aaaab2ea90aabceab9867a10adb2ca, 0x5e009294fb204b07, 0x1002aec9547b248101cd, 0x85645524f382a722a8, 0x84cfda415204a5aa3f30adb2ca, 0x400d0acda95d215579d590d2e1502ca, 0x8564924f382a7210c, 0x564924f382a722ca,
0x10dbe42d07cf29553cc5f6, 0x2004325a940bd2b0e, 0x42a759279c153ecb11, 0x2ad0e307ea64e97aa861eceb17, 0x42a379279c153ecadf, 0x2ad50630150c9473b695aaa82cacacb21, 0x44a804866ecd75feedfe75554f3caaaaca9c, 0x85409279c153eca9c,
0x855da1634aa5acf, 0x10a8124f382a72adf, 0x101811aec9547b204b02, 0x9542404da155f53bdb755d3d52c3d2b02, 0x5409279c153eca9c, 0xa8124f382a72a9c, 0x20000000000494000000001e026ca805ac1, 0x5438c0355555526e5425e124f4,
0x225428403555555db5d99553aeea5a502cf, 0xa871806aaaaaa0e5425e125f4, 0x100421042d4fa1d5557d55d15642150344, 0x20000000000c23555555db08555dfecd6aa6d0adb1cc, 0x1d3550e97e09e52a721cc, 0xac804f382a721cc, 0x10d93ed0012ca, 0x46afa5b54684aaa32cf,
0xa824f382a72344, 0x159008282a723b0, 0x15048282a722cf, 0x44a9b3b201aaaa807814f4, 0x42b2ea1b50dcf382a51cd, 0x9ad412eb2a8, 0xaaeadc797572d2eb315, 0x1534957d99d4152eb4f4,
0x151aacaaaa92f2fea0eaddc9bac9db5f1, 0x4eaaaaaaaafe57f977951caaddc9beeb5f1, 0xc9d55555555fcaff2ef2a3955bb5531eb5f1, 0x41090d51aacaacba42aafeb6af5d954eb5f4, 0x151aacaaaa92f2feb22addaa9bac9db224, 0x4eaaaaaaaafe57f977950daaddaa9beeb224, 0xc9d55555555feedfe5de556aa5571eb224, 0x193aaaacaabfd87e5de54eaaa5571eb224,
0x193aaaacaabfd87fde54eaaa5571eb224, 0x2159750f9279d5aa51cd, 0x10acc83bb6f23adaaa530224, 0x2159b79279d5aa55f1, 0x5460fd2cea6505f4, 0x42b2ea1f24f382a51cd, 0x2b3212364dea5617, 0x42b36f24f382a51cd,
0x546a7d6aa55b3e3553d7175f, 0x42b249279d5aa5224, 0x8564924f382a54f4, 0x10ac804f382a51cc, 0x2159008282a55f1, 0x159008282a53b0, 0x1002657557540fd0617, 0x54c20f6b2c8a575f,
0x215fd1e79d5aa55f6, 0x42be1679d5aa56de, 0x10ac957efc98691f, 0x17043280aa0b983, 0x1904a0ff281a9c, 0x10a824f382a575f, 0x215048282a5ac1, 0x36b7097efc8f0adf,
0x23dda42b2af3a52a3b02, 0xa824f382a591f, 0x15048282a52cf, 0x96790233d2a33b0, 0x4120004800f0d06daaeb6ed42f15a3adf, 0x8240009000daa120b2aab2eba395df755ca9f52e12b02, 0x21597555e8259d5aa72b06, 0x52503fd5520cfb0e,
0x7565425d5d0f2301b11, 0x432a131ea960fc82aa32acb, 0xa4a0b7a51a87b29, 0x119d20ccbb2e, 0x4b2eae732fa77ee97d0d2e150b2f, 0x42b2eae9d04b382a72b2f, 0x42b2eafd04b382a72adf, 0x200000000001aaaaacba5d74f6919c156fb02,
0x40000001e3414035d95bd3b57b5779ac4ebb2f, 0x10acbaaaf4148cead51dfb02, 0xa4004d7a92ebb34, 0x3213800eac845002b37, 0x320294d2c94055eb4c, 0x10acbaaaf4148cead56fb02, 0xfaaaacde9dfb9e74eb294ebb34, 0xfaaaacde9dfbbecceb294ebb4d,
0xeaaaaf9f574df16aa705f4, 0x2a38609b555555ff297fd43fb53d4b53, 0x1514c3095acaaaf98c7612d97b4c, 0x21597555e8259d5aa5b02, 0x5d5ce7f4efdefdf4eb3a31acbb06, 0xa4a0b7a5387b2f, 0x2159757e8259d5aa52a5, 0x148a0a09b5555db3bdf757f099c571aaab315,
0x4346eb36e01aaa964004aec, 0x8509bb4035559d731c9562d81b06, 0x10adaaaaa8f412ce6f571acb315, 0x10adaaca8f412ce6f571acbb06, 0x148a0a09b555595b3bdf757798b71cd352, 0x42b2eaabd04b382a5315, 0x42b2eafd04b382a51cd, 0x12cbb9a9f4efdefdecceb2557d1b352,
0x4203fae9241b3f5f4, 0x10acbb9ae577dd4abff2ad3dfadf, 0x1085dfd74af9d5aa2bb06, 0x2159795e82919d5aa5352, 0x2159795e8259d5aa5adf, 0xa986952805b02, 0x42b2f2bd04b382a5125, 0x210bbfae919d5aa2b315,
0x6555dd47bf0fbef813d46ff, 0x8565c3d04b382a51cd, 0x4034b5990fdd5fc7aeba6b37b5f4, 0x42b2f29f3bf74be9f4cee25f4, 0x13c7a04052a36ff, 0x54a503b2a519d6ce2badf, 0x1294127d04b06, 0xa940d316a51b2f,
0x3e002a554ab96e820b34, 0x196b65a0200b9684b4d, 0x8565cf0523382a55f4, 0x8565cf04b382a5acb, 0x25535fe498b5b6b2f, 0x12a8cf3aaa54b6545b6b4d, 0x21555f5e82919d5aa5224, 0x42aabebd0523382a5125,
0xbe5d26a187224, 0x85a0d70c1b951bb53, 0x85649d0523382a5b4d, 0x85649d04b382a54f4, 0x10ac8504b382a51cc, 0x1590618082a5acb, 0x2bae0daefbab97cfad5d604, 0x3aeadb5df7572f9eccee2959,
0x2159028082a55f1, 0x10aadcaf41bf19d5ab212da, 0x12a940d316a3352, 0x4a6e9c12b3cc6de, 0x215f593e82919d5ab212a5, 0x3a795d2a955b2b6359b4ae4, 0x215fd3e82919d5ab212a5, 0x10aa82523382aa622da]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x42bfa7d0523382a52a5, 0x42bfa7d04b382a55f6, 0x2150c8280842aa3ae4, 0x85567d0523382b212a5, 0x85567d0523382a52a5, 0x10a8434e53842aa3344, 0x85567d04b382a54f4, 0xab85c12482a5acf,
0x2a72b65354ae1e81b17, 0x42aa736a5fbf74be9f52aa1b17, 0xa9a9c12482a5b21, 0x10a81d0523382a52da, 0x1f319a79d387acf, 0x10a81d04b382a5344, 0x10a8d04b382a54f4, 0x2151a08082a5acf,
0x215068082a55f1, 0x21500682a5ac1, 0x4630f74afd387ae4, 0x46b233caefba95f6f7525b17, 0xdeaeddee9dfba5f4fa55f6b29, 0x5567d0523382a52a5, 0xa81d0523382a52da, 0x23555550657454953aaa3b17,
0x5745d04b382a5b17, 0xa81d04b382a52da, 0x1503a08082a5344, 0x14ca5dea0dcffae4, 0x9d4e3d54ca5f4fa555393bae4, 0x36b6795e7481b17, 0xac8c30523382a51cc, 0xaac30523382a5ae4,
0xa8d0523382a5ae4, 0xa8d04b382a591f, 0x1558608082a5ae4, 0x151a08082a5344, 0x15068082a55f1, 0x1500682a52cf, 0x119cb0bcbacb, 0x8edf433b2a5f4fa5b3cbb21,
0x21d19c9548cf29570adb10c, 0xeeafdcb552573da3b29, 0x26ea30f42aa519f4ad30b29, 0x1d7d3eb5523382a51cd, 0x8edf45bf0fbe86d32dbb29, 0x75f430523382a55f4, 0x3a33eb5523382a7210c, 0x46d0d9772d5215b21,
0x46d3e8ed52fa7952abdcebb29, 0xea9b3a3b54be9ddd2a70b2f, 0x3a33eb5523382a510c, 0x7461b5523382a510c, 0x425906be9c1b3cb1cd, 0xe8c30523382a51cc, 0x46d16ca79d3e812a5, 0x5e1b54b382a510c,
0xe9cea10a4aa6a8230327, 0x211d9d9492bbb652aaa30327, 0x212c800ad3091d, 0xbc304b382a1c327, 0x21b184ba54eb9f4a0cb1cd, 0x3af32b990954afa7d4aaffbb29, 0x47a7d04b382b21b29, 0x47a5f04b382a5adf,
0x8f4304b382a55f4, 0xbc304b382a51cd, 0x400000000342d5074aa519f4a3c327, 0x42e8259c15952d315, 0x42e8259e52b212da, 0x808259e52b212da, 0x808259e52a52da, 0x10104b382a52da,
0x1d771276549329b3cb315, 0x13b7d0ceca929654a7327, 0x2a7614eca926520f315, 0x27630ceca929654a7315, 0xe8c3052482a51cc, 0x3653cf975a3315, 0x100000baa6b09eca92974af0327, 0x178608082a51cc,
0x86f5ce01f2530327, 0x20208082a5327, 0x100404156f4f4, 0x410dfb294aaa35f4, 0x1004b382a513e, 0x2008082a55f4, 0x200082a55f6, 0x10abdf670bbd5d55604,
0x42a36ce16751aec604, 0x85561d9c2cea5604, 0x10000000dece2946754af91e, 0x20000001bd84b28cea591f, 0x85e1d9c2cea5604, 0x3aa00567dc569c959, 0x5e1d9c2cea55da, 0x2e0695ba8619eacc9dc,
0xe940775306ca530a9a, 0x85561e83ceaa70ace, 0x754e4385827553bdadf, 0x3aad17405363591b9cb29, 0x3aa63f41e7553bdadf, 0x85e1e83ceaa7091d, 0xbc3042cea55da, 0xbbc3aa0b91d,
0x2b230ce55b9f2aa10b959, 0x2159b550ccb61b997d2e263d, 0x2159b90ccb61b98cfd2e2ace, 0x2d002aec954748546271, 0x8015764aaf948546271, 0x85546bae104270aea72271, 0x2254c30084e57552a1281817e7, 0x42b3ea1825bd2a727e7,
0x150902e9ccaaacd6deed2aa181858, 0x856461825bd2a725ed, 0x2153aeb8652195b16a72271, 0x8567d74f290cadd87ea727e7, 0xeaaaa841595496e5d64ef2aa32668, 0x10ac8c304b0ea725ed, 0xbe8007aa0b668, 0x10aac3045512a727e7,
0x10aac30451aa727e7, 0x13a40c36f81858, 0x2155860802a72271, 0x8000000000000000000034f2e06e9152e31959, 0x10ac8c3045530ea5273, 0x10a1376806aab3b2392848134c, 0x1505d6600000235d, 0x82c8c3010e56766d26ea0db3f350,
0x75567d4304570ea5350, 0xeaac8c304570ea5350, 0x10ac8c304570ea5ace, 0x10ac8c304930ea5363d, 0x10ac8c304930ea5273, 0x16a4261806aaaaab3231d848134c, 0x55a171bf9a0f2ab333a55002123, 0xa84805656d5667d4d2e1aa97ca7123,
0x75566e4304b0ea5123, 0xb54240b2a355fd0aeab95556d327d7134c, 0xeaac8c304b0ea534c, 0x8566e4304b0ea5354, 0x1085dfd74a82dedf3b0, 0xa8d5030012aa0263d, 0xaa89550000eaa02aec, 0xdda9baaa90805b640ad55545f5,
0x3b2a6aea8642017a155002601, 0x401041e4155f5953f3557b2aaa942d5554146, 0x2aa1cf80016d0065f5, 0x2905594c843c10002601, 0x155033a0ca9401ed0065f5, 0x526acaaa855ec3c16b5540ad5565f7, 0x10b20a0a72eb55f59530aabda554a1faadf146, 0x13427034a908022f3,
0x1004107905575e54feded2d005f7, 0x2aaed538000055f8, 0xaa84950f0bea4807601, 0x207094001ca1006345, 0xa552ab3beb90f14250aaf5d5475efd321, 0x80d456dd801ca15004345, 0xa5aaa18461e0aae97cd7f74d55475efd125, 0x215543aa7eb320f22ccbadbcdbd802178,
0x85550505397df555f9530aabda554a1faadf125, 0x1d02d30eab2aa05c8ad954146, 0x5aa4820f2eab2aaebeb2b321572aaa942d5554146, 0x654aa55596855425001d4d551456178, 0x103b5766554250f152d525555366d556178, 0xb55b6ba30f152d5515555366d55541e1, 0x103b57542a157b0f153a15515555366d556178, 0x10ac8c304b0ea5125,
0x10aac304b0ea5146, 0x8566d5430451aa5123, 0x9ab01fdc27a90a805810c2, 0x124d78797dc3e680581178, 0x1280000000000000000195493d82f03e95e2861e1, 0x564261822aa8772a9121e, 0x8566e430451aa5123, 0xeaac8c30451aa521e,
0x10ac8c30451aa5123, 0x21591860802a5123, 0x4000000000000000000012afe6a70b7904aae3121e, 0x2155860802a521e, 0x87461b54b0ea510c, 0x800000000048d1eb70d2a612273, 0x10000000000000000000dd0ddaadb2ba98c2554af2f3, 0x856a1adcb0ea5146,
0x10e8c304b0ea5125, 0x15d1bc94efe5755052a612146, 0x15d1bc94ee1bc8fd2a612146, 0x10e8c36a802a510c, 0x10e8c33d802a5146, 0x877d4304912a51cd, 0x10e8c304912a50c2, 0x21d1860802a50c2,
0x8e4304b87baa6210c, 0x80000000015ab2bcaaa5e2123, 0x217860802a72125, 0x80000004872baaab52a62146, 0x217860802a34123, 0x100000000000000000006b4ce3bd97d6e6392eb146, 0x217860802a5123, 0x9490d7c05b6146,
0x190f9f5c321b5512535d178, 0x55404000aae55552a861cd, 0x17860802a5178, 0x21d0a0802a50c2, 0xb805d29c2b01cc, 0x17683ca511cd, 0x2151a0802a51cc, 0x2101b3802a51e1,
0x85aa0ef810eab021c, 0x21010468aa0d21e, 0x42020802a72125, 0xdf86148521e, 0x42020802a50c2, 0xa8db3802a5123, 0x151a0802a5125, 0x80ab4b0ea521c,
0x10104b0ea5225, 0xdf8061485271, 0x2020802a5273, 0x2b25e3fd3b85321, 0x10a839c51cea5327, 0xeb9545b2860e8233e, 0x7542c6a28e751df344, 0x7542c6a2b82756f344]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x42f34e2b82756f344, 0x842ce2b82756f345, 0x101f007d2534c, 0x3aa655fbc08f4fa134d, 0x426d074e68f4fa134d, 0x10859c0156f350, 0x109e47ef0ecefffa1354, 0x10aac7ef255bfea5354,
0x45856c2a4b5c32f34e, 0x41fd461c2a28e756f35e, 0x4142ab1ea28e756f354, 0x21acc9cfd22b5c39535e, 0x8285560628e756f35e, 0x40aafa1c2a28e756f31b, 0x2157974fbca51cea5393, 0x85412a2b82756f31b,
0xbe81ea083354, 0x9290c72a96853b0, 0x8541a2b82756f4f5, 0x43a31a490c97fa1503, 0x2132c8ffc248f3ea533e, 0x8054ca4bd7c3677ffd2f321, 0x8c2b20bca968533e, 0x4637c2a10a4bff503,
0x1099641f0abf4ba7d2f321, 0x200000000400012e825c9, 0x8c2b20bca550cea1533e, 0x84cb20f8455704ea1533e, 0x42791ea2b82756f321, 0x105af00133e, 0x13b96da61b5ca, 0x213683e150f83a7d2f503,
0x42f1ea2b82756f31b, 0x3a759045eac95dc2b605ed, 0x800000000000000000a132c83e6eea85cea15213, 0x213c81f9dd6e756f213, 0x427903f3b82756f213, 0x435907c54b49955ed, 0x800000000000000000000012132c83e2a5ae7d955f5, 0x2132c8d70fb8e756f5f7,
0x105185641f71eaacaa993ea55f8, 0x84f2062b82756f213, 0x4617707c54b5c395321, 0x1099dc1ff3955ae7d95321, 0x10a4017e365f5, 0x85e062b82756f213, 0xcedbc1d4c19f53bf344, 0x40000000000000784015d333ea725f7,
0x400000e39f97bd427bb825f8, 0x1000003ebaaf8ffe73ddc3955fb, 0x108022b82756f13e, 0x85560628e756f344, 0xea9674fe1dcac8feb21345, 0x1d53293e1265f3ea5345, 0x10b2ac86a7fba1f24e35e, 0x2132c83e265f3ea535e,
0x100000000000000480000e5ed, 0x12642dcf40db00135e1b5f7, 0x1053b59397dbb7b50b76d5557555445f7, 0x10000000022c005ac82601, 0x42f1ea28e756f31b, 0x2011d8f3b225566640e1eb, 0x85e0628e756f1eb, 0x13f517e265d23550ef213,
0x8541a28e756f213, 0x200000613293e265f3ea5275, 0x100000000000000001f865672276, 0x1080228e756f13e, 0x54ee69434aa51eb, 0x1080228d56f213, 0x210040156f1eb, 0x11aac1580cea5275,
0x8d45ac06756f275, 0x11aac1034ea528e, 0x541a16756f31b, 0x80216756f321, 0xa8340156f327, 0x10040156f344, 0x415fc4a8d5cc345, 0x20d4fc4a8595cc345,
0x1506802a534e, 0x85e8b015cc35e, 0x118dd0286ab0393, 0x2ba00802a54f5, 0x4200802a5393, 0x200802a5393, 0x10f980ae5034f5, 0x10a8d051cea51cc,
0x5dd42b838d56bc2e8, 0x10a8008d56bc2e8, 0xaea8008d56f4f8, 0x10a8008d56f4f8, 0x1501c0ea5503, 0x75642d80756bc5da, 0x2a57d3fec5f1, 0xa9209c8b2bf77db595c5f4,
0x7546d80756bc5f4, 0x546d80756cb5f7, 0x546d80756f123, 0x150642134e57eefb6a1c5f4, 0x2faa37421fb6a5125, 0xea8d00156f125, 0xa8d00156f5f8, 0xa800d56f275,
0x42f0ec31e75d0f28e, 0x57406c31e756bc2cf, 0x3ab63285febba034a9, 0x159568ba3f0c3a7d5c4a9, 0x159568ba3f07a7d5c4a9, 0x574084d1e756bc5fb, 0x57404d1e756bc2cf, 0x42f0ec31e756cb28e,
0x8406c31e756cb28e, 0x75e473fc1e825bf, 0x574084d1e756f5f7, 0x57404d1e756f21d, 0x9da80ab863cea1c1cc, 0x4fcc79a3cea1c1cc, 0x8404d1e756f1cc, 0x1d5b1943202e1001e1,
0x159569432ed7fb684528e, 0x2b2a6784b01bd5d7604, 0x100255dec6baa17eba5b692bbc1f8, 0xae810816756bc5fb, 0xaed8c7235001532c604, 0xae80816756bc2cf, 0x130c940caaaca847faae1d73d3, 0x27e725185fa50754e1c615,
0x10810816756bc615, 0x1080816756bc2cf, 0x840843da756f61d, 0x2b2a62d7f42a3546a2b0c2, 0xaca810816756f0c2, 0x2ee3556151a756cb28e, 0x10aaa00aaab73f3a109aaaaaac975f0fbcb31a, 0xae810816756f28e,
0x42aa81e7532c21aaaaae8108202b3, 0x84084f1a756f2b3, 0x159552aa8655427aa67547a131a, 0x10810816756f28e, 0x1080816756f2b3, 0x87455802756bc2e8, 0x4272392fe0f4e0f3b7, 0x10815802756f2e8,
0x2133ffc603a7d2bc350, 0x8745016756f3d3, 0x1081016756f350, 0xcaaac0e823b7, 0x3aa760de645b4ea1c12e, 0x87401e756bc12e, 0x108016756bc2cf, 0x100000000000001faa760de6458756643b2,
0x87401e756f12e, 0x10d8c6100b4ea2b26e, 0x108016756f26e, 0x8016756f2cf, 0x17357280020f3b2, 0x8745048956f5fb, 0x874068956f615, 0x3602d6556356bc61d,
0x3602d74a956cb63d, 0x108048956f61d, 0x43be702c8556f63d, 0x874502c8556f63d, 0x8745028d56f213, 0x20000340000000000000c681a395a2acaac804123d6, 0x2a0132555d552d55554550dc0e4f8, 0x20d4a5ec8121263d,
0x8745078356f3d6, 0x4aaf0000192a8664a, 0x42caa0000f92a8664b, 0x64aa0000f92a8664a, 0xc940021df753bbf953a7d6d745b1349, 0x846a354364b, 0x64a0010efba9ddfcaed55fd6d5dece0349, 0x1928003a0a394fadaa8464d,
0x554b20020075552aa84650, 0x84efce782ab7fe6773f349, 0x9576542a0f9485522621, 0x10e8a00156f213, 0x20000016ab01d7e7efa3b1a5506c754349, 0x127743b2b6040dd43d6, 0x213bf2811553e51ff349, 0x10e800556f12e,
0x2b53b030beac84ce5349, 0x42d02755736a53d6, 0x210200156f349, 0x21000156f1eb, 0x2b0bb23b8356f34c, 0x81416356f3d6, 0xbcbc6785f4ee743a133cb543, 0x2e508ab32087953bf20d,
0x2b3bca38956f20d, 0x5670638956f34c, 0x567048956f615, 0x5aa13a164ee5555dd4c37555551543bb1ff621, 0x1d29ae1264d, 0x2a0753e750554af650, 0x2b0ab321986956f162, 0x2b3bca18d56f0dc,
0x5670618d56f162, 0x567028d56f621, 0x159f53e0f56f650, 0x29374a835c3bb3b935706b2add6846a4, 0x156a802a61c9654d6cb559569d2f3e612709, 0x2b3bca0f56f0dc, 0xa80d50f5d26a4, 0x428754199d550af8f66c0aa594709,
0x215aa0cceaa857e6f66c0aa594709, 0x10a08332b2aa15f9bd9b6ca52a594539, 0x2b38be0f56f162, 0x567060f56f162, 0xace00156f162, 0xac00756f539, 0x543bb9faa13650, 0x2aa05e55e8956f20d,
0x5540bcab0556f20d, 0x150628ea3219, 0x1501c6139d5952eab2be373185a62114, 0x540bca0f56f0dc, 0xa81780356f114, 0x81780356f20d, 0x95e54a8124cb3b2, 0x1000156f3b2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x20002a53d6, 0x54fc55d391baf4bfae1f23e1, 0x54de4553afbae54be399f23e1, 0x17379f385a4a86399f2650, 0x2a6f36b53afab64abe399f23e1, 0x5dc02eea5a726a4, 0x199b187faca4d6352709, 0x2f36a7b0a8c54923523e1,
0x4b3e75a8c0156f71b, 0x1f379f3ad46d9011abf71e, 0x1f37930c2934531ccfbf732, 0x26f2aea75a8c5d0a3523e1, 0x3e6f3e75a8c5011abf3e1, 0x19f3ad4628d56f3e1, 0x10802170bb5271e, 0x211ea36b8f592f73b,
0x21f0a99df91e0f744, 0x211ea36b8f56f73b, 0x4000000000000000000000037bb5597186ce4aa95a0f745, 0x33e75a8c0156f71b, 0xe9470cce0f745, 0x20a765d0c8d56f750, 0x5c075a8bbaa62752, 0xeac61dbf4c98fb2aa0b757,
0xccf9c3a56c8d53bf757, 0xccf9c3a56c8d56f750, 0x82bd160f75f, 0x199f3bc628d56f766, 0x19f3bc628d56f3e1, 0x800001422b4c7a1724e0f7e7, 0x21f3b4c7a171e0f7e7, 0x55554aa9f28aad06833,
0xb400a12ca807504, 0x8080e80a12ca81612504, 0x9455b09654e4a68212858, 0x19915a63b1b92756f893, 0x1b2cad250189f, 0x17b86928078b5, 0x40000000000e7e2b4e6c3ba5018bf, 0x171c016a0b8c1,
0x9ff9da636bb8a55bf8c2, 0xccf9de36e8956f8e7, 0x2104ba56ba8e55bf8eb, 0x199f3bc6d0556f7e7, 0x74ab924e0f8e7, 0x800000241b0c965b0bf8ed, 0x200000d1ba55c8f56f4f4, 0x2000000619590e3d052e7573f8ef,
0x10acc853b9b0caae756f8f1, 0x42aab214c6192756f8ef, 0x33e778c0156f7e7, 0xdf9d6a36ca86b1abf8ef, 0xf9d6a36e86756f8ef, 0xf9d6a369e756f8f1, 0x1f3ad46d0556f8f1, 0x43ae1a9685905,
0xdb40592a8392f, 0x1000000000009ada75675da86b1abf931, 0x100000000000bda756a35d8e756f934, 0x2000000000017b4ead46b02756f744, 0x3e75a8c0156f744, 0xdf8fa569e756f93a, 0x4ffced31b75ee55bf8bf, 0xf9de36ca8956f8bf,
0xbd93ba5b1c986bb2ae294e, 0x13516e12959, 0x400000000000001a4800495b, 0xdf8fa56c98b53bf94e, 0xf9de36c8d56f625, 0x15bf3b4c6d7714a0f8c2, 0x9ada5ba56ba8e55bf94e, 0x1f3bc6d0556f8c2,
0x74ab02756f93a, 0x1d2401530eaa61294e, 0xdf8fa55d8d53bf95c, 0x170cb2b3b2630a98754af973, 0xf9df7228d56f86e, 0x2db5d52fbdd95416dabacb8ca, 0x1f3bc628d56f86e, 0x2095b59be8527aececacb65a22d1,
0x4004df4fcce7aeceaaacb65a266e, 0x8000000001a018d009953f37b7904d555ce755565b2b214e165, 0x2028000000001a01895001515521acc800e2d2, 0x17b48326334cc8754af165, 0x3e778c0156f165, 0x7d3ba040150ad2d1, 0x17342d24535edce2d2, 0x6fc5d0212950f65f,
0x2000001991756c1ca8953bf66e, 0x37e2ead80af2bc761, 0x525254c7ad4acb8ca, 0x40000000016ea5505dd4dca10ca982a352aacb973, 0x7741e75384e53979, 0x400000000000006baacca83fe555ae72cf986, 0xc845d52c840c7a11989, 0xcc9ff56c1ca8954af986,
0x15b3704132a08398a, 0xfc83bbb7610ca98a354acb98e, 0x101a850000f32a6e9a9, 0x1000000cc8bab657ca8956f0c5, 0x20008000000000000000167cfab657ca8956f324, 0x100000000000000003e44aab562, 0x2e685a48a61b3ce66e, 0x1991756c1c98b56f73c,
0x8a7d2f988, 0x20000000000000000001741a925259a8, 0x200080000000000800000167cfab657c8d56f73c, 0x800000000b0000018fbaa720e56d2b3ce9b9, 0xc853baef7610ca98a350aaacb9dd, 0x800000000000000002c00675325b482aacc822ba, 0x800baba94aa612817554a49de, 0xf9d6a7ca8956f2ba,
0xf9d6a7c8d56f324, 0x2000012aef22864a3b826b3bf73c, 0x6fc5d5b0141bc9b9, 0x9f8bab2508754aadd0a9e9dd, 0x200000599156a17bb8956f9dd, 0x100000d5779d486c4b86b3bf73c, 0x80000d00000db7959486c4b86b3bf73c, 0x15d555906be62b86a354a9ea0c,
0x10aaaca56be62b86754afa0c, 0x100001a00001a155594ad422b86756f73c, 0xcf9d6a7e8956f71b, 0xa4fa042e0673c, 0x400000dd2286c63a8a175bf9dd, 0x200000599156a17ba8b56f9dd, 0x2155594ad422a8a756fa0c, 0x1f3ad4f0556f71b,
0x17577914362cfa8d6f73c, 0xaa9bc8bab606d4beb3bf8f1, 0x175779143262eda8e74acb9dd, 0xaa9bc8bab2724da86a74af9b9, 0xccc8bab656da86754af9dd, 0x56cdcdd0fd2a03a0c, 0x667cfab656da86756f650, 0x20000000000000000007b81292525a29,
0x20008000000000000000167cfab656da8956f650, 0x52536ef42acba3d, 0xaa8a1d5b9017182a59, 0x326d75dd5b19b7ed272cacba6f, 0x65e1ad841b512a5a70, 0x643eebbab656da86756fa6f, 0x2000800000000000000037cfab656da8956f650, 0x4000000000000000001e79142d09ed98b56f8bc,
0xfdfb842d24d726751df3aa, 0x2000800000000000000037cfab656d8d56f3aa, 0x1f1756c6f9240bf650, 0x1791756c0cb8d3bf6ce, 0x852d25642afa70, 0xff9f56c0cb8d6f6ce, 0x3e75a80356f3aa, 0xa9bc8c7aad3f4ab41d2d6ce,
0x19f5375db70a54d6e1750bec1d2, 0x7cdda10b4fede54c72ee5d373a71, 0x199f3acaedb9f8655aee153bbc6ce, 0xcef8ddc3f057fd2da71, 0xcccf9dfe10ca86753bbc6ce, 0x10cf9dfe10ca86753bbc6ce, 0xeb9ba0432a03a81, 0xccf9f574210ca86753bcb757,
0xcf9dfe10ca86753bf6ce, 0x9f9aa14c801757, 0xcf9def0ca86753bfa89, 0xf9def0ca86753bfa96, 0x6fc5d0206f2bca96, 0xcc8baad3f0ca982754af973, 0x8000000000000000167cfaba13f0ca86754af98e, 0xcf9def0ca86756f98e,
0xf9def0ca86756fa99, 0xf9def0ca8956fa9a, 0x54dec3d53b9fa54c64ecfcaac, 0x15935fe7ff6a633faece9ca71, 0xccf9dfe14a86753bf6ce, 0xccf9def4a86753bf6ce, 0xcf9def4a86753bf6ce, 0x6645d569ffda981754afa89,
0xccf9def4a8954afaac, 0xcf9def4a86756f6ce, 0x37e7d5d1ffda8956f34c, 0xf9def4a8956f34c, 0xcbda9774379ba9821b9d326ce, 0x642a5d595950bae5414aceaafaac, 0x1550059557b531cac9e65e6ea6bf1ecdeab8, 0xa55400547fe72abcaaaacdd4c199bd7ab8,
0xb540056554ad00755d92eab9, 0x295500159557b52cacaae8d5676dff791fab9, 0x22f9de7ca86756fab8, 0x7c3d503aa03e02ab9, 0xf9de7ca86756f643, 0x3695090ab6b2ad6ce, 0x4a0a834d95535b33c8272aaa55fff73efbfa8e, 0x10aa013326b6924e55552b7e53ee9bfa8e,
0x8555025554201aaaaa806a99, 0x25055401565432904e55552a91412aac, 0x42aa80285ed22a9ccaa55d433ace9bfa8e, 0x2a2576542e32993fa11aac, 0x1d282dcd950a16a129642ab8, 0x74a009aaaab61aa83a85f721afac1, 0x1d28026caababa5554309542b5b97aa9eac6, 0x3a5004d5555b1d41d42fb97aafab8,
0xaa802ca956656439935cbe3c9eac1, 0x8396b401e4a0ace, 0x3a5550059935b4ea54e6552b6d54eeaafaac, 0x5764a97b53702a551ab8, 0x29550055956eaaace8c5b77f4f9dcdeac6, 0x4b2a5550183d56caaa86aaaaa95052a52eacf, 0x4b2a555005775bd1aaa96d555552aea6b5f5b36eac6, 0xbfe800e0cfacf,
0x1793bc3a86756fadf, 0x2595280235bec942aaaaa806ae4, 0xca96406f2e0032aa3bb97653aec, 0x4a0aa80ceaa538dc61aaaaaa540059d, 0x1f3bc3a86756faac, 0x12af9de7ca8956fadf, 0x14f9de7ca8956fadf, 0xf9de7ca8956f2ba,
0x190a4930acd8565a556f643, 0x2bb254bda9bb4aa536ce, 0x154f830ad4ddbf66528bf, 0xeeb5555a72aab2b530caa5a9a, 0x8017614aa8272aab215e412fae4, 0x17508209caaacaddceff653af6, 0x2e5ff5569caaed855aaa94afaf7, 0x1f1abc3a8956f8bf]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x1f3bc3a8956f643, 0x9f817b3d1801af7, 0x21f3bc38e756fafc, 0x404084081b02, 0x4dc2a5d7da9efacbf92a5b07, 0xea401aa3f2b11, 0x190f8d5a7e6b537294ab21b07, 0x10f8d5fe09b8d592fb07,
0x554b209caaacb5437fd3eb11, 0x27aebf7209caaac96543f7d2fb16, 0x10f8d5e79b8d592fb07, 0x10f9de79b8d592fb07, 0x4ad009eb5de2b16, 0x2f1a864319b9a865573fb29, 0x1f09554b326e85d6cbb2d, 0x10f9de79b8d56f324,
0x10f9de7c8d56f625, 0x21f3bc38d56fb07, 0x1f3bc38d56f621, 0xfa80a952859a8, 0x21f3bc09a756f160, 0x9f8af0fdacb86f4cb184, 0x42c86b6542ee143555552b5aa94e210, 0x21f3bc1a756f2a6,
0x400775537553786aaaab32bb2fb2ab611acd32e, 0x128000000000000000000024dd565554d60bdcc2b95575f31acd741, 0x5d56554104f556775cdcaabeeb21132e, 0x1559373555676c12eb21741, 0x15009375593d586aaaaa10977e633785, 0xbaac98e1aaaaaf9dbf965c6649d1, 0x6d64c704e5557f5fcaaafea6e19d1, 0x1599055a617bbc9554ab21132e,
0xa87c6af3f64aa9592f32e, 0xbaa84104f5566cee537f7592f741, 0x150f8d5e79d89592f32e, 0x10f8d5e79d89592fac1, 0x10f8d5e79d8956f543, 0xdaeb57557429d8a96fac1, 0x10f9de79d8956fafc, 0x1550f8d5e7e89592fadf,
0x150f8d5e7e89592f32e, 0x150f8d5e7e8956f32e, 0x10f8d5e7e8956f543, 0x6d75aba50aee083adf, 0x800eeaa171a98aaaaab3b7630bfececbb29, 0x1001dd542f0cf5776ec613d7535cbb29, 0x1b50bc33d57a9b8a6356fb29, 0x10f9de7e8956f2ba,
0x7c3e304c2abb3842fb16, 0x36a1695564d502556fb2d, 0x10f9de79a956fb2f, 0x231d5458d684b34, 0x540f582552d5654556b81b37, 0x2a0126f3aaaa151d5654556bbcdccefb37, 0x2a0126f3aaaa1597aab9a8c6ad7f7592fb42, 0x54024fc2aa1777aab9a8c6ad7f7592fb4c,
0x2007feaaa9475d59b1ab5fc22b4d, 0x54024fc2aa1772dad9a8c6a3b7f7592fb4c, 0x56a485540fb9b4b53, 0xa801fb379d5550a8eab2a3f556bfdcecfb42, 0x21f3bcf30356f160, 0x159a15007634324, 0x54024de755542a29cc92ad73db92fafc, 0x92e77955708aaaaab207f650bb37,
0x21f3bcf0556f160, 0x1000009555ad526fb98d742f625, 0x7fde66d5a33fb95742f625, 0x1000009f28e5526fb98d74a0fafc, 0xe9fbc8d74233fba74a0f625, 0x3e1799b04f557d4a6faba556fb16, 0x21791abc58956f625, 0x800004cbbccb4aae1a94aba96fb16,
0x3ff2f36a555350fdcaba96fb2f, 0x150396aa171bdaa86aaaaa95d6b81b37, 0x8000000000000000000165ad92d896, 0x130000000381897, 0x3a1f1abc598756fb16, 0xa42a01766bb37, 0x19957d77b55d3aaaaac856c57fed59d, 0x1503956a01aaaaa8581742,
0x3a1f1abc58956f0fa, 0x40000000d54b5526bf9574a0f59d, 0x10fcdabc58956f32e, 0x5d54321904c235bb37d5d7f56f741, 0x1b50c864130b555cc37f56f741, 0x1b50cbdc82616cb8a556f741, 0x21f1abc58956f0fa, 0xfe9e642a38506c12f32e,
0x21f3bc58956f0fa, 0x43e7780356f160, 0x8000000010004b867b3f2ba, 0x521e086990801543, 0x1f3bc586756f625, 0xec8140525741, 0x767dc14ec199bf33cd742, 0x32bbb2505307ebe09c7e7,
0x10aaacddacaae8c5714aa91742, 0x215559d9949845715257e7, 0x42aab263569845714aa5742, 0x2baaab2377845730caa51fb, 0x86555400d9572ce, 0x1f3bc58956f0fa, 0x2af3a2ae8c5514e71fb, 0x86564a07550d32163f,
0x1550aeee8654db393a1742, 0x2bb2b32bbaaa6cda8d425592f7e7, 0xaeaaaca7555543a8e5592f742, 0x295004c35bf95373bd7aaca82aa1ecbccdf168, 0x5be7780356f168, 0x4332514e0f537b47e7, 0x2aa002d5d282d5522ebcf8bf, 0x3e7780356f160,
0x2aa6f21286ce2a86393bf168, 0x2b322bc62a86756f168, 0x2b762d9462a86756f1fb, 0x55422bc62a86756f2ce, 0x5422bc62a86756f2ce, 0x32aaa5d0822a86756f63f, 0x26ef619d0b5401d2f732, 0x26ef62bc62a89592f732,
0x422bc62a86756f63f, 0x4000000000000000142aaa09f822a86756f732, 0x4a2bc62a86756f1fb, 0x322bc62a86756f3e1, 0x1000000000000003c9742d5156d27569e732, 0x22bc62a86756f732, 0x36f2619d8148ad92f742, 0x2b2aa2ad43a86756f766,
0xcc9ff56ca3a86754af8bf, 0xaa9bca83ab7fa0a86b1abf8f1, 0xacca83ab7ea6e0a86751df8f1, 0x52d056d2b3bcb90c, 0x5d5209fb49095a61b986, 0x2b322ad43a86756f766, 0x1991755a63a9821754af8bf, 0x2b322bc3a86756f168,
0x3322bc3a86756f66e, 0x9dcbd9756c34a873ea58bf, 0x2a1bb28642b32d3554828f1, 0x20000000040001044e973, 0xa9d9b253b7705d552b37b4127, 0x9d8d72ad299de52a76cb5e9, 0x3b22bc3a86756f127, 0x322bc3a86756f3e1,
0x2a1156af4a86756f0f9, 0x2a115ef4a86756f5e9, 0x2115ef4a86756f766, 0x494924bb85d5538bf, 0x2ab7b7b2bad25de3750acf8ca, 0xa9b2168615838f1, 0x2ab67d95d692ee9b9750acf8ca, 0x5547e55d9286ea6fb97535f8ca,
0x206556ef42bbaeb61db9c2cf979, 0x1285a4b8175bb3989, 0x1032aa5d2acea9f86ea6b6acaaacf8bf, 0x655412acea9f86ea6b5b97535f8bf, 0x376fe9287b3783979, 0x2100215839b9, 0x974aa0132aa61f086aaaaa59d9055412a3d, 0x14974aa01132afe7eba1aaaaa4a02a89,
0x740019553f35b2bd55574aead5ffd55a3d, 0xaa9baa02e583aa7, 0xe80032aa7e6b657aaaae95d5aad0efa3d, 0x5555533aaa02072b5b07, 0x40eaa5216d06b16, 0x3a000caabd986f0ead5aa950ef15b, 0x3a000caabd986f0ead5aa956f15b, 0x11e85d5537cb,
0xa540a152a8000ca0a2f, 0x104aaa16b554ca55a09aaaaaf983f92dfca2f, 0xa8532a1feff00d55554355a0a3d, 0x1d0006554ed574af5555d2bab55a15a2f, 0x15512aa35c00a3d, 0x740019550a82f0ead5aa950efa2f, 0x3a000caabd8af0ead5aa956f15b, 0x8200b424c8475550008bf,
0x25952aa802acaa6421aaaaa8dd5dcb7b33af15e, 0x12ca9554015dd42e35552daaaaaa55d4d6a3b35f645, 0xa98d4025b73b953163e84506598, 0x25952aa802a9ba8452c9ea9c2ad54a9fcaf598, 0x5422bc3a86756f15b, 0x20556765aa92cee0015e, 0x422bc3a86756f168, 0xa921ed9062ce,
0xa84aa10a7479482598, 0x84a98795f016445e9, 0x4a2ad43a86756f0f9, 0x20000000000000000ea3094362eda7599563f, 0x22ad43a86756f63f, 0x5425509f82a9833ea5645, 0x4182aa0905e29a100073f, 0x5a002aa94750004766,
0x4a0aa824ab2b232ae9a10008b0, 0x974aaa092aec8d42ba6acaa8068b0, 0x56de7542d3b71d4c19f56f8b3, 0xe80fe6cdafebdabd65766e55ab7721349a9, 0x9654aaa094eaaeba84361acaa814249de, 0x12ca95541290aeba84361aaaaa81424a89, 0x1d4834dd355b0bdab4d55556646ae7f57571cbc5fa, 0x1952aa8484a7f628d955000a8e,
0x74001d39b3dab4e5556646ae75f7550ef5fa, 0x129ed5e1d5da3550ef3b1, 0x56674011b86aa10fe85d555eda0237d, 0x1d3807cdf55b0bdae85d55764ee751dccacf3df, 0x9654aaa17e6cabada986c13555550b4fea11ca9c575, 0x10079643140cc8065cc, 0xb40a12c8c50006599, 0x4a0aa8484a67309426aaaaa8069a9,
0x12ca95542fcd957575530daa54d5555423573adaf9facad575, 0xea41a6cababaaebdab4d55556646ae75b5f0acad575, 0xa5542c13800035fa, 0x9652aa0552aeaae9a92e1aac82424a2f, 0x15d4a84ea9542a3d8475482005a0, 0x1d00a6e9aad85ed5a6aaabb2faae75f5b0ead575, 0x12ca95541250aaeba84361aaaaa814243af, 0x12ca95540aa2aae9aaaded52eaaaa570b9d7c243af,
0x129ed5e1d5da750ef3af, 0x2059c0b0e8023b1, 0x4b29550bf4eaae9a92e1aac824243df, 0x25055e1d5da750ef3af, 0x2b2500464aaadff42eaaaf6db019137d, 0x801d60387435203df, 0x64ba199902655203e8242417a, 0x4b000038743520222]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x98e199902655203e82424175, 0xe9c03e6faad842b2535555d91ac956c61513a, 0x29550b0434808e315a15140, 0x32a90d094abaea1b7b0d5555643424175, 0x65520053a73617b5929aaaaec8cfb55375c175, 0x1d00074e6c15929caaec8d64aa5550ef175, 0x200f5096a10800617a, 0x3a6cca80016100017b,
0xca955424fca6351a86dec3555500037d, 0x20704a4a584d0e804a03df, 0x1160002f41a4152, 0x215542ed237948a95355929daa3bb75153, 0x2d2832092a854035555000221, 0x4a0abc3a86750ef13a, 0xd860f6a83153, 0x215542fc2aa51a8574d955000175,
0x4a2bc3a86756f13a, 0xa955755643d49cd6f253a9e37d, 0x131aaeaac826ba0ba86b6f140, 0x252ce8dcbf9b0637d, 0x26355d2a5c21aa89599537d, 0x22bc3a86756f140, 0x2a7e0c61b82956f37d, 0x152ab556a36e86750ef0f9,
0x2a1515e37d86750ef0f9, 0x80000000000000002fee8556a34936750ef1fb, 0x25515e37d86750ef0f9, 0x2553f2e81abaa552a151fb, 0x190ae855e1f0bd955aa1537d, 0x324aa406553a176ae8140e3af, 0x10950aab556a17b92750ef3e2, 0x4aa2ad40d86750ef575,
0x4aa2bc0d86750ef0f9, 0x2125556a9d542292750ef1fb, 0x94a04c2ef75485575, 0x4aa2bc586750ef0f9, 0x2a2bc586750ef591, 0x43e7eaf78015a0, 0x4d0aa4a1ed065d8, 0x5261bc6486750ef396,
0x14a816ab60171b, 0xaca41ab2e30a54b2aab410631e, 0x522bc6486750ef31e, 0x4b2029644f743, 0x5261bc586750ef396, 0x522ad4586750ef746, 0x522bc586750ef0f9, 0xa9f84de55eff18555520f31e,
0x22bc586750ef591, 0x522ad46486756f361, 0x1f3f2bde09644f744, 0x800001f3aabe3d0fcee1828b0, 0x33aa2ad4586756f8b0, 0xea97f60ddc33acbff8b3, 0xaeace8b60ddc33afff8ef, 0x12941f2e0399e,
0x1000000000000000050aaae8b625c33afff123, 0x4aa2ad4586756f123, 0x100000132e319a5422b86b6f650, 0x522ad4586756f361, 0x22ad4586756f31e, 0x2000000a555d14d3b877aae2650, 0x2915ef686756f650, 0xaaaaa64216d2412746,
0x5554e5e642ad368f54aaf6a6e0f1d0, 0x5261bc586756f294, 0x15041a30021004396, 0x9557409b775c3bd56f505, 0x2915e7e86756f0f9, 0x522bc586756f1d0, 0x22bc586756f184, 0x404b431e,
0x2915ef4a8956f505, 0x87fba3cd9bbbd5264591, 0xa80d65dcebb0acf858, 0xceceaeabdab533ebcbaccef893, 0x19d515e1d4cf2956f168, 0x4000000000000000000002aa7421eaecd92aae5f34893, 0x11564033c838b0, 0xa867542f6c8d4ceaaa550ef9de,
0x25515e28d4ceaa950ef9de, 0x25515e1d4ceaa950ef9de, 0x25515e1d4ceaa956f9de, 0x25515e1d4cf2956f168, 0x33a157aaaaeefa9ad55215168, 0x19d5095e1d5a995d54aa15168, 0x8068000000000000005ca5756541005c89e, 0x200000000000000000f50aaeae872aba5b05560c2d3,
0x800000000000000003d42abaa17eaead5aaafea1599c, 0x1000000000000000007a8557542f0ead4d6aafea1599c, 0x200000000000000000f2a8542f0ead4caeaafea15168, 0x25515e1d4d6a956f168, 0x25515e1d4de956f168, 0x5547e157b56a6f579750ef2d3, 0x55413f57b56a6f579750ef591, 0x8ce637b56a6f579756f591,
0x8ce57b56a6b5579750ef858, 0x1f3ae825c349ebcf8ca, 0x2915e1d4de956f2d3, 0x4b5096e15294aa5591, 0x4a50a84b5a9b5caa5858, 0x4aa2bc3a98756f8ca, 0x2a28424e181979, 0x522bc3a98756f8ca,
0x4a514b5a8a5573f99c, 0x855097230dcaae29de, 0x522bc3a8956f9f5, 0x2000000000000000e68546801a2f, 0x1515e1d4de956fa3e, 0x3af0abde92525a29, 0x1d00ba583a40, 0xa540256543332aaa9539951dba9bd4aa646ce,
0x115e1d4de956f6ce, 0x4ed59096e551522ba3e, 0x22bc3a987592fa4b, 0x15994aa41b58d573cba51, 0x22bc62a98756f732, 0x22bc3a98756fa4b, 0x3af2bde92525a51, 0x76d425096b550525a87,
0x1df0a6fbb28a5b3fa89, 0x400000000001cae1141bb0aa82556fa8e, 0x22bc3a8956f643, 0x17bc2f2181a51, 0x554aa4ecda87, 0x6fc257bcee281a8c, 0x3e12bde77142fa8e, 0xa80cbd0569caaafba5effa1a9a,
0x81d50252f47d52eccebaab, 0xa81baba01aaaaa8581aac, 0x55296abe55565def7f7757ab8, 0x102cf4b8f54ed5f2b32e65ccbcbbbfbfab8, 0x1702d0e55565c2cbfeeedac6, 0x40421caaac83d52eccebae4, 0x150a9ed5e2cde9592fac6, 0x2a15055e2cde9592f1f7,
0x255055e2cde9592f1f7, 0x255055e2cde956fae4, 0x1b973f0abe5665f7c72aa5772faec, 0x40cafa7c1d5c081af6, 0x21b2ebabaaf959973bf1caabfbbcecbab8, 0x1fb5e834bf86bd73b17, 0x29055e2cde95372fab8, 0x5e4fcfc219647a59553df52faec,
0x4dd56ef4fc1ec081af6, 0x29055e2cde9592fab8, 0x36a115e319cd65952cfaec, 0x29055e2cde956fab8, 0x2915e2cde956fb17, 0x1b7b7fd59995768dbb296cbb2f, 0x5dcaa1d5991cacc8d642b3263592cbb2f, 0x3a550eacc8e5665f5642b326356cbb2f,
0x36a115e319cd6d52cf732, 0x520abc598756f732, 0xac1ddd280a2b73b, 0x6ca1d30cf55ea6ed931accecba9a, 0x522bc598756fa9a, 0x4aa0abc594556fab8, 0x4aa0abc58956fab8, 0x520abc58956faec,
0x522bc58956fa8c, 0x9cbaa07730d25b29, 0x4ea1094b4b8a556fb29, 0x20abc598756fa4b, 0x17f3e82c75dd6cbb2f, 0x20abc582956fb2f, 0x25160da6d6e5570bfb42, 0x4fa0b2c0acb72c,
0x20abc58956fa4b, 0x561f15a9730caa5b29, 0x22bc58956f0fa, 0x29156a1d3e756fa8e, 0x5d22852a499427570ceb29, 0x4aa2ad438e756fb29, 0x100000052aa83af631ccfe756fb4c, 0x54a528d49942b74bbb53,
0x5efd4029942b70bfb5a, 0x4aa2bc38e756fb4c, 0x520aad4292753bf361, 0x4aa0aad41a756f1fb, 0xdfae8211f94d5c2aaa9933f3e2, 0x2915a6f392756f3e2, 0x8412aa8142b3b201aac83412b53, 0x255055e1fe756f5d7,
0x2e002c94b0920003b6, 0xe89550032a07aaaa806b5e, 0x4aa0abc1a756f1fb, 0x5d22ad438e756f3aa, 0x520abc38e756f3aa, 0x29055ef1e756f361, 0x520abc1a756f1d0, 0x200000000000000000000000292952537d,
0x15ea8f975055555253e2, 0x5df5c3325d7, 0x1000000000000001e95d5950d5555640c5c63f, 0x40000000008000b00d952aeaca826aaaa5d3c5c744, 0x800000000000000b5bb55d595593aaaae95dc67ea54dc8a4, 0x4000000000000007ddaa9dacaac9d5555e6efea7ea52adc63f, 0x255055e1dc7a9592bc3e2, 0x2aabe5cb63f,
0x255055e1dc7a9592f3e2, 0x64fdaa1aa65a821744, 0x7c2b2019e5412f8a4, 0x6d6c2157b7d4f43ea5d2bc89a, 0x8000000000000005daba84fd5e1d2b9abd4ba189b, 0xab4aa3ac5539b596b89c, 0xb7421caaeac557f57bb89d, 0x255055e1dde9592f89a,
0x255055e05dc7a956f3e2, 0x1039516fd4dcb33636cb89b, 0xb955419518efddca1553f554cb89b, 0x6c970950ad6d89e, 0x255055e05dde956f1be, 0x255055e1dde956f3e2, 0x4b0d98b56f7da, 0x191c3540818bc,
0xd9e1ae4b819c5, 0x520abc3b8756fa8e, 0x100000000000000000000000de931d2537d, 0x12a8af1d95e5aa556f86e, 0x1482af9905c5bf56f89b, 0x4aa0abc0b8a956f1be, 0x4aa0abc38a956f146, 0x8dc1296393704aa51be]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x520abc38d56f1be, 0x94af700152cf37d, 0x6cf5d0217f68186e, 0x367abde172ca0f89b, 0x255055e32de956fac6, 0x1bb55d0abc2b2fb6ab92efecb29, 0xbbfab64b27760f590abc7e7, 0x255055e075e9592bc744,
0x56dea57bcb7e7, 0x1b556e9e55565aa1bfefceb11, 0x12a82af1af4acfbcbb11, 0x255055e075e9592f1f7, 0x4a50aeabf5e56c6b2aa5573f744, 0x255055e35e956f1f7, 0x80000000000954d65d5999bd08d5d4732556cb3e2, 0x4aa0abc68756f3e2,
0x14825d2a55d5eaa5570bf732, 0xaacc92104aa5744, 0x255084131a6d5daa556f732, 0x361d13215e1289a, 0x15012ba01aaaaa8581ac6, 0x4aa0abcb02956f732, 0x10a642134a0f89a, 0x4aa0abc670b56f165,
0x1501ba01aaaaa8581907, 0x4aa0abc16956f146, 0x95415780356f146, 0xa415780356f146, 0x3ef068ab6f165, 0x1f38229a8756f1be, 0x52a10bc268756bc1d0, 0x2915e1dde956f1f7,
0x52a0eaa953a0aa60c1fb, 0x40015543af5555d7db55c813e2, 0x148af3fde956bc1d0, 0x2a502f867abcb1fb, 0xf863ebcb150, 0x148af3fde9592f732, 0x148af3fde956f177, 0x2915e35e956f1d0,
0x522bc16956f1fb, 0x2915e7cb8756f1be, 0xa940067f21f7, 0x6fde00a79751b621, 0x521f7d552a655ab6e559f289b, 0x1096a354018ca, 0x148af3fc3acfbf89b, 0x452aa94035240e8eb,
0x25509bacbf57476ad77f59b71ab8, 0x13b901070cfebae4, 0x14a82f0b24faceaaadb11, 0x148af3fc9f592fab8, 0x2915e7f87592f89b, 0x2915e7f8756f177, 0x522bc68756f1be, 0xa45780356f146,
0x400000001a0000006f7b3b3201b574831d0, 0x8af3fde9592f1d0, 0x40015543aaa75597da8ec6b0e4f8, 0x115e7f87592f1d0, 0xe80b5355a0b3e2, 0x115e7f8756f4f8, 0x22bc68756f4f8, 0x42146db85592f63d,
0x43c1db2756cbb11, 0x56146db8556f63d, 0x45780356f160, 0x13f39005c23ca29, 0x100000000005a46be1b76eac8e7595cb17, 0x2ea486cdf505a5b29, 0x2553f841d0e9827592bcb4c, 0x15d5514365f4a829592bc505,
0x12a9fc365f4a867592bc505, 0x957e7c3a3f4a829592bc34c, 0x95574baa76ad6982e1d2bc5da, 0x6dfc01d3783b5a, 0x95574a13b5ff69827d2bcb65, 0x814d0800210cb66, 0x9401419298200b69, 0x2553f84d0e9827592bc34c,
0x1000002cc8bab65f0ca8956f0c5, 0x12afcf84d0e9827592f0c5, 0x100000049f8228e7535cb505, 0x2a155d284e4369827592cb123, 0x800016a90196b5c1006986, 0xb869280c1d02b4c, 0xaa8a15550c2006b65, 0x42aabafe13b05ead3a9bddcb973,
0xbc00000000000000000c82b65, 0x2553f84cb0e9827592f123, 0x80000080001e90196b5c1006139, 0x2553f84d0e9827592f123, 0x17d91d2501168, 0x20000000000000000aab33e75d357654be7592bc1d2, 0x149ecf84d0e9827592f1d2, 0x14fcf84d0e9827592bc2c6,
0x14fcf84d0e9827592f0c5, 0x1bf142691ae9e7d2bc0c5, 0x1bf094265ae9e7d2bc0c5, 0x1529f9426aeca867592bc0c5, 0x1f9fd91fd8c0150cb2c6, 0x57e7f6427ed5d07c350cb2c6, 0x2932f84d0e9827592f0c5, 0xa9a3ac003d4a01d2,
0x100000554fd56c7ab2aad0f82bb90c1d2, 0x293f84d0e9827592bc1d2, 0x293f84d0e9827592f0c5, 0x267d08df04ea5123, 0x152e9f9f82dc23c1d2, 0x2e10968eb1d8012c6, 0x2a5d7b09405dc23c598, 0x82aa54baf616b5cee7f4c61f,
0x2952e84d69827592bc61f, 0xa55ff421d372e8e75376b625, 0x29bfd3f3ff7f8275376b750, 0x52284d0e9827592f0c5, 0xa42559080001750, 0x24aeaac84007a082973, 0x53206a656ed5aa155552a4ecc11abbcebc34c, 0x522846e9827592f34c,
0x52286e9827592f34c, 0x84305a1f0d2545e, 0x5228d0f865592f751, 0x55647f512a5839, 0x200003c7aa0daebb8c57f56bc83b, 0x435d55994ee8afea2b948, 0x80000000000403c0040840b50027b6, 0x20006a1f7abaaba1b0d4b50cdfe8d5633708,
0x158000000000080000a93796aab3afa6f575b596b7b6, 0x432aa5d718b77a1949, 0x8000000000080000a93796b33afa6f57f592cb7b6, 0x2932fa84e987592f16a, 0x14986baaaa6ae986556f7b6, 0x554295d2857705412f897, 0x1078d00d55155547955905bb24e94a, 0xac35241e9410624d,
0x14aa858592a161740e234, 0x168132aef210a4f5038194b, 0xb402adb973f099cf5590a964ae6aa16e20f, 0x2950285375509eda96aaaa15d99d973555d6e20f, 0x5261a84e987592f16a, 0x4333815d30caa3420f, 0x526186e987592f20f, 0x52286e987592f227,
0x267d01035bff234, 0x2b0c2be13aff92a524d, 0x492a94aaa01b740e2b8, 0x52070e109557daa15af66e7b6, 0x32900d95509554edef4d656fad775fd1e2b8, 0x5261a84f87592f16a, 0x526d73f57fc83eb592cb24d, 0x526186f87592f16a,
0xa55cf5551fe812acddf20f, 0x52286f87592f20f, 0x10803fe02227, 0x13f28464be99e56af24d, 0x2f306b2b619d987573f2b8, 0x526186f8756f24d, 0x14a823f7dab42aa1552eb2b8, 0x52a082fff0eae22b8,
0x37ea08fd6fa04a0f621, 0x4ded52eb751, 0x153016a6a817b6, 0x5ce17641a52af89b, 0x55fd416a97641281948, 0xa95410195025573f94a, 0x4cea16541d025552acb89b, 0x52286f8756f177,
0xacc30df04ea5123, 0x4202d0002b8, 0x1b71e66fa929d2f621, 0x36ef257fc9fd6de9d2f89b, 0x10da80c9fd55de9592f12e, 0x11466ff827592f621, 0x1147ff827592f12e, 0x5dc184cfd5b783621,
0x3a0c267ef827d2f621, 0x1712be7eaa8a9592f89b, 0x23c67ef827592f621, 0x2286f827592f12e, 0x2b057ff865592f621, 0x82d8302556f89b, 0x8282d025592f94b, 0x741f8c1df0d25906,
0x3e2b55a1f0d32194c, 0x5dc11a49df783959, 0x1df14ab20efbd412f986, 0xb841949291a2b98e, 0x7640bd69522b9bb, 0x10416ea102a08d2b26b4ba42f8, 0x82aa03765664eced46d9075b32ba4a0b, 0x1282aa0a15508ddc1d6a56549684226,
0x64a6186f87592f123, 0x1577340162b213, 0x4a286f87592f123, 0x2286f87592f1d0, 0xe801ff1e0b226, 0x2286f8756f226, 0x152d2e65e9d8a956f2f8, 0x15551fc216e9da86756f343,
0x17529de6fd3d082756f45e, 0x400016f332a09da9b7cf6d43db56bc1d2, 0x155993f84cb3682756f1d2, 0x4aaa53dacacea5366e, 0x8b254160a9642758, 0x25faa8421b3f806c765, 0x557542b2b617f07cf7726c758, 0x8b5154e28229642906,
0xbaa842babaa6df3682756bc758, 0x2aa13f84cb3682756f1d2, 0x2aa13f84d3682756f45e, 0x42b0da86756f758, 0x2ab329d0987182756f765, 0x2149dcc39d8e7592f906, 0x5542284cd682756f1d2, 0x3a142a76d4eacea594c,
0x5542284f682756f45e, 0x642284f682756f45e, 0x6426b95f79bb93b3b50cea5986, 0x800000000005ec5fb31aaed5da756f0fc, 0x100000000000bd8af3a355da86756f934, 0x15908beab69da86756f3d3, 0x64228cd682756f8f0, 0x64228f682756f45e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0x2bab3a03b3b512a5934, 0x54a28f682756f934, 0x5228f682756f986, 0x5566450987182756f765, 0x5542150aca9fb56ed6573ea598e, 0x2000000000000002aa842b33aa67c9da86756f9d4, 0x55427f0987182756f2f8, 0xa859d3041e591343,
0xaa84ababa67c9da86756f15b, 0xaa8450987182756f15b, 0x2ab322ae98482756f645, 0x556645098482756f742, 0x155084aba7ed5b08fcea5765, 0x55427f098482756f2f8, 0x55422ae98482756f234, 0xaa845098482756f15b,
0x1176a76d1567592f1d2, 0xaa84508582756f234, 0x8d53d7376adbda64ea52f8, 0x5426b959d552ce9da873ea5645, 0x15508beb669da86756f3d3, 0xaa84518482756f15b, 0xaa8450582756f15b, 0xc8450582756f15b,
0xa450582756f15b, 0xa8909b270ca0f2d3, 0x320ea532f8, 0x4684df086556f3d3, 0x2a14a5aedb86556f45e, 0xa94150981b8756f61f, 0xa9415082b8756f45e, 0x955e480261f,
0xa945082b8756f45e, 0x4000001264eacc86556f645, 0x100000090aacadd4d7caba556f742, 0x542a8425cb986556f645, 0x2f39920756f765, 0x473e940156f327, 0xaecbdc25ba953a556f2a1, 0xa94508498756f2a1,
0xa9450858756f2a1, 0xa450858756f1be, 0xa45058756f2a1, 0x4a284cbd182756f327, 0x5d4284e5daab1f823d3, 0x4a284cb782756f327, 0x23c2badfb50cea53d3, 0x2284d782756f45e,
0x100000000003d8bf6635f682756f645, 0x363acda97ea58f0, 0x4a28cb3682756f645, 0xa85f590d52501906, 0xda8642b5b50eff945592bc90c, 0x3b228cb782756f906, 0x4a28cb782756f645, 0x2f6b25f95eea652906,
0x4a28d782756f90c, 0x228d782756f6ce, 0x3f2e6181934, 0x228d78756f95c, 0x561082756f98e, 0x45280b8756f9d4, 0x4502b8756f94e, 0x77c3936514a0f9d4,
0x10000000000286523c1841b529dd, 0x1b0a555c90ba92ba0ddf9dd, 0x645240987592f9dd, 0x764504987592f123, 0x76450498756f123, 0xb4504987592f5fb, 0x1d2654ab2b0cb987573f705, 0x9450498756f123,
0x1594b7560756f705, 0x450498756f5fb, 0x45058756f9dd, 0x15d950426599d74e756f698, 0xaec8a132cfe574e756f698, 0x15d9142659fca86756f698, 0x4326184cb0ca86756f709, 0x2bb2284cb0ca86756f127,
0x432284cb0ca86756f127, 0xb99c03756f327, 0x522db996105592f344, 0x7ec3ac2ba14853e1, 0x1fb14265867d275372f276, 0x52284cb0ca86756f127, 0x10a4ea1ec634276, 0xfd84a13d6c2d6cddf505,
0x7ec2509ff32d6cddf505, 0xfd8a13574f3a9bddf625, 0x52284d0ca86756f505, 0x52284cb0b927592f2d5, 0x9c81b762698, 0x1098b0a47762709, 0x36f20196cb21d6cb73c, 0xdbc87f685ecaa5d6cba0b,
0x1598c65801a12, 0x52284cb0b92756f709, 0xa4630aeb4fdede7593ea0b, 0x15d9308c2a4ae9e7590abc16a, 0x80000000002d2be30864aa2c35ca3e, 0x432284d0b927592bc16a, 0x1779308c07755ad9b1ba50, 0x2bb2284d0e867592f16a,
0x432284d0e867592f16a, 0x10000000000000000007504242aa0bfa864b2b7571dc95ba9541fa, 0x52284d0e867592f0c5, 0x52284d09e7592f1fa, 0x5760082d7b52d5, 0x20f28a0d3414e3dc, 0x1000000796aa5c1006625, 0x290485290c8e9d000317,
0x20003a5b2bb052f721557cdac9ca84ba00317, 0x21914269fe86756f547, 0x4fcc201fd56862755, 0x2914269fe86756f7d9, 0x2f2602d4b2d739e7db, 0x432284d0e86756f16a, 0x1004fca1525775ae7573fa50, 0x52284d0e86756f7d9,
0x179303edcb2d54cba50, 0x20000000001d41da964212d82a62, 0x219142659f9e756f3aa, 0x21914269f9e756f155, 0x432284d09e756f155, 0x366184d0d8a7554cb16a, 0x52284cb09e756f127, 0x52284d09e756f155,
0xa4509a105592f16a, 0xb800aaccaaf180, 0xa4509a10556f1fa, 0x526184d1e7592bc317, 0x745019e6b6cb31c, 0x526184d0b67592f32f, 0xd98461390fed656756f344, 0x2a486dce4352acace0f361,
0x1fb30c2721b4fa756f361, 0x526184d1e7592f32f, 0x14a816be01361, 0x52284d1e7592f3aa, 0xa4509a05592f505, 0x1b30c265f8f6756f344, 0xa87b152ae2547, 0x526184d1e756f6d0,
0x14a82133e9f5729573f709, 0x52284cb1e756f127, 0x52284d1e756f127, 0xa4509a0556f6d0, 0x4509a105592f709, 0x4509a10556f73c, 0x4293b99c067592bc7d9, 0x26184d48e7592bc317,
0x26184d48e7592f317, 0x26184d1e7592f32f, 0xdaf552a14a86756f344, 0x2284d48e7592f140, 0x2284d1e7592f327, 0x4509a05592f32f, 0x21e6fd8d573f344, 0x23c26f8de7573f3aa,
0x4509a0556f3d3, 0x8ddc1e40d2bc45e, 0x14b9fe74e2a822bfbc505, 0xdfbbfd6434a82bfbc6d0, 0x5228d09e7592f0c5, 0xa451a105592f0c5, 0x411200216a, 0x27067cf05c327d2f20f,
0x451a105592f0c5, 0x2f23d78da67592f1d0, 0x11bfaedf185592f34c, 0x4a28cb1e7592bc1d0, 0x8ff7d6fdaa85592f645, 0x4a28d48e7592f0fc, 0xacf8be7f8de7d2f13a, 0x228d1e7592f184,
0x451a05592f0c5, 0x2aa1de942c8a6b74e1d0, 0x1bf17c6d085eb73f20f, 0x1f17c6d085eb73f32f, 0xd83f1b42052a0b34c, 0x3e2f8da108973f34c, 0xebb6fe6cc3a98f52bbb45d, 0x5228d48e756f45d,
0x5228d1e756f20f, 0x153655e5c4a98f71a9e645, 0x54d957f92edb295739e645, 0x11847e36f8de7573f650, 0x228d48e756f45d, 0x228d1e756f184, 0x451a0556f0c5, 0x2b1ceae232f,
0x15152780d45134c, 0xaaaaa642f234502645, 0x155533cbbcd9d7a771baebdedf566, 0x526186e86756f294, 0x52286e86756f0f9, 0x1f303edcaaad571cb566, 0x522869e756f645, 0x22869e756f63d,
0x1f308c3755aaf3f6ce, 0x37e618b1bbab54a0f6ce, 0x54a286e82956f6ce, 0x52286e82956f6ce, 0x2ef00a84aa556f6d0, 0x291436cd989756f709, 0x5261869a956f6ce, 0x54a2869a956f6d0,
0x522869a956f709, 0x149efaaf3aaadca0f73c, 0x526186ca8956f73c, 0x27e3ad5fe152c81743, 0x321147fb8f56f743, 0x526186e8956f294, 0x522d85386e556f73c, 0x526186c8d56f73c,
0xa4c30d0556f24d, 0xa450d0556f294, 0x450d0556f73c, 0x45016756f743, 0x10d8a9573f7d9, 0xa45012956f90c, 0x94503186b56f90e, 0x2bb26eb4aa5931]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0xa94502e8156f90e, 0xa945028d56f90e, 0xa45028d56f90e, 0xa4c3180f56f94a, 0x1498600156f24d, 0x148a00156f146, 0x450508d56f2a1, 0x45028d56f2a1,
0x8f3f502528aae271b, 0x5abb49752a394a, 0x45048956f0fa, 0x8a00156f95c, 0x1066cdb282756f986, 0x291b5c6c8a67573fa50, 0x290a68754aad569e1fa, 0x5214d09e756f155,
0x2138409571fa, 0x20000003e6435e6756f755, 0xa40109e756f155, 0x127403c1620f, 0x260f0f82756fa50, 0xdda7c2d1a66, 0x4010f82756f226, 0x40109e756f226,
0x6fc31e10296fa50, 0x80210556fa50, 0x20fd0a7592fa6f, 0x2aaaa990fb827692e0fa8d, 0x555533ab2e709ce8e4c97949bba8d, 0x15554c84f45d78617574ea8e, 0xa400e86756f0f9, 0xa4009e756f155,
0x4009e756f566, 0x800000000000000000000a485ba5b2a1bcad645, 0xa4009a9592f7db, 0x21587bf86f3f897, 0x2607c8a9573fa66, 0xa4009a956f709, 0x1480105592f7db, 0xa400f8756f765,
0x148010556f709, 0x77dad59074d54cbff765, 0xabb80f4a522b897, 0x177b5684e814cbfcb9b4, 0x80105592f621, 0x74b029aad4cb765, 0x74b02fb5d2e294b, 0x8010556f709,
0xa401e7592f0f9, 0xa401e756f155, 0x428167592f94b, 0x200000000000000003f546da993ea1c98e, 0x40000000000000000ee78e167592f9b4, 0x40000000000000001a7816e7592f9b4, 0x40000000000000001a698e167592f98e, 0x94c01a7592f906,
0x4a00f9f592bc98e, 0x940a167592f98e, 0x9401e7592f9b4, 0x401e7592fa66, 0x261c2fd4c6bf57bba6f, 0x940a16756f98e, 0x942816756fa8d, 0x94048e756f165,
0x9401e756f571, 0x401e756fa8e, 0x57547b09aa5a92, 0x100000f570e534a6181a92, 0x54214b789592fa9a, 0x24a55be0cab21aab, 0x2be18000ab9, 0x128005592fac1,
0x8005592f621, 0x214d1a956f180, 0x942812956f3d3, 0x10565060f7d9, 0x942822a98d4156f8ed, 0x1074016e2aab, 0x942822a99c156f2da, 0x942822a98c556f2f3,
0x4000000000000000704a25dd4dceb54af8ed, 0x172cef74a148d73f9d4, 0x450e84a01ed6a89, 0x8000000581757c1a65eca348201036fd4126, 0xea8d503c13e7407d4126, 0x20016282ee8a7eb73e6afbbab32a7085642555542a0, 0x942822a98756f2da, 0x94282498756f123,
0x8dfa1f14aae217f, 0x20016282ee8a7eaeb3e6afbbab32a7055255554126, 0x942848956f123, 0x128500156f126, 0x8020556f0c5, 0x4048d56f2a0, 0x800556f2da, 0xe8032e832df,
0x109b3e8654be756f2f3, 0x8086970f833d3, 0x239250caaa5d63524f6, 0x21367d09ba86756f45d, 0x4241d0c8e7592f45d, 0x2a0c8429509cb852e7592bc500, 0x213618653e7592f2f3, 0x118e49432abf6eb9f24f6,
0x168a002500, 0x2aa3012f86547fa4af7cc, 0x426c30c82e7592bc7ce, 0x426c30c82e7592f4f6, 0x426c30c8e7592f7cc, 0xdeffdb93e3750d6727ce, 0x3ee2aa9fe9505a582e, 0xfebe4ff4a975a589a,
0x118e1d1f84dd4c7e759f28ed, 0xdeb6dc9f1ba97d6918fc, 0x231c3a3f09ba98fceb218ed, 0x17dffb1a5553056728fd, 0x5f47d5d1f85554c7eb9f291e, 0x175f851801934, 0x231c3a3f0ca98fceb218ed, 0xbe8e7f84dd543eb9f27ce,
0x231c3a3f0ca97ceb217ce, 0x21268653e7592f2f3, 0x157d6d9fe3750d6589a, 0x1d154ba3f0ca8edceb218ed, 0x32a6aa9fe1951f838fc, 0x4484d09b8e7592f4f6, 0x32fad751bba50389a, 0x4484d0c8e7592f4f6,
0x424d0c8e7592f226, 0x1173f2f2503569c3bad7ce, 0x6555e5e4be19eadea9643bad89a, 0x6554b2550b4f7d654b2d53bad8ed, 0x542dbacfaad4954a9bfdd91e, 0x1d5282112b29f3acfbf8ed, 0xe853d2e6ea60291e, 0x22d55412aa6dd32168c494e,
0x1d52836e25653e7592f94e, 0x2a5042365c7e7592f960, 0x29042365c7e7592f986, 0x15282112b29f3acfbf8ed, 0x201743492198e, 0x2a504225653e7592f8ed, 0x2904225653e7592f8ed, 0x45acab4aba2dc0194e,
0x290423653e7592f8ed, 0x22423653e7592f2f3, 0x116b2ad2ad8d419d285b218ed, 0x155552aaa8403d02960, 0x152eedc4acb827592f392, 0x55556ee5420767b302973, 0x2a5d844acb827592f12e, 0x55556ee5420767d02392,
0x2aaab772a15b75553755f6dab218ed, 0x2aa5badb97faabf6d592f8ed, 0x2a5d844ac8e7592f12e, 0x15b737991fab6eea610828ed, 0x10c837b4973, 0x27d844ac8e7592f12e, 0x27d846c8e7592f986, 0xabab9b84cd559d5577753085a4391,
0x44844ac8e7592f221, 0x1132a2842c502391, 0x25055401754d65eabbaa732973b1da833df, 0x44846c8e7592f221, 0x155552aaa84e40042f3, 0x4246c8e7592f226, 0x109b3eeab92756f5fa, 0x155121b3e8ed542ae756f8ed,
0x44841d09e7592f45d, 0x197ac361ea9e7592f1c8, 0x197ac26ea9e7592f1c8, 0x322426ea9e7592f1c8, 0x33b276a35c93acccaf2e8, 0x229426ea9e7592f3af, 0x22426ea9e7592f3af, 0xcbeb6c2ff0b927d2f5e9,
0x524d82a2bcacea55ea, 0x1551e8e42ff1abcacea52d6, 0x1d1401cf605fa, 0x64484d09e7592f1c8, 0x972ef2e4ad56f2d6, 0xa8ab3214802a9e7cc, 0x2f584d09e7592f2d6, 0x2ea086eff6c96c6a52e8,
0x152665eda3927d0af8b3, 0x4484d09e7592f2e8, 0x965afb927592f327, 0x104014dd4ffaaa157adfe9533a9e45d, 0x1282aa17e68c6b2f61aaaaa806575, 0x2f58469e7592f2d6, 0x76536eab5d92756f327, 0x1b240b9e45d,
0x1f7d94e80b921b950f6ce, 0x3a1d844a9e7592f6ce, 0xaaab8e542a1955d694b29d0af715, 0x22d556de64ab7f24abb861ddf8ed, 0x155554c87c10028ef, 0x13eedc4a9e7592f715, 0x1950baba6ab927d2f5e9, 0x27d844a9e7592f12e,
0xaaaacec956ed641bc856f3af, 0x2aaaa55550800145d, 0xaaaa6542d91af5540acfb9e5e9, 0x55553255bb53a5ddd54ad5929e294, 0xa964148b79075e9, 0x27d8469e7592f12e, 0x1d2866dd5e09275b1f5e9, 0x2a5296fce2bcacea55ea,
0x2aaaa955d55356e683612, 0xaaaad8d75542d5bb927f19e612, 0x3270edc69e7592f5ea, 0x64e18469e7592f612, 0xa64336eab5ab92756f6ce, 0x3226dc69e7592f294, 0x54a4a560927592f5ea, 0x6448469e7592f1c8,
0x9536eab5ab92756f6ce, 0x226dc69e7592f294, 0x49085a09e75950f5e9, 0x94150d055764c2101555500030e, 0x5d5deeede5eb2ab3b2af69d51ddf6ce, 0x42caacb65401c2c715, 0x27d38469e75950f6ce, 0x2164014dd566ecc6a9b55552cab86ea6731bc8b3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x10d7596c10024248b3, 0x4a0aa8484e7309426aaaaa8068ed, 0x4a0aa87d84b261095c575555d977b54838ed, 0x27d38469e7592f162, 0x4e18469e7592f162, 0x107bbaaa54807bd1e6ce, 0x19559d550aa41b9a3b7e7cc, 0x540a8469e75950f5e9,
0x540a8469e7592f5e9, 0x42a8469e7592f12e, 0x9a0f6a83294, 0x2af6fe7e72482a4822e8, 0x2afbb3e72482a4822e8, 0x4d02b922ebf5e9, 0x4e0c69e7592f1d2, 0x42469e7592f12e,
0x1000006e82150d8b28cea51d2, 0x32a165554a73ec92a64226, 0x556b0828e7592f1d2, 0x15dbb48415da86756f2e8, 0xba8c0434a9bda52f3, 0x2bb630ead8df6aa97db595c31b, 0x2bb6186c58e7592f2e8, 0x292ac660231b,
0x74590ca856bed7db595c566, 0xbeb8da36857cc, 0x574b2009d6bc8ed, 0x3a2cbd9ba96bed7db595c566, 0x21d2fdf3b6b218ed, 0x576c30828e7592f2e8, 0xcbcf9546801566, 0xaaaaa554205e3445f4,
0x20174a3b8618ed, 0x15550543bb7690a9b947e15986, 0x152421957b4a8554a3bd95989, 0x56642d02a57dbd2ad9d4, 0x2a70c2d2417db592f9d4, 0x555abb333ae39afa57ce19fa, 0x2aa17f2caaaa83b5052a5a2d, 0x2aaab6bea76ab2aaaa3056dabf6a6e1a50,
0xcaab9e655524a95a3b50efa59, 0x155056666556daf6ea6e55ff6f5ca, 0x54e1841417db592f5ca, 0x1506640024f9d4, 0x155556aeaa864a973c24f9fa, 0xa9c308282e7592f9fa, 0xa9c30828e7592f2e8, 0x7dc5553c7505a5a38,
0xacabcda947514102a50, 0x159579fd59d5552bed5abf6a5a59, 0x2594a834d593baa9f956d655412ea64a81, 0x12ca5402567e6d4de542b7aadb0476a64a97, 0x273aabd475528100a9a, 0x2b2aea395555d55394fbe9b535fa9a, 0x64e1841417db592fa97, 0x9ed21076d657db592bcacb,
0x270c26a417db592f317, 0x4e1841417db592f317, 0x24eb554a90a8195976a78, 0x4dd5d4655d56bed5a59592fa78, 0xc9c308282e7592fa81, 0x2d5959509bf56fc3f956fa97, 0xabab642137ed43f956f344, 0x9c308282e7592f162,
0x98e1909818e7592f317, 0x9c30828e7592f162, 0x361c720022e8, 0x65eb0828e7592f344, 0x3a0546d000a97, 0x216932aa17db5995acb, 0x45aaaab55757566ed2f6b257db5995986, 0x554150caa9f6efa9ff0ef989,
0x116aaaad55d59553c2fa9ff0ef989, 0x55542841417db592f5ca, 0xaaa8508282e7592f0c2, 0x22aaaea86b2ab26be835ca, 0x2b2a59d590f85b6ad5fb56f114, 0xca8508282e7592f0c2, 0xc8908282e7592f0c2, 0x15dd90c8415d8e756f1d2,
0x5d520845da86756f1d2, 0x6d208415da86756f317, 0x6d20845da86756f1d2, 0x890828e7592f1d2, 0x12aa4d36a1f206317, 0x155592855423d6aab86b92f344, 0x153642a505555bf56f5c0, 0xaaafbd5423596aab86b92f344,
0x13a4d36a3a8b206643, 0x5406a94ab2094750048fd, 0xc9c308167592f162, 0xac964aa7f801344, 0xaaaacec956fce2bc856f3af, 0xaaaaceaa95767c5a97c615612, 0x2aaab3b255d163461c986, 0x2aaab2772550f4feeabaaab6369e612,
0xaaafbb543d6aab86b92f612, 0xca8508167592f5ca, 0xc8908167592f162, 0x42ff2619d0fa6d541686ac612, 0x44a84833b26082a8ad04632, 0x255680212c9dbcca86d52eaaaad6b40ac986, 0x23a4a5a8ad04989, 0xa801276a6f761952baaaab555d2ab6a59ac632,
0x26eaa6fb21952baaaab555d2ab6a919ac612, 0xda9b94329b5556aab86b92f612, 0x8908167592f612, 0x10000000000061c6f6da86756f632, 0x848167592f632, 0x52639d0d8b50cea5758, 0xee9bece85ef950ceb21986, 0x2b33addf51d5ad59579e3,
0xaab65421e9545049f1, 0x84d0c82e7592f140, 0x846c82e7592f140, 0x1b6b9469554c13afff15b, 0x40000000000000000ab3206a8df62d7, 0x846c8e7592f221, 0x8469e7592f4f6, 0x108282e7592f140,
0x10828e7592f15b, 0x108167592f221, 0x137287577c750cea52d7, 0x8167592f2d7, 0x821a5d2f5ea, 0x1010d943caa563d, 0x809fed142f65d, 0x1000000552bf942fd5ab554ab2168a,
0x152bf8542fd5ab64ab21226, 0x5557dc0efaeafcab64ab2168a, 0x405556657e04aa6e194b, 0x1000000000000000b9f9015406986, 0x2a7e6e087d657542ead554ccef9e3, 0x2aa1243e1d5aa9592f68a, 0x5542484155aa9592f0c2, 0x54a484155aa9592f0c2,
0x54a484155ad592f0c2, 0x52484155ad592f226, 0x3eaaaa78094aaab750f68a, 0x15b95500e95d5aaa992f68a, 0x15b95500e95d5b2992f68a, 0x54684155ad592f0c2, 0x100d95ffd54e8f6ded4dcaaa5595766d, 0x9bafada42fd5ab554ab2166d,
0x5e184155ad592f66d, 0x265b042f1d5aaa556f114, 0x8084155ad592f0c2, 0x1000000000000007bdea17edaea8a5594d114, 0x54e3954d5d514aa5226, 0x400000000000001fbee5590bf7f565a5594d68a, 0x101082a89592f114, 0x1082a89592f226,
0xa95dea957a5db25592f68a, 0x1f90342581839, 0xb9ef854950f858, 0x2ab7a842264ad592f94b, 0x2ab7a84264ad592f94b, 0x2ab7a8425ad592f68a, 0x1dd6aaab462bb6412f742, 0x150095954aeaa95554c2a353f284ab219e3,
0x17bd43e2e4aa9592f9f5, 0x195685542a5692aaa9592f5c0, 0x17bd43e2daa9592f9f5, 0x2f7a8425aa9592f166, 0x4c0000000000000000005815c0, 0x32a72384cbf964150f9fa, 0x1956eaa974cb36a7f3aaa6b5950fa0a, 0x17bd43e2dad592f9f5,
0x9252e81a5cba19fa, 0x2f7a8425ad592f66d, 0x56ee5aa9b0ca28168a, 0xfdcb543a1ddb25d2f68a, 0x15b9b6aa4d2a74a0f59d, 0x15375f7929743bb9e4ab21742, 0x46a8425ad592f68a, 0x5aa970fa8655e5fcad590af0dc,
0x20a8148aa918417552a4b81160, 0x808425ad592f0c2, 0x52ef508489592f160, 0x23543a14dcaba5d2f553, 0x5ef508489592f742, 0xadebb543a1dd765d2f59d, 0xa45508489592f160, 0x8d508489592f160,
0x42004200553, 0x40008de62acaacfdba4dd56459d, 0x2dbdd3c955d26f592f5bb, 0x4dc6eb3efaacfdba4ecab21784, 0x52a012fae329a52866aee335f10f, 0x10108489592f10f, 0x10000000001b21fc042f110, 0x177a8419d2aa9592f5bb,
0x177a8419d2ad592f784, 0x369904d2a5544f7e3, 0x177a84252ad592f7e3, 0x400000000000000005b8e5e5fd9085e42a3b592ad20d, 0x17a8419d2aa9592f20d, 0x17a8419d2ad592f784, 0x8000000006340000025565b2aa10a7af2159bbd2bc7e5, 0x17a84252aa9592f82b,
0x2b7a8424dc2ad592f2d3, 0x2b7a842642ad592f2d3, 0x2b7a84252ad592f2d3, 0x17a84252ad592f2d3, 0x101bd98d42b3e4aa9592bc615, 0x177a8419cdcaa9592f5fb, 0x101bd95421b3e4aa9590abc615, 0x177a8419e4aa9592f5bb,
0x540672caad5560e42b2781135, 0x12d3a6aa39550bd666cecd6ab76b215fb, 0x52a035ccca9a554155642b2781135, 0xbd420f6daa9592f5bb, 0x17a8419daa9592f20d, 0x17a8419dad592f5bb, 0xa8524ac6512a55fb, 0x2a0374ed64c652aaafaafacbbc9554ab21615,
0x2a0374ed64c61550aaa8c6b2ef2555bb594d615, 0x17a8425aa9592f166, 0x10000000892f6e764a6eeb4d615, 0x17a8425ad592f166, 0x15275425a5d765d2f2d3, 0x2f508489592f615, 0x2ee09feba052563a, 0xfa841b85aa9592f66d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x2a03764bf733aaaaa6155bb82a556f708, 0x44a841b85aa9592f784, 0x1d38794ba555412f785, 0x655675542a0eba3a817b5, 0x25fa8419daa9592f66d, 0x433a8419daa9592f708, 0x32bbb250714f7e5785, 0x44a8419daa9592f20d,
0x44a8419dad592f20d, 0xa8419dad592f20d, 0x4000000002cfa90fe0296f5bb, 0xaebbb542fdb2b652566d, 0x8000000000000000f7764a551c0caa5708, 0xbbeeb542a3a5daaa556f784, 0xa8425ad592f166, 0x2a15425a5d765d2f20d,
0x4c392a85470e76556f784, 0x8e52540720867b5, 0x47f59d550c85fa169cab216bb, 0x15084829592f6bb, 0x1508489592f6bb, 0x41d9c0ddad592f784, 0xac308489592f24d, 0x4308489592f24d,
0x8425ad592f166, 0x3a5155674095374d5fb, 0x159b952aaaa1dd6e9594d5fb, 0x108489592f0fa, 0x3a041c25815fb, 0x10ac1d2f784, 0x32be19743a8e5d2f7df, 0xe96117a17e0,
0xbdea1001592f742, 0x1b1e941ded592f7e1, 0x5ea1001592f615, 0x5e184596d592f7e1, 0xbc3080ad592f0dc, 0xbc308b07592f7e1, 0x55e5147577e3, 0x14974aaba6851bb8248a0ea57642183,
0x17861001592f183, 0x151640363832bd, 0xa921f76067e1, 0x655ba3855e6bd9917e3, 0x32a59007b59f7d59b7d7d75aaa5cc361e82b, 0x861001592f24d, 0x3ba09e398e556f7e3, 0x2b3bb252a8ee34aa5708,
0xce92a1001592f160, 0x6564d080aa9592f708, 0x8a1d50403c24742, 0x170412ca800382b, 0x74a1aa7197d4aa3741953424713, 0x1d2868b7f57593512ba5d555164210c83b, 0x1d28680e9abac9abca8eba5d555164210c858, 0x2a006e01aaaaa858187b,
0x3a550901d3b5979754adacaa875554eaaa63535f0fb, 0x33a35841d986aa9592f0fb, 0x2a013baa08eaaaaa0b7ec2487e, 0x33a35841d98ea9592f0fb, 0x33a35841d92a9592f0fb, 0x33a6841d92a9592f0fb, 0x33a684692a9592f0fb, 0x674d080aa9592f0dc,
0x6564d08129592f0fb, 0x674d08129592f1c8, 0x32a71a575c20abdba12d6, 0x32eef297d5d30aaf37bb772f2d6, 0xce9a1001592f10f, 0x4fa90fe0296f160, 0x564d08129592f0fb, 0x800000000000000000001eebab2d50bcafef55bb509df162,
0xa804caeaceeac95d5654212ec24183, 0x5d7565aa11e95fdeaa550ef162, 0x74aa1203a6aeee6beb2bb2ebaa10aa97ce4210c183, 0xc8a15900c2061c8, 0x1d2a84809d9dbb9742aaa32855eaa559934183, 0x255009375d59dd90cbaaca85ec75bb53f51fb, 0x3a68418354accef162, 0x5754c3aab8035f6183,
0x3ab3e8c9702ba11fb, 0x57741d5d30b87d5f2577b42d6, 0x74d080aa9592f0dc, 0xbca81fe3812d6, 0xabbac866425b984337bb772f324, 0x74d080ad592f324, 0xaea9ba67555549509594d183, 0xe9a1001592f0fb,
0x4fb08306d592f10f, 0x4000000001ebd91b43c2f160, 0x80000000001201600115643ac802183, 0x1294b6eab7056f2556f461, 0x800000000101200601b2b72e191e5542ba7813cd, 0x100000000120040000eb6e6ef72dbd5d55777295272039e, 0x6fd321795f4deaa550ef39e, 0x89083182a9592f160,
0x66cb50bc3524ab2139e, 0x890828a9592f160, 0x890818f592f10f, 0x1121001592f39e, 0x1011ae1d5253cd, 0x6424a84b90f592f461, 0x1d2aa809904ba0e5b2a025bb, 0x12cab414064d55d64d5f4b95599d555164210c588,
0x74aa120327eb26b205555543aaaa18117d, 0x3a0085fefda472ab32ef2ab5539b50ef588, 0x74010bfdfb48e55665de556aa6350ef17d, 0xe80217fa948e55665de556aa6350ef17d, 0x2092abfafb46aac8581588, 0x13420f4754accef162, 0x1d2aa8068567747d550eaaa9e0cf17d, 0x26841e8ea9592f17d,
0xcbdacb949555599f35194a0f461, 0x2000000000000381e3d6dde98baa1ebd64f6, 0x1000000000000705406ec9fbb99cc5d55085543fdd62ad, 0x4d08306a9592f5c3, 0x8bd9d1f40dd661a, 0x1000000000000705406ec9fbba4c59555085543fdd663a, 0x4d08306d592f63a, 0x4d0830f592f640,
0xfbcba0644816d0, 0x8495080ad592f615, 0x109a11fab54accef162, 0x213423f56a9592f708, 0x150901935b597f51d55554fef55719fecb713, 0xa8480aa9adacbbcacbd55554f6ae955719bcef609, 0xf9cb25500fbd5d5a0713, 0xa804aa85667547555553fbd55c653713,
0x4268478ea9592f17d, 0x84d080aa9592f0dc, 0xca9554b030d6670cadd9bdd5556723535cb17d, 0x109a11fab6accef162, 0x82e811673d617d, 0x426842d6d592f162, 0xe9540485a5d1d55555b23814f8, 0x84d080ad592f0dc,
0x263d2e80d556d535f5c3, 0x4d080ad592f324, 0x14804c98ed5f4c55dd182eeae5f31b2bb, 0x4005531dd98c3eaefa379fbb7f53f52bb, 0x800aa63bb3187d774aaaa9b7f53f52bb, 0x84d08587592f17d, 0x109a1001592f17d, 0x52a012bb2a5959d5d3d90555365772f2bb,
0x9a1001592f0fb, 0x7de51b43d252bb, 0x2bef3b2767ade55725535f177, 0x46842d6d5372f177, 0x57de6566542f7c97554aaa3371, 0x46842d6d592f110, 0x54a5284d1aa556f162, 0x8d08282d5372f1be,
0x4b22546ab085537b4349, 0x170950033a05aaaa8581371, 0x8d080ad5372f177, 0x4000000000000007cfb98c7840cd631be, 0x8d080ad592f0dc, 0x130ac2a152404aa5110, 0x2610da5b5572556f349, 0x1080ad592f324,
0x11a1001592f0dc, 0x1500190976554baf58ab76a6e1145, 0x108587592f349, 0x10828a9592f145, 0x800000000000000000a01a1d6aa8796badc12ad160, 0x2a765dd53c230755c60ab2a1, 0x21001592f0fb, 0x40476110,
0xe9400d3d6145, 0xde8561955b0f4fff160, 0x1555d30e76543965d2f24d, 0x150a89001592f2a1, 0x1508d001592f324, 0x10a89001592f2a1, 0x108d001592f125, 0x1289001592f160,
0xca812aea810a4aa517d, 0x10d001592f0dc, 0x2351ab20d2afff125, 0x131a3508124ab2117d, 0x13b243baa2a64dd7624d, 0x201001592f324, 0x1001592f125, 0xa945818e7592f3d2,
0x45bc1e7592f1fa, 0xa87818e7592f3d2, 0x8b01a7592f4f8, 0x87818e7592f3d2, 0xd8082927d2f582, 0x1000e7592f4f8, 0x94d028e7592f5c3, 0x101028e7592f5d6,
0x1d01b0f6182609, 0x4c71ecff50dc2a191615, 0x128008e7592f5c3, 0x6c1da8e64ea64615, 0x299003192a02e46c63a, 0xa40468e7592f615, 0x1485402c5463d, 0x17a5b69d010862f9,
0x29f03c79f592f240, 0x2a0355c0006c26b, 0xa41228e7592f240, 0x10c8037b42f9, 0x1dd2ca4fe4d57084eb21352, 0x100099e4cd79969555fb6a1c601, 0xa4068e7592f240, 0x209dd5d8e7592f352,
0x8274082e7592f5d2, 0x824682e7592f601, 0x413ba28e7592f13e, 0x827408e7592f13e, 0x82468e7592f13e, 0x10028e7592f240, 0x23d98e968526e, 0x150beaea2dbcb492bc314,
0x468e7592f13e, 0x8e7592f240, 0x27592f352, 0x5e0a925255be, 0x36020a5815c3, 0x1d0054f835d2, 0x1592f5d6, 0x5436468e756f601]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0xa86828e756f615, 0x1680b15a2b626, 0x828e756f627, 0x10008e756f1d0, 0x4725759fb1412e2640, 0x195d2ee9640a98f74e650, 0x80468e756f165, 0x468e756f13e,
0x8e756f13e, 0x564b24e82724e0f165, 0xbd9b7cb6b393faa0b559, 0x10f3a5cac806640, 0x43ae451e756f559, 0x12823700156f650, 0x56425078ab6cb31c, 0x564286451e756f127,
0x75760082d74e650, 0xaaf96dd62b552ad74e657, 0x56416451e756f127, 0x1506c01ae221d, 0x806451e756f127, 0x20b765f3a952770ceae2290, 0x43acd686756f290, 0x43acd1e756f165,
0x804d296756f2ba, 0x804d1e756f1cc, 0xbf8036af3aa, 0x3b21ddbc8086756f327, 0xacceaa955656434b8c27574e3af, 0x76423b0c8086756f3af, 0x7643b0c8086756f327, 0x450c58ab9680043af,
0x25596acb4927b3f6ce, 0x1524001f9e6ff, 0x3a2abddba803b5b1f39e, 0x2b2a0abddb816756f39e, 0x74bb0c8086756f327, 0x155552aa9402d20705, 0x65642391848675b1f290, 0x549f1a80e756f1fa,
0x74b5c8086756f1fa, 0x4a768a756f290, 0x2aaab3aaa500bf7e327, 0x7416f7461f757fd6cb355, 0x656435c806756f327, 0x100000000000000001b9ab955a0f355, 0x32baf5c806756f3b9, 0x654b5c806756f327,
0x74b5c806756f1fa, 0x54215506a4fe33f39e, 0x875c806756f1fa, 0x3a5254d660f569e39e, 0x32bafb0816756f559, 0x2a08349594c94c6a6f3a35abc6a5396, 0x32baf5816756f396, 0x654b5816756f327,
0x5e7402da55433f396, 0x875816756f165, 0xc844c806756f396, 0x956520d570c14e3b9, 0x555aa482486756f321, 0x4205dbe433f3b9, 0x555aa48486756f155, 0x552505a8a7b3f31c,
0xc84c806756f127, 0x2e7af01aa9b3f155, 0x100816756f127, 0x10e8002b73f165, 0x8006756f1cc, 0x2756f165, 0x54b078d56f2b3, 0xa9600b56f31c,
0x159d9d990682a973f321, 0x9602c156f321, 0x9600b56f355, 0xbeb41c0525396, 0x2baa28f59b9752e23b9, 0x4f07b4156f3be, 0xe8602c156f39e, 0x9e02c156f3dc,
0x743078d56f559, 0x4f078d56f3be, 0xe8600b56f39e, 0x9e00b56f571, 0x54a15992e891552e25ca, 0x8600b56f5e9, 0x20e0556f162, 0x202c156f3dc,
0x3ba0cca8005615, 0x200b56f162, 0x150800956f37d, 0x80958a956f615, 0x84068d56f63f, 0x10800956f657, 0x12800956f6ce, 0x406b4156f6ff,
0x2929aa65acca4ba5708, 0x14cec8aa4aaccaa84ba5708, 0x22b5ecb4cf713, 0x4068d56f615, 0x800956f155, 0x42059d4bf56f248, 0x9605a8956f63f, 0x96058d56f6ff,
0xcad8d7547ad5ee952acb708, 0x195b1aea8f5a8a973f123, 0x10028d56f123, 0xa94556f248, 0x98b56f6ff, 0x8d56f2a0, 0x43053b8ad4cb5be, 0x2000002ac94d9f08c2a597f3baf615,
0x6564c651eae6fb3abaa192af615, 0x200000d9592a4a7086a5953f3baf708, 0x960d194556f615, 0x80000000000000005408fb28c6a16af708, 0x96078956f4f4, 0x10048956f539, 0x81e394551df615, 0x100294551df63f,
0x100294556f6fd, 0x94556f713, 0x8956f5be, 0x10034556f708, 0x4556f708, 0x156f714, 0x1785c052a5fdb59f2722, 0x65dc617014a81d5bd72c,
0x11bcd80031bd732, 0x19b75583a54be759f273c, 0xbdad80031bd740, 0x32f0b80a54be759f272c, 0x2000000000000000000000002993385a4a86b5552d73c, 0x1000000000000000000000001dd903757fa5745, 0x327b80a54be759f273c, 0x2a156a84cbb48f1bd745,
0x2ef3617014a81d91bd745, 0xdaba80031bd755, 0x125c611bd760, 0x2f0b80a54be759f2722, 0x2ffbe0e099529c72c, 0x1d9df0a7c959df795559f2745, 0xdad80031bd764, 0x27b80a54be759f273c,
0x2a26dccb694569cc745, 0x74617014a945590dc745, 0x1bb583a54be7590cd77e, 0x52aeb08480aaafac7da, 0x17aeb80a54be759957df, 0x2f0b80a54be759957da, 0x1749290027df, 0x157bfd0a918feaaa57e3,
0x5e17014a97ceb21745, 0x4f7014a97ceb21745, 0x12c8eda55da895953c77e, 0x3a308286d44acfd9c7da, 0x2f7b050da9455953c7e3, 0x218566483eeafd9c7e7, 0x2f0b8254be759f2722, 0x25f1ca2a867595b25e9,
0x1d2f82ad4be759f25e9, 0x250d8e7da94559529c755, 0x291426483eeafd9c7da, 0x1bb582ad4be759f2755, 0x4d28742aa5ff8507e3, 0x32a1654046007e7, 0x10492f0c2b9c7e8, 0x4efc33cfa307e9,
0x27b9c0d4be7595b27f6, 0x27b8254be7595b27f7, 0x556e5e4a725e5f7d0facc82b, 0x2aaa5d0a85c5509af2a11b9c82e, 0x27b8254be759f25e9, 0x3a925e7d4d722, 0x3a6eb1ca2a867595734e, 0xe98fecdf7945595d139e,
0x3a182ad4be7595d134e, 0x27eb6d80baba1139e, 0xe850981faad1755, 0x168ba76a1513e35d09bd83b, 0x3aa15b7bcfa1858, 0x743055a97ceb211559, 0xac7292ed3acaedc83b, 0x420a9de4abe369cc87f,
0x1555bb9509d21f0a6c31b9c888, 0xaaaddca84e90f9fa6c31cc888, 0x27b9c0d4be75957893, 0x15500729a5189b, 0x4f7381a97ceb2189d, 0x41515c5f09463d09cc8c7, 0x27b8254be7595734e, 0x27eb05c1d97c6109cc83b,
0x5556c6a12bbfbff92e35d1cc8c7, 0x4f704a97ceb21559, 0x2a93ace44ba8654155b283b, 0x2e4b8209dcbeb555b28c9, 0x6e5dc167243b528dd, 0x27b80b4be7595b283b, 0x5432d29c8677694238c9, 0x13dcf219dc3795559f28e7,
0x2000001a4b8209dcbeedf28f2, 0xaaeaab765c653b864db5271e, 0x134a90a9610022f2, 0x217b80b4be759f238c, 0x27b80b4be759f238c, 0x5a75d8972f8613071e, 0x4f701697ceb218dd, 0xa94dc01b9495978e7,
0xaaab4a551dea9751acadec8f2, 0x200e002f0c2db8f3, 0x2ab277292f9aae5ffd955728f4, 0xaaaa95aa1a4aae5ffd5555728f4, 0x27b834bea3595b28f4, 0xaafdc94a5a5c370acadec132, 0xaaa9416937e55d995d7528f5, 0x5557d5e4aad06b6155d995db28f5,
0x27b834be7595b283b, 0x54b207ab86f2a1f508f4, 0x55556ee542124a878f5, 0x13dc1a5f3acfec90c, 0x15555bb92dabe87776a52cedee90d, 0x9d5554adb57d95b98d5745db490e, 0x27ba824be759f290d, 0x27b834be759f28f4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x1554c92b21dd42ab63590dc0c2, 0x4f70697ceb210c2, 0x10000000000b3ad362effcea590d, 0x56e0d52e8390e, 0x3a2a6c5b8fd6b0912, 0x9213c80e5dd931, 0x152dd5e2d4c7ef32a72912, 0x155082f16a5f795559f2912,
0x153bde2d4be759f294b, 0x17f35cea9d9bc358394c, 0x42e4ab9928006994, 0x4a2cce8610004565, 0x3e296557656100040f8, 0x153c3d4fd500000f8, 0x100b2abb2a53d5f04b2ca42cc565, 0x402ca8655426ee304b2ca422cc565,
0x40095555b7393b86dc52aaa9420acc565, 0x8012aaab6e6f77bb7f395554aba0acc565, 0x80132ab26e6b577bb7f15d554aba0acc565, 0x2a53794154bea3595b2565, 0x554ddd3b065fdff451bd568, 0x2a53794154be7595b2565, 0x15f73b8e6cfb4eceaacfd9c757, 0x2a53794154be759f2565,
0x155ff0aa84ec14dac51bd757, 0x2a35b0a9744a86a3595b277e, 0xaaff854a760fddac51bd906, 0x2a35b0a9744a867595b277e, 0x1d34611bd906, 0x547e159dd08529f79555949c94c, 0x139690c9d5d4be19eacc99c, 0x11216cb6c6639996d99e,
0x32abef537255276a5d995553dd99f, 0x2a7794c0d4be759f299f, 0x556d7c9590643ba5d55949c9c2, 0x2a28ab24a8ad555949c9d1, 0x2a7794154be759f2302, 0x2a778254be759f2302, 0x1571b5e2d4beb555b2565, 0x2a505e2d4be759f20fc,
0x2a15e2d4be759f22f3, 0x152aa453ed4ba95952d565, 0x2a554aa8c0dc17d0facc568, 0x54a08254be759f20fc, 0x2a14e06a5fbd595b2565, 0x5429c0d4be7595b2565, 0x5428254be7595b2568, 0x5429c0d4be759f23d2,
0x5428254be759f22f3, 0x400000000015ceb578bbff3aeced302, 0xe9e7046152a873d2, 0x4a08254be759f2302, 0xb8c378b52e833d2, 0x3a5a9dbe9505a5565, 0xbbac2a53b07ed5d6d91bd5e9, 0x2e3f0a94ec2aa8675952d5e9,
0x2e30ce3d54be75952d5e9, 0x5c6181554be75952d5e9, 0x5c618254be75952d5e9, 0x428254be759f2302, 0x37e15a3d9ac553c5e9, 0x6fc380b861afbd5e9, 0x290aa3c93acfec73c, 0x54a01dc33acaddd757,
0x15503b6580177e, 0x46ed079d2433bb7e3, 0xabfb540ee5f5aafce7e3, 0x54a0834be759f20fc, 0x2aeb08625cb2ad592d7e3, 0x9fca7b39663573acadec3dd, 0x4081edc72d592d7f6, 0x541082dd42aaa95952d7f7,
0x542834be7595b282b, 0x40003462b4000395283b, 0x20001f552292ee61a543213922caec83b, 0x80001c94568000189d, 0x100004fad15f6ee61a543213922aaaec574, 0x2d00f43aaa84075483b, 0x9c903f021550a7d40089d, 0x27240eddce6c2b6aea15509d7e2aaaec90d,
0x25a9bea50014c912, 0xbcfb2fe072495494b, 0xa8deaf032e5f3adedd300, 0x151f94f671a4aa5d95c578, 0x547e52aa421b2a5394c, 0x2aa7af54c9ecf555cbe2aaaacc100, 0x2a1405a5f3acfdd100, 0x109596c32aa57ece803d0300,
0x1b000e1486a90438c, 0x153740abd84b23992f84b2ab928955521f9, 0x81ad37553955b39b75519fbeeaa922aaaacc1f9, 0xa800d50a80b542d9, 0x1b00da7e7aabbb55932eeaa924accc300, 0x10b2aad2800138c, 0x55556d7c2aa6d06565e1d3aaec509, 0x21000214a80b52574,
0x804caa9caad9fabafc9fbeeaa922aaaacc1f9, 0x10099553955b0ab8e4fdf75557e2aaaacc1f9, 0x21e559098a7a854e1524954300, 0x2aa0409a5f3acdadd1f9, 0x2aa0409a5f3acfdd1f9, 0x2aa041a5f3acfdd0fc, 0x2a141a5f3acfdd100, 0x542834be759f21f9,
0xdafbfbd2f6a872f3, 0x15b52da8705d42aaa95952d300, 0x6d64af6aab48fdcbe75b90c509, 0x2141a5f3acfdd300, 0x4212249f95d93509, 0x32aebe92e9fd4d4615b0bacfce52b, 0x32aebe904feeb2bf0bacfce52b, 0x42834be759f2300,
0x86f548aa9152b, 0x54d03dbac192d574, 0x15534316a5d4aeecd578, 0x800003522854a49927595c5e2, 0x2aa05e3cbe75952d578, 0x2a04ba254be75952d5e2, 0x85f800afb9c5e9, 0x5540834be75952d578,
0x20716a5f3ac9fcd5e2, 0x2071e5f3ac9fcd5e2, 0x155374f3bba74a10cd5e9, 0xaa9a9d386a5f7d5590cd5e9, 0x112e2aecbe35590cd706, 0xaa9a9d12a5f7d5590cd5e9, 0x15534512a5f7d5590cd5e9, 0x21b45549dac8aa00ead2c706,
0x80c2a93b537b5a81cca932a952c1fc, 0xa83be7a84a930ce84242aae03292, 0x7426a84d30ea941a68235c, 0x3a3542154986554ae0615570e412c3a2, 0x4061f5465752acc9d6565c395b5934c1fc, 0xa4155154084d7afbe7361aaaaa8063a2, 0x107c36942d3b53df39750d5555402d4c3a2, 0x4061254f56ce5d435555569b2d0cc144,
0x44accd9928108063a2, 0x8d57b0b4c32aa572d7642aae182292, 0x10351d9cba977e76565c39f5934c144, 0x10f2ac84db27ec966821fc, 0x2a0e8d5d50ac84c32b3321215570bd0267, 0x7437542b2134eccbf64e1970ceb211fc, 0x2aad397507e7765c39f5934c144, 0xb93a0391cac831fc,
0x5540834be7594d0fc, 0x542834be7594d100, 0x6c99b48ad1144, 0x1535362d4be75dd1267, 0x54296d2b2552a191292, 0x2aa04b63cbe759572b5, 0x2aa05e3cbe7595734f, 0x54d4e811b4fa303a2,
0x54d5509da976affba555d111f, 0x2aa6aabde9f6a5d4acaebe11f, 0x554d550e9f6a5d4acaebe11f, 0x554094154be7595711f, 0x6fc594569cc226, 0x106fe6552694569cc267, 0x29375d3196575a0bbd1e3ab, 0x94550909fe4ed4c571d55554ad24503bf,
0x1000aaadb752ac9cafaaba31acaebac30e, 0x2aa04a374be75957267, 0x55409424be7595711f, 0x5540834be75957267, 0x542834be759572b5, 0x54096c797dc2a9130e, 0x5540bc797dc2a9134f, 0x1bd2fad5567cfa1303db,
0xaa9a9d0ff4be35d09ae3db, 0xcaab9777a1acda974aab211535, 0x2aa6adde9a76a5d9d5590be535, 0x6f55f230dc32a1154e, 0x5540dd8497ceb21535, 0x2b218a591568, 0x54043d9f94592bac573, 0xae815086b5d021b0578,
0x964ce63d551d4597aa835e2, 0x94150d7b0bfc986555664d55550005e9, 0x8950906764c10155500270a, 0x25055425ec2593f3955d971d5555b2065e9, 0xaa8128497ceb2111f, 0x21951f8540d5c1083141, 0xaa810697ceb210fc, 0xa850697ceb210fc,
0x4296c797ceb21100, 0x43f4697d46b211141, 0x4294154be759571f9, 0x2a004eac9fabda8ea9d55083d93267, 0x429424be75957267, 0x87e813ceb212b5, 0x1702a5d1e6d4bb3aab21130e, 0x3a2ec62417d52c9cc348,
0xe8508013b56dc34f, 0xbfe8e0c8073db, 0x1752553a4854c7efaba1303db, 0x85282a97ceb211f9, 0x8528497ceb21141, 0x2a0472004226, 0x175245376ff975b2130302, 0x33abbebf32a077a508330e,
0x5c0a8c2cbbbab211345, 0x17704b55b1b4bad59933db, 0x5c0ca463dd505aa352b, 0x850697ceb21300, 0x2f7208a296caaae7d52b302, 0x554096c4ba865432a50b168, 0xafb9ec0774b2ad77b2345, 0x1552ec3a39cbe7577553db,
0x41b98c2542aaae35d93535, 0x1955f73b8494ab2d5377565, 0x2aa5b9424bea35d73db, 0x152ec3a39d432b215777345, 0x2aa5b9419d432b215777345, 0x2aa5b9424be75d7345, 0x4b5830b93aaa53535, 0x1552ec3a3543b3aaae2565,
0x554b728497cea5565, 0x1955753ea858eb235bfb573, 0x1955750d412f6c32a3750bfb573, 0xcaaba86a16e0aaa8c125e2, 0xaa8128497cea5168, 0x2a19696c4bb4b2a535e2, 0xa983284a8655c6ae25e9, 0x13357a385d53a157f3720]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0xa8528497cea55e9, 0x216435babaee143555552b5aa94e210, 0x1b00264203cc8063e0, 0x4005277b1a543a49afabdcdebabfde210, 0x2a95bc949455377649, 0x801ee14ba35432ae3574e210, 0x8528497cea5210, 0x850697cea5300,
0xcec94d762d4be7d1cc573, 0x173000f1bd720, 0x26e5ac154be7595c573, 0x26e5ac24be7595c573, 0x80000000007ecff96c383675d7734, 0x20000000000e6e5b96c4ba96ceb21745, 0x64b728497ceb21573, 0x26a6b942433acfec745,
0x4d54958497d7213071e, 0x26a6aec7a865432a2b79c, 0x83728497ceb21573, 0x8928497ceb210fc, 0x1000000000079d929b96c7a955cea53321, 0x4dc2021dd52d57e573, 0xc8128497cea5168, 0x2e349addc3d955aa53321,
0x8928497cea53dc, 0x128497cea571e, 0x10697cea5732, 0x20f0cea5745, 0x2baf5d8b50cea09c79c, 0x1d55af44a86753ec740, 0x15d7ac154d6e753ec79d, 0x15d7ac155ae753ec79d,
0x2baf582a86753ec740, 0x27aec5a86753ec79c, 0x54b582a982753ec6a4, 0xa96bd1aaf5d753ec79d, 0x54b582a861753ec7e3, 0xcbbec1cf08127f7, 0x54b582a86753ec740, 0x54b5d8b50cea1c7e3,
0x215af44acc92b211355, 0xa96b0635304ea1c39e, 0x1535551d8380182b, 0xb5e0ed0782e, 0xa96b055304ea1c355, 0x150a70841ea1539e, 0xa96b50150d46a1c6a4, 0xa96b0550d46a1c6a4,
0x54b5981a8675d3c888, 0x1555bb950974b6af3d0850893, 0x54b582a8675d3c34e, 0x2b25924ec07c2faba11888, 0x5554b2a150bbbd73e17d569cc8dd, 0x1555bb950974b619e85f430893, 0xa96b0550cea1c2b3, 0x54b58486753ec132,
0xc94ebb06101cc3dd, 0xa8529d810955a591757, 0x5554b2556bac12a8579d, 0x15556c8434fabb86b59716e, 0x40faf0de77cc7f7, 0x55557dd54a009d5582b, 0x54b58486a35d3c6a4, 0x149b8002559d1893,
0xaaaadabc95272f8f4bd78dd, 0x54bb0848675d3c8dd, 0x54b5848675d3c34e, 0xaaaa964ab6eb2195d45d592dc8dd, 0xa96b090cea1c132, 0x152dcb60ddd52d593e3dd, 0x32ab0aec786a35d7327, 0x1b3d763c351abbdfb5e2,
0x4322c78de197888, 0x2ab0aec786a35d7327, 0x2ab0aec78675d7327, 0x2a5aec78675d7327, 0xea856eef2a5395d74dc15b2e0ef, 0x54b5d8f0cea50ef, 0x8640c38de197345, 0x15b06dae6d86759552b16e,
0x152c7736c3f959552b3db, 0x15509bc94170e30acfefdb3dd, 0x54b58486a359573dd, 0x2a5ac243f9595553db, 0x2a5ac243f959573db, 0x54b584867595716e, 0xa864b7d24abeead953e3db, 0xaaaddc94ba05dc33e9bddb565,
0xa96b090ceb21565, 0xa96b3070cea155e2, 0x3a9484aaeb59779d, 0x6555e5ae1629546888, 0x54b58486a35d7345, 0x322a5c0b9255973dd, 0x3febf487b1476a4, 0x1595325e54ae05d7ce559553dd,
0x54b5848675d553dd, 0xa80d28d6a1976a4, 0xab40119ead782b, 0x54b5848675d716e, 0x5654c972eb96eeaff6fbae0327, 0x54b58487b6a1526f, 0xa96b090cea1526f, 0x15952dca1f6fceaaaaae2327,
0xa96b090cea531c, 0x4905c5f2955aa15327, 0x4f5848675d52b345, 0x4f5848675d55345, 0x177abadc1df3e29c34e, 0x4f5848675d716e, 0x9e39481304ea1c34e, 0x278e6fcd50cea1c3dd,
0x9eb0550cea11c34e, 0x4c1ecdf8012dc3be, 0x9eb090cea11c0c2, 0x4295d4192e75b72b34e, 0x9eb3070cea153db, 0x9eb090cea1526f, 0x4f5d8f0cea1c345, 0x9eb09304ea1c34e,
0x9eb090cea1c0c2, 0xa98350bafc9e552f765b5427a, 0x9eb090cea50c2, 0xa82d83950cea1c16e, 0xaa81d04bba50327a, 0x81dd8b50dc2a1c345, 0xaa82d8b50cea1c345, 0x4e6f4d8b50cea534e,
0xa82d8b50cea11c3db, 0xaa828d950cea11c3dd, 0x65dc9099c12192dc535, 0x5574489d50cea11c535, 0xaa850c81d50cea11c559, 0x1b0800e195571, 0xaa82c81d50cea11c559, 0xaa8289d50cea11c535,
0xaa82c8d50cea11c559, 0x775a950c2c578, 0x155050550cea11c5e2, 0x2760b235652959991705, 0x1505055304ea11c348, 0x4ec1646acacea11c705, 0x37e1e4d0acacea11c705, 0x15050550cea11c3db,
0x2132625e5675d51c2c7, 0x4264cdd70cea11c2c7, 0x15059010d46a11c3bf, 0x10aa899b0578, 0x15059010cea11c2c7, 0x15503b37e9d25cea153bf, 0x1185fa5003705, 0x1505090cea11c2c7,
0xcbd8a13b12b3617d597c74b, 0x65cb509ba9bab3617d597c757, 0xaaad9c33ef1cf8c26aacc758, 0xaa82c8d5304ea1c348, 0xaa82c85950cea1c355, 0x400000000000000000001d42a8dc154aee91ec757, 0xaa82c8d50cea1c348, 0xb8149b98b5185c323559,
0x2959cfc3c102757, 0xa82c81d50cea1c370, 0xa82c8d50cea1c559, 0xaa82ac3950cea1c79c, 0xaa828d950cea1c16e, 0xd994bd903355, 0x42e84dd16742135c, 0xaab96a135734ed4617d57cc3dd,
0xaa85089d50cea1c3dd, 0x224a7603e17d55ec79c, 0x2aa05427602b76efaa32c79c, 0x1550a10550cea1c5e2, 0xaaab96655067670becdeec740, 0x555410cfa9d5609d251758, 0x565d2b480ba1767cc, 0xaab96655734ece15daecc740,
0xaa8289d50cea1c348, 0x155050550cea1c11f, 0x1d0a1773776433aba1116e, 0x406d5e8555574035590345, 0x10000000003df7c19d3b0ad82102382, 0x4ecfdaa63357997bac22aaccc382, 0x81c00492aacfa9d554ef339d95f455d03dd, 0x2107b03329908014fe,
0xbafad54c66a769d9c22aaccc305, 0x17532d4c66a769da8c22aaccc305, 0x2ea65a98cd419da8c22aaccc277, 0xa8289d50cea1c277, 0x15b7c95d45946faaa1c2b3, 0x36480fc59dd6d2c8, 0x15050550cea1c11f, 0x80000000000000039f4070a45f0c277,
0xa82d8f0cea1c100, 0x15502a1d2dc3f6e351ecc2b3, 0x150a1090cea1c2b3, 0x1505090cea1c11f, 0xa82d8e90cea15132, 0xa82d8f0d46a5132, 0xa82d8f0cea50ef, 0x432a34baca805aae751cbb100,
0x2593212168c21010a4502141, 0x2080254caa9caa5d5556abbeeef2aaadacafbb141, 0x1001282ab6a97550fa87ddde559757bb141, 0x5465aefd824a51171, 0x150a1090d46b21100, 0x150a1090d46a5100, 0x15f1d43a72beaa8215995141, 0xaa85b2a90eebff255371e1d7,
0xaaff955ec32caad57b5267, 0x11d2ba5b7999184792acdbabdfbb278, 0xa9aaa1d38ebf6b2150fbb141, 0x150a1090cea5141, 0x1955b4aba807416bdfbb1d7, 0x2129a1efdc5597278, 0xa833e9d0062a2, 0xa9aa63d1abf6a950fbb1d7,
0x1505090cea511f, 0x84d8f0cea50ef, 0x11210550cea151d7, 0x109055305c2a52a2, 0x11210550cea51f9, 0x1090550cea52a2, 0x1121090cea1526f, 0x40814ed2aeb91bd2b3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0x1121090cea52c7, 0x8000000000000003a84c3a9870a5aa11c2cd, 0x109090cea50c2, 0xffb766c5b842e1d1cc210, 0x272a123d7ed41f0c277, 0x86d8b50ceb2115b, 0x86d8f0ceb21210, 0xd8f0ceb21221,
0xd8f0cea5277, 0xfba8a13b12b3617d595b0c2b3, 0x11a1055304eb212b3, 0x8682aabceb212cd, 0x10d0550ceb210fc, 0x10d090ceb21210, 0x1090ceb2116e, 0x87090cea5221,
0x1090cea52b3, 0x23d4b3a14acd85d232b5, 0x4f1e8f1856b02b5, 0x20050cea52cd, 0x6c900459dd54d2d5, 0x20010cea52d7, 0x10cea52f2, 0x94029eafab21305,
0x54224c59e7595c12e, 0xd8b1c2ea72305, 0x54154c59e35595c30d, 0x5424e8131aafab2131c, 0x54224c17e7595c12e, 0x2eab6048d4df455d9520b, 0x5424153e7595c12e, 0x80000000000ba8449e3546b2130d,
0x17f550362bcb2d597431c, 0x1900537549ddeaeccb640152304, 0x2a63532eabbccb67f6741aaae1f9, 0x200000fd4c96d200031f, 0x2b6950da000321, 0x2a6353eabbccb67cecae6aaae12d, 0x200000000400002ae1f9, 0x7d3201565aa0b2e8,
0x850d31ebe002325, 0x150010a954eef55de555b2114d52156, 0x1535b12722ccfee51aadb12d, 0x17908a149de59bb99b4156, 0x3e950d2a000304, 0x295501aabaa042c20431c, 0x47d50216ba0431f, 0x1680ad55375515dc305542121031c,
0x869546a9baa942eeea956aaae84acaae194, 0x102d283baa8542faa5556aaad984acaae194, 0xa84482a7ceb211cf, 0xa8482a7ceb2112e, 0x1509051d46b21194, 0x11c005d54fc70c8aabe6feb90bcaabb1cf, 0x8000000000000000003800bba98d4fa19167cecae6aaae203, 0x100000100000000000001231a09741e282203,
0x400000000000001c849480001203, 0x4000004000000000000001ddd4fd57479167cecae4aaaae12d, 0x1509051ceb210be, 0xd8b1ceae212d, 0x11d46ae212e, 0x2e7b5664b2fea0b157, 0x5541efd7cee565eefee501cf, 0x21d1bb5664b2fea0b203,
0xa8489d1cea51cf, 0x114e66203, 0x37e00776664137b20b, 0x5491c13bfb33982220b, 0x2000034000000000000b0038ba2aacac81812bf, 0x42eacc847024210c30d, 0x4000000000000f090f140aacac8181310, 0x870ac807aab20031c,
0x12a812d559955f7d2cdacccb5f27215f22b, 0x11e55501555201acaa8581321, 0x4aaa09d55529546e0d65542ca55326, 0x4aa04b800ea806338, 0x2906e82aab2abefba7cbc9b3292f14c, 0x4148035433a3caaac8181340, 0x20a401aaa5771e55564ae283345, 0x45579b5940692f177,
0x102dc0867470e802345, 0x554aaa018601aea82aa181348, 0x2dd3b29403361f349, 0xa40f69d41d565652aa18134e, 0x40072ddced73a17292f161, 0x29006aaec9d8f6eb2d1c2a761349, 0x12e9613b92f2fb135a, 0x29006aaec9d8f6eb2d1ca76135b,
0x1000aaa772765caaccedea6543370, 0x2500055764ecbd5978b3ba11370, 0x940015529d961978bee66382, 0x940015529d9619b29ba6638f, 0x94001553d9619b29ba6638f, 0x4a000aa996cbd599db0ae63a2, 0x2095540153aa15d56547ee61813ab, 0x8009d5bd25654650ae63bf,
0x2abd242397e663d1, 0x2b21d51640d48060003d5, 0xabd6cc555950eabb4f26142, 0x557a48471266142, 0x250692f169, 0x5274d9fa4382, 0x19064af3a2, 0x754192aaa97523803c7,
0x2a356f4e550bc23d5, 0x546a9ce550bc23d5, 0x9552004a4003ca03d8, 0x3b3aa9001010003d9d563db, 0x800000800000280000036b4002b2ab6eea375c6f3ee15373bd316b, 0x1556bd81c8475952eccb33a, 0x5f2b5acb33a, 0x2f010c81fd2f3db,
0x5cad504d750a7ad3dd, 0x12cdc5bdc81fd2f0fb, 0x17535ab8d08617fd2f3dd, 0x410bbe72f23b7b5d49c4c8, 0x9a021903e0f0fb, 0x2aad5301b713e0cb3d1, 0x1003655646e6021916a0cb3ab, 0x2900ff5572b81d967436ea0cb3db,
0xeaa9875534a5013dd, 0x2021903e0cb3ab, 0x2021903e0f3d1, 0x1347dbf942fe0bc3db, 0x2a012607cba72aaa7b4ba14c8, 0x2a012307d43a72a4bc847e0f4d4, 0x3a1b4234ba573cf4d8, 0x10cbc87e0bc4d4,
0x10cb97e0bc4d8, 0x6c0e664fe, 0x2340e63552b, 0x295001485675470e802535, 0x150241d0ae810f4bb2b20053c, 0x16acbdbae86461e976565aadd40e6, 0x842351ecd743a28220e6, 0x2108d408c2ee2820e6,
0x10866c8c2ee2822a6, 0xe92a9555575508f45d557bb2a7, 0x2ea494c900450a, 0xa82033c0072a04535, 0x84fa6ac2ee2822a6, 0x11c26bd90395d7852a7, 0x815d394f8001550, 0x675baaaa2c3a28225c,
0xce92aaa2c3a28225c, 0x102ab214caa5494955aaa3146, 0xce932a2c3a282146, 0xce9323c3a282252, 0x647a871e8cfaee012a7, 0x102ba7a9b550a9aa48aa3317, 0x19d0321c3a2822a7, 0x19d023c3a282252,
0x102ba62baaa4d5264137b317, 0x12dd74c5b50ca93bbb32993db201, 0x175904aa104a43612317, 0x2a6baaa8de4b21395cc043a4, 0x4d75d28ed575557d692842aa32f5, 0x136f4a3b550f6315c73a4, 0xb4f333b25948cf2150a53a4, 0x5a7999d92a65f4f21528253a4,
0x675b763d642282390, 0xc93763d6422823a4, 0x36fbb1edf3a80559, 0xc93763f422823a4, 0x19d02a2dce2823a4, 0x81db92552aa0b559, 0xb56bf628255f, 0x556c609cf9aa485c6e0560,
0xb9492a8e5784aa62565, 0x2b5fb14b5560, 0x56bf628256a, 0x3af5254a73b573, 0x136b476282573, 0x337ae0a855c752455373d057f, 0x15b5b147757f, 0x6674dc2ab802b36a3585,
0x1993d7065655c9706ae76a3585, 0x15555b59bd55d16e2c8359d, 0x1f1dedd7b155435585, 0x2100552282559, 0x9492a8e5784aa62565, 0x80b597b14b559d, 0x15fb14755560, 0x1485550364201aaaaa806585,
0x11f6b6a3bd523b14737359d, 0x15fb147757f, 0x2bf628256a, 0x3a6f55b1c355d90e8ba956266, 0x556c650e4aa917520266, 0xf82b55228a0266, 0x56fde00597bb59d, 0xdf82b43a28c159d,
0x81a775357f28c2aa75d1637553b2b560, 0x1b37143d522825b2, 0x104efc7072a9142b5560, 0x9df82b55228225c, 0xdf82b55228225c, 0xb9c15aa91477560, 0xbaaa825d7a5c0559d, 0x7c15aa915c7317,
0x40ed69fd4f159d, 0x14806caaf82aaaaea97b6a377b25c2, 0xaf82b5522825c2, 0xf82b55228212c, 0x13e87cc723c3a2820e6, 0x1701b5522820e6, 0x74231eaaaac81aaa325c, 0x20ca854b2a1a552282266,
0x4aad0d4cb574087b3bb2b200317, 0x74990daa99682266, 0xb54f0021d50000280, 0x40016547abe1b43a2831127, 0xe9321b552282146, 0x1d021b552282127, 0x2d94aaa4170d201146, 0x80000000000003da76a7e3f08494b5a2b19f,
0x4fcad087b2a8525c, 0x1021b5522820e6, 0x101b5522820e6, 0x20055228219f, 0xd863552282266, 0x1753380126b280, 0xd8c3552282127, 0x664dcdc7e9555b5b8d2ffa2b266]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x19553799bf6aa9b5dc69777f575b2a6, 0x8c3552282127, 0x13735508caa303d977952eb266, 0x2d954aa9402d202a6, 0x521aa91744266, 0xa43552282266, 0x43552282127, 0x54172a28212c,
0x41552282266, 0x5522820e6, 0xb640da282127, 0x21d0ea8b70e96ceaa32a9, 0xb42da282127, 0x92e79da282290, 0x119dc15a2821fa, 0x462c943950022a7,
0x2a0834a5d4c943242042a9, 0x230a6f575355665a2822a9, 0x463077b1d5667422822f5, 0x4a508575355667422820d4, 0xe895502dc05aaaa80617b, 0x125c15a2820d4, 0x5c15a2820d4, 0x855503554201aaaaa8061fa,
0xa42da282214, 0x42da2820d4, 0x1708001d52b127, 0x84b5a282146, 0x106b5a282259, 0x47b5a282266, 0xb5a282146, 0x5a282201,
0x1d36c577bcbbb252, 0x3a6d8aee92e252, 0x125c61bd278, 0x10d083515c1ac290, 0x42a765b755555556b2a9, 0x85fa50032e8, 0x6ec697ea76ababaa1531eb2f5, 0x493975d9d5595955537b2f5,
0x74db15de0252, 0x2d48f6c73baaaba155d2eb180, 0x2000002000000601dff9d3b9555b75955534bb139, 0x403a0d7ceeab2bb139, 0x403a1fceeab2bb180, 0x10000000000030093eeb2fbd552dc278, 0x403a1fceeab2e180, 0x21398dc32964a96d278,
0x4021e57ceeab39c278, 0x4021f7ceeab39c278, 0x80000000000180492acbcea0ab1d0, 0x138f01d520f555902f5, 0x4a00b2992801317, 0x109587dff9dd955f75d5573ab1d5, 0x1480cb437b4368a0341, 0x2d0de5cada85dc4b139,
0x40948f01d6fcf4a02101fc, 0x10740696d285, 0x80743f9dd560139, 0x23ec6857555fcdd4aefaeebaaae0180, 0x400012ae1d0, 0xd8f1e8715d560180, 0x40647bcd665eb8a01d5, 0x8f1e8715d560180,
0x100e8715d560139, 0x54d593fd06df5646e7eb60180, 0x21d78d656437ea51fc, 0x1010eb7df746e7eaae0180, 0xabc721909eca15993b955391b204, 0xc86d61909de5993b955b4211, 0x2ae958554fcf77615993b955391b204, 0x100e8715de0139,
0xb8c192801180, 0xa9a51eff9ba52efaaaa3204, 0x11e8715de0204, 0x100cc591aea943d15de0211, 0x47919764f15de0211, 0x4759764f15de0278, 0x2f07d73b75a893771865c72528f, 0x1783ebebad6dc93d196c72a3211,
0xbc1c7aeb5b7297df766dc2aae0211, 0x159764f15de0211, 0x9764f15de0211, 0x10cac8635903278, 0x764f15de0211, 0x1318a24e5a6ace278, 0x149f432cb5de028f, 0x800000000006bdee1d6ee8a1d5ae291,
0x9f432cb5de0291, 0x8001801277fbeae1f75a42774fcae2ba, 0x20058a93cab4ab2aa77d555f42e2, 0x293e86515de028f, 0x1d353b542a082f74daeac2e2, 0x13e86515de028f, 0x1f08074abeb7bb291, 0x13e8715de028f,
0x4f4118e057dd5e291, 0x3a0d65aef2e2e2, 0x741acb5de02e2, 0x743cb5de02e2, 0xe8715de0139, 0x106353b6974b6bd71fc, 0xa87057aba2b204, 0xabbcaa9bf6bb215d1e204,
0x137bcfa5ecb5c1e204, 0x131e7011477211, 0x1301e8715c1e204, 0x541ab74036bd7252, 0x101e8715c7204, 0x2036ebad2836b597278, 0x2aa242bad3183675597278, 0x2a0f2380128f,
0x2aa24bad2836e15597278, 0x261fad1e75597291, 0xbf81a57872e2, 0x12e8715c1e290, 0x12e8715c7278, 0xe8715c7139, 0x543857da096ceaa3278, 0x4385fa9fea342f5,
0x4395c78b6b75306, 0x5c3941752fa76312, 0x10e18715c7278, 0x10674061e85306, 0x8001801277ee5570a97679595774fcae2ba, 0xaa83144cb5a5306, 0x2ee0c230ff5b2baaa51312, 0x218715c7278,
0xee9230515cb22ba, 0x151630515cb22ba, 0x55458fda096dc2aa51184, 0x15058715c7184, 0x1058715c7184, 0x55d418fda5d142b2204, 0x15068715cb2204, 0xbaa85f50515cb22ba,
0x2eaa6838d329953fb312, 0x17552ec332d3796dc2aa32352, 0xbaa8509bcb4bbb36e1551fb35e, 0xa8909828ae5ec37e, 0xc86c8715cb2352, 0x19028715cb2352, 0x1068715cb2204, 0x177038715c71d5,
0x2eaa608ddc2bfe08a9319db290, 0x4000000001eaa12b575676d228235e, 0x36339c519bcb6b52eb35e, 0x170d08715c7290, 0x5542599537d5529df676642aa0b157, 0x175516654df554b3efb3b6e1552eb157, 0x17068715c7157, 0x15126841432511d5,
0x1068715c7204, 0xe84a00d7bb290, 0x2000005a81a4f1bc370e2ba, 0x4d0a8715c72ba, 0x10a8715c72ba, 0x128715c72ba, 0x1571a4a8e282311, 0x1d0941a6183352,
0x22d8c2a0e9429f435e, 0x5dad570d4715c735e, 0x8715c7204, 0x336a1074b6755955278, 0x81d3bea8a628213e, 0x40efcbea8e282311, 0x81cfea8e282278, 0x1033ea8e282278,
0x20b3ad1e755955311, 0x1090ea8e282302, 0x104ea8e28213e, 0x171e6a0d801278, 0xe973a041212b2f5, 0xe9dcec862821c9, 0x1071e962821c9, 0x1713a162a801ed,
0x10823d0209d55278, 0x54d97756962a8028d, 0x1502e962822f5, 0x104e9628213e, 0x5c0c2a592e96d46aa31c9, 0xbc8ad5d162a802f5, 0x113a50e282302, 0x20a50e282302,
0x2090e28213e, 0x270e282302, 0x13f08e282311, 0x1f08e28212b, 0x1f0e28212b, 0x10e28212b, 0x206b2a0e854ee7555c6a341c9, 0x4f0964541fc,
0x1035950742a773aabbaa341c9, 0x9da83f30daa5211, 0x171a77e1854ee756c6aa3252, 0x5ca0d7460a5d6a3291, 0x1968e2821c9, 0x5c2241bcdbdcd52252, 0xbdbcea740cb8f66d721292, 0x56d7cabab631742aab2ee1f22f3,
0xb8a2cb8cb15cb2292, 0x4efa7a4dba28212c, 0xb84cb8cb15cb212c, 0x800000000001bdf8baa929ba4b6b5f52156, 0xb84cb8d15cb212c, 0xb74355b0c1a51156, 0xb84cb8d15c712c, 0x9d6b59916282156,
0x170990315cd1156, 0x170990315c712c, 0x542e6c3e52ceaa3156, 0x3e03206282157, 0x21f20628212c, 0x21a61a865546b0a9bd5aa5156, 0x32062a80156, 0x1750b0315c36157,
0x1931470315c7139, 0x32062820bf, 0x5320ec7e096d46aa6212c, 0x8a7869d482139, 0x21a1628212c, 0x40000000000000007b99600e96ceaa3139, 0x400000000004000007ca87080e96ceaa3156, 0x100000000034000007cb85080ebceb60157]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0x100000000001000001f22f54d2e96ceaa3139, 0xcbfa9216282156, 0xc95490b1477156, 0x2aa05754d67f324ea34157, 0x2bba085a48e75d7181, 0x6674d0b1477157, 0x5fde1ac27b2d82181, 0xc94d0b1477156,
0x1929a16282156, 0xa9a003eadb157, 0x100000000000000005a8ebb2184, 0x320216282156, 0x202162821c9, 0x6ce4f09ac2096dc2a51cf, 0x104b15c70be, 0x20962820be,
0x5c92e8532096d46ae212d, 0x2162820be, 0x214a842a765b75d55b60bf, 0x115c70bf, 0x20314d412c, 0xcb4030a477712d, 0x14806148512e, 0x40628212c,
0x20000000000000000000f0137553dacdaa955cb62bc83139, 0x1012282139, 0x2a03554a5557f95a955e0dd87148, 0x22820be, 0xeec8156e01148, 0x3ab32505ba492f156, 0xabbec9416e021181, 0x5b251ed71ea0194,
0xabbec9416e01181, 0xaeec9416e01156, 0xacaec81ee01181, 0x544842a8ddfb31c9, 0x2bbb207b80ecf1cf, 0x577640f7012f1cf, 0xaeece9dc4bc96f90c1ed, 0x36e00429511fc,
0xaeec81ee0211cf, 0xaeec81ee01181, 0xbeec80da0aa01cf, 0xbeec80da0a21cf, 0xeec9416e01156, 0x179528c636b5c9fb0eb1e8, 0x77640f70e3b1e8, 0x77640f706b1e8,
0xeec81ee01156, 0x24806a08c91181, 0x756560d70e2c1cf, 0xeac80770e2c1cf, 0x10813f28661e8, 0x5753b2112ff3e3d77d51204, 0x4ed652065970e6204, 0x4ed65207970e6148,
0x101770e6204, 0x9dac80770e6148, 0x75640f970e6148, 0x1770e61cf, 0xee80770e61fb, 0x42b3af1839d072120b, 0xa8a7637fb06d7daf4c218, 0xee82cb2e02122f,
0x5f41baa052a3230, 0xee81f2e0122f, 0x5d6400e9752a62230, 0x54fd5520577030db252, 0xee80771e2252, 0x9db80705321276, 0x1dd00ee011fb, 0x81d00931ab4ba0790995500e5,
0x40e804955b6afa0790995500e5, 0x24c899034bed00010e20e, 0x3a00d5b1dabefa40c84aaaaae0e5, 0xe807713211f6, 0xe8077125194, 0xac9c0171ae020e, 0xaac8d415ae01148, 0xac9c0171a320e,
0x12c805604212, 0xac8c0571a322f, 0xac80771a320e, 0x4000000000000750095b0e5beb2aa296be75122f, 0x100001a000000000000001d6fb2a3accc8edebbe75122f, 0xac941dae0122f, 0x1592806e01230, 0x433a06fb83252,
0x8575676757409fcda8d211181, 0x15900ee01148, 0x1d00ee01181, 0x210016551fb, 0x9fa82560420e, 0x19d75048081212, 0x15a8256e010c5, 0x158356e010c5,
0x5676304b84ceb20e, 0x54b3b332d5b5e4a6ceb212, 0x25f5a80150ceb276, 0xa967665415b5e4a6ceb212, 0x1000000000000000020ece82b6bb81ceb276, 0x1000dfd2a12b27d, 0xa67665415b5e4a6ceb212, 0x14c9dcca82b6b84ceb212,
0x5676143b84ceb212, 0x75cbe180856eb276, 0x567605b890ceb20e, 0x567605b84ceb20e, 0x2000000000000000000016d70e372212, 0xa67664748ede4990bfb28d, 0x2b3b08e15cfb3fb291, 0xacec23857092b28d,
0xacec20b7092b20e, 0xe85218b706b214, 0x19280073bd28d, 0x1598057092b20e, 0x742750d5b0da5291, 0x159805709520e, 0x3e13a86a852ab3e6212, 0x15980570e6212,
0x1f19ac195dbfc8dd5521291, 0x2b300ae021291, 0x2b300ae0120e, 0x56d009cbadee212d, 0x200000000000000012f2b332010ecaa8650193, 0x376d90d716da0b212, 0x20000000000000001f2b33201b74a8650193, 0x64d7a100dbdf825214,
0x23999008656565a0b291, 0xaf420139712e2193, 0xada0139712e212d, 0xaec601577125193, 0x6cb320706da0b1d0, 0x40047b655591e3265a0b212, 0xada01b712e212d, 0x801600fb2aac83d0cbf5a0b193,
0xada0b712e212d, 0x15807712e2193, 0x2f20000bd1d0, 0x4037d5f655540fdfd326f1db19a, 0x15840770ce2b19a, 0x463bf1e3b748215212, 0x1580770ce519a, 0x158077125193,
0x46905ba5e619a, 0x46f2a968f48c71f6, 0x152cb4b2aa2dc967614d212, 0x1580771471f6, 0x2b00ee010c5, 0xb416e30019a, 0x150a0b7286620e, 0x21c2e021212,
0x202ee021214, 0x425096cff1e5228, 0x16b416e02104c, 0x254a8259f5d1dba74a551214, 0x16b74be1f5b7485214, 0x2d683e1f5b7485214, 0x1294555280aae221e, 0x2d682ff5b748512e,
0x2d682fff748512e, 0x5ad05ffee0112e, 0xfbc03b2986214, 0x336b233437d72cd6321e, 0xb5a0bdae0112d, 0x16b4116e0112e, 0x16b416e0104c, 0xb9a12b58a520e,
0xba94a12b587211, 0x15020b7286621e, 0x5a1bee01228, 0x125a1d3ae01239, 0x75fcb2a951b8c3508125a, 0x5a1fae01239, 0xb416e0119a, 0x100ee01126,
0x920d7287211, 0x8e0d7125194, 0x23900fae647228, 0x42e01ba4d25a, 0x27500fac3a2ad271, 0xd8bd5dabcb95ecec1278, 0x20d7287211, 0x1485c034266278,
0x407564b2704592c86291, 0x4aa00095595552ca8c1165bbb2160ca, 0x150058fb6802cca12c0d8, 0x3a0d76830ca, 0x2550951aaf7272aeaaa0e5b29000d8, 0x9ee0d76b80291, 0x1db1c8a6a9fc95c60f275, 0x20d76b80275,
0x7ecae050c964266291, 0xa8be1637094ec1292, 0x4192b360168a92295, 0x320d7683181, 0x95406520ca541b9154154a86291, 0x2003556554799055429b, 0x1072057683272, 0x1060d7683272,
0x20d76830ca, 0x10a417e6161f6, 0x3e3d7865a1d4d272, 0x1000000600a0c94000c15552275, 0x20000003002ed54d577294965332b75541d4, 0x9d60151aa2cb275, 0x20d702b41d4, 0x494852092756286291,
0x8f4eb40004cba01e0, 0x10000001c02b33a1d07041665d5612a, 0x10a84d021508000715f, 0x20000003002fd4d577294965ab2577560c4, 0x400c00412a40c6, 0x101aa2a855767e65322ca6641560e8, 0x10000000000001a41e5a864be059241f0e0, 0x41ae0410c4,
0x2000dfabace6526ca55641f112a, 0x17ab66523bca55674a00e8, 0x1d1ab66c92bca5565d45112a, 0x2f56c823bca55674a00e8, 0x490ae010e8, 0x41ae0112a, 0x10bc35408114d, 0x200f2e01151]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0x101c972e0115f, 0x641b970f21e0, 0xc8372e011e0, 0xc972e0115f, 0xc936e011e0, 0x23e4dd94811e3, 0x8000000000b020ba4871eb, 0x1906e01220,
0x878b77060f3, 0x8b77060f5, 0xf94a92ad1ae, 0x80ebdae011cf, 0x75ed73e8019d, 0x1000000000001e5501baeea61ca861d4af856ab21e, 0x75ed73860c7, 0x2e1e7dfa12672ac810f3,
0x20029d28bd59b49754ae219d, 0x200255516547dd52d95654ae221e, 0x2063dd6ba756221e, 0x1d37a8742377d9752a3223, 0x2e00000000000000003a8ed1e5229, 0xacab9d57575547dd55a825212, 0xebdae01204, 0x1d16e01212,
0x116e010f5, 0x212e0121e, 0x55e5f55220, 0x2e01051, 0x9abb0a5151, 0x1016b1e521e, 0x9ab1e5223, 0x176ca54238fd5510c,
0x5a2a54238fd1e10c, 0xb408438fd1e10c, 0x5a053238fd1e229, 0x10a4971e5233, 0x2d695278fd1e24d, 0x5a05278fd1e229, 0x2d59c69c8fd1e258, 0xfbcdbecadad340e259,
0x1000c00add5d0d555740dc0e196, 0x4003002ddceae86aa56ae6c0e12d, 0xff874bf23d87637e12e, 0x5a0469c8fd1e258, 0x2e7184e3ab9a37e155, 0x2d6946d8fd1e04c, 0x5a046d8fd1e04c, 0x5ab3838fd1e12e,
0x7de43b3be6e9a37e12d, 0x9640839a3d1e10c, 0x200000000000a851e1d1e512d, 0xb40838fd1e04c, 0x56f1e1d1e510c, 0x5a701537825155, 0xac18bd7825196, 0x86838fd1e229,
0x560c6d8f7e239, 0x552b3809a8f7e24d, 0x5419c6ab8f7e24d, 0x1526402e187258, 0x100ba3cc9f20a10259, 0x154ef9c130eaa8f7e12e, 0x5419c11dd8f7e12e, 0xa81f416a321d,
0x5419c6d8f7e12e, 0x2dd3d76813551f6020b, 0x4b3a9d04aa481ac218, 0x25e9c12cd8f7e178, 0x1568e70382a70a54b05e510a, 0x15916ffe0372953babbcda96084136, 0x105f85bad7e4e5de466282fb2e111, 0x20485bad7e4e5de466282fb2e10a,
0xc9c303cb405242ce111, 0x1912079548ea15557926aace111, 0x40f2954e150aa80754136, 0xb9c0549d25001112, 0x439c12cd8f7e10a, 0x439c2cd8f7e10a, 0x21e7c6d8f7e111, 0x423b8544d8f7e112,
0x1ff2a9baa40f9d7741136, 0x43b846d8f7e0e5, 0x205d0b2cac85cecba612c27aae102, 0x439c6d8f7e0e5, 0x20028a952941d857ac102, 0x458c6d8f7e102, 0xd9ea10706c70bf, 0x10e4024aa8310a,
0x4702dbd5a5111, 0x3e3c6d8f7e112, 0x41ac6d8f7e118, 0x4346d8f7e0e5, 0x102405542efe31fdd676ad55d1ee04c, 0x2000003da0bb0710b, 0x96308386d7e04c, 0x8d08386d7e04c,
0x8b1838f7e102, 0x86838f7e04c, 0x96600f6ab0e5, 0x11a101705e5102, 0x56f1ed1e5112, 0x8dea0a71e2b118, 0x10d0705e5102, 0xad8ea5071e512b,
0x192c0016ab12e, 0x10aa5071e2b136, 0x1502a5071e512b, 0x130e5071e5136, 0xa851e1d1e510c, 0x11250171e512d, 0x8929cd51e513b, 0xa4f78253151,
0x55a550130dce2b162, 0x1125071e510c, 0x155013215641c80612b, 0x540694aabab229ec8a00c13b, 0x1504aaab3a0f2a42c151, 0x869cf31e5111, 0x10d0531e5111, 0x1f4c8ec73d565aa3151,
0x10bd7c059055d0162, 0x2ab7af80b202164, 0xbcf2b2ee0f948154178, 0x14a81071e5151, 0x16815031e5162, 0x1681071e517a, 0x10d071e5193, 0x5a70171e0d194,
0x10fce85d71e5196, 0x129774a5539787197, 0x23e85d71e0d198, 0x138f99771e519c, 0x1f0171e51a1, 0x42524b8f7e1c6, 0x4242b619a8f7e13e, 0x41185d351e513e,
0x4185d531e5196, 0x27d51dc2aa4a851c7, 0x7421e853a778b00f5, 0x1bbb770c0778b01ca, 0x4185d71e50f5, 0x3a10142a09013e, 0x5a70171e504c, 0x830171e504c,
0x83071e504c, 0x170603b1e50f5, 0x11203b782513e, 0x11203b1e50f5, 0xb9db54003bd155, 0x100bb1e50f5, 0x40000000e7531e5194, 0xaa802de30196,
0x2aab792a487198, 0x803cb283bcde51c7, 0x47e50a4ab955871ca, 0x10e5071e2b10b, 0x25071e2b10b, 0x4b51ed04aac118, 0x25071e510b, 0x109070db21118,
0x109071f21118, 0x109071e5194, 0x1071ee2197, 0x42f257b0e19579230198, 0x5ebb0e9578321118, 0x1071e5118, 0x75672c366063197, 0x804dbeb54755959035bdfd198,
0x4027ce5715555565a021419c, 0x75672c36604197, 0x10dc01261a1, 0x272c366041c6, 0x4277396b35871c7, 0x195535e956c1987caf1ca, 0x15573aa4b59ad7a41ca, 0x94ea0f58661cb,
0x2e754963395b411ed, 0x2a024201aaaaa85811f9, 0x277396b35871c7, 0x2b657494e3935871ca, 0xb87eeb1f209, 0xadfbba75cb935c8320b, 0x14803552ee95f0866085220e, 0xa401ab7eee91a47260852213,
0x5200d5bf774963935871ca, 0x2d396b35871c7, 0x108166041ca, 0x2ae974ad87358d111d, 0x5200d555ba7cb2b35c8320b, 0x439396b358720b, 0xbface809cadcee620e, 0xaacecace809b9adda620e,
0x131842d725ff93215, 0x4b396b358720e, 0x20017f92b9ceb3259594c4162, 0x4df3965735b41218, 0x1f3965735c941218, 0x13965735c941218, 0x1f59bb696b35c8c221b, 0x2eaaa5696b35c8c221c,
0x13b9592aa56159ae7d20223, 0x26eb25549633735c8c2223, 0x13965735c83162, 0x400e72b8d7e5665a0214218, 0x6cdb2800ffd223, 0xa9eec0131a602d, 0x81396b35c830c5, 0x1396b35c83162,
0x12954abed7d9358e1b21b, 0x173fdce80c9addaa33229, 0x1396b3587162, 0x200000000000001c3c57afb56602141c7, 0x17b59f0d372b3f183321b, 0x800000000000007097b59f0c3959f8fc5321b, 0x56e4ae72d66084102, 0x1254017261c7,
0xa804b5aa3aaaaa8a90002b, 0x45001164ae2874b290021b, 0x2afeaa772a67395a900151, 0x56e4ae72d66040c5, 0x3f25739d66566040cd, 0x3f25739f6566040cd, 0x7e4ae70e566040cd, 0x7e4ae72d66040c5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0x8a7d00ba1102, 0x3b2b3b2a90e4726900111, 0x654dcaa90e4726900111, 0x202a50124aa49741e084151, 0x101528092924ba0f2e84151, 0x5cae72d66040c5, 0x4ae72d66040c5, 0xea940ee1050cd,
0x5672d66040c5, 0x5200d55750ba5be393f184103, 0xa401aaaea17496393f184103, 0x2e672d66084103, 0x3b2ae768d2fb2604111, 0x2672d66084103, 0x3ee7549d66476908002b, 0x26e12d660402b,
0x2672d660402b, 0x272d6604103, 0x2a7d00ba1111, 0x2002f64b901d6151, 0x8aea315da90015f, 0x6dfceea32da04197, 0x293aea5439d656161cb, 0x57ceea32da1831cb,
0x7ceea32da183197, 0xca461a4e851cb, 0x8000000000000ea0137726ab6aaa6e10274bd800d8, 0x4a0682aaa6eabef2a59f909555f73aa0c20b, 0x9542415b982a3565542cc4c20e, 0x2fea377096d7850d8, 0x5fcee72da1830d8, 0x7cee72da1830d8,
0x57da72da183197, 0x87da72da18320b, 0x7da72da1830d8, 0x29002caa5dd2308a0852181, 0x4dfda72da04181, 0x5fda72da04181, 0x6fdae115da04197, 0x6fda715da0415f,
0x6fda729da04197, 0x6fda72da0415f, 0x54c03ff7197, 0x87da71a5a0420b, 0x12a80166ce10af503ba020e, 0x520059042115d2a084420e, 0x95400aaaaf7b2918415074612c, 0x7da71a5a0412c,
0x1db56ac0869bddeb20b, 0x4012ab26aa7358197503a13b20b, 0x7da72da0412c, 0x8ae729da0c0b181, 0xae8ae729da0c30e0, 0xe8ae729da0c30e0, 0x8ae729da0c30e0, 0x96729da0c30e0,
0x96729da040e0, 0x56533672da044181, 0x8325406168a921fd, 0xbe8d272da0440d4, 0x5ba01befcc4104, 0x5f5be72da0441fd, 0x12a83ee74af6b2ae145d550b55148, 0xbe9672da0440d4,
0x4b0a9407924aa1410e, 0xea4672da0440eb, 0x9540293165d1f5543b204122, 0x12a80520ceaacbbe8eb2aa1d901f34148, 0x12a83755b3aab2ee0d655421501f34177, 0xe9672da0414148, 0x16861552e8fa2c933aa40ea, 0x4500ca84bf6a000514c,
0x213d764a01aa9fe6181, 0x4500ca84a9550403c2414c, 0xc80ef2b2aa99d55f1946b2ba552e4c2414c, 0x4a7e9672da0440d1, 0x81e9672da0440d1, 0x92085c3253e60ea, 0x4a051801bb290014c, 0xe9672da0440d1,
0x1041e4e850d4, 0x5be72e4a0440ea, 0x16f9cb6bd7c4121, 0x2df396d78c4121, 0x259f3873636a84122, 0x4b3e72da0844122, 0x4b3e72da0440ea, 0x5be72da0440ea,
0x2f2ab26e14fc9aa044121, 0x215599d51e495524aa140eb, 0x801494573872d694410e, 0x8008b33a58741a14122, 0x95402937909a81afcc10f8643413e, 0x4200aa484d4000613e, 0x457396d021b70eb, 0x8ae72da04240eb,
0x4aa0ff2c817d549553c6410e, 0x169672da042410e, 0x42eacc847900424148, 0x1b0026427c81080614b, 0x6492a84ca6642f210c8058114c, 0x9672da0424022, 0x4179672da0440c0, 0x520fb4816ab3a073ee30eb,
0x1001c37860f6d14b, 0x479672da0440c0, 0xe855955000310e, 0x9672da044022, 0x12a8006e8529791260c0, 0xa407bd44afaa52a0c30d1, 0x10079672da040ea, 0x469672da040ee,
0x9672da040d1, 0x520020e71865a0cc20da, 0x25500007ca53260e0, 0x3669479d54f260ea, 0x2002b750ecbd1d9cdd74c710ca, 0x1081096576d10eb, 0x520020e71865a1420ca, 0x520020e71865a9000da,
0x200b750c67555591d9f2b40ea, 0x1000738c32775b410ea, 0x520020e71865a040ca, 0x520020e71a5a040ca, 0x563eff0da, 0x9cb6ada7730e8, 0x9cb6acee760ee, 0x9cb6ada760e8,
0x520020e72da1c10e8, 0x9540378006900121, 0x213a84edbde614b, 0x520020e72da040ca, 0x100105554a2f5a040e8, 0x20020e72da040ca, 0x2d3b4b456805121, 0xa8aaa0b51a6121,
0x12da72da0402b, 0x654a00a553b92a57cf754a8b1126, 0x20e72da0402b, 0xaa56715da040ca, 0xa84e9c633c64126, 0x5d4cb6e994150ba4133, 0xd99d672da142133, 0x6ee526fba49cf9d6d134,
0x9fcb23570f6414c, 0x80502cffb323b0f64146, 0x4ceb396d3cdc1022, 0x6cceb396d3c5022, 0xbe9ee303e660ca, 0x56e54a63d53754ed9d32e16126, 0x20fb14efddb1133, 0xe9d672da04022,
0x7c9502ba87a4af126, 0x3be15f75284c2cb4b26133, 0x10d672c7604022, 0x5672c3a040ee, 0x3627f4cab750f64133, 0x5672da1c1133, 0x2b396d7850c9, 0x5672da04022,
0x1396d3dc202b, 0x272da1c10c4, 0x272da040c5, 0x41961d3c910c9, 0x4196d3c910ea, 0x23930c2d72579f70ee, 0x6c2e963933dc20ee, 0x42e963933dc20ee,
0x80963933dc2116, 0x108c160411d, 0x80963b3dc2116, 0x100000000000000000001ae9708f1d9ef2612a, 0x6dae2963b3dc2133, 0x47714b1dacc6fa4134, 0xbcdca40016d146, 0x3ae2963b3dc2133,
0x8e4a0b0a5d14b, 0x114b1d9efa4134, 0x22963b3dc2126, 0x20000003faabef20d65a040e8, 0x963b3dc20e8, 0x96d3dc202b, 0x20000006961d3c50c9, 0x4b48c6ae04116,
0x2a7929273ca3121, 0x9cd61bed9d3e54121, 0x656148c6ea704112a, 0x5a596953a434133, 0x2596953a434121, 0x8296fb61c10c4, 0x2596e73a43412a, 0x5de03e8bbe6134,
0x5a596d3a43414b, 0x2596d3a434121, 0x20a5af9c9ed9313d, 0x56596a193c7213d, 0x56596a93c720e6, 0x1000001944ac23553f0453121, 0x2596a93c720e6, 0xb92101b99d3e7302f,
0x4a514b7d933a45302f, 0x2596d3c7202f, 0x5a596953c505b, 0x5a596d3c505b, 0x8b2c76040e6, 0x86596d3c5103, 0x2596d3c5103, 0x640856d5945104,
0x5e04b5fb3c5121, 0x43cb7db3c505b, 0x3e0fe4a3930f4502f, 0xc83963b3c502f, 0x87963b3c502f, 0x8796d3c502f, 0x961d3c505b, 0x4096d3c5022,
0x96d3c5022, 0x6c92da0402b, 0x14832da0402f, 0x10f832da040c4, 0x17832da040c4, 0x10832da040c9, 0x832da0402b, 0x1d012e4a0402f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x1d012da0402f, 0x21012da0404c, 0x1012da0402f, 0xe9e0b342604c, 0x16872e4a040c4, 0x10c8fa4d0c9, 0xd84963b7850d1, 0x1b092c76040c4,
0x1092c3a04042, 0x109395a0404f, 0x1092da04042, 0x64a2a8dc1214d04f, 0x7f76c03e6605b, 0x148c76040c4, 0x800831cecc86aaaab206ae7d0c7, 0x12c76040c4,
0x12da04022, 0x20e04022, 0x43074d02b, 0x11a1d022, 0x11e502b, 0x204022, 0x85906533ed02b, 0x8d06533ed02b,
0x1694eff727d6a84267302d, 0x13809d9d73ed02f, 0x415fecb6a84267303e, 0x4b7fb7eaa542133ed02d, 0xbfdbf552a09fced042, 0x27fe82815704c, 0x202001d54d21d04e, 0x1000379ed21d04e,
0x20ed9d3bac9568420f051, 0x10500e75abb1eaa547e66051, 0x2003f38f552a09fced042, 0x42d207523d54a8261d04c, 0x40303a91eadfa8261d04c, 0x8a3dff5b39fced042, 0x13d64aa7c614d04c, 0x5c94bc90421057,
0x1000000000001c350e14f8205a, 0x64c3aab0be, 0x65e0b81ab4214cf0bf, 0x1147bfeb6733ed0c4, 0x20000000000000000000001be90eaa7c614d05a, 0x87728333ed0c5, 0x1065408eae93ed0c7, 0x74b70d4133ed0c7,
0x74b71c133ed0c7, 0x1000000002000535260d1, 0x806a9e81bd02660d8, 0x2d0004824b943759502660da, 0x74b70733ed0da, 0x20006f0521d0e6, 0x106b383adf7d73ed0e8, 0x193a75ab6e133ed0ea,
0x20ed032e4eaa542133ed02d, 0x10df2743ab6733ed02d, 0x877704133ed02d, 0x20ae1f5fa733ed03e, 0x2d0322d5263d533ed02f, 0x2d29fd3e054cf051, 0x168197275bea333ed051, 0x8197275a7a733ed02f,
0x2f31dfc1567cad051, 0x1f2743a7a733ed02f, 0x83bcf973776467cad057, 0x19280034cf0bf, 0x87770133ed02d, 0x83b40cbb81e67302f, 0x41da065c12e733ed02f, 0x41c365c14ae733ed02f,
0x8770733ed02f, 0x1000000adc10834d292051, 0x6561bcb825ce66057, 0x100000b52c800cce660c5, 0x10c379014e61d051, 0x82b8d0733ed057, 0x10bb54b5757de619c0c7, 0x858d0733ed057,
0x5e562562ded0e8, 0x86599753a9fd4a49edfc0ea, 0xd9810733ed0da, 0x20000000000000020c02840eab0ea, 0x47fda855d97d3eeeab0ea, 0x1901336050ee, 0xfd830733ed0ea, 0xd830733ed02d,
0x3e789f33ed0f5, 0x7cf0733ed103, 0x8d0733ed02b, 0x6cc58c30c946af4d02d, 0xbf8fe0f40102f, 0x2b625f47d52ce61d0d8, 0x41df43a4933ed104, 0x2a685d62995cb3ed10b,
0x41df4724933ed02f, 0x41df43c933ed02f, 0x1000000000000000355d630bac5371ce66104, 0x36b185d67f3a94e61d04c, 0xa81be835394e61d0d8, 0x83be835394e61d04c, 0x83be80733ed02f, 0x82be83334e61d04c,
0x1000000000000000551be07810c4, 0x5ec0a44e9b9a660d8, 0x17496f664ffc94e61d0d8, 0xbe80733ed03e, 0xe80733ed0c4, 0xa5a5acc3aab0e8, 0x107edba51dc27104, 0x400000000000000000000047f8ed042133ed05a,
0x80000000000007fa84c07914cfa110b, 0x179008333ed05a, 0x17900333ed05a, 0x1900333ed0ea, 0x82681a733ed104, 0x86b0823e814cf10c, 0x6c904c8b3a14d112, 0x861b083e8133ed115,
0x64bb081a733ed116, 0x40000000000000000000003587c1f7e6118, 0x83b081a733ed115, 0x83049a7213ed11d, 0x64b581a3533ed116, 0x83581a3533ed116, 0x364e9fe191c3aab11e, 0x10660164ed121,
0x6c9581a733ed05a, 0x83581a733ed115, 0xc8281a733ed116, 0x100000000001fb25bf970475e8211d, 0x43587c48f7a67310c, 0x4000000000079da7fe5c17caf4fa111d, 0x800000000000daa84b32f6166d52735eb11e, 0x8681aa333ed10c,
0x105e4ed11d, 0xa4b97020e611e, 0x20000000000000004c87cb034e7126, 0xa8681a733ed12a, 0x8681a733ed104, 0x10000000002c00000354b21f891c2e6610b, 0x5258152733ed042, 0x6522bf8149c6a61d10b,
0x52581a733ed10b, 0x54dc95f813c2e61d10c, 0x8181a733ed10c, 0x81a733ed116, 0x100333ed11e, 0x10053ed12a, 0x202353ed12c, 0xaaa9412414d12d,
0x5554ce3daa1d131, 0x11f6353ed133, 0x228363539dd136, 0x2000000000000006e839404cad137, 0x200000000000000172e394033ed139, 0x542f2a75928602e313a, 0x1f161836353ed13a, 0x8ea353ed13b,
0x800000000000000bf0ad64a2bec6a1d13d, 0x212a353ed146, 0x6c00053332ef553a8d75d43795cf149, 0x654a4aaac3748614b, 0x360002999977aa9d46baeab9f5cf149, 0x1529522552314c, 0x2a353ed0d9, 0x20b6353ed0f2,
0x54167a4254aaafaa82d979b5f93149, 0x10d65547e8b250420150, 0x64061e353ed13e, 0x4161e353ed149, 0x21e353ed151, 0x4c7e94c15c6a6156, 0x12ca2a4015f, 0x546ac94114d2a1d161,
0xfaa829518036ab162, 0x8000000000000007d4064a0a5753ed163, 0x800b2353ed156, 0x96400a6d792d161, 0x32353ed161, 0x153340aa40163, 0xbfc810e6cf575dd54d164, 0x944836255c6a1d16f,
0x2353ed137, 0x135f5587f2b323b4a66139, 0xcf890c055ca67313a, 0xbdac893aaafa9eaf3ba1173, 0xe9adcaa8c4aaac8181174, 0x372a24fa02af3a61d173, 0x25000000000001d2aa00a17024126174, 0x5416ab176,
0x94592d177, 0xb40456d177, 0x20a820b177, 0x115aa0b178, 0x2528e086178, 0x24a4a51179, 0x128009a51179, 0x2695251179,
0x7412eb179, 0x20800820b179, 0x15041a283179, 0xb400456d179, 0xb5406a83179, 0xc940d285179, 0x14b434285179, 0x2020023179,
0x97402e83179, 0x1501a02a317a, 0x29024052317a, 0x10ba96d17a, 0x2924052317a, 0x14b7428517a, 0xa8d51a0517c, 0x12c8ad0717c,
0x12809a5117c, 0x253404a317c, 0xc80899717c, 0x151a02a317c, 0xc899010717c, 0x14929240717c, 0xac85d07181, 0x12c80ad07183]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x129a53405183, 0x252824901183, 0x29294d01183, 0x292814d01185, 0xac805d07185, 0xe85597185, 0x26aca2185, 0x252a4901185,
0x2503404a3185, 0x168a597185, 0x1d000104802185, 0x10416283185, 0x1147d07185, 0x158e49469812185, 0x12bc02e83193, 0x75c0fd505194,
0x940194, 0x4716e5194, 0x190b92d194, 0x251d25119a, 0x92ad052319a, 0x775a2aa5e582119a, 0xef800a8319a, 0x1080116e196d19a,
0x12974342c019a, 0xb4694ad68119c, 0x159ad0719c, 0x320328519c, 0xdb40d2a8319c, 0x5ed52eb19c, 0x1b0c05a8319c, 0x2d16e219c,
0x5c07593baa6219f, 0x6c604be8b52eb19f, 0x14c9467851b5, 0x100000000001ae1603b821b5, 0x800000000000000000035ad92d1b5, 0xa9c655904071b5, 0xbe81e2831b7, 0x56cdcdd0fd2051b7,
0x100000f570e534e1811b7, 0xe803e831b7, 0x25055401655d66576daeab2bb32d021c6, 0x13405a831c8, 0x292aca021c8, 0x1013fc042f1c8, 0x150aa1d7a5e765d2f1c8, 0x1550059a511c8,
0x56e0d4e831c8, 0x81038472d592d1c8, 0x4ea51c8, 0x557a4841e661ca, 0x546a9ce90bc21ca, 0x21903e0bc1ca, 0x276a8b01579f3ed1ca, 0x4e08b01579f3ed173,
0x400000000000000056003a11ca, 0x9c1602ae73ed13a, 0x17136e13ed173, 0x100000000000000d3897bea890aeeed174, 0x2a0c95554ba3c6661cf, 0x1397ef7d5905d4ae6731cf, 0xac0aea41ba11d4, 0xaa40056a564a0f045d61a6,
0x10501fbab2b2a16feae8dcf765dd511a6, 0x9c314282ae73ed1a6, 0x9c30482ae73ed1a6, 0x9c3012ae73ed1a6, 0x9c0eeeb2414d1cf, 0x9c016ae73ed13a, 0x250cda1d174, 0x5233fda95e1d1a6,
0x9d6008ae73ed156, 0x9c058ae73ed156, 0x9c01ee73ed13a, 0x802d26e73ed156, 0x9572280533eab174, 0x100066e73ed156, 0x10200ae73ed174, 0xe8094ba61d1a6,
0x150c3412811d4, 0x1000ae73ed13a, 0x462c4bafdcba1174, 0x5f5ae73ed174, 0x9404956bc5617c, 0x75ae73ed174, 0x10000000000000017727e9c2acdcc661d1de, 0x2000000000000002ec32e9c2acdcc661d1df,
0x566e73ed156, 0x98e5524a051de, 0x5ae73ed156, 0x8d43e92a14ba1174, 0x434bb52ab4a6731df, 0x400000000001ca2439b4ab4a67317c, 0x2e73ed13a, 0x462e55f694cddeeed17c,
0x800000000012000397a3950d43a3599df1baaddfdacd135, 0x8c1c053273ed135, 0x6575427ea0de84d7955f3acd149, 0x44823ad3273ed149, 0xed9c016e673170, 0x4123ad3273ed149, 0x129827d9bdb06dd53a117c, 0x824053273ed149,
0x4375e19dd4a673174, 0x104808273ed174, 0x4000000000000000fd04104a61d17c, 0x98300dd6ed1df, 0x10000000000000015297abc05d26731e0, 0x404a7673ed0fb, 0x404f6e13ed139, 0x490f67b3eded1e0,
0x92027b3eded1e0, 0xa491f2b22a811e5, 0x12404f673ed1e0, 0x404f673ed139, 0x4000000000000001d5f567ebb4f76af17c, 0x4000000000000004fda5ef59769ee675117c, 0x43d8273ed17c, 0x9d400540cad1e0,
0x808273ed139, 0x8273ed174, 0x80673ed12c, 0xe82354a61d17c, 0x178ddaaaa25eea5d4d1e5, 0x1d3aaa891ba11ed, 0x1ff4ca8746b3fad3752fdaaad1f5, 0xee9f9c9c213995908e77ee6731fd,
0xb6ca4af1fe, 0xa74275a7673acd1e5, 0x14e815a7673acd1e5, 0x14e815a7673ed1e5, 0xaf8dc022414d1f5, 0x29d0027673ed1e5, 0x542849a7724af1fd, 0x450027673ed1e5,
0x4ef21950b7595f733fc1fd, 0x27790ca8f699d59d33fc201, 0x13f818bf2173e9c201, 0x27f003a73ed1fd, 0x45003a73ed1e5, 0xab5df432b1925d549dd1fd, 0xe801599f3ed1fd, 0x1d002b273ed1fd,
0x21484db87aafe0bc201, 0x118e1d267d6aafe66203, 0x40000000000000002a7c3a49c72aafe619c201, 0x10a0000f6dda8292155973ed204, 0x4000000000000000611fdba976f66dc235d37d3f9320b, 0x40a82b8eb273ed204, 0x4282b8eb273ed204, 0x42829ab273ed203,
0x987efc2aa169d6aa54fc204, 0x829ab273ed201, 0x1f1beaaaa8e0d52673203, 0x174dbaa84ea192e554a673204, 0x10a5e43b6a19b06554a673204, 0x4c979494f1ac8320b, 0x853e1d7cdf8d5554a67320b, 0x150183501d55542ec2420e,
0x8000000000000000000d0743632cd211, 0x1002b273ed1fd, 0x170eaa025541201, 0x118f33b6a7729cdd4a61d203, 0x8f47e3d41ba9220b, 0x14920ed6212, 0xaaaaac81811f9, 0x2a63d6af213,
0x472a93230fa81215, 0x118e1d7553c8aa6eb3a61d218, 0x2265ea703a73ed215, 0x2265ea0fae13ed218, 0x66e57ba34999d6ed21b, 0x200000000000000f9b90d43b6abbe4cac9baeeed21b, 0x2265ea0fa73ed215, 0x5de0e7673ed133,
0x43d5fad3bf93ed0f2, 0x10aaa85265210fb, 0x76d667f5a773a6a4156, 0x8ea0fa73ed0f2, 0xac3b2568aa6e94cad133, 0x1498e5529205133, 0x8e17a73ed0f2, 0x2b0d575542a7a6ca93156,
0xac353f55509fb676633f2d1df, 0x46a9a0ba73ed215, 0x149479486218, 0x9a0ba73ed156, 0x23540d5d3fced1df, 0x404275ba73ed215, 0x808493a73ed1df, 0x8493a73ed1df,
0x277f4855574cee1ca67320d, 0x1003a73ed0f2, 0x2529c6aaba6032eeed1df, 0xafca64aaebb8eba54cf20d, 0x25004ae83b2f994cd943660e0, 0x5601697a73ed0e0, 0x3a61c2aaa1ab2bee661df, 0x40b697a73ed0e0,
0x93ba3e97bba120d, 0x80397a73ed0e0, 0x13ac7d5005156, 0x16875d53e94f2a51bcad20d, 0x1d9f031a73ed215, 0x2047d500521b, 0x20000025cc23031eafe0bc21c, 0x97a73ed0e0,
0x4b20126526620d, 0xca9bcb742aaabf19e554261d1df, 0xe9bcb742aaabf19e554261d1df, 0x9d54f07f26215, 0x1f3798d556456954e1d21c, 0x400ba73ed1df, 0x1d07541a4cad1e5, 0x3a0c08cf25bcf20d,
0x9a47baaa7f19e54a617321e, 0x1f1bada7545699d4293223, 0x3a73ed21e, 0x1000000000000000d5fb7e9a14a673223, 0x32600794cf228, 0x10000000000000000fdbd55549196d4a6173229, 0x27d1e9a054a61d21c, 0x1d0b0a73ed21c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkPacket oracle packet58 state58.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state59 : {s : Snap // s = advance oracle packet58 state58.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet59 : List Nat := [
0x3a90b0a73ed229, 0x290b0a73ed215, 0x10b0a73ed229, 0x1db01e73ed22b, 0x1b01e73ed22b, 0x40000000000000000076e13ed173, 0x1592c50022f, 0x101ee13ed230,
0xcdeeaa9e5fbab3a617316b, 0x820e80752673232, 0x101e73ed16b, 0x2a5d8a3879f3ed20e, 0x22d85879f3ed20e, 0x15013ab3ed211, 0x4f0b0e73ed0e0, 0x2ae0c3a733bfa9d55d5d4d20e,
0x2000000000000002ab8057142e13ed161, 0x322554c173e61fd, 0xa9f9a6d43a6d73b0754a6730f2, 0x9e004273ed0f2, 0x433b0d04b3eb1161, 0x8f200273ed1fd, 0x9e00273ed161, 0x200273ed173,
0x801a73ed0c0, 0xd996e6754959f1e830e3, 0x273ed0e3, 0x20093ed0fe, 0x9ba0064201aaaaac802148, 0x15686945500d5555643424174, 0x2f6a72de0ce13ed1b5, 0x1553f286df547ae42931f5,
0x19b72ceb82ab20c810bed204, 0x4000000000000000000003d564c373a1595bbd55a13e9c20e, 0x3e535e0c73ed1b5, 0xaa9f941d18e7f9d5dd3204, 0x3e535e093ed0c8, 0x5b20f29209d0522c1b5, 0x173801bf59977bbf791d8d65fd22c20e, 0x6d4a1d08073ed20e,
0x6d4a168073ed20e, 0x6d4a68073ed21c, 0x7ca68073ed1f5, 0x2aa61182ab2a06d7290ed204, 0xaaf9c15555535452acaeed223, 0x2aa7bf3a7afa31c7d70eed11f, 0xaaf9c1555551ec52acaeed204, 0x2aa7bf27663d18e9fd70eed11f,
0x372bf780473ed11f, 0x32aa0f7a370ed204, 0x372bf78073ed204, 0x549085664d51ba1223, 0x372b165540f3ed229, 0x40355554b321e10853ed119, 0x372b354cd0853ed21e, 0x54c1b3a6233,
0x6e562ca8033ed21e, 0x2aa29f8564cbd164266239, 0xe87214352d23c, 0x1556a5a6a28b1fced243, 0x25500761699650d5555674a08224b, 0x4aad550718554a314d5590000db, 0xaa80e3996cab8b61aaaaac8020db, 0x8059b601aaaaac80224d,
0x2aa6bbf7ae8dc5beeded0db, 0x80080d5500224f, 0x4e48a6aaaaac802253, 0x400002ac802254, 0xaa9aefda6a28b7d3ed0db, 0x1d52b55542421549dadeec30874500147, 0x94155097b0aa94ed6f761caa874500147, 0x80bb0564276b3e750f412a952c167,
0x6e562c80a33ed147, 0x2aa2555747585d550d167, 0x2abff3aa5b5d599d7705261c3, 0x44a84833b2659435550021c4, 0x4c04aaaaac80220a, 0x5e28250d5555641644239, 0x19f3a5554abf51e624b, 0x818250d5555641644239,
0x155ff90964cb20a53ed1c3, 0x8655230a1aaccd24b, 0x372b165e093ed119, 0x6e562c8073ed119, 0x87426929b7a1124b, 0xbb852301d3ed253, 0x6e5668073ed253, 0x36b90b9e640a33ed257,
0x36b939ce1e33ed257, 0x36b934e1e33ed257, 0x6d7269c013ed1c3, 0x1f731acaa9ea24366f1cc, 0x6c334e1a53ed257, 0x2596981000258, 0xaa84a4ac8c33896259, 0x56eca131e8d4338fa125b,
0x6c334f6073ed0c5, 0xd8669c013ed191, 0x4a670b52e093ed202, 0x4a550b520f3ed257, 0xd86168073ed202, 0xd8668073ed257, 0x27918697db4efc25c, 0x9540e0cee772b2a3eaa41020d6,
0x8668073ed0d6, 0x1d0c0033ed211, 0x3f2709251f66f25c, 0x10c0033ed228, 0x5cbef28e283263, 0xc9b95fcb651c7b4eed15b, 0x554ab7ea7ad80115b, 0x5d5433668093ed264,
0xa8321015954a7c1002265, 0x109dcee82caa53e0812e82105, 0xfe84a1ed022c109, 0x64dcc15250d3ed105, 0x2999d2daa5cad130, 0xc9b9828093ed105, 0xc9b838093ed105, 0xdb838093ed105,
0x94ba61d264, 0x7428b7783265, 0xac9d80982b54a1d266, 0x2b773761870433ed0ff, 0xd868093ed0ff, 0x204841eaa87950412c, 0x1005ba5af0521d266, 0x41b55e1d50000268,
0x20015b971c93eaf853ed269, 0xa7cea78cd01270, 0x15bfb6837cc53ed270, 0x19397356540b21f3ed271, 0x1593f341c7a9f3ed272, 0x3e3b9431aa4c23d0cd275, 0x2b27f60a0667f3ed271, 0x150407d07276,
0x6c65a8dd2a83278, 0x2b7f600e67f3ed270, 0x56fc020267f3ed271, 0x2b27e00ba67f3ed272, 0x564fc00267f3ed271, 0x56fc00267f3ed270, 0x4000006ea8253475bb82271, 0x432fb08ba485272,
0x7c232ac6042eea5cad272, 0x5efc0067f3ed271, 0x1d3fb3a96664c7d2a83272, 0x1d3fb3a96664c175ba83272, 0x6fc0067f3ed270, 0x8455cfdbf4d3ed271, 0xdf9ebf0aff3ed269, 0x37e13e061f3ed272,
0x37e13e03f3ed275, 0x6fc2401f3ed27b, 0x3367cad27d, 0x6fc009f3ed27e, 0x1bf154ab72e08fd4a14d280, 0x1bf155de56e477d04282, 0x37e0e1eaf3ed280, 0x1bf03bb27b1433ed101,
0x37e05327b1433ed101, 0x2ea0fb2759052171d286, 0xaa84ba09c9c2d21000288, 0x6fc0808aaf3ed101, 0x6fc080aaf3ed1df, 0x12541726286, 0x400000154c653f07b532fd28c, 0x101328cc0b6a61d28c,
0xac82c62aab28d, 0x98d42605b532fd291, 0x260d4aa1372ce9739dd292, 0xc85535f509e8bdd73ed295, 0xd8bba1987fecf3ed29b, 0xc8377f509bc9fb73ed230, 0x4a5795a7cad29b, 0x3224d7ca60ff6e1d230,
0x32154d7d426181d73ed282, 0x6449af94c0b6e1d295, 0x159c7d0729c, 0xc893194c0b6e1d0f5, 0x429dc638e30ecad291, 0x1f7590546e31c7b90eed29e, 0x800d5d4de6d5d42e190b565fe4119c0d2, 0xe8096c32ad10d,
0xae8e77b12d95ecad0d2, 0x11403bf0299183fe7ed1b5, 0x150677b12d95ecad0d2, 0x2a0cef625a1ecad1b5, 0x82d835594c840c561db, 0x80000000000571abb2e3085f66f247, 0x2aee6787411f62cf288, 0xbbd8eb21971a6db6a0cad288,
0x400c0012a0c18c, 0x273794eb8cd47abea7757bbcad240, 0x21cef625a1ecad0bf, 0xf9c07d07247, 0x1f392f625a7ed0bf, 0xbc9cf9313fe7ed29e, 0x2ab6392c89351564ed29f, 0x2afae1f123c72d2a1,
0x36eb329594a5ec6d79f1ed105, 0x15b39f2625a7ed105, 0x1f39f2625a7ed240, 0x42ab75487af0e9d6288, 0x4054e42eaa50beca8cedeebe557d106, 0x20b614daaceabd84ec631801e4, 0x32f279751c1253ed106, 0x32f279751c125ed12a,
0x272f27f2c06d2eab176, 0x32f27972c125ed12a, 0xd8ef6a35b176, 0x80000000e9003a83aad0acceab76de121ad, 0xeca8c3d053a401ec, 0x10cb80ca5280000c2016d, 0x200000e1972d21202a3e9f74aaf9143aa00d5, 0xe8003c000ba211c,
0x20000000000000000000003c32e01602a3eed825aca743aa00d5, 0x1124acb53a20d5, 0x1f030951aa3ca805d040107, 0x74210101951aa00356ab42011c, 0x85c584a8d505f4e0895a40113, 0x526a674d182a611c, 0x10b8b0d011f4e0895a4011c, 0x4042a4011c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkPacket oracle packet59 state59.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state60 : {s : Snap // s = advance oracle packet59 state59.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet60 : List Nat := [
0x2504341a4014a, 0x106c02a4015c, 0x1937400615d, 0x12c02a4016d, 0xe8a4a423841cb, 0x7402a401cb, 0x205da4011c, 0x402a401e2,
0x4d00000000000000598e1c55861f200, 0x16c9892865a9dd4216, 0x800000000000000000079890215ae6dd41a2, 0x9f4a3f40ba21af, 0x40000000000000000003cdf52b27e033e3b73ffd41af, 0x1300196a401af, 0x200000000000000b3141e2c0216, 0x9834d6a40217,
0x130096a40216, 0x17570816503217, 0x654b320d7f1c023d, 0x32ae79d1dc57f1c026c, 0x83224576a4026c, 0x2681284d08126d, 0x7543327d83a40288, 0x56f224b6a40288,
0x2eb9125b52e5289, 0x5d7224b6a40289, 0x83224b6a4026c, 0x2000000000000000c2ac95eba055f7288, 0x100000000000000032654b551beaed2a6288, 0x6cf201b52a6288, 0xebec1eb9ae8d7d7289, 0xd9e4036a4029e,
0xdecb4f919b697d714f, 0x235968719b697d711c, 0x1183201b52e511c, 0x23064036a42012b, 0x336b2d0e1295f70cd, 0x11e85c8c6bbfbf5714f, 0x23064036a400cd, 0x1064036a400cd,
0x124036a400cd, 0x1165b52a611c, 0x4606bb019fcef12b, 0x10864948990314f, 0x1004b6a400d5, 0x32aba033f9511c, 0x1f00b6a4014f, 0x10f5375ce73db5150,
0x21ea25cf3e7a2150, 0xe8f6a5901384162, 0x80c4b9e43a2150, 0x805b9e43a2150, 0x805b9d3a2150, 0x805b53a2150, 0x1001b6a40162, 0x100b6a400cd,
0x173a400d5, 0xb6fc011c, 0x16a400d5, 0x822421d2e511c, 0x22421e42e511c, 0x44843c84011c, 0x2121e42a614f, 0x424c2c840150,
0xeb5f412b96def15c, 0x4243c84011c, 0x19d018c38dc0143, 0x555574662d4c014f, 0x10bbbc1c38d4c0143, 0x4f593c7eca40107, 0x42104021043c2004113, 0x200e501c0077420113,
0x21e5740113, 0x43c8400c3, 0x11407d070d7, 0x14943ca6107, 0x8d0210d2e5113, 0x1000000000000000407ebc2e511c, 0x4a2a40128, 0x149290ca6129,
0xc840113, 0x17007a4011c, 0x803d2a612b, 0x1007a4011c, 0x43152e512f, 0x1152e512f, 0x22a400c3, 0x52a6128,
0xa400d5, 0x1501ca2c0113, 0xb822c0128, 0x102ca2c0113, 0x10812a612b, 0x101a2c011c, 0x8a2c013d, 0x20062c0143,
0x1b002ce03aac806146, 0x2000e2c0113, 0x22c00d9, 0x467eea87d004011c, 0x1082843c0128, 0x543f4d067e10cd, 0xdac8381a94143, 0x2f500813c0146,
0x7e7c1e0eb3146, 0x1594865cd559004014a, 0x45b5995070404014b, 0x108283c0128, 0x45b59902c04014b, 0x479590871c1c014f, 0x23ca945eac1c0150, 0x4f59902c04014b,
0x567c4f823c0150, 0xaccb80e3c0151, 0x4f599002c011c, 0xaccc80a3c0136, 0x168484c7f54a4955900400c3, 0x227c321d647e02ee20c3, 0xac83e803e1113, 0x25804012f,
0x15999000c00c3, 0x67c1e0fa211c, 0x1599002c00c3, 0xacf8383c011c, 0xeec800eb3131, 0x159f0014011c, 0x159000694136, 0x2b2000c00c3,
0x20997f6020, 0x1950016573020, 0x65320225b7e1113, 0x94058ee511c, 0x66c0e25b7e1113, 0x195001656020, 0x1505802750cd, 0x2e597ec1a675113,
0x75cb0ec1a675113, 0x32a04024c0113, 0xd92783c0086, 0x32a002c001f, 0x2a002c001f, 0x2002c001f, 0x40001, 0x130b18a0e3003,
0x1080c9d3e2823008, 0xa861a14e601f, 0x406546bdd2a823020, 0x26a2f4e738b74c026, 0x9a838f47823086, 0x84d45ca8c2cde3026, 0x11a89b51f9ded9d4d2e30c3, 0x84d40d46b354de30c3,
0x11b67f4e8296d0cd, 0x109a81a8d604de30c3, 0x26f6ab0d5, 0x109a81a8c2cde3026, 0x46600060c3, 0x983a8c35e3026, 0x1b1b238010cd, 0xf99db2104025c0d9,
0x4d56db70405c0cd, 0x1350171804c0d9, 0x1592a754dd7c71de30d9, 0x3bb6b1cb80d69c0e4, 0x4da78c35e3113, 0x7564a5b8c71de30d9, 0x15d9bb5043b1efb611c, 0xaecdda8ee7b1efb611c,
0x9858c35e30cd, 0x130b18163003, 0x100002828f432eaaddeacd9dc954086, 0x8cf26ef5477aff673113, 0x5214c87c100211c, 0x2005d2e82121, 0x575c727fe08145611c, 0xc864090dbd21128,
0x9e033d75853df74b6a4f12b, 0x5ee43830df8521128, 0x13c072eefaf61d9efba557ff3612f, 0x2a1ab3b87db6e312f, 0x98f938163008, 0x130738163008, 0x13068163003, 0xb99be1f801008,
0x5752590aaab478c1086, 0x173161f801008, 0x5cc1cbd47f82113, 0x6d74fa5712ea412b, 0xb98397a8682113, 0xb98b7a8682113, 0x17316f5000113, 0x2e62c3000113,
0x55dda697c1a412b, 0x5c7f584d74a0aa5212f, 0x17306e80212b, 0x2aee0efdacd8c02f212f, 0x2e60d000113, 0x1348219f80112f, 0x429548555743da71131, 0x131219f80112f,
0x4000017545b3acb40f2131, 0x4d737a2f801131, 0x12540e15982136, 0xf9ade2f801131, 0x1f3122f80105a, 0x9c0665caaad3dcd9d9dd655b70d0, 0xe809b80b5d004200131, 0x3a4a6ce01aac831d8c200137,
0x19532f9dd76c61b5a40d0, 0x19532f9ed66c61b5a40d0, 0x986717c7820d0, 0x266e8c7e3c77137, 0x10812ac82e4613b, 0x4c48c7e3c77137, 0x98918fc782137, 0x2a77321f0843348cd5c6403e,
0x1d79d0a5f1f7e6128, 0x1953b3a6d4dec630b5a403e, 0x98917c78203e, 0x13122f80103e, 0x42d7dacac0d6404c, 0x1082acac05a1405a, 0x1d5696dd55547b4f30d0, 0x263f40dae7d60d8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkPacket oracle packet60 state60.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state61 : {s : Snap // s = advance oracle packet60 state60.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet61 : List Nat := [
0x2624500004c, 0x5412619753fc130d0, 0x5600b59006a412f, 0xcbcea43755d9d354ab20131, 0x26a00f2c807d611a, 0x170364b0aaaa803d611a, 0x1559f7953f3fd925c0011b, 0x4cd0ff404f311a,
0x4c3ff404f311a, 0x23bdbaaac8761852611b, 0x85e6ec1a09456131, 0x1302d0e808211b, 0x54cab559950782026, 0x29524a1aaaaaca8100131, 0x4c1ba30c9cf3131, 0x152aa816b524a3aca806137,
0x2a000ab8650d5555655a02138, 0x102b204aa9403555500013b, 0x4c357747e0820f1, 0x1968365ab96800413d, 0x11aa39f7000013e, 0x4c1ba349cf30d0, 0x4c1ba33cf30d0, 0x8002a496572aab2ae715c6e10f1,
0x9837404f30d0, 0x1306e8082026, 0x1306e80205a, 0x260d000003, 0x21b2b5dfe95b8503e, 0x80000000000fd132babfe375e86104c, 0x4203abfe3d4b303e, 0x840757fc7a8003e,
0x80b3fbf50a7d5541df1a8004c, 0xdbd96aa1b55ff53549405a, 0x150555421ca814560d0, 0x42a2574dd213d4940d0, 0x54046584dfd0d4, 0x840747e3d49404c, 0x1080e8fc7a8003e, 0x200000200000f30f99c32aebb9352604c,
0xa95b21010c95205a, 0x3aea6eacabac7a8005a, 0x4075f7c7a8005a, 0x1b5b840024f0d0, 0x80e8fc7a8003e, 0x6e6fc197c6e0d8005a, 0x6cdd24d97d20d800d8, 0xeba8c7a520450f1,
0x75c06eefd20d800d8, 0xa94d2df8010f1, 0x8c06eefd20d800d8, 0x118c497c6e0d80106, 0x6e524d97d20d8005a, 0xdaa80bfc7a8011a, 0x2000005cd95a9147a8011b, 0x1180bfc7a8005a,
0x1bb05316050d8, 0x64a6c9fc7a800ef, 0x212a4aea5000008, 0x5333a59dd4a16106, 0x4a6bfc7a80008, 0x12a8ad328e050d8, 0x80bfc7a80008, 0x8d1ca94352603e,
0x108597c7a800ef, 0x1083fc7a800ef, 0x11a8bf069a80106, 0x100e942cd2a1b11a, 0x5f545e8b1746411b, 0x8c7e97d2046411b, 0x83fc7a80008, 0xa8c5838a6e96d0ef,
0x4e6f838a6e96d106, 0x8c7e97c78211a, 0x11af8e09520511b, 0x2350a30d2015120, 0x8c3dd942cdcca412a, 0x546aa84d129512b, 0x8c2cbe3da412a, 0x8a242b8bbee32131,
0x1187297c782131, 0xb9e30d205132, 0x472b217e905f4137, 0x118597c7820f1, 0x8d64d2834dc711b, 0x1000002523f8c615dce412a, 0x801e85575552aeaf392a5250c131, 0x11b831fc78204c,
0x11891fc78204c, 0x2e100ea1411b, 0x4761dfe3cf312a, 0x8ec3bfc78205a, 0x8c783e3de3106, 0x11d817c78205a, 0x1183fc78204c, 0x1d53fc7e1b5a405a,
0x3a0fc7e1b5a405a, 0x3a0fc7e3da405a, 0x74183e3da405a, 0x7407e3da405a, 0x4f03e3da4086, 0x57e9b17cce5030d8, 0x41fe3da4086, 0x6dd4c607f68dc70c0ea,
0x5294a8fc7820d8, 0x2e935a64b72e84a30b0, 0x52968fc7820d8, 0x8168fc7820d8, 0x4e1c7e3ec50ea, 0x14ac3e3f1f7e60f1, 0x574047e3ec505a, 0x756fc28d608de30cd,
0x54347e3cd405a, 0x21bafe3cd40cd, 0x42afe685672ca84ae00d9, 0x4347e3cd405a, 0x868fc7820b0, 0x83fc782008, 0x107f80103e, 0x219038094086,
0x210787810c4, 0x2be6a86a159412ad0cd, 0x1483847810d9, 0x40132a51ba6d4ae33dac10ca, 0x19083ac2810ca, 0xda52e60e4, 0x1908387810ca, 0x14839c90810ea,
0xbcebc7254106, 0x14839a1810d9, 0x148387810ca, 0x11abe96aa050810ea, 0x10787810c0, 0x1183cff0c10ca, 0x2f2a0b55167bb97340ea, 0x2fa0b55167bb97340ea,
0x1183cf02b40ea, 0x23079e0410ca, 0x1395c0a3d070ea, 0x2587acaa806118, 0x23079e010ca, 0x83cf50711a, 0x1079e010ca, 0x12a80aae4568211a,
0xa98c95990064124, 0x20f020011a, 0x8000307b80512a, 0x107b80512a, 0x203d000118, 0x20f000020, 0x129aa7dd9770496124, 0x94d5dbddf77582124,
0x170619fd2dda9d5616131, 0x2e1d4487fe547216137, 0x956fad6139, 0x153037aab60ddaaa5216137, 0x3a52554365fb5b0113f, 0xb94d55cedabaaa496137, 0x129abb7bbee082108, 0x129abb7bbee02108,
0xb800000000000ca035eb4e6124, 0xb98d3b213efcbcd4137, 0xb52f73d13f, 0x1d533abfae8b70b8d57a0142, 0x2082dc1dd56957756554a8766143, 0x129abb7bbe05108, 0x574c7845d1a456124, 0x22d21dfd16466137,
0x253576f56382124, 0x253576f5605142, 0x564cac8b6026143, 0x253576f7c03143, 0x3a52a437ba085e5145, 0x13eeec8efe5145, 0x129abb7a69e5146, 0x20000000d76eca96a9b614a,
0x2095ba7d953947d014a, 0x253576f4165146, 0x4919ea56d14a, 0x56049530ca6ea14ad14b, 0x4a6aede80214b, 0x404e614f, 0xd81a597150, 0x5ca6acb40cae3151,
0x4a6aed804ae3151, 0x5421f9a992d15c, 0x129abb607f79715c, 0x1592c83f80115d, 0x400000000007acb409fc0e615f, 0x5c6b8cfe0abeee015b, 0x8a04fe0abeee015b, 0x27559b4faf5d251162,
0x253576c0fee315c, 0x4a6aed80ae3151, 0x2335656fc14c26162, 0x4a6aed80cc26163, 0x2b20aef7e0abea4164, 0x177bb032a94db439516b, 0x5cf5c0caa430c6a416c, 0x4a6aed80c66042,
0x2e633755218fe73164, 0x5ca6acaa40caa4164, 0x4a6aed80a6164, 0x94d5db00016b, 0x200000000a516c, 0x9225a1295716d, 0x250007e616f, 0x4e36fc0c4c170,
0x1183a9bdf801170, 0x13576fc2945172, 0x13576fc287162, 0x540d643f6426176, 0x119c0bbdf801170, 0xa9210a84d534717a, 0x13576fc1c6183, 0x26aedf801162,
0x4f56dd55952647b5afad170, 0xa85e37c82183, 0x1b38f42d185, 0x151543259fd284ef7e6186, 0x125a1595b79f7e6170, 0x249ab2a72f3d26186, 0x2339ab32fa33e421610d, 0x15556a9faa42fa31ae43613d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkPacket oracle packet61 state61.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state62 : {s : Snap // s = advance oracle packet61 state61.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet62 : List Nat := [
0x5555aa14eaabeaf8daafe611a, 0x2aaaa6a35531db8d1adc56188, 0x15556a98eb2b6f3d2611a, 0x15556b8eb2b6f3d2611a, 0x1795a4aaaaa2da4fad13d, 0x155b3c8c7ab7a2b6c5026, 0x54535656de78210d, 0x5453756de78216b,
0x100000000002d6424dd56c36c5186, 0xbaa400b6fb1188, 0x2a013755b79f6f6188, 0x54026eab6f3c960bf, 0x219320282188, 0x36032380118b, 0x83b5b00018d, 0x15009baad86820bf,
0x15009dad868218e, 0x7c1d4dd4b34d4196, 0x1500bbad8682196, 0x4000000000000000000000003b01f505820c7, 0x64498d57c05f719a, 0x2ab907d557fc78219e, 0x55a1756fc7821a2, 0xa80756fc78219e,
0x2aaa9f75773f3efad2fb921aa, 0x2ab96beead86820fd, 0x5555ee4aaee155fd0652fb921ad, 0x32aeb3f590cfee964bdb1d1af, 0x2aaaedb5770aafed9e7ec95521aa, 0x5562beead86821aa, 0x151aa01ca161ad, 0x32264a0959006a41af,
0x2ab2f756c34f30f8, 0x5565eead868212c, 0x6553ff215555b00012c, 0x5639dacaa9c05ce4117, 0x809dacaa9c05ce412f, 0x2e63ae8555543c8fe3312f, 0x2ef7229647a8e0cf139, 0x5ddc628555545a8e0cf139,
0x74617085554b72da4158, 0x81eacaa9c1a412f, 0x46eacaa9c1a4139, 0xeacaa9c1a4170, 0x54140e1ab18e, 0x5400c5ab196, 0x10201bc212eb1a8, 0x2afe52af1af,
0x131d401c13d1a8, 0x98ea03e4a1ab1b4, 0xa81078469d71b6, 0x1000006bbc8e0fff790eaceb1bb, 0x1d91c1d7bee9d52b1be, 0x2ef2380b7fbd531b1bb, 0xa8103c69d2d1be, 0x1277c006151bf,
0xe9400da84d5d21531c0, 0x3a48bd1c769d5531c1, 0x7403d4efd50ab1c0, 0x7403d6fd50ab1c1, 0x3a48bd73429d5530c4, 0x19957b97b951eeedc7d3dbd2d1c4, 0x332af72f72a06c23e9edeced1cb, 0x1d002643ab0c4,
0x5c0a983bb2755212b1b4, 0x2a1c01a12b1b6, 0x1000000000073d9d585bb2565a151c1, 0x400000400001f521952c20c20afbd1cb, 0x1d00c3ce0ab1bf, 0x3a0004e0ab1bf, 0x3a00043ab0c4, 0x400001aee7a8bf04fd4e61bf,
0x74f1e065d4ca1d198, 0x74f1e07d4ca1d198, 0xadbc1f56599fb52d1bf, 0x9cbc1f54b559fb52d0e0, 0x74f1e2d54ca1d0e0, 0x8000000000000000000000021483837b9fb4d131, 0x5dcf1e3d4ca1d0e0, 0x74f1e3d4ca1d0e0,
0xe81a3d4ca1d0e0, 0x404aaaaac8020f2, 0x1b036740b95002131, 0x3200104a1aaaaac802179, 0x1900b7772955f2abab146d142, 0x2ba6b3fb2bb2a495337b219c198, 0x77435420f5ca1d198, 0x77434a0f5ca1d198,
0xe81a957362831bf, 0x3ba0d555754074d41ad1c1, 0x1537759741040b801cb, 0x5655a50f6a6441cf, 0x77415a0f5ca1d1c1, 0x5655d7aaa10c7bfeb2efe161d1, 0xee8020f5ca1d198, 0xa92a057f831c1,
0x15d8352d1d1, 0xbbe8022d5ca1d0ce, 0x3e5254060c861a3, 0xc80057ff564359dfd70cbb80100, 0x64002bffaa1f7f4f2e6ae957100, 0xbbe8023dca1d0ce, 0xa9540f59e431f5490944c100, 0x2b2b322ebe55d211a3,
0xee8023dca1d0ce, 0xc81ad375021aaaaac84102100, 0x16a6406b487a155641b2a4138, 0x102b2a0400e44198, 0x10ca973c86abb20bb22c1cb, 0xc80d6f75b90f86abb21056f26100, 0x2003e843e1aaecf9825d9f3c0cb, 0xef984164367995d9f3c0cb,
0xe81a07dca1d0cb, 0x5656640be55d21100, 0x1375021e4795f5d95b29c100, 0x740d3c2e557d100, 0x5dc11a40d7f4c1af138, 0xe8423485f7831a3, 0x40aa86832500d55554344c1cb, 0xbccea8643492ac20b296a44c159,
0xf949506ec801c80615a, 0x2d5b7550d2ec95ca191b296a44c159, 0x412a804be843ea972fdb5c7b2a0c0d3, 0x209540254ddd5be1ec9cd66fa6bb2a0c14e, 0x740d1ee557d0d3, 0x14b5434bb2500d55554344c100, 0x3203800aaaaac80214e, 0xe81a3dca1d0cb,
0x4950197f4c1af0ce, 0xe83d0fd2050d3, 0x742d4f3dca1d0e0, 0x3a7bc095669b4d100, 0x52f578b4e83138, 0x5e46e86af159, 0x13f4ea45145fb52d15a, 0xe85833dca1d0e0,
0xe85983dca1d172, 0x1d0b005ca1d0e0, 0xe84b8292c30bc172, 0x74a30c0152d17c, 0x1d274928d5dfdd192, 0x5d26ec82af1a3, 0x1d4ac928d5dfdd1a9, 0x1517c0114550ad1cb,
0x1d002dca1d02d, 0x40000006840cb, 0x32a4ac8b58ad952d0e0, 0xa80a19550d114, 0x27a00043d114, 0x3a00043d02d, 0xe830092dd29c0c4, 0xa9ae000caced0e0,
0xe83012dd29c0c4, 0x9e8790aa805b9c172, 0xe8016dd29c0c4, 0x37a5386b0caca5933d0ec, 0x6d4d956ac33e99d994d0ed, 0x1b5928492e57b25b39c0ec, 0x20000007940592810ed, 0x13656557540720850c10e,
0x26e10ad8057b25b39c10e, 0x544a4c6b9594b6010f, 0x1d002da09c0c4, 0xead2025a0d0ec, 0x15d06025a0d0e0, 0x1d0082da0d016, 0x1010e9433c930ec, 0x13d002da0d10e,
0x1d002da0d016, 0x276992d0c4, 0x55dcf002eb77650e0, 0x537776510e, 0x7408f71aca5d710f, 0x3a000e0d016, 0x98ea03ec61d0e0, 0x4c7503729fe46e310e,
0x5dc01f59d385d125, 0xed8006f6d13a, 0x1d0065056d10e, 0x940be6125, 0x2a4a8c2714ffa4af13a, 0x4f541fa9056d0da, 0x4f54f1a9056d100, 0x9ea8169056d0bb,
0x9e81e9056d0bb, 0xe81e9056d0bb, 0x1d7001056d0d3, 0xca9320f567cdbf50cd0da, 0x104109aa62ca51100, 0x13d587d559fd174a51100, 0x2d0096c95c50004114, 0xe8302e896d100,
0x1d287af114, 0x1d007056d0bb, 0xbb83093b04cd0da, 0x15500515521aaaaac802100, 0xe83093b04cd02b, 0x2b2040e00d0da, 0xe80b3b04cd02b, 0xe80bd04cd02b,
0x1d017a00d02b, 0x400000000015f5eca1a431566103, 0x1d0610503dd108, 0x1d060503dd108, 0xa561f00e19c0f1, 0x1d00703dd108, 0x3a0460a00d0ac, 0x3a040e00d0ac,
0x3a020e00d0da, 0xe878901f9c0f1, 0x15d0f1200d0d3, 0x1d0f1200d02b, 0x3a00e00d02b, 0x1bd2e832ee62865f4dd0ac, 0x2ba0c002d0ac, 0x3a0c002d0ac,
0x3a0003d016, 0x404a06502b, 0x1d03ce0602d, 0x1d02051e5a10ac, 0x4c7501b21eadb0bb, 0x1d0205595a10d3, 0x1d02053da1032, 0x1d007a1e20ac]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkPacket oracle packet62 state62.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state63 : {s : Snap // s = advance oracle packet62 state62.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet63 : List Nat := [
0x2ba0460804b0d3, 0x1d02053c7032, 0x3a040a1220ac, 0x3a040a0602b, 0x7c7593f404bb032, 0x11d40c04ac0ac, 0x3a01863830bb, 0x40000000000001dc005d8020bd,
0x2000090000000000e016c04e0d3, 0x100000000000000b12aa16c04e0bd, 0x1d3412060d6, 0x3a0186060bb, 0x3a00a0602b, 0x8e02502d, 0x400404e0bb, 0x3a0680208d,
0x740000016, 0x116fbdd0fc8d102b, 0x2115404a8a302b, 0x5e5501976b7c08d, 0x20d404a8a302b, 0x29786020208d, 0x1b254302138e4094, 0x10d005c09c,
0x20c06a8502b, 0x2090013094, 0x15a5406850b2, 0x20d406850b2, 0x418008502b, 0x20e05386090, 0x20c780602f, 0x4194003090,
0x41800502b, 0x209048602f, 0x175028c2569c090, 0x10fb0096095, 0x2b1e002090, 0x41200202f, 0x40006016, 0x101f048502b,
0x1f0480d02f, 0x203a00108d, 0x8e67be86affa90dfd090, 0x81dc90e492ad090, 0x8a0dcb2492ad095, 0x14ae9546d9c92ad099, 0x81dcb90492ad095, 0x800000000000000028e4a1e10b2ad09a,
0x103b80c92ad090, 0x119b9400540ed095, 0x101a82492ad09a, 0x10382492ad095, 0x2aa34124bbcad09a, 0x5404124bbcad09a, 0x5404124bfad09a, 0x4000000e6fe3d4a523820af,
0x2f66e37bc70254bc0af, 0x2f661de0e4badad0af, 0x11e07c7820b2, 0xb843e0fd270820bc, 0xa9a03ef830cb, 0x2e3c124bfad0ce, 0x2b7284124bfad0d6, 0x32ba6f2eb610c71e160da,
0xa81f56050e0, 0x2b584124bfad0c1, 0xd9b9400540ed0d6, 0x414124bfad09a, 0x1db79d0a9cf8138ea4f0af, 0x64b1825c32ad0af, 0x2e53d84d39dc32ad0d6, 0x43a85c6539c92ad0da,
0x20ebb2d95551caacfed9d44ad0ec, 0x1979d4a40cef692ad0ee, 0x2f232cd39dc32ad0d6, 0x2b3a04d39dc32ad0da, 0xb92a76175ee8ab574d0ec, 0x3232cd39dc32ad0d6, 0x6465819dc32ad0d6, 0x1907423a9fe1b4d0da,
0x3232cb3dc32ad0da, 0x3232c092f692ad0db, 0x37fa19dd3d2acba8f6372f0ee, 0x3232c12f692ad0db, 0x6465825c32ad0c1, 0x646825c32ad099, 0xa8fc33a39550cded92a40af, 0x26a4792dc32ad0c1,
0x414792dc32ad0c1, 0x828e0dc32ad0c1, 0x82825c32ad099, 0x12aa8dc064214d0c1, 0x800000000006e2f47554fec810cc, 0x210260fc260ce, 0x4147ac92ad0d6, 0x8282492ad099,
0x80a6412ad01f, 0x4082f2ab36dd0842109a, 0x215cd1e4212ad09a, 0x5cd1e4212ad09a, 0x5cd1e412ad09a, 0x5c073e32ad0cd, 0x1505d7d52ddf942e60d9, 0xb80e412ad090,
0x9de552826f28109a, 0x438264212ad09a, 0x2eb29366f94e160c1, 0x826412ad090, 0x9feb636c7b71d09a, 0x2a130f2aaae27de4211d0bf, 0x43c80492ad09a, 0x190332a49fc92ad0bf,
0x11332a49fc92ad0bf, 0xb8605c8de11d0c1, 0x45ccab4f23d52afbad0cc, 0x45ccab4f3724ddad0cc, 0xcab499b5aecad0cd, 0x899569c722aecad0da, 0x108d666c35a40db, 0x332a49fc92ad0bf,
0xab52159937eb7c32ad0da, 0x33269fc92ad0bf, 0x2ae3ead82e3820da, 0x42e844bade42ea10e4, 0x3321e57c552ad0cc, 0x3323d7c552ad0cc, 0x80db02e5b19c0cd, 0x1906fe4fc2552ad0e9,
0x8f99b1c36ef217b1d0ed, 0x33226fc552ad0e9, 0x2b0ec36f3d2160ed, 0xbc8cd0dbe5ec2e97b6042, 0x6640fc552ad0cc, 0x2a01ec2a367406a91830cd, 0x6640fc92ad0bf, 0xcab4a190dbe7dc64fad0cc,
0xa9aca90dbe7dc64fad0cc, 0x7c66ccdbe4bae4fad042, 0x175c8a043b3a4bfad0cc, 0x1f1b86b336d57085d3610cd, 0x664b1c92ad0cc, 0x46fbe0fad01e, 0x2a952a666daeaffae4bcad057, 0xcc80492ad01e,
0xc80492ad042, 0xd82492ad057, 0x95203b806f2609a, 0x65e46e37795576de8ba372ad09a, 0xf81b5976d83b1becad09a, 0x4e3d61becad09a, 0x2a91c6fa382f251cad0bf, 0x11ebf2becad0cc,
0xa8412190ecad0cd, 0x41297d75641c9510da, 0x2a6752957f56647a55f7aacd0db, 0xeaa55fd654046000e2, 0xa99d4baaabfaa182ba31aaad0e9, 0x423d61becad0ed, 0x11326f3252cee2dcad0ef, 0x23d61becad09a,
0x5f5f413a7510ed, 0xa99d4a155fd56b82af1aaad0cc, 0xaa54a997d56b82ed1aaad0bf, 0x4121becad09a, 0x840ce90ecad0bf, 0x41233e9bad0cc, 0x4124e9bad0cc, 0xaa54a99795508c1579d3acd0cd,
0x1f1f2fa382ba50aaad0cd, 0x4124ecad09a, 0x1f06aab2e0995dbaad0bf, 0x42eae8e31674210cc, 0x2a1f9d7a42e32ad01e, 0xa84e07ad0aad01e, 0x10a40492ad01f, 0x818fcbbb6bab20aef2571028,
0x15082490aad01e, 0x1082490aad01e, 0xa40490aad01f, 0x1df3d4dd65c05dbabc028, 0x82490aad01e, 0x23575554c126abad01f, 0x2d5694ab26bab32317dc210bf, 0x3e0e565c2121dabad01f,
0x1282492ad0cd, 0x82492ad01e, 0x9d2024fdd042, 0x179006e781057, 0x5ec07b71c3abd090, 0x4279c124fdd095, 0x479c124fdd042, 0x19001c56d09a,
0x20b22524fdd0cd, 0x4164024fdd090, 0x100000000014076ac3abd095, 0x360de97642b1c81b00cd, 0x20a3d64fdd095, 0x414124fdd090, 0x40524fdd042, 0x400003c294bb38e45bd074,
0x41c8e2cfdd095, 0x4124fdd074, 0x5641720c5bd090, 0x417cdfac94d095, 0x9a02c56d099, 0x2f94ac94d095, 0x5e0ac94d074, 0x47ac94d074,
0x40000000005be80630c556d095, 0x206fbfa491bd042, 0x82494d042, 0x4b3a4b3d074, 0x967480d074, 0x101480d090, 0x1b0e41615095, 0x9a680d0c4,
0x2595ddee14aa8a150cd, 0x10480d02f, 0x2a5065bd57b585042, 0x36a0e5bdbb585042, 0xea4d5f0bdbdacad5099, 0x1d1b21bbda8377a50d6, 0x20152deddacad5099, 0x21327dd2acba150d6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkPacket oracle packet63 state63.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state64 : {s : Snap // s = advance oracle packet63 state63.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet64 : List Nat := [
0x402afd2acad5099, 0x3e0e5b4da4ad50bd, 0x20157cefa4ad50d6, 0x400000000071bd4aab590f6fe032, 0x402afd91cad50bd, 0x490a546e13db4940b02b, 0x402afb33cad502b, 0x402afd3cad502b,
0x178f439025032, 0x402a3dd3a4f6044, 0x402a3dd3cf6044, 0x8043d2af5425099, 0x10ef015505430bd, 0x8055fa794302b, 0x2252a97d3a747099, 0x2252afd3a74705d,
0x20038010c8cebb218743a85099, 0x44a55fa748505d, 0x8055fa748505d, 0x8055437a785081, 0x8054b7a785081, 0x8055fa785044, 0x44965fa55815081, 0x4364dba5585099,
0x4d24b76d030e099, 0x814b61a94f602b, 0x815fa748502b, 0x43dcdae721c81505d, 0x10f74bbaed8e4e475074, 0x224ee977577b1c815090, 0x21703431c095, 0x10b5736d9df654d50bd,
0x814dba781505d, 0x814dba78505d, 0x40afb33cf6054, 0x40afd3cf6054, 0x815f2a785042, 0x473ecbb6285074, 0x46a5fb6285074, 0x815fb6285074,
0x45adfa785081, 0xeaec005bb08c, 0x3e0c3a5240ac090, 0x815fa78502b, 0x5fa78502b, 0xa9ad21a15042, 0x103bc585033, 0x3a196e9297b83e00c,
0x23dcb66f81500c, 0x2e0b7760fe8e2044, 0x47b96c5815044, 0xb96c5815054, 0x7c5837e1a5054, 0x108a0dddcbb5533a505d, 0x1b496c585074, 0x6eec58505d,
0x4b66f8500c, 0x96c58500c, 0xbc58500d, 0x1048500e, 0x4386502f, 0x12e801031, 0x21928a05033, 0xeac6dfe8b296d035,
0x249453c2c035, 0xd94e2da1042, 0x9453c2c033, 0x9fdc0dd3035, 0x15094a0bd2014, 0x1280c2c014, 0x14fb8013c033, 0x248e40865035,
0xfb8013c033, 0x100eca28ca3044, 0xfb803c010, 0x12803c010, 0x29281521033, 0x853ec148ca0b035, 0x128145012, 0x1f4d8465033,
0x100000000002c10d70a9563537b035, 0x21cdb70a6c2737b011, 0x21cdb3da42737b035, 0x4000001c249081035, 0x9a00f6ab042, 0x403bbdb1b8e0b011, 0x403bbdb48e0b011, 0x128207011,
0x1280700c, 0x20e0c00030, 0x400000043eedd8c2951fb033, 0x1000000115fa50d2a0b00f, 0xa75f6252a0b00f, 0x75f6252a0b00f, 0x75f625a0b00f, 0x5e0b011,
0x1d240a0b00f, 0x10e9261976101e, 0xfa8dbf0302b, 0x1903d4281032, 0x1d2402b006, 0x1f240500f, 0x2000000000000000000000000b92aab4782033, 0x4e29d55b2b682034,
0xbad2aa2adb6d7042, 0x42b555b2b682034, 0xb555b2b682034, 0x16aab64382034, 0x20ced4d96833fc044, 0x54ce168a1fd049, 0x9d4df2d582044, 0x25531c382014,
0x127e4eb6557783049, 0x10eb76dd572c91054, 0x87f7ceb77491057, 0x2d5064382031, 0x1035bb6eab8d2f26034, 0x40eac8032f61044, 0x2d531c382014, 0x4379f538c382026,
0x42176d7dc6b1bc034, 0x173a921f5c1026, 0x641a5630d819fad042, 0x2e7524382026, 0xac96505c702e, 0x201bc046c010, 0x16afac382034, 0x2d524382014,
0x540854b7e5570492c026, 0x986b921ec5031, 0x214124382031, 0x1060921e46034, 0x640c2ed97e16034, 0x4124382014, 0x124382031, 0x432405034,
0x921e601e, 0x20000000876651864a3042, 0x12405006, 0x4282008100b, 0x82008100b, 0x2008100f, 0x8600101e, 0x14d85200102d,
0xc942978042031, 0xb42978042031, 0x10b9c297802032, 0x45eab87b2aba0041034, 0x10b4297802032, 0xa54297802034, 0xb429780202d, 0xb49780202d,
0x96b7802031, 0x646bd41c5032, 0x1482bc2c5032, 0x2905780202d, 0x1057802034, 0x4a16001035, 0x170501c6036, 0x2ee0a001003,
0x2e0a001003, 0x14a4d0245035, 0x1482d83c34037, 0x290502434037, 0x29050245032, 0x520a00102d, 0x10501c6032, 0x20a001003,
0x3610424ae0000, 0x3610424a3000, 0x1908212d702d, 0x21042434000, 0x450bc1c74014, 0x2795fe1e4400b, 0x2aa10243400b, 0x3210243400b,
0x2102434000, 0x21a50243400b, 0x4d1edb460011, 0xbc2c3400b, 0x102434000, 0x2b024500b, 0xe996f0400d, 0x4d1ad7014,
0x812d7010, 0x963c5014, 0x47a001017, 0x102945011, 0x10245000, 0x2001000, 0x8000003, 0x802006,
0x100400b, 0x80000000400c, 0x800200d, 0x800000000000000000400e, 0x2000000000000700f, 0x8400e, 0x4000000000000100f, 0x273010,
0x4013011, 0x13004, 0x1000000000100c, 0x81010, 0x2000000000000000007011, 0x4000000000000000001011, 0x25012, 0x20000006014,
0xe002, 0x10005, 0x22007, 0x206017, 0xf941e990101e, 0x820f0aac85701e, 0xe9d8217219a301f, 0x7c607aac85701f,
0x8207aac85701e, 0x100320b701e, 0x1681af16001f, 0x1d016404020, 0x1ff0015508671023, 0x3e0064502023, 0x2087903024, 0xff800aac9a32026]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkPacket oracle packet64 state64.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state65 : {s : Snap // s = advance oracle packet64 state64.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet65 : List Nat := [
0xff800aac9a3026, 0x3e006404023, 0x200640401e, 0x87c2816aabd85023, 0x10f816bb02023, 0x43e601b5765295026, 0x10f81675306026, 0x10fa806ab306027,
0x2083ca02028, 0x10fa80eb306027, 0x10f816b306026, 0x7cfc0b2dc8295027, 0x15f014107029, 0x4080350502c, 0x10f816b07023, 0x21012b07020,
0x2d01cd01023, 0x42020cd01026, 0x4202404023, 0x2025200026, 0x323d70f978f2027, 0x2024701027, 0x201036350d1028, 0x20240401e,
0x20203b02023, 0x10392412c2026, 0x9e034a51027, 0x3a0a010d1028, 0x2060412c2026, 0x108512916411027, 0x10850329b0c11027, 0x400000000036d4215a594876f202c,
0x1f0141b02027, 0x200c1b02026, 0x103c03027, 0xbc103029, 0x20039303102c, 0x1050f930202d, 0x10bd63863147202e, 0x20039302023,
0x2003b02023, 0x12858002500026, 0x9400bb9c6026, 0x1001bb46026, 0x200370400c, 0x42080307021, 0x2a0030c6026, 0xc8c7285d0102c,
0x954c251c2ca9c602c, 0x4200307020, 0x2180107021, 0x2100307026, 0x20030700c, 0x1146019, 0x230040701b, 0x23000701b,
0x4000000c, 0x1000008, 0x195053c118701b, 0x1004118701b, 0x1d03060ad701e, 0x100118701b, 0x1061e00020, 0x20020001b,
0x200019, 0x430780001b, 0x10780001b, 0x410007020, 0x10004b01a, 0x10004701b, 0x170007020, 0x1000701a,
0x400c0701b, 0x101c07020, 0x20c0700a, 0x40700a, 0x803f247201b, 0x743bc9aa1fc101c, 0x40200700f, 0x40007002,
0x20006003, 0x10000009, 0x800400b, 0x4000400f, 0x2007010, 0x20001001, 0x87005, 0x403003,
0x4006008, 0x4003006, 0x2004000, 0x106005, 0x202008, 0x806006, 0x20001, 0x15002,
0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet65.map decode) state65.val = true := by decide +kernel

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

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H1 := by
  intro a hF hU
  apply finalPacket oracle a state65.val packet65
  · apply good65.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := RamseyCubeCopy.cube_closed
