import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-! The clause encoding is copied from the merged reduction at Git blob 1706fa57a1ca2967db93c09ea30a3b876cdf038e. The binary tree operations are copied from the merged resolution proof at ae28955a02447647eed10085b20bdb0a0fc39757. The finite certificate records learned clauses for this Ramsey gluing instance. -/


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
[0,1,2,3,4,5,6],
[3,1,2,0,4,6,5]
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
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6)
]

private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 466056 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)

private def cube0 : List (Nat × Nat) := []

private def cube4 : List (Nat × Nat) := cube0 ++ [(0, 2 ^ 3), (0, 2 ^ 9), (0, 2 ^ 18)]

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
            let v := loneVariable (Nat.xor known.2 next.2)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) false)
          | false, _ =>
            let v := loneVariable (Nat.xor known.1 next.1)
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
    let (q, rest) := unary 49 (Nat.shiftRight w 3) 0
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
  empty := OMA.R45Rup.Indexed.Data.empty 8 12
  put := OMA.R45Rup.Indexed.Data.put
  test := OMA.R45Rup.Indexed.test
  sound := OMA.R45Rup.Indexed.test_sound


private abbrev Snap := State OMA.R45Rup.Indexed.Data

private def start : Snap := load oracle (baseF ++ cube4) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0x16c004, 0x1f0c0002a6b005, 0x4c5ab006, 0x2a60f04d62b008, 0x55c0000045ab009, 0xa4a00001f3a600b, 0x12412ab00d, 0x54a0029eb2ab00e,
0x2314002d21010, 0x23d0000d43014, 0x8400001fa53015, 0x1d0001c13016, 0x646ab017, 0x1046ab017, 0x134a4ab017, 0x5642eb017,
0x24c840b017, 0x9742eb017, 0x1505a2b017, 0x644ed017, 0x94d4d017, 0x644ced017, 0x12524ed017, 0xa8d52d017,
0x19012d017, 0x210214d017, 0x29242d017, 0x1d0ba4d017, 0x16a82d1017, 0x24a9491017, 0x14c8293017, 0x20ca413017,
0x1d283a1017, 0x2929521017, 0x2a49543017, 0x252a491017, 0x29294d1017, 0xac85d7017, 0x12c8ad7017, 0x55406ab017,
0xb5406ab017, 0x56402eb017, 0x24c8040b017, 0x97402eb017, 0x15041a2b017, 0x65402ed017, 0x954094d017, 0xc940d2d017,
0x14b4342d017, 0x16a802d1017, 0x24a81491017, 0x14c80293017, 0x20c82413017, 0x1d2803a1017, 0x29281521017, 0x2a481543017,
0x25282491017, 0x292814d1017, 0xac805d7017, 0x12c80ad7017, 0x5540006ab017, 0xb540006ab017, 0x5640002eb018, 0x24c800040b018,
0x9740002eb018, 0x1504001a2b019, 0x6540002ed019, 0x95400094d019, 0xc94000d2d019, 0x14b400342d019, 0x16a80002d1019, 0x24a8001491019,
0x14c8000293019, 0x20c8002413019, 0x1d280003a1019, 0x2928001521019, 0x2a48001543019, 0x2528002491019, 0x29280014d1019, 0xac80005d7019,
0x12c8000ad7019, 0x554000006ab01a, 0xb54000006ab01a, 0x564000002eb01a, 0x24c80000040b01a, 0x974000002eb01a, 0x150400001a2b01a, 0x654000002ed01a,
0x9540000094d01a, 0xc9400000d2d01a, 0x14b40000342d01a, 0x16a8000002d101a, 0x24a80000149101a, 0x14c80000029301a, 0x20c80000241301a, 0x1d28000003a101a,
0x29280000152101a, 0x2a480000154301a, 0x2928000014d101a, 0xac8000005d701a, 0x12c800000ad701a, 0x5544c8301a, 0x16a8208301a, 0x1254a68301a,
0x6542c8701a, 0x954928701a, 0x674d90301a, 0x1277490301a, 0xa94950701a, 0xc94590701a, 0x214a420101a, 0x14b7520301a,
0x1d27740101a, 0x55404c8301a, 0x16a80208301a, 0x12540a68301a, 0x65402c8701a, 0x9540928701a, 0x6740d90301a, 0x12743490301a,
0xa940950701a, 0xc940590701a, 0x21482420101a, 0x14b43520301a, 0x1d243740101a, 0x54046ab01a, 0x644c80b01b, 0x2082080b01b,
0x54682d01b, 0x74280ed01b, 0x94d012d01b, 0xa49014d01b, 0xb4506d01b, 0x1252024d01b, 0x2174042d01b, 0x546a8d101b,
0x644c89301b, 0x94d29a101b, 0x2082082701b, 0x12524a4301b, 0x134a694501b, 0x129a501101b, 0xc89901701b, 0xa8d51a501b,
0x129a534501b, 0x1492924701b, 0x6404c800b01b, 0x208020800b01b, 0x5406a800d01b, 0xb4056800d01b, 0x5406a80d101b, 0x6404c809301b,
0x940d281a101b, 0x208020802701b, 0x124124824301b, 0x1340a6814501b, 0x1281a5001101b, 0xc8099001701b, 0xa80d501a501b, 0x1281a5034501b,
0x148129024701b, 0x6404c80000b01b, 0x20802080000b01b, 0x5406a80000d01b, 0xb405680000d01b, 0x5406a8000d101b, 0x6404c80009301b, 0x940d28001a101b,
0x20802080002701b, 0x12412480024301b, 0x1340a680014501b, 0x1281a500001101b, 0xc809900001701b, 0xa80d50001a501b, 0x1281a500034501b, 0x14812900024701b,
0x546a808301b, 0x2a35468701b, 0x742e850301b, 0x4a694d0701b, 0xa494920101b, 0xb4568a0301b, 0x12524a40101b, 0x10ba1740701b,
0x1300000038101b, 0x200000004901b, 0x4c0000000038101b, 0x1300000001800101b, 0x320ea50000301b, 0xe80e0c8000701c, 0x4150000d4301d, 0x1140007d7022,
0xa942c3980004025, 0x810ac8ad3e027, 0xb54e6802028, 0x10b5401ff000102a, 0xb5bea7800102a, 0x1680f4080001030, 0xfa7c23d8001033, 0x1007527d5490000034,
0xbdac19c03a, 0xdc800000ad2d03b, 0x32a948408001048, 0x74571600f3a6049, 0x200d4005ae835504a, 0x4600007a462eb04b, 0x640000022cab04c, 0x2680000154a1104d,
0xa41e948000104e, 0x17383f401118, 0xd9c14aa800007119, 0x3200d408000111a, 0x32000e4005cab11b, 0x10e80c128000111e, 0x4e40fa50000311f, 0x5407aa940d07121,
0xa8200adc12e83121, 0x1904053208001e44122, 0x12400001c990801123, 0x15500ceaa001a124, 0x27200d43125, 0x168c35203128, 0x8740289d1643a1129, 0x1d2ca68312a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0x3a00308000f4112b, 0xff8036f569f59a12b, 0x2928415630000112c, 0x805e8af3a2c12d, 0xa7c0a68312e, 0x9aea153425130, 0x1906a3541131, 0x92a1525425133,
0xf8aaaa16543ca82134, 0x800000ea6be993755507e545d0a135, 0x800000ea6be99955507e545d0a135, 0xf8aaaa1743ca82136, 0x1000007aaa98cab3aaa7ca82138, 0x20000001aabaa2cacaaa135, 0x118aaad5901aaa13a, 0x234000356c19550caca8f0aaa13b,
0xa402559080113c, 0x5e0820bc150213d, 0x46ab32d55955390556545555213e, 0x17954aeaad82baa2aaacaaa13e, 0x1954aeaad82baa2aaacaaa13e, 0x76402baa2aaacaaa13b, 0xfae8755e5e6baa2ecaaa13f, 0x7412baa2aaacaaa13f,
0x11ec7d505144, 0x20aaaacc82baa720aaca82145, 0x94dd9375c484147, 0x155595556aea9c82ab2b6aa754145, 0x9412baa2aaacaaa149, 0x412baa2aaacaaa149, 0x2340003f4155554aca87aaa14e, 0x9402baa2aaacaaa13b,
0x4000029ed15547ece13e, 0x94a9dd0a764c09d43151, 0x2b63590ed8e6bab6a5aaa153, 0x80005810810801157, 0x545b590ba1e5490e15c, 0x1978095505168, 0x80abaa2aaacaaa135, 0x8000b5d55556aea992ab2b6aa75413b,
0x4aaaa084c95d5f53aeaaa13b, 0x2baa2aaacaaa13b, 0x11a0002d755259551546a7d70e13f, 0x8d05d59141427145, 0x858aaaa1655c0c84149, 0x8000069ca116a2accaaa13f, 0x2a7acbcfa1e5490e14e, 0x2340005854ca7d535e5490e14e,
0x45b55550ba3d4fa1153, 0xdea98edea959d03170, 0x102f51aa5174, 0xce8b51aa5176, 0x2340005fbed9e554c6aabbe6aeaaa178, 0x40000394ca709a7aa4aeaaa14e, 0x4c59faa2aaacaaa14e, 0x8d0001610a6655459f53ebaee178,
0x100000e0dfccc8b3ea4aeaaa178, 0x459faa2aaacaaa135, 0x946abed432114e, 0x23d00d4317c, 0x855419080117d, 0x10ac2a6803180, 0x1186ab4b62bd41181, 0x36b3ab367099bab6aa5aa182,
0x2103b2a4ea801187, 0xda9564109a7aaeaaa70aaa182, 0x5f45e92b3a118a, 0x4aa484d3d57953aeaaa182, 0x5c649e57e7d4a118c, 0x116b27ab372a13e191, 0x200001d2484d3d57953aeaaa123, 0x9faa2aaacaaa123,
0x10f285643ca861135, 0x20f509e0bd421138, 0x201e43cace178, 0xf973a125543ca82182, 0x845597b033cafc84191, 0x44cbbaea8aaae1fca82182, 0x83c854b21e55da1192, 0x4205ef5455570fe54550ac191,
0x407aa2aaacaaa13b, 0x3aa2aaacaaa13b, 0x3ea0ac974b2a3d4fa113b, 0x1000c0000602694b280a197, 0x2000b505655775aaa2d5c270c13b, 0x171c5036ae1aeaaa13b, 0xb56906d01198, 0xf8aaaa3543ca8219b,
0x21200029e6575f4eaa679ca8219c, 0x1345036ae1aeaaa13b, 0x4516a2aaacaaa13b, 0x197bd50263929c8419c, 0xcbbaea9aaa15555590119d, 0x23b800154a119e, 0x40004cbc8c377995255543aa77eeaaaba119f, 0x1000008572ef32a90ca82776aeaaa5aa19f,
0x250000172f6b2a4c8bb6aeaaa5aa19f, 0x108bd0ba11a0, 0x4b9597b5bf0afacf656d54211a9, 0x250000172f6f7638bb6aeaab21aa19d, 0x250000172f6f76381b5b559b4aa19d, 0x25cac9a5b07656d4a119f, 0x10000064a4948011a9, 0x200001f2b2b2aa92a8fb2b6ab3211ac,
0x4a00002e5ec36381b5b559b4aa19d, 0x745ac92b2b211b4, 0x10000037147036b6aa350aaa19d, 0x400000615512aa0e56d431b8, 0x9400003e6555dd4d50272aeaaaaa51b8, 0x400003e6656381b5b559b4aa1ac, 0x2600000058011b9, 0x2000025f55756deaaa155555821ba,
0x214baaaa8d5d26d4fa11c6, 0x80000737d9d0ad95821c8, 0x1374a55642a02554211cd, 0x1050000aeb2aa1b7aa8ab36b6aaa3c1ba, 0xbecead8ed530c9c211c6, 0x477332a154325011ce, 0x6656381b5f59b550aa1ac, 0x4ae0f55071ba,
0xca52aaaa152543554211c6, 0x3a54aaaa855baaa587d54211ce, 0xf80537e3e8f411d0, 0x100007d0ed5554fd6deaa90d6d54211d2, 0x2168542d0a8031d3, 0x100001732ed7c8bb6aeaaa3aaa1d4, 0x9d2aaaa1500e56d54211d5, 0x194a555542a02554211d7,
0x2a63eca80051d8, 0x134a4a80154a11d9, 0x777555542a9bf1f655d554211da, 0x4a00002e65da38bb6aeaaa3aaa1d4, 0x106564a9bb5707655d554211db, 0x6c19555342a1e56d4a11dc, 0x100c2a6856c2841dc, 0xb9d65554955d505fce7d4a11dc,
0x332a72ea590a87f6aeaaaab211dc, 0xeeccaaa855376a04e55d554211df, 0x941955534b617d4a11e0, 0x9400005ccbb47036b6aa32aaa1d4, 0x8105954a4165411dc, 0x1000012eb2ed7c8bb6aeaaa3aaa170, 0x400004bacbc947036b6aa32aaa19b, 0x12ea555542a02554211d2,
0x128dd55542a9bf50aee98d554211e5, 0x3a54aaaaccab4a627d54211e8, 0x116a354005aaa1ea, 0x10b2a1654001ce1f0, 0x20000753fddd52fdacab4257124cacaaa1f0, 0x100eaa01f44aaa1f1, 0xaca55249555ea281001f3, 0x2aa950cc8215557a8a046ce1f3,
0x116eaad697ec0e24990c126, 0x20fd416982021081001f4, 0x5d65da38bb6a2cacaaa126, 0x2000002daaaa9daa95542a0e56d5421170, 0x4b02103e94841d1, 0x20116a2aaacaaa123, 0x193b71d8e2d4634aa126, 0x100000f2773a1415582170,
0x116a2aaacaaa19b, 0x8a7d0ba119d, 0x203d07a28f411ac, 0x2a2aaacaaa1d4, 0xa555542a9bb52b4ecdd554211f0, 0x416a9bb517ecde5411f3, 0x100001a555542a9bb5287ecdd554211f5, 0x80000daaaa154dda943f66eaaa17541f6,
0x86375555d9b05cbabbeeaaaab211f7, 0x8406a035431f9, 0x5d4000fa11fe, 0x4235aea9aa5201, 0x14a8529d755b1b80120d, 0x1d775555d9b05cbabbeeaaaab211f7, 0x41e9bf1f75f4120e, 0xeeaaaaecd82e5d5dd375555593e1f7,
0x20b5bf93f056d75e542120f, 0x200003dd5555d9b05cbaa9375555593e1f7, 0x4a0b2992801210, 0x415554aaa5fbd06541211, 0x200007ca9dcd8e5d549baaaaacbaee212, 0x200007ca9dcd8e5d69baaaaacbaee212, 0x40000f9531d8e5d69baaaaacbaee20f, 0x5c763975e2aaacaaa20f,
0x191f540801212, 0x80000db2a15b0d4a1fb37959f50aa23d, 0x940000b5555599b05cbaa9375555593e1f7, 0x32ab3363975526e1aacaaa1f6, 0x652d5550aab9c5282aa17541f7, 0x6554363975526e1aacaaa1f6, 0x654b63975e2aaacaaa123, 0x8000079d9d0ad555821f6,
0x248000059bead8e08f46390c1f7, 0x5363975e2aaacaaa123, 0x2480000eabab2ab61a8bf66eaaa5aa1f7, 0x4900001d5565755215507676aaba1243, 0x1240000755595775b7aa82bf676aaba1244, 0x80000f276a14a5a0982245, 0x4900001d5754361a975526eaab21aa1f7, 0x1280000eaaeeb2ab60b974766eaa53e244,
0x400003d6dcb63975526e3acaaa1f7, 0x80000e6faa14a5a0982244, 0x400003fdcb63975526e3acaaa1f7, 0x2000001a4363974c366eaaa13e246, 0x100005821595775d4954babbeeaaaba1249, 0x116e54280124a, 0x2000016bebf36397556e3acaaa24b, 0x10000161595770a4abefabbf6b3a124c,
0x4b2b2afb6928ed55564ee55542124d, 0x800005aca9abbda4abefabba6eaaaba124c, 0x12400003597577b4957df5526eaaaba124d, 0x100000f52bbfeac1558224e, 0x24800006b2eaef690aa975526eaaaba1252, 0x363975e2aaacaaa1f7, 0x677555575552551526eaaaba1246, 0x19083f2642124b,
0x2eef6aabaaa92a8a9375555d754246, 0x5dc2aabaaa92a8a9375555d754252, 0x2039590dcb8c7faf2aaa5253, 0x46eaaab2aab215f718d26eaaaab21254, 0x101caa55420f5e541255, 0x3af6aabb36a18c693755555975420d, 0x200003d955555d55fb53d718d26eaaaab21246, 0x200003d955555d55fb5f718d26eaaaab21246]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0xe95aa155590afbfabe832aab21256, 0x16aaacaaac855e5fd47faf2aab21256, 0x200003d3f555d9b1c7ea93755555975420d, 0x326755550aa4aa2a4dd55421246, 0x9abeaaaa8555fcaa2a4dd55421257, 0x84654940b5425b, 0x1000006014c87c10225c, 0x20000079539bb0d47ea937555559754260,
0xebdaaadbaa46e3f5fd7555559754261, 0x80e5529f175e541263, 0x820b541501ab21264, 0x400007a1555b7548dc7ea937555559754265, 0x80f529f175f41267, 0x200003d0aaadddf8dc7ea93755555975426a, 0x4900000ea63b1c7ea9375595935552260, 0x80001f2ab2ab630ab55526f2a750aa26b,
0x2d555955590afb8c7ba6eaaaab21254, 0x40000f95599b1c7ea937959f50aa254, 0x40030000011aaaaa8642551a76aa17a256, 0x100003e555ecd568276aa1752a256, 0x200007aaaabbadf8dc7ea937555559754265, 0x4000063b55550dfa47ea937959f50aa26a, 0x216a842d5080126b, 0x400005b55550dfa47ea937959f50aa26a,
0x40000f55550dfa47ea937959f50aa265, 0x40000f9550dfa47ea937959f50aa265, 0x2000036aaaa532b2494c95426a, 0x80001f2aa1b1c7ea937959f50aa254, 0xa96c705562aaacaaa254, 0xd89f32d421265, 0xa6c705e2aaacaaa254, 0x9200003cacaeaa5232ccfa126b,
0x4006480000f2b2bab638fd5276a7aa26c, 0x643611c150726d, 0x800c900001e7543638fd5276a7aa26c, 0x557de556e5e3f1555421272, 0x567dd75a51fa9bf41275, 0x1000017aaaaaaeef6950a8fd526faba1279, 0x100000b55553577754a8547ebba6faba1279, 0xacb52b2d480127c,
0x664aaabab2a94fa83afaba1285, 0x2500000eaaaa6ae1bf2a8fc3a6eaaaba1286, 0x252800006aaaa6ae1bf48fda6eaaaba1286, 0x800007a977f560aaed43287, 0x6c705e2aaacaaa272, 0x3a2f5f6b2b21286, 0x2704105e0e82288, 0x2a61752ce8fd5262cacaaa289,
0x200003e5676533ad5558228a, 0x80001eaaaba6ea59d1faa4ce352a295, 0x10382f074e7297, 0x1755d956e8fda76ba1aa29a, 0x2a1374ce8fd562aaacaaa289, 0x75a907fa528a, 0x25374ce8fde2aaacaaa289, 0x326794c807295,
0x81d5af34ea529a, 0x1240007933aa4a4698229f, 0x100f240007932eeaee6ea59db9584ce5a2a1, 0x4705e2aaacaaa289, 0xa5555655567555e5cb6ffaeaaaab212a9, 0x7755557557dd55e5cb6ffaeaaaab212a9, 0xeeaaaa85665555e5cb6ffaeaaaab211e5, 0x19501f1e5412ae,
0x200005acbfa9c8dfcb6e937959f50aa1e5, 0x1d04fc2a6ef6a54ea665411f5, 0x2fe59095a2832a9, 0x158cfc2a6ef6a54bba665411f5, 0x10caa03974fa12bd, 0x200005acbfad8dfcb6e937959f50aa1e5, 0x4057ae7e7eb21529575675f4a2be, 0x202bb93f3f5370a94b6e9379555f4a2be,
0x9532bb2a952bf675e5412bf, 0x3afeb637f28562aaacaaa1e5, 0x75fd6c6528562aaacaaa1e5, 0x9deaaaa856666e5cb6ffaeaaaab212be, 0x75fd6c728562aaacaaa1e5, 0x20b2a675f7fbd065412be, 0x42bb32d54afbfbae832aaa52c3, 0x490001e15d995550ad8fdcaba93755555f542c3,
0x5fd6c728562aaacaaa1e5, 0x5a12d55280123d, 0x20000065dd55553f5bb97f2facdd554212c3, 0x32a50641502b2a52c4, 0x10000032eecaa9faddc94ab6b375555593d22c3, 0x5fd6c72962aaacaaa1e5, 0x4900007cccaa85297bccfa12c3, 0x2480003e5565543632bde76b3a12c3,
0x10caaa01bccfa12c5, 0x8000010f5543632bdd262cacaaa2c3, 0x80000a77799990812d8fcfa12cb, 0xdbc32a80052cc, 0x1fd1f641516d50d412d4, 0x3230d655541516d50d412d7, 0x10bbbaaa9d95416f4b6aaba12d8, 0x4000007b3ab63296dd262cacaaa2cb,
0xaebacaaeaa4ce2a4dd554212d9, 0x4000007b3ab6396dd262cacaaa2cb, 0x3f3ab63a5413f5aaeaa2db, 0x5f55755292aabba867412dc, 0x75f6755292adba867412dd, 0x19299c2aa15deee7412df, 0x200000e2b4568012e1, 0x956c72962aaacaaa2cb,
0x92000137b32b2baa9496de76aaab212dc, 0x12400007b2aab2bab63296dd276aaab212dc, 0x2480000f55657755292d836aaab212dd, 0x920000f95553bd5b194b6e93b5555b4c2dc, 0x9200009f557bd5b194b6e93b5555b4c2df, 0x212ca802d012e3, 0x124000075553bd5b194b6e93b5555b4c2dc, 0xf9c0759072eb,
0x12400007557bd5b194b6e93b5555b4c2dc, 0x252400007557bd5b194b6f3b5555b4c2dc, 0x1240000655553bd5499cb7e13b5555b4c2dd, 0x24a8654329790975d554212df, 0x40000f06575dd426e5579096cdd554212ec, 0x32eaf0acaa52f21e5412f3, 0x124000075553bd50c99cb7e13b5555b4c2dd, 0x2529400007557bd5b1cb6f3b5555b4c2dc,
0x56c72962aaacaaa2dc, 0x17a9a102b2003eec132, 0x101d93bd955f775194b6f0cfcaec151, 0x15b14b5152a52dd, 0x204cae8132ba12ec, 0xb8ec72962aaacaaa151, 0x2a0d52ba16de772ab211e5, 0x1959b75d95296de62cacaaa20f,
0x1d9b75d95296de62cacaaa20f, 0x1240000bd90aec99cb6f2133adcacac2f4, 0x4000007857412d8372ab212f5, 0x2000003d9b75d9496de62cacaaa20f, 0xa6c72962aaacaaa123, 0x6c72962aaacaaa1f7, 0x2083a2acc9abd8ca37dfb4fcaec132, 0xb4f26675297975f4120f,
0x43d065565dd2a57975f412cb, 0x407415555977b1947ae933fcaec132, 0x10001c0d5953d7b1947ae933adcaec132, 0x2000038e353d72a954269822dc, 0x9400007d2b8d4f5c32a51bd86cdf412f4, 0x1d9d599559775d952bcbafaba12f6, 0x250001c0dd53d7b1947af33adcaec132, 0x4000071ee54dcd5d2674aecdf412f6,
0x2304933e90014c2fc, 0x800e0201fca9bbbaec99c7af33fcaec1f4, 0x400701035654f5d764ce3d7909fcadcaec1f4, 0x4000701d2b8d4f5c32671bdacc56a2fc, 0x5f5ec71e2aaacaaa132, 0x8dd55566554aa57975d554211f4, 0x3aeeaaaa1557f528f5e6eaaaab211f4, 0x1dd555599533a95ee9375555d754301,
0x100000d75953f533a95ee9375555d75430d, 0x2a0612d4130e, 0x800006baca9fadfa947af375555597541f4, 0x5f5c77ea51e2aaacaaa1f4, 0x5de5555542aafea51966eaaaab21253, 0x2aeba058330d, 0x1d9555550adfa947af37555559754252, 0x1d953797f52a9a283301,
0x75c77ea51e2aaacaaa1f4, 0x5c77ea51e2aaacaaa1f4, 0xb8ec651e2aaacaaa1f5, 0x3b3a599955d948f4baf2aa7252, 0x1d9d7755550aaeca47befaeaaaba1252, 0x254aa8655291e975e54126a, 0x75dd55542a1948f7c26eaaaba1252, 0x77555542a1948f7c26eaaaba1252,
0xb8ec71e2aaacaaa151, 0x103e83d04fa1252, 0x1500c200421301, 0x4000093852968264aaec310, 0x766dec651e822cacaaa312, 0x8405320fd82427313, 0x372fa7acca98dd613c7aba5314, 0x537ea51e2aaacaaa1f4,
0xa6c651e2aaacaaa1f4, 0x100003e555ed6768276aa1752a1f5, 0x8feaaa15d933bdd62aaacaaa256, 0x7d5542bb2671e822aaacaaa256, 0x7d642bb2671e822aaacaaa256, 0x1240007facaa4a5229822c3, 0x12920003c95d90a529284c54c312, 0x642bb2671e822aaacaaa256,
0x24800016aaaab2aa19338f7c26eaaaba12d9, 0xa6c71e2aaacaaa123, 0x9200003c86c238f5e67f4c1f4, 0x9200003ceaeaa523b04cfa11f5, 0x1555357d55f7528f47ef2aab21254, 0xaabbacab4a3d1a86541256, 0x555df54c3651e8d665554126b, 0x1002e974fa12d9,
0x400300000eaaaa6afaa9528f47a6eaab21aa254, 0xcbdeaa54a3d79fedaaaeaa254, 0x2000078749d1e843f3a126b, 0x197b0d8ca3d79fedaaaeaa254, 0x1915575655291e8fde54126a, 0x4000079055577546e91e8f4dd554126a, 0x6c71e2aaacaaa1f7, 0x2e1752cea565266acaaa254,
0x239d04aa90b5426a, 0x10c71e2aaacaaa26b, 0x471e2aaacaaa272, 0x2955dc84993707198, 0x52ab184993707289, 0x33a00d21289, 0x4a6954003ba12a1, 0x1f05dd14c08c7312,
0x2a7afa12bde6ebab21313, 0x169d24c8003314, 0x3a52aacee84a6046bba1315, 0x6e54f5f4256826ebab21316, 0xbbcfa1317, 0x19b01907319, 0x100000ea7afa128d375d593d2313, 0x2a7afa2bde6ebab2131a,
0x3a52aaceac8a6046bba131b, 0x128555675645303aebba131b, 0x1280000753d7d1469baeac9cace313, 0x4a00d2131a, 0x2a63d15ef375d59755231b, 0x101ee8a6075c7326, 0x105dded5566574095555d754327, 0x4fa53bd5555995023f255421328]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0xe94ecfd5542aee28ed5b2aaaba1315, 0x171811e2aaacaaa13b, 0x40007e832aaabab22bde6f2a750aa151, 0x10000146aaaefa2bde6f2a750aa151, 0x1001c00003cca9ba8d369746aa328, 0x9bca9baa45782f2f0aa32a, 0x400700001472aefa2bde7ea3550aa151, 0x8000f0aaaabab22bde6f2a750aa32c,
0x1000006aaaaefa2bde6f2a750aa32c, 0x100001c2aaaefa2bde6f2a750aa32c, 0x15d537548af05c70aa328, 0x2b6f2ba04cea70032f, 0x295d37577d15ce083332, 0x400700000f2aefa2bde7ea3550aa151, 0x10000707eaabaa077565276a53555232c, 0x2504cf2aa15012aaba1333,
0x2099e55665745782eaaaba1334, 0x12800003555595d15ef37559d3555232c, 0x25280000755595d15ef37559d3555232c, 0x10a9baa45782f2f0aa340, 0x9200001cdddcdd655dc53b3b50ed541346, 0x190e8af79fedaaaeaa151, 0x4a02aa01bba132c, 0x1001d5914142732f,
0x5556df4505a6eab2b21346, 0x800003d56df4505a6eab2b21348, 0x100000f3a6ea341558234a, 0x12400003cca9baa456abdc734b, 0x65f4055f73321351, 0x94a00001736fa282d3f555b90c348, 0x8000138fbeaaab2ba2b5556eaa535552354, 0x20000e099e5555654082abb555d3d2355,
0x200000eaaab2ba282d37559d35552354, 0x4a000016aab2ba282d37559d35552354, 0x4a000016ababa282d375595935552354, 0x14811e2aaacaaa123, 0x17500e590713b, 0x2001e120c85c1006151, 0x100001e5de7745796cdc1aaa348, 0x7dcba2bde6ea3caaa348,
0x200003cbbcee8a08ecdc1aaa354, 0x1000d1ce9d5dc732b2afe36bd57647aa151, 0x7de77451a62cacaaa151, 0x800007fb97451a62cacaaa348, 0x10eaa001f44aaa355, 0x8182aaaef6fa2bcbaeb270aaa198, 0x4fd90567565529ff9065412da, 0x98b34abbb6bff25641355,
0xecb5555756574569b82aaaba1355, 0xb55555dc3a2bcbaeaaa70aaa198, 0x655d4fa2bcbaeaaa70aaa198, 0x100000eaaaa6aeaefa2bdc36eab3a135a, 0x4900000eaaaa6aeaefa2bcf26eaaaba135a, 0x4900000eaaaa6aebba2bcf26eaaaba135a, 0xb7d740801360, 0x42a95b21026421362,
0x200003d5d4fa2bde76aa350aaa198, 0x2aab6ebba29bc76772ab21363, 0x800003d556dd774505a6eb2ab21368, 0x36b00d43369, 0x811e2aaacaaa198, 0x5f4655d358262cacaaa348, 0x36baaa4ae801368, 0x3a75552575df7523cace36a,
0x1585549080136b, 0x435552575df754a3cace36a, 0x10000006aaaa6331ae9abea8262cace36a, 0x4000000524aa93185a0980a36c, 0x42632aebde62cacaaa36d, 0x17822aaacaaa36e, 0xb87c5358262cacaaa348, 0x80000061555b9714d6ad3b49cace36f,
0x12dbed21370, 0x4900000b555bf14d6ad3b0c9aaace368, 0xe8d1e2aaacaaa123, 0x8d1e2aaacaaa123, 0x2a05d4c83368, 0x14c94cb280136a, 0x80000737d931ea94d8236f, 0xaa4e43801371,
0x6c7ab4b27e790aa36f, 0x400000002642721c1780a372, 0x105a87524eb21373, 0x11e2aaacaaa123, 0x1140fa119b, 0x20bcceb2136e, 0x2e023cd61aa3a0, 0x92f053a13a1,
0x4f96b41f42003a3, 0x75c352033a4, 0x4ab299280013a5, 0x200001cdf4dce7c70df72ab213a7, 0x4000039be9b99c70df72ab213a9, 0x200001e74dce7c70df72ab213a7, 0xce955279df6854213aa, 0x21a84c67612fcb7fa53ab,
0x838f3f59b90aa3a7, 0x179e554080013a9, 0x87264216d9023ab, 0x107c8ab332b929eb213d8, 0xeaa555dd6fd555493b052b213d9, 0x8000f577cbbadfaacb85e09823dc, 0x3ad95375bf55557eda9652a53df, 0x8000fb4bcbbadfaac9de09823e0,
0x40000179775390b21cceb213e0, 0x3ad953753bd950f56cb3aba53e1, 0x42a2c84025433e2, 0x437953753bd5550f56cb3aba53e3, 0x8a03e97207a1410, 0x47aa6ae955633b0432b21411, 0x1b0de083412, 0x752b2eeb7eaaaaf3a9652b213d9,
0x4000079775390b21cceb213d9, 0x1000005e5dd4def1e76b2b213dc, 0x216542ee9e10fa53df, 0xca9de75765425bd51c32a53e0, 0x10c6ba3dee9e106ba53e3, 0xf80d55012a5413, 0x200000bcbba98d1e76b2b213dc, 0x75b2a6ea77b20d6cb3abb213e0,
0x75b2a6ea77a3956cb3abb213e0, 0x752b276a7657bd4b3ab2b213e1, 0xea565dd4ec1bd4b3ab2b213e0, 0x403d4fd51ea53e1, 0x200003cbba98d1e76b2b213d9, 0x8915555d5ce6d543d9ab3a13dc, 0x1132a9d080013e0, 0x10fdea10053e3,
0x128ec2d2501411, 0x155903224d64002414, 0x22aaacaaa1d4, 0x250000002c55481415, 0x102b2a9480001416, 0x151aa2a94c5000154353, 0x21604205e40804417, 0x200071aa2a94c5000154353,
0x100000198c76aaaf215f3a7615aeaaa353, 0x20f5505c94fba1417, 0x80001658c76aaae35f3a7615aeaaa353, 0x372e02f995d995aeaaa353, 0x1d5592787521418, 0x10010c8792c27419, 0x8092a528f49d4a141a, 0x125436eaaa24ed554c6ab2b2141a,
0x15f93478341b, 0x3be5041e8341e, 0x2aaab2e154e76aaf72aaaab21426, 0x2aaab2e15676aaa772aaaab2141a, 0x2a734783426, 0x2b2b22d676aabb2aaaab2141a, 0x406aa87916a5427, 0xac85545aa7d5421aa439,
0x565dc5b6d5542aaab21aa41a, 0x11a809da8b2a5443, 0x52aaaae355126beaa77b2ab2156a, 0x36b2ae35516beaa7f2ab21aa56a, 0xcb808fa15953aeaaa353, 0xa555552aab799d4ceb2b2141a, 0x2eb2aa555906f32bab2b2b2141a, 0x36b2a95516beaa7eaaab21aa56a,
0x190121d51aaeaaa41a, 0xaaacaaa1d4, 0x46f210b8d3a027656a, 0x8ecbf25e8fdaa7656e, 0x100001c6eaaba71d747ffea76571, 0x80000e37555d196bbafffea76573, 0x2375509ce5951aa76577, 0x1280000c6eaaaab2d775d676aa1536573,
0x200000efeaa6a3531c336b3b5555957578, 0x1280000faeeaaaa6b31c3f3b3b555595361f0, 0x4a00002bacb83c13b559d32aa1f0, 0x114fa1571, 0xd8ea58564c75555976577, 0x2eb2f1eaaa69f5555976577, 0x372efa725eeb96a7656e, 0x45d4aaaa854aaa5072b6aa157578,
0x1000182aaaa6b6a6e6386195b559957578, 0x400005b97001f59d350aa1f0, 0xecc8a6300556e, 0xecaaa826a004577, 0x1055552aaa86d200578, 0x76655556a3861b3b555d5757a, 0x766541304ea354157d, 0x766555565861b3b555d5757a,
0x1d9354c7d972a557f, 0x952aaab2aab76a90c27555d57580, 0x12a555567dcfd29b5dbd5555957580, 0x4e955550a807b6aaba1584, 0x800007ccb80f3b559d3aa580, 0x10003e756a5eaac92aaab21588, 0x2008001f3a693f575f6aaab21589, 0x7765555542a948395b55995758a,
0x4072a9483df59d7590, 0x1995379537155a795b55995354591, 0x532aaaaa6b6a6b0a81b5b555595758a, 0x40000f97001f59d350aa1f0, 0x4a0003d414683580, 0xbebad5c5842df2aa589, 0x10e5dcd0ba1d53aeaaa353, 0xbeee85d68a7658a,
0xcb8a1d21d53aeaaa353, 0x5f552aae1546ff21f2aa591, 0x32e004aacaaa1f0, 0x646f2aab5196c9db55559536353, 0x100001d7de5556583b3b5555953656a, 0x1d9684d7dba31d541593, 0x6d61d55d501ab3a1595, 0x11a0bad50801596,
0x40000759959555afa47ddb5555957597, 0x200016120c85c10659e, 0x4a500002ced4d2583b3b555595365a4, 0x40001f2a50b4c74daccea55a5, 0x4a000059db80f3b559d32aa5a4, 0x2faa6952c3afb55559536353, 0xbea9a4055b555595365a7, 0x8001ef6ab52c3afb559d3aa5a8,
0x14db80c2015aa, 0x40002c1541908015ad, 0x100001f755654bb3aa0e56d215af, 0x1b0ea255415b0, 0x2000059dba4055b559d32aa5a7, 0x940000b3b7001b559d32aa5a4, 0x55642aaeaa0dfcceaaab215a7, 0x276e75571615dd559f2aa589]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x5ced52aae246ff21f2aa5a7, 0x12a853aaaaab9398db2ab215b2, 0x5cedc56b465999f2aa5a7, 0x87c3d571ab54215b3, 0x1340a192872045b4, 0x55642aae1566d4ceaaab215b5, 0x2a76a955713eaa7f2ab21aa5b5, 0x42aaa05d46aa555559575b8,
0x2e004aacaaa589, 0x9b32a32d4075a4, 0x4a500003e554e0db3b55559536573, 0x14c84e348015a7, 0x94a00007caa9d4033b555595365b9, 0xca81eb3a15ba, 0x326ebae5b4fa39d3c5bc, 0x800e00003e5642a763cf277321aa5c0,
0x4007000012eb327506a9d93b559d3aa5c1, 0x800e000025d64dcea1c6e53b559d3aa5c1, 0x471aa34da0825c4, 0x17d95db1cf42a3bb5599575c6, 0x800e000025d64dcea12e53b559d3aa5c1, 0x200003d64dd465b65761d75c9, 0x10019400004bac9b9d4033b559d3aa5c1, 0x800e00002d5664ea0d53b276ab21aa5cc,
0x37eab332baa6a3bcb836f2aba15cd, 0x84f326e751f4dcbb5555d3c5cd, 0x800e00002d564dcea48b3b559d3aa5cc, 0x400543c8b559d75ce, 0x4279937db51fcadb5555d3c5cd, 0x200007cc9d4033f59d350aa5b9, 0x400004b9daac073b5555953656a, 0x4900001ded54ea09b3b55559575bc,
0x94a000059daa9d4033b555595365c1, 0x2000025f65740b4fa39d365cc, 0x4721b1c3b2bb99953545cd, 0x4007000012fb27527c6fb276ab21aa5dd, 0x5f64ea1cd3f59d350aa5dd, 0xfc8a1d75df, 0xbec9d4033f59d350aa1e5, 0x100001e766ebb6387656399575c6,
0x400007e9bae815d3c65c5dd, 0x4c33ba87435dd5063c5e0, 0x2e01a00002d4ecdcea1cd3b5555d3c5c6, 0x553611ca59015e3, 0x45965a0f251d215e7, 0x100b2a949aa55aeaaa1575eb, 0x15d375db1cf42adb559d3c5e3, 0x13b099e168a3c5eb,
0x203214864201999575ed, 0x1555d9d5351a6d42ae53755599575ed, 0x55743e75435ee, 0x219555d9d5351a7c2ae53755599575ed, 0x8c055420728e19575ef, 0x1000024e15d37d5351a7c2ab3b559d3c5ed, 0x64ea019fee9aaeaa1e5, 0x4a500003e554e2cd3b55559536573,
0x326e7715ae1db559d3c5b9, 0x24a855f5c5683ad75c1, 0x4519baa450b7ef0aa32a, 0x1000015d664ee14d3f59d350aa5c6, 0x8d4014c835eb, 0x200002bacc9dc013f59d350aa5f1, 0x5cecdd52284abfdd70aa5f2, 0x1f7000015f6546e2b5c3a39d365f3,
0x4007000015f64ee14d3f59d350aa5c6, 0x800e00002bec9dc013f59d350aa5f1, 0x94a00001d54ee14d3b5555953656a, 0x6437a0d8015f2, 0x1243f258015f3, 0xaac9b9dc0a8b27ea570aa328, 0x5564dcee14d3f59d70aa328, 0x200003cecdd468765761d75b9,
0x80000fd37548aa90c6c5c9, 0xe966eaefa29b55be970aa5f8, 0x11d74dd5df450d67e970aa332, 0x83965a06ad1d215fc, 0x43b5a0fa1682601, 0x5c00000011d74def5c1d67e970aa332, 0x2000000492ef36eee3f9a7725aa607, 0x400700002f64ee14d3f59d350aa328,
0xcb8904ba1756a, 0x200001e1555d02954c9825b9, 0x800e00005ec9dc013f59d350aa328, 0x64e039fee9aaeaa1e5, 0xa657a004328, 0x67cc784ba957573, 0x940000148d552609b3b5555953542dd, 0x9200003cea864c1ac8a7eaab215c6,
0x4900001e655526d58d676aaab215f1, 0x4a00000b954fda63866d67f2a55a5, 0x94a00001d55261cd3b5555953542dd, 0x8e7f4b489d7545a5, 0x1000012fb2930fbb3b5555953545cc, 0x8e561cabb955953545cd, 0x200380000c0404b280a5f1, 0x4007000012fa6ebb261c6fb276ab21aa607,
0x1f9327c6fb3aaa157608, 0x8cdc3261cd3f59d350aa573, 0x8cdd261cd3f59d350aa573, 0x800e00002d74dede4cbd91c721aa5a5, 0xdb84f375435cc, 0x4007000016ba6e1932f66d676ab21aa5a5, 0x800e00002d74dd261c3b3b559d3aa5cd, 0x100001fa6e1b1c3b293b559d3c607,
0x800e00002d7643264f8c776ab21aa608, 0x800e00002d74dc3261cd3b559d3aa5a5, 0x200001e5261cd3f59d350aa2dd, 0x4007000019ba6ed77ab4b7e7aa573, 0x11a11b2a18ced64baaaab215a5, 0x21cc075075cd, 0x20000727652aed19a76aaab215a5, 0x200001e5224d3f59d350aa2dd,
0x1000007aaea814aa64ed43573, 0x400004bece8554a6c9545a5, 0x100194000064aecaec98e96d80a607, 0x86384ee545a947559d3c608, 0x800ca00002d74dd4a4f81b559d3aa607, 0x2003280000c95d94852a56d80a609, 0x10c709bea9b853f76bd5599575ef, 0x64069fee9aaeaa1e5,
0x10003c2ab52c3afb559d3aa2db, 0x575554a618f5b55559572dd, 0x575552618f5b55559572c4, 0x65554a618f5b555595354588, 0x65602fee9aaeaa2c4, 0x6407fee9aaeaa2c4, 0x491a00000e4ce835a5, 0x491fbba15a8,
0x100002caad76ba767565435ef, 0x12400003aaab5dafbbaabab2aa765ef, 0x200002e433ddca7faa750aa5ef, 0x400005c867bb943aa750aa5ef, 0x400005c834a1d59d350aa5ef, 0x5e550b5a99281607, 0x4e04c847552609, 0x3aaa1b4727eaa7f2ab21aa60e,
0x9574aae1ec996b2ab2160f, 0x400000fb21b4727eaa7f2ab21aa60e, 0x3aaa1b52a353f9559f2aa591, 0x4aae7ba8d4c6aaaab215b5, 0x3b21b476353f9559f2aa591, 0x5dd54368e4fd42b32ab21418, 0x248d00007b219f27eaab2b2aaab215b2, 0x5d40c6ea3559d55559575b5,
0x257952160e, 0x200007ec806c6a19559d32aa591, 0x2007aacaaa2c4, 0x1909d475d12b3a1591, 0xc84e5843db55559575a5, 0x200003c84ea3846393f909aaec5b2, 0x1552b65a12d75b5, 0x2aa13b8a7fafeb3aaaa13c5ef,
0x554277143afeb3aaaa13c60f, 0x1d0ca84a953b655ecfa1610, 0x155775536ddee6ddde4cfa1610, 0x4900001d55ecee2866c7276aaa13c60f, 0x100000f37d5396d2e982611, 0x21ecb3a16941ead21612, 0x3e7928b25001613, 0x13041e4e805615,
0x2480000f2f672c3229fcae9aaec5b2, 0x2480000f2f672c269fcae9aaec5b2, 0x490001a5ceaa42ac8a7eaab215c6, 0x860f5900ab2560f, 0x4900001d575524847e7676aaab215c6, 0x8e37515c6ba025c612, 0x155b7529fa57655de5aa5c616, 0x2aaeaea5257655de5ab21c617,
0x400003d55d5d4a4847e7b6aaaa1c618, 0xcdb99cfd29b79dd5d957619, 0xaa4ce171866d7aaaaa561b, 0x400003e6dcce148413b3b555595761c, 0x4900001d55ed248413b3b5555d3c5c6, 0x200003c85263a6f43fa561c, 0x4900001e5ed24843b3f555d70c5c6, 0x4900001e75524866c727eaab2161d,
0x155b752852195d9dd559d3c616, 0x437c06dbeaab2161e, 0x200001eab6ea50a4329d3b5555d3c616, 0x200001eab6e90a4329d3b5555d3c616, 0x200001eaaeae924329d3b5555d3c616, 0x4900001e5ed2486453f555d70c616, 0x4006480000f3aa931c7ebba76ba1aa26c, 0xf98e1905617,
0x2aaeaebf4aeeaaace83618, 0x1240000797b498eba6bfba7eb230aa26c, 0x89f31a5421619, 0x4900001e5ed26385df27eb230aa26c, 0x20000392aaf61ba4215498c21619, 0x2370d250161b, 0x80000e4aabdb5debbaabba76aa5c619, 0x490001e4cbdb5debbaabba7eab0c619,
0x800018108080161d, 0x65ec04269fee9aaeaa26c, 0x572f6ba104f42ab3b5599575b2, 0x4000079d50a52d2ac9825c6, 0xcdbab87d2a168a3c616, 0x55eeaeb2a107fcc1b559957619, 0x400007557b3afa7cf3b5555d3c616, 0x2ba7833ab27619,
0x40000797b3a8fe79fcae9aaec616, 0xcbd85df53fe6f3b5599575b2, 0x412ae81d3b6954361f, 0x1240000797b397e79fcae9aaec5b2, 0xcbdebb852550ce83616, 0x4f72cdbea8b5f750d5421622, 0x9200003cbd8dc29ff379fee9aaec616, 0x65ec0469fee9aaeaa26c,
0x131400169575b2, 0x89265ecab6ef083559957616, 0x1124c87436f49aa557622, 0x65ec069fee9aaeaa26c, 0x200003cbae54dd75aa152aa7cea5616, 0x400003e5dd492a81b5b5555957616, 0x49120007cbd808b5b5555957616, 0x65ec07fee9aaeaa26c,
0xaacaaa26c, 0x652aaaab5f483d75555d95616, 0xca555556a383d75555d95616, 0xdfa4b1a62cacaaa616, 0xdfa4b1e2cacaaa61c, 0x675dd5555a1483d755555995623, 0xdcbac91a6eaab211aa626, 0x2938d59685e095e15627]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x7dded554d61483d755555995623, 0x1bf031e2cacaaa623, 0x10701f59b730aa3a7, 0x3a0308f41626, 0x254caeedfa95fb3af2a195628, 0x100007876a6951c1d9baee9b9ace62a, 0x29480e62cacaaa616, 0x2948122cacaaa61c,
0x10647d00662c, 0x9b9dbac91a6f2b211aa333, 0x520022cacaaa126, 0x3a15555ae81f543333, 0x105592aaa842543623, 0x76655556a383b3755555995333, 0x3b33a577d2ef4bb29562d, 0x8195564d09b42b677ba162d,
0x1f480e62cacaaa1f0, 0x20000036a6951c1d9baee9b9ace315, 0x1480e62cacaaa1f0, 0x33a571940a195313, 0x148122cacaaa315, 0x94b2aab3b21483b3755555995334, 0x4b2aaaff21483b3755555995348, 0x4b2aaaff2483b3755555995616,
0x965554b21483b3755555995334, 0x1001e04ccb8e491a6f2b2130aa616, 0x1386c91a66acaaa254, 0x1000001b537db1c1d9baee9b9ace57f, 0x17f7f908114a19561c, 0x101e62cacaaa254, 0x15509329502b2a557f, 0xdba9fac8b25538d5541616,
0x20022cacaaa126, 0x4500d431df, 0x2550138ca53a7, 0x1590aa81fd5421aa616, 0x195013072a561c, 0x85543c96bab21628, 0x2002cacaaa62a, 0x4a0002d4146a8162e,
0x20e855542ae5861b3b555d5762f, 0x200003e95556a383b3b5555955562f, 0xf805291f47d7630, 0x7c555500fb7ba1631, 0x1d0aaaecbcdc847db3b555595757a, 0x80000f53b9531c85dc7b3b5555955557a, 0x4a00001d4d2583b3b55559555288, 0x105564a1483b3b5555955557a,
0x105564a483b3b5555955557a, 0x9400003a98183b3b55559555288, 0x1031a7acaaa288, 0x800a840d59d9562f, 0x2aae2ca67595995632, 0x11ec7d55633, 0x540cf53b59559d51aa634, 0xab54aaab60cd73ab2a5635,
0x101e7acaaa634, 0x2ab5f4a87f559d3aa635, 0x16aaacacacecea8e55bd5957636, 0x20aa9bacacecea8e55bd595752636, 0x400005aa9bacacecea8e55bd595752636, 0x800009753752eceab6f656c3a59e, 0x5d2348e51eebaeaa59e, 0x5d258e51eebaeaa2db,
0x29155566564a1507b6b3a159e, 0x82a1d09652035af, 0x54d612a8b5b55559555636, 0xb818b1eea9aeaa2db, 0x2006acaaa2db, 0x4eaaaa75f483d75555d95636, 0xad556be907a2cacaaa636, 0xbd56be907a2cacaaa636,
0x1552bbea5a7b3755555995637, 0x4f2e28ef4a62cacaaa638, 0x55634b4f662cacaaa63a, 0x82ad4aaa8035263b, 0x5eaa75d583b3797aeaa63c, 0x2aaaaefa2b4f66eab2b21346, 0x5542aee28eccb72aaaba163e, 0x2aaa17715a7b3755555995346,
0x5565b4f662cacaaa346, 0x4f25ff8262cacaaa637, 0x1001c00000675d5f8f26eaad1aa63c, 0xaacb68262cacaaa346, 0x675ebe96862cacaaa26b, 0x20038000079d3751a6075611aa2d8, 0xa9baa45687e790aa340, 0x205800003e5de575df52d04c6193a34b,
0xbc6968262cacaaa26b, 0x800e00003f4dcebab1a76aa371aa34b, 0x100000f3a6ea34e428236d, 0xbcb68262cacaaa26b, 0x491a50001612354390c2d8, 0x80000fd95904ad55582340, 0x8000242350a52d04cd5234b, 0xcdbbd5432148d3755555995334,
0x100000eaa93f4b4137559599352334, 0x2a0b704ed21348, 0x15056823cacaaa334, 0x4dd2a2b413fdb90aa34b, 0x4079200001e76527e96827eb211aa36d, 0x1096823cacaaa26b, 0xbc69683cacaaa2d8, 0xbcb683cacaaa334,
0x128000075559590a85552f57559db522c4, 0x219e555754aaa15549aaa13d234b, 0x5554ed642a152cdeefedcaeaa34b, 0x3290a5af1edb9aeaa2c4, 0x109683cacaaa26b, 0xf8ab332a9550981d795559952c4, 0x800058baab2a95509ac137555559952c4, 0x100003decebe9686f2b2130aa34b,
0x4ae34b4f662cacaaa36d, 0x42b723480136f, 0xac6968262cacaaa346, 0x112a7d9536d, 0x92a1d59d4981d75555599557f, 0x22f95435c9, 0x4696862cacaaa2d8, 0xa9bbf43ece83346,
0x80001ea6eae5d5b76eccea15346, 0x800e500003d4dd54cba3969ecd611aa346, 0x1931aa942515546d0434b, 0x4007280001eeea75d5b4f66eaab211aa57f, 0x4007280001eeea75d5b4faeaab211aa57f, 0x5b2a15956ce981d755555995636, 0x40000f7b3aeada7df59b730aa637, 0x54f493200555995638,
0x64ae5b4fa2cacaaa63a, 0x6565b4fa2cacaaa63a, 0x6e77454a862cacaaa198, 0x565b4fa2cacaaa198, 0x81d577577db5b6415555599557f, 0x2f77ab580163a, 0x1000007caa9abaeedada7d755555995355, 0x36eb725801363,
0x25b4fa2cacaaa355, 0x5d4fa157f, 0x1001c00000decebab0b6eaaa91aa637, 0x7e74b219563c, 0xfbadc5484a62cacaaa151, 0xacb6862cacaaa151, 0x1001c00003c955df451ee95c51aa198, 0x248000079553575dd1747f36eaaaba135a,
0x4b6862cacaaa123, 0x13000005801151, 0x4000000161b5975954580a2d8, 0x4000185953755f70a97ed6526eaaaab21315, 0x82aab2ab2a950ab6f655d5542119f, 0x800b00003d4dd54a14b4faeaab211aa19f, 0x800e500003d4dd54a4b4faeaab211aa19f, 0x55d54a7fba12b2a15315,
0x15d83acfa7d95334, 0x4007000005575537592ecb4fafa91aa346, 0x800e500003ddd54a4b4faeaab211aa19f, 0x20000003549953b7728541d980a315, 0x10e92523ee82346, 0x1164a9495280134b, 0x400380001ea6ea6172855b7b676ab21aa315, 0x80000002ed4dd4ce4b4f2aeaab211aa35a,
0x55b2b2baa950ab6ece55d554211db, 0x800700003d4dd4ce4b4faeaab211aa1db, 0x8f6bab22a801315, 0x800e500003ddd524b4faeaab211aa19f, 0x2b282545b4755d951db, 0x800000036554d5d4a14b4faeaab211aa35a, 0x800e00001e554d5d4a4b4faeaab211aa35a, 0x800000037d6d4a14b4fafb211aa636,
0x400700001eaeaea525a7db559b71aa35a, 0x80001ef6925a7df59b730aa19f, 0x800b00003ddd57cf216826eaab211aa2c4, 0x400580001eeeabe74b536eaab211aa2c4, 0x10aaaabbacab4a2ea86541256, 0x11a00001cababafcfa5a9b7955d95256, 0x255010dd4321275, 0x100003ded4a14b43f59b730aa256,
0x100003ded4a4b43f59b730aa256, 0x40000f53753b73a8542c9822c4, 0x200007bba9da9b8542ad4c9822c4, 0x100003decc2e63b5327ea3730c35a, 0x200018000f03aa61b15aaff76ad1aa372, 0x3253f3b143aa1d3b559995636, 0x1683cacaaa19f, 0x201cacaaa256,
0x24bc375dd9526b, 0xbc37559599526b, 0x800000bc9559599526b, 0x94271a554ecaaa1535a, 0x85547a46bab21372, 0x200000e1516db953bdd5b4c636, 0x85547ac2bab21637, 0x2e02c94390c63e,
0x5dd522b4ceb2b2b2a15640, 0x1000007d5516db95dd595b71c636, 0xab6cd903640, 0xcacaaa26b, 0x10a84c695d05d95636, 0x42532da7db559d51aa641, 0x17000000006721aa5db6aaba1642, 0x80000000a532da7db559d51aa641,
0x21518d2ba02195643, 0x42352da7db559d51aa5a5, 0x80000fd91aafa5a7db559d51aa597, 0xb800000006371552182643, 0x25b4fa6acaaa597, 0x8abaa755cb536bd70aa5a5, 0x42531a5a9bf59d530aa641, 0x15d0e99d5555957644,
0x3a00ecac83645, 0x200007855228f5742759555646, 0x100003c27714d69bf59d530aa198, 0x80009e4367595555c1, 0x100003c2532da9bf59d530aa5ef, 0x10aecaedfa4d69bb5555d51c5e3, 0xb80680000f3b929afa5a9bb5555d51c641, 0x400000002772531a5a9bf59d530aa32a,
0x3b21530acc3667bf59d70aa5c0, 0x4cb6866acaaa32a, 0x846a34b53639d530aa332, 0x100003c2352da9bf59d530aa198, 0x200001e4ee742b656bd75a5, 0x200380001470cacab75555e3bb559d3aa5c0, 0x12d4014c835c0, 0x4007000028e13759503e59bbb559d3aa5ef]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x965ab2a97c943555995555ce, 0x200380000f3b91aafa5a9bb559d51aa5f8, 0x4a00300001e772351a5a9bb559d51aa5f8, 0x4b6866acaaa123, 0x15555595925a53b3b55559555198, 0x1000003559595925a53b3f555d530c198, 0x100003c2a50a5a7b3f59d530aa198, 0x1555559590a855a5395b555595757a,
0x100003c2a50a5a7df59d530aa198, 0x100003c2a525a7df59d530aa198, 0x80048000a8234b, 0x41e948fbabd757a, 0x26725a7db559d51aa588, 0x80000f3b9529fa57743b5555d51c2dd, 0xb4fa6acaaa198, 0x2149fa5b21bb555595552dd,
0x400002e5740aeea64c6b0c588, 0x100003c2b2a6750aaeac956c6b0aa588, 0x40000f9550a52d2ac98259e, 0x200007ccacaa54aaebe6a393f59d70c1e5, 0x80001e1529fa5a9bf59d530aa1e5, 0x255d0a9bb555595552d8, 0x8a96866acaaa1e5, 0x2003800000caa7ab0b76b2a3a2d8,
0x1001c000006a15f5b5376ba11aa2d8, 0x6743e75432dd, 0x8d6866acaaa2d8, 0x16866acaaa332, 0x1280001808081588, 0x205acaaa59e, 0x21bcfb619575a5, 0x101b59595555ce,
0xb5e5dd5959955dd, 0x2000017aae954beb42a6e3cac5e3, 0x800005ea87d52e75f53b599553cac5e3, 0x100000bd57b5c953b599550bcac35a, 0x44acaaa35a, 0x1d554944caca815e3, 0x2aafff1c9faaacaceacdace418, 0x1000075096a5aaceeacaa9ace418,
0x2f7ea9738d5675215e3, 0xcaacab3a15ef, 0x10000750967aaceeacaa9ace418, 0x216b573ab3a15f8, 0xacaaa418, 0x56c2501835f8, 0x4aab2b2baaa9303aeb2ba1612, 0x4f264aa634a9faeaaaba163c,
0x40caab2684da5db5959d3641, 0x74995d0126421644, 0x4e6a383b3b5ecaaa1f0, 0x2b2baad3682eb2ba120f, 0x1b08cc794b0e641, 0x2153b5533981b3b95f50ac646, 0x4900000b7611c7af33faccac1f4, 0x248000f24aa14a522982647,
0x248003430b2a1531a54fb375555d70e648, 0x24800341eaab2a5499dde6faa764a, 0x49000016a153b93399c2537595d70e64a, 0x2506ae8132ba164d, 0x20ed5d5f72a99deca6f2aaa51a64e, 0x1594c9565529f6ae541660, 0x270215375d5f72afadaaa94de54134a, 0x3e6a3981b3b5accaaa1f7,
0x835d5654d3682faa734a, 0x26a3981b3b5accaaa1f7, 0x12400001ca854ee52a7d9bacaebb9ce34a, 0x4fa294dd7429d49b9329363c, 0x920000c1dd755df2b61749defab9cac646, 0x13b0bad507648, 0x4fa4a56554a9f506aaaa764a, 0x920000c1dd755df2b6749defab9cac646,
0x3e7d05d4a415554164e, 0x26a383b3b5accaaa1f0, 0x1061697d34af4baab0aaa1f7, 0x20c1abb2691c1555dd334a, 0x2a63483b3b5accaaa1f7, 0x279d9590654a3ecaaa34a, 0x263483b3b5accaaa1f7, 0x56564507aeab3a1646,
0x26583b3b5accaaa1f7, 0x26583db5accaaa1f7, 0xb876545d05c50aaa355, 0x1595dd508565b55559d3661, 0x565765542bb36b3b7ccaaa355, 0x139a8d3baebd7ccaaa593, 0x9a8cabb36b3b7ccaaa355, 0x1027747d0fba1593,
0x1f7f05d021847d93642, 0xc92a1595d0847ab3275959593661, 0xc86490dbd21662, 0x216dd65766423b799bd73dcaaa661, 0x1595d99083b3756dcaaa661, 0x2e1d992ecabadc50aaa67c, 0x920003cfb550a52b2b2a0982647, 0x26a383b3b7ccaaa1f0,
0x26a383db7ccaaa1b4, 0x860aaaad50801355, 0x400001d5419080167d, 0x20aaeaacaaab542184fba167e, 0x15baaaaa542eb399d5774ccaaa67f, 0x1000007552429095c52c680, 0x2a67283db7ccaaa67f, 0xca4c70c98f521681,
0x1f0c16540801682, 0x22c95018af5959593683, 0x2a6583db7ccaaa681, 0x26583db7ccaaa1b4, 0x22d4045aaa1f7, 0x1342a694b0e684, 0xeaf412801686, 0x21595954a95eea6e7af2aba16ab,
0x810eacaa54a7a119ebaeacbb9ce6ab, 0x9bab776415076b8, 0x124000030ebbd9cfd4c0d9baeacbb9ce6b8, 0x4272981b3b7ccaaa6b8, 0x2480000395d571855409d9dcaebcce6b9, 0x10215375954aeca83fb7ba16ba, 0x4a0d08132ba16bb, 0x13854a8aa57e97c136bc,
0x427283b3b7ccaaa24c, 0x200000033816aca8133b83f2a51a279, 0x19b3e5401a936b8, 0xf80f2a0165416b9, 0x8e04a6eb2a190cffaa832aa936bd, 0x10000000126ea190aa981b3b7ccaaa279, 0x2480000b577b28d41d9dcaebcce243, 0x4e04a6eba14ea657f293244,
0x20000a0eb2f6a6ea192aff996cdd55421245, 0xeb546a9800d4a1285, 0x42583b3b7ccaaa243, 0x2e7555d557f55d9087aeaaaba1244, 0x1b9351aec8bf6763caaa244, 0x15593518643b2997ece245, 0x190b90724d, 0x40555574cebb3f6b299559d3d2279,
0x2b2ab2675d9f3fd9dacfeec279, 0x92000d0b9d59550ca529d3bd59d3285, 0x4e057756552bb3e119ebaeacbb9ce2da, 0xb8d7645fb3b7ccaaa244, 0x9f645fb3b7ccaaa244, 0x13ec83b3b7ccaaa244, 0x2036eaaad508a93b5ecaaa249, 0x2aaa95508bf6763caaa254,
0x199552429955283279, 0xcaaa82a14aaaa947d2285, 0xca8351b8f2b2532da, 0x15556a845fb3b7ccaaa249, 0x1d01840eec354, 0x80f52907abd763c, 0x101bb5751aa85746b3b69ccaaa353, 0x2480001b6abb6a3283b3b5555957589,
0x2480001b73b6a3283b3b5555d3c589, 0x235283b3b7ccaaa353, 0x27283b3b7ccaaa244, 0x4072a939f17ecde5421249, 0xcaa4c70ee65421249, 0x19b1aa53353, 0x2700aaa81b282f2ad3589, 0x1555499c5fb37555559d3589,
0x101b755507543aaa9d5ecaaa1d7, 0x12c5fb3b7ccaaa1d7, 0x2aaab70861db555595932da, 0x107a507460caaa5bc, 0x32bfae5dd758362a, 0x2e583b3b7ccaaa6ab, 0x2583b3b7ccaaa6ba, 0x2f2167006ba,
0x13ed55542ad59552c2b6aaba11ce, 0x101b7956acc84ae15b5ecaaa126, 0x40007aaaaacb66554c0ca826bd, 0x200006aaab2a955955097e545d26bd, 0xcaa5566425f95b7ccaaa6bd, 0x25000007aabbae875543bb272aeaaaaa51b8, 0x1b739425fdb7ccaaa126, 0x1380655a1b572ad31b8,
0x201956ea8dab5555dd36bd, 0x1b73945fdb7ccaaa6be, 0x800f01d55554aa85aaa2ee9ece6bf, 0x173945fdb7ccaaa15c, 0x1123795dd995055455ecaaa1c6, 0xc81d55595d6aa875541559d3d21cd, 0x1b72c25fdb7ccaaa126, 0x32a146325415501aaa13f,
0x4e2532a4cf9fe540caaa13f, 0x1b72c5fdb7ccaaa126, 0x172c5fdb7ccaaa126, 0x2036eaaa9550aba52b6a91aaa1c6, 0x2e583db7ccaaa1cd, 0x2583db7ccaaa1b4, 0x4d4f165321d953244, 0x36e3528bf6763caaa24c,
0x36e348bf6763caaa24c, 0x36e58bf6763caaa243, 0x2b295508bf6763caaa244, 0x2e348bf6763caaa244, 0x2e58bf6763caaa1d7, 0x656fc2abed9d75555d953254, 0xbaba86bed9d75555d953254, 0x2e58bfb63caaa126,
0x5dc69076763caaa254, 0x920555012aad3635, 0x2aaa990861db5555955532da, 0x2aa26c004aaa590, 0xaaaaa642ba3c1267f, 0x13d9eaaaa009dd3681, 0x5c69076763caaa244, 0x2b27b0861db59595553642,
0x5cb07b63caaa1c6, 0x2348bfb63caaa126, 0x46907b63caaa157, 0x4b07b63caaa1b4, 0x800ea8b507aa71cd, 0x26af21483b37555559d32da, 0x2101f5543d9baaa5642, 0x13d87e84ad1432b21683,
0x2769483b3b5ecaaa24c, 0x19b3016a532da, 0x4c348bfb63caaa126, 0x80d9d452ca83aa5aaa13f, 0x986907b63caaa126, 0x129409d72a5324c, 0x2a6eba099dc17555559d320f, 0x2a7e1483d7555559d361e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x2a10a45fdb59529ec589, 0x5de9076763caaa61e, 0x815542594b555dd3647, 0x12825642568bab2b21661, 0x8a9076763caaa589, 0x8a907b63caaa6ab, 0x8d07b63caaa6be, 0x2000001eaa15518fecc4aaa6bf,
0x4103a8b34ea56c2, 0x260000068e433ad147aa6c6, 0x32f212a8bf67723aaa6bf, 0x100003c04948016c7, 0x1555992a8bf676aa3aaa246, 0x6c08bf6763caaa243, 0x107956423ee826bf, 0xd81076763caaa13f,
0x13402a90a805416cb, 0xd8107b63caaa6cd, 0x5c08bf6763caaa1d7, 0x10002c19d9366f5d764ce3086cc52aaa243, 0x40002e4a6c94dd7554ce3086cc52aaa243, 0xb81076763caaa13f, 0x64226499559d31d7, 0x2eab2483db59529ec243,
0x8107b63caaa13f, 0x107b63caaa243, 0xbbb8d20ecc0caaa638, 0xbb8d20ecc0caaa254, 0x1957b94a54f66bcaaa6d5, 0xef8a0836d8, 0xea9e03ad52fda8195bb326d9, 0xe80acaa5543f6b20eaace9ce2be,
0x6ec2a6864a5016d9, 0xc94f5ac82a192941ece6da, 0x2a681acaa55667ed44add9ce6da, 0x1954aacaaf8b6637caaa6f2, 0x9db8d20ecc0caaa126, 0x55556ee420ecc0caaa6f2, 0xea490c7a956f8, 0xd87b01fecc0caaa6fa,
0x2aaa6755b7076637caaa721, 0x5d5552aa1076637caaa73c, 0x5554ceaa1076637caaa721, 0x2aabf721076637caaa249, 0xd9eab6007daaa6f2, 0xeb8d20ecc0caaa126, 0xb8d20ecc0caaa244, 0x1055550caa840195249,
0xac8655420e540caaa254, 0x940ce9323d439d953638, 0x270c254508016ab, 0x4fa0aaaa0840a936d5, 0x75ee520f40caaa254, 0xbeb8c320f40caaa638, 0xeb8c320f40caaa638, 0x175971ceca9557411bbcaaa6da,
0x75c6907a37caaa6da, 0x65755533b2a571642721, 0xeb8d20f40caaa126, 0xb8d20f40caaa244, 0x232420e4cca638, 0x831d6a1908664fcc1df55dd36da, 0xbb9d60f40caaa13e, 0x4dec209799d9536da,
0x32a102165421721, 0x100b2a10165421741, 0x64eafa28333293742, 0x5aa02b3abaa996aac87d2743, 0x5642e393036637caaa742, 0x1fd01c13743, 0xebd820f40caaa742, 0xca80a5b2a195744,
0x402aaa3b5082aaeb662ecaaa73c, 0x20f516a0bd41746, 0x2a16ea4ea82bf662ecaaa6fa, 0xeb960f40caaa126, 0x21faa1568461df5997a13e, 0x209294e53ca16da, 0x36baa559087bea3aaa13e, 0x101aa102354216fa,
0x5cb087a37caaa13e, 0xd9a55d5d52aa8d3ba30fce73c, 0x20000000055d52aaaf8ba37caaa73c, 0x820d5d50efc83955dd3774, 0x5cb07a37caaa13e, 0x416baaad0c3ab95773c, 0x1b5d52ac83df959593774, 0x574ba5d7583775,
0x8000000e0f6eabaa1083d5eaafaa73c, 0x1551ae0f045aaa778, 0x129c3dd574a107663dcaaa77e, 0xb960f40caaa73c, 0xbe960f40caaa34a, 0x40321528064a1774, 0x2aa630ae83d79555995377e, 0x80d250981d79599953781,
0x13b85fa53783, 0x11960f40caaa77e, 0x1039654321877c13781, 0x8000071df26e6750eae9e3559953785, 0x36e63550e83dfd0a9eaa781, 0x11212a9d0801785, 0x1f1e8000c293786, 0x3eff0066420a159953787,
0x1d000a31aa153789, 0x9be12555590a54e39959953787, 0x195485544b866ec7d045aaa2d6, 0x32a999551279bb38766423ecaaa2e7, 0x674d0b83d547eeaa2ea, 0x80a58bfa37caaa2e7, 0x1340e52832aeed9555995378a, 0x8005efd855490baec8547d045aaa2c0,
0xa8000180808012d6, 0x8001feedd5490baec8547d045aaa56c, 0x1184001fa5378d, 0x1759951ad75412e80378e, 0x2001ba35bf2575d7642a709e34bcaaa2db, 0x5eb7e07b215384ea59b7caaa2c0, 0x1014b07a37caaa2c0, 0x100cb17f40caaa2db,
0x2600652832aeed955599532e7, 0xeda415c004aaa56c, 0x2731a82bbca11e5adaaa56c, 0xdd832a53787, 0x4b07a37caaa13e, 0x117a150aaeae83d73975955532c0, 0x960f40caaa13e, 0x1d01c132c0,
0xd9fb4a7822db, 0x402e40f9900372e7, 0x7c00ed50c1356c, 0x20f40caaa198, 0x2aeeae0a7564ccaaa1f4, 0x4297beed21781, 0x22f83baa9dca6d7ceca51abdaaa78a, 0x29df14eea3414293791,
0x22f83babdca6d7cdd4a51abdaaa78a, 0x1070e8ab05c3a1791, 0x14abc338004792, 0x19b0001aa53793, 0x40aeaf729154e4ccaaa78a, 0x107a645aaa794, 0x20007a540b2b2a4ca9553276a74c795, 0x205757b94a7564ccaaa254,
0x36eae0a7564ccaaa1f4, 0x36ea3a7564ccaaa254, 0x7497beed2178a, 0x4000078080801797, 0xf80aea521b563a798, 0x10a493183a1799, 0x10f5d5d90cbd5abd3aa79a, 0x4a0d0a403ba179b,
0x4027614c863bb5959d37a7, 0x153b0c86431ddaedd9eaa7ad, 0x84312709252aac127b1, 0x2776e990da4ccaaa7ad, 0x800000004a986aa10d662dfaa7b2, 0x1b264203cce7b3, 0x11abad508017b4, 0x6dd471e4ccaaa254,
0x1595d4c86477555559d37b2, 0x6c53f01252a90b0e7b5, 0x55657643296dbcaaacbbde64e, 0xccbaba653a1b70acbb9ce245, 0x32a76086477555559d320f, 0x1000001e654ee64294fbcaaacbbde1f0, 0x2eae0a7564ccaaa1d7, 0x5d5c11564ccaaa1f4,
0x1000007caaaaa55429dd5bb59529ec245, 0x5d471564ccaaa245, 0x1953b04323dacadd9ec20f, 0xaeaec8643eb25b0ecfaa7b2, 0x9d4d5c214b8233ccaaa1f0, 0x54d5c10c8e4ccaaa1f0, 0x65407cf3eec32a, 0x5d5c10c8e4ccaaa1f0,
0x42a7729bbb597fb5d2faa7b5, 0x155550836556daedd9eaa133, 0x10f5590ca6caadb5d9591a7b6, 0x9c00e5d0c137b7, 0x5d5c148e4ccaaa133, 0x5d5c11e4ccaaa133, 0x200000f995571aa85363bb5d29eaa1d7, 0x5d471e4ccaaa1d7,
0xf80fa04da0821f0, 0x36eea085bb5952fc1f4, 0x197b05c7abb59529ec20f, 0x400700001e177504efbb5d2faa245, 0x3321043eadb0dd9eaa5ed, 0x2f7297824ccaaa244, 0x80ab2ba9b503d59575e0, 0x84001fa537b5,
0x556565532197b95bbd5d32c7b8, 0xb940001dd937b9, 0x55674d280057ba, 0x20ad55555d084d4574eacac9ce7bc, 0x2d0a9babad2e7b3ae9b9cac7b8, 0x5ec17824ccaaa244, 0x4305555042055d937b8, 0x5ec11e4ccaaa133,
0x4900001ef6ee6185b3afb9cac244, 0x100001eab2b26308d375ddd35b9, 0x25f82aaae8a723d437bc, 0xf82aaae8a6aa2d55417bc, 0x20aaaba509aa8b5555dd37bc, 0x409528ea3d457bd, 0x80000f997730d3a1bb59529ec7bc, 0x1001c00007ccbb94277ddaefbfaa7be,
0xaa9450db6b4aa7bf, 0x100001eab3a6308657764d452c7c0, 0x5cb1e4ccaaa244, 0x40000000155319eb85a0980a5b9, 0x4b1e4ccaaa7be, 0xbdbdca42ddaeeaafaa7c0, 0x102b2a948017c2, 0x1d57b9485bb5d0a9eaa7c0,
0xb860f974877c3, 0x2eea6a32ab53372ea5327c4, 0x10000d0732e3ab532732ea5327c5, 0x42eae085bfd0a9eaa7c0, 0x3a0c990a5532e73cac7c5, 0x21596aa864a5017c6, 0x1680f408017c7, 0x6dd471f63caaa6bd]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x21acaaa9565529b2ca97d412d4, 0x219555d95954a6cae6a5b555dd32d4, 0x5d471f63caaa2d4, 0x40075a1b57ad3608, 0x494acaa5543f6b20eaace9ce2be, 0x178cf5500056cd, 0x46b2a95599fbd0dbeaace9ce2be, 0x2b2a9559997bd0dbeaadd9cac2be,
0x56552ab332e70dbeaadd9cac2be, 0x320ea537c5, 0xacaa55667ce1b7d5529cac2be, 0x26956552a5f6ae5417c8, 0xdba8e3c0caaa254, 0x19d375954aa8455beaace9ce2be, 0xba8e3c0caaa1d7, 0x100001ea76ee285bbd50a9cac2be,
0x2ab2ee3185bb5d0a9eaa5ed, 0x1537d53f08cdb59599536bd, 0x2ab2eea085bb5d0a9eaa20f, 0x80000000aaa6eee509dd37697a245, 0x5ddcb1f63caaa245, 0x10005016ab2ee618a1bb5950a9ec6bd, 0x4250b1dac32a537bc, 0x75cb1f63caaa20f,
0x2617010642932be, 0x200000009955908664cfb6f27fa51a2d4, 0x100000004caacaca86653a1b97d0afaa2d4, 0x54df54115721bcaaa2d4, 0x10aa8099725ed, 0x805ea66c0ac6bd, 0x87d7408017bc, 0x44aac95b2a2a877c0,
0x8b5dd54ceeaa66c0ac7c4, 0x10152aaf084399d55537c8, 0x5ddefc63c0caaa7c9, 0x2000000049210f5ee40aaa7ca, 0x47b99370ab42019727cc, 0xbbbd823c0caaa245, 0x1950a53b2b79d9f22d4, 0x80355555954cc854cf37e1ac7cc,
0x1132a15064aa017cd, 0x2aaabaa9997b59d59bf50bcac7ce, 0x5555755332dd5b9f50bcac7ce, 0xaaaaeaa645d5b9f50a9cac2d4, 0x1555d54ccafd6e40aaa7cc, 0x987552aab47aad799d55537ce, 0x75efc63c0caaa2d4, 0xaaa82130ec324caaa7c4,
0x5557542115721bcaaa7c9, 0xebd823c0caaa2d4, 0x80000002754df4c610b723daaa744, 0x5674c6115721bcaaa744, 0xeb963c0caaa744, 0x22655765aabb25017c4, 0x200003cfddc630b6750a9cac7c4, 0x32e10019727c9,
0xb963c0caaa244, 0x11d823c0caaa7c4, 0xaa965a1b6c1aa7c9, 0x5404c812555537cc, 0xbe963c0caaa363, 0x11963c0caaa7ca, 0x327336aa1d6a6c393a7cc, 0x963c0caaa7ce,
0xa4255908017cf, 0x1000001cab32557bcceb217d0, 0x9abdb823c0caaa7d1, 0x155375d97185b3afb9cac64e, 0xacaaccc85eebb5959d327d2, 0x195595599908a1bb5959d327d2, 0xaacaaccc85ea3bb5d2faa7d3, 0xbbdb823c0caaa64e,
0x5f57cf5283a17d2, 0x80001808108017d3, 0x230c16a537d4, 0x1770823c0caaa245, 0x276194bc7e2ecaaa795, 0x402e84ad143a157d5, 0x4eedc178fc0caaa795, 0x37332904b64bdaaa7ad,
0x2183fe42bbd77d6, 0x9ddb8207c0caaa254, 0x15559906ca5acadd9ec647, 0xaaaaccca5ef3b5d29eaa647, 0xac8652f040caaa1e5, 0x55432905e4ccaaa647, 0x10aaaecca6cea1bb5959555795, 0x1244aaaaccca6f429f959957b6,
0x170c1252a877d1, 0x10aaaaccc95415d5bf959555795, 0xedb8207c0caaa1e5, 0xe83843fa5254, 0xedb823c0caaa1e5, 0x372ab670b67daaa795, 0x5655547d506b2b217b6, 0x2f3dd2aaef2a5054f6caa0acbbde7d7,
0x2042aaab2aa0bedecacbdcafbdac7d7, 0x40000f0aaaacaa824edfcafbdac7d7, 0xe8411e4ccaaa133, 0x2aab2aa05bb5950afc7d7, 0x1d0823c0caaa795, 0x1b3016a537d7, 0x16823c0caaa7d8, 0x9a81fa537db,
0x8000f0152a942d04cea537dc, 0x11a3c0caaa7dd, 0x1000001cc6b2aa97bcec21aa7de, 0x10b823c0caaa7e2, 0x800000e6b733255b28d6cea1c7e3, 0x135b9994d946b6b29eaa7e3, 0x2909552056474c7ee, 0x5c17824ccaaa254,
0xb82f040caaa254, 0xb823c0caaa254, 0x823c0caaa332, 0x23c0caaa647, 0x207caaa7ad, 0x8dd4aa06a753cac7be, 0x250d5c04aaa7e3, 0x3a0ecac8037f1,
0x102192accacea5d552d4c7f2, 0x158b2501d6572937f3, 0x10765525755474847f6, 0x80c9555655541535599df529cac7f2, 0x37aea5551ea7529cac7f2, 0x2a5d4aa82037f6, 0x755754aaba551c0e7f7, 0x2b2a555287a56572937f8,
0x1955d52aa8f597952dac7f8, 0x321555401ce7fe, 0x119ea5254a01800, 0x201eb23eac84801, 0xb569f952a755542eb25794de802, 0x4d2b4252c0e803, 0xd83c0caaa7be, 0x26ce975325cce7f2,
0x4d6d5541e7529cac7f8, 0x2aa6eaaaa0f3acbb9ce802, 0x2aa6eaaaa0f3ace9ce802, 0x55ed5541e7529cac7f8, 0x2b2f9da0fa1682802, 0x200002d4c68c5b3acbcce3d9, 0x200003efe5e027529cac351, 0x11abaaaaab25bbdbf96fcce3d9,
0x2b2b32f01bd529cac3d9, 0x8059550032a57f8, 0x565665e027529cac3d9, 0x56765e027529cac3d9, 0x83c0caaa351, 0x89539edd42d001804, 0x6ed54de067529cac805, 0x75676764ef532e2ccac3aa,
0x32b237d301bd53cac3aa, 0x65646fa602753cac3aa, 0xaa9da80876ba1c809, 0x56753a6027529cac3aa, 0x49081b70525aab0e3d9, 0x8404ed5553a577550ceeacfce7f2, 0x199bf1b849b856c2bbcac80b, 0xac320c8754df6c9c29380c,
0xac3226557533b3aab6f3212a9cac80c, 0x20276aaaa5d054b29529cac7f2, 0x406eb2aa51eca55959d380c, 0xac3209540e975332149ce80d, 0x15864190b4ba13329380e, 0x2b0c899295674df54b3212a9cac80b, 0x40caaa3aa, 0x1004caaa7f2,
0x9c69c6caaa805, 0x92003ca02011ee3caaa80b, 0xb469ce3caaa632, 0x469ce3caaa632, 0x469c6caaa80b, 0x4f4af2e8380d, 0x800001a947749432ba1aa80e, 0x2aab6b20c96aaab2180f,
0x40001691de9d95d29eaa80f, 0x101caaa80f, 0xcf82fc080001810, 0x17770000ab2811, 0xb80c812, 0xdb40d2ab813, 0x22e816, 0x92e12d680001836,
0x1d0a8000274841, 0x410002c0b842, 0xdc8a5907843, 0x495292a52c6851, 0x16a8002ca0856, 0x2d3800240b857, 0x17d9540b859, 0x80f0a4eba9485b,
0x14832029041e0a85d, 0x4c000000058185e, 0xa5cd287861, 0x1096a683862, 0xeb53ad0da2863, 0x80e34da10a866, 0x3ba024ee8ba0d4686e, 0x10c9361c32003871,
0x1d280264802872, 0x320ea5003873, 0x150ac6f000876, 0x4204f5b5900a37b877, 0x26000007b42958655d40dd4a9a878, 0x99400001f57ee6dc6e750b9da82c3d878, 0x4c00003c6e33bb8dcea173b5005878, 0x980000000058187e,
0xba861880, 0x20000005974006c881, 0x4000000b2e8002882, 0x1d09405b9a883, 0x94d77deadaceaa57bf6bd7886, 0x2697567641483d0688c, 0x800000405ecb7aa173b5005878, 0xd80354a56282886,
0x3ae7a5a554a5628288c, 0xb47d0941a2b88d, 0x1b9725c6ae1c85552b758488e, 0x233dee55c3550aaa560a8288c, 0x6f4b0e8cf2150ee01891, 0x297baa98d4952ab4158a0a892, 0xd82350a5ad6801893, 0x3766bdaaabe9d56655ab054179a892]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x80bdaaabe9d5665552b054179a88c, 0x80bdaaabe86d4df55215d479a892, 0x12f42e83dd0289e, 0x405fd5a15599554b532d7bb8a6, 0x4e587467550aaa562828b1, 0xa565f01d51639ff74bb8b6, 0x14afded65c39995535dcc72d74bb8b6, 0x80bdaaabe86d4df55216c79a8be,
0x800000405edfaa173b5005878, 0x83dbf54329000878, 0x1146aa8c1, 0x80000045acdbf41a1838c2, 0x4a3ab9faaa77c6a2c73e6bb8c3, 0x8a7d90014138c4, 0x8b59bd1ebf8d42a64c7b8c6, 0x40000022d66dfafe3502838d1,
0x45acde8f4b3f23ba5d45d034, 0x8667d900140b8d7, 0x104c00160ab8d8, 0x8b59bd1e967e415d45d034, 0x6cd21380c806e78d9, 0x449ac8d53ba55552874bf7bb8da, 0x20000011f36fd7f9b50058db, 0x255769f6401c8ec4ca8dc,
0x80009952807a18dd, 0x290dc215bd2cdf8102e8dc, 0x1487b65bd2cde98102e8dc, 0x1164a2cac7018de, 0x65426a86b078df, 0x10171acdbee95656b078df, 0xaa940d5828e0, 0x1487b65bd2cde9802e8dc,
0x20000003f40059c8df, 0x290f6cb7a59bd30008dc, 0xb80000e549cd18e1, 0x1012a02c992a4e154eb8e2, 0x1176ca73a5939803d8e3, 0x2b676eb8e4, 0x400000d791b2ee0a57181eb8e5, 0x22f6cb7a59b9530008e5,
0x405c6afa3d049518562b8e6, 0x80b9cc2fba081f028e7, 0x8b77f557d1e8249c2b74e8e6, 0x8b72aa8dcaa67026bbfd2dbb8e8, 0x22ddfd55f472a675525b6b74e8e8, 0x405c6a6ba3d6aa4aa018e9, 0x45bb9df75f5aa3ba6c14e8e2, 0xa5c00075e434e8ea,
0x42aa495554c7b2a67552dcb26b74e8eb, 0x8b773beebca99d5416c14e8e2, 0x5546ac9f37ebbddf4accce9a8e8, 0x8b776eebfcdca9802e8eb, 0x22f6dfa59b9530008eb, 0x40000022ddefc3a0ab504d8ec, 0x6fc374964ba50038ed, 0x200000116ef7e177795699ea018ee,
0x200000116ef7e1d795699ea018ee, 0x741e60828ef, 0x200000138ae10e9bb8f2678950ceb8f0, 0x940000022dc21fd1e4cf05bb8f0, 0xa64ae0f55848f1, 0xcaa8d570028f2, 0x4a00000116ef6fd7952aa99e038ee, 0x47006aec5ba8f0,
0x116efeaaa0ca554cd5d80a8f3, 0x22f6dfa59b970008ee, 0x9557ee35308e566404b6b7bb8f4, 0x22ddef47af2a7eaae6aec4e88c, 0x45bbde8f5e54fd55cd5d8288c, 0x2e75fd1d5cf55848b6, 0x200000116ef6fd18555cf06d8b6, 0xa55ef5848f4,
0x200000116ef6fd7953f557180188c, 0x1298ae148012a158b6, 0x8bdb7e966fcb05e8f5, 0x9c0544aac255ab8f6, 0x117b6fd2cdf96038f5, 0x42aa0ff6ce4b8f6, 0x22f6dfa59bf00088c, 0x6fc550e8dc29554e94ecdcb4bb8dc,
0x6c1abdca8dcaa7eaa95aec4bb8dc, 0x46abdca8df7e6d41aec4ca8dc, 0x8d57f554efcaba8903b9a8ee, 0x8d57b5554efcda855281b9a8a6, 0x46abde8f5fe6d436c4e8a6, 0x11aae4bbbfcd8955848dc, 0x1b6ad2500018f5, 0x2355c6a35fdbb548018f7,
0x11aa19509befcda8377828f8, 0x46abdaaaaf8d5542abf6b054179a88e, 0x41edfa59bf00088c, 0x1494a1765afe38dd479a88e, 0xa4a56a765afef91d80a88e, 0x40000031aad5f777954a8542d828a6, 0x83eee508b71d828b1, 0x825aaadd806e018dc,
0xd8357bdf5777970ba42d8288e, 0x2d0f4259d6c8a29a8a6, 0x492abdaaaa977e65c9b5d80a8f7, 0x46abdaaaaecefccb835d80a8f7, 0x8d57b55509befccb835d80a8f7, 0x4e5e90eb8693c6018f8, 0x3619432500018f9, 0x6de6350eb8c2a507c6018f8,
0x5abeee508b4d828fa, 0x8d57bd1bbbfccb86d8288e, 0x20000011aaf6fd7f99700588e, 0x2f31fdaaaa82a50417068f7, 0x1d1a87dd66652a50417068f8, 0x3e5495429480ade2b8fb, 0xa94172e3848fc, 0x2a506bbc864a75d8fd,
0x4929ebaaaaac9555432556a6c5a9a8f8, 0x10000de4a85541ff7eeb6e5ba8fe, 0x10000de1baacaaa83fefdd425ba8fe, 0x4929ebaaaaac97e7ca0a6c5a9a8f8, 0x469ebaaaaac97e7ca0a6c5a9a8f8, 0x11a7fab325dbf2a8018fd, 0x2341656d6caa094eb8fe, 0x1750aa1ff0ce95c7a31b8ff,
0x2684e55d525950b54aeefeef1beb900, 0x10000008d39b69ebfcf9406d8f8, 0x154940a3bb8fd, 0x201ec4ac900, 0xe802082901, 0x46fdeade553eea16c71e902, 0x20000011a736f597f9f2803903, 0x402000023455b777950c955a03904,
0x201000011a2adbbbcadf955a03904, 0x2341656d6caa0ec849a905, 0x20000011b76fd7f99700588e, 0x1006b96c5ba8f8, 0x5209e8d5214c89122b902, 0xcea5f7e434bb903, 0x10000008bdb7ebca9fc95e048e6, 0x4333abb9283904,
0xaa4290e8e5d5fe45bb906, 0x24a6414cbc106907, 0x8f467e6f26a64c24e906, 0x33a1e6bb908, 0x45ede8f7d4fcdc2a6c4e902, 0x40000022ddec7ba0f06d8ec, 0x83dbf4b2e13000906, 0x83dbf4b2e30008e6,
0x800000585d7d915404d902, 0x1000000b0baf2b212a801906, 0x8bd3beebca99d5416c14e909, 0x45ede8f5e54ceabaa15d44e90a, 0x6cc00162b90b, 0x4e19ede8f5e54ceaa0b7e5e90c, 0x1000000893db7ebca99d543425e90c, 0x45ede8f5e54ceaab0aec4e909,
0x4f95909415d4ca96426e4b90d, 0x10e9772b36fb2a955d054b27e6e4b90d, 0x200000117b6fd79530baa8403e8e9, 0x83dbf4b29000034, 0x40000022f6c7ba0f06d878, 0x22f6dfa5040ec5d878, 0x22f6dfa504345d8e3, 0x10000001dabb380e828e6,
0xd9f4162b8e9, 0xbda1b75d1fc3fd7e8ec, 0x45efaa8dd6eba25eb7bb8ec, 0x80000045edbf5fef460aec4e906, 0x1000000a43db7bbbfdcac9a182909, 0x10000009c559b0febe99e6c144bb8d1, 0x10000008bdb0febe9de8c30c4bb8d1, 0x80000045edbf5f4ef462ec4e8d1,
0x5ed49abe9410c4bb8db, 0x22f6dfa53d86828c2, 0x3a5b3e8028d1, 0x14aa45698e018db, 0x2aa1aeb964ce4b8e3, 0x14b56eab238cb27f2a2b8e3, 0x10c964aeeab238cb7f2a2b8e3, 0x3b21ed86ce71b8ec,
0x1bbd1e95d75216c4e906, 0x8d05d796b801909, 0xca40b0cbd60190a, 0x3ef29a50f490c, 0x236ed5546fba6afa3704b6b7bb90d, 0x11a0ba6afbeea097bb90e, 0x41edfa53d802e8c2, 0x4680ecf6a0975ab906,
0x46954d592e84b280a90d, 0x11a55032ef3f2e0d945ba90e, 0x107b555187cef6e5c15819a892, 0x235432a31acec9dc1584891, 0x8dbb5551bcef6e5c15819a892, 0x432529566536e10790f, 0x4000001e355dd6543ef6aeba3704aebe37b90f, 0xa492a949516902910,
0x8dbbd1d9ddbaaaaa9560a8a0911, 0xa9fa8bb6f2ab212bba9c7a5912, 0x236ef47676eaeaaaa95add45d911, 0x9edaa1934b2a96d8e6ab912, 0x3ab0952aaa41507913, 0x83dbf4a7b000892, 0x4e3a5492acd8fc1028c2, 0x12864a90f,
0x20f6fd2bef803d911, 0x2354aa52ceacb7c7bf9577b8c2, 0x4042d3d79d596f8f7e34e8c2, 0x41edfa57df0008c2, 0x14941692e914, 0x46a9d1b8296c332bb915, 0x202f6aaa9d59d9d0d9767b79a916, 0x41ef47aeb3b3a10b27e34e917,
0x107b5554eacece86ef4b67b79a916, 0x547aaae94b2172ce0918, 0x66e553aaabb3ad295d7c6a0918, 0x41ef47afa6af261b0b7e72e915, 0x8dba992805918, 0x83de8f5f4d5e4d616c52e915, 0x20f72a37d597796825b95f7bb919, 0x41ef47aeb3b3a10c727e5e917,
0x405ef47aeb3b3a10b7e5e8dc, 0x83de8f5f4d5e4d616c4e8dc, 0x2a3d4a50011915, 0x83dbf4a3f00088c, 0x8000000fd7b5406d8dc, 0x8000001edfae376a80390e, 0x76401b96ce93916, 0x3372a9d5282296ce90b917]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x83dbf4a0803d878, 0x107b7e941000034, 0x8000001edfa5b70802e878, 0x4000000f6fd2d9ec05e8b1, 0x1295e5182a53917, 0x2095554baaabb3a104b7f2a532919, 0x8195554baaabb3a104b6b3cbb919, 0x40dfd553aaabb3a104b6b7bb91a,
0x21a81955000591b, 0x4067d54552ce8403bb91c, 0x427d553aaa19d3f04b6b7bb91a, 0x219806bab2d1ffa591c, 0x4505a831ecea31b91d, 0x10a83f342591e, 0x1497a14eaaeacc97c7bfd7bb91d, 0xae42a9a15900791f,
0xa97c9092ab2aa78fd7bb920, 0x213eaa37dfb9f9704b6b7bb918, 0x8000001edfa5b3802e878, 0x157805d50058b1, 0xb40fd00ba58e3, 0x4fa04eea80ba58e6, 0x10f0a42ba76a9f19532a2b918, 0x11aa41d51c7bdf7bb91a,
0x848d46e15d3b54f8cb6b7bb918, 0x20f5285775521ba2b91a, 0x10c2ca9421d5480191d, 0x109f551b86dcfc496c4b9a918, 0x2080008ec4bb91a, 0x4fa91dac8ad00a12b91d, 0x4348ed554a168050ceb920, 0x10cbb55528476d0bf7bb920,
0x14d9cbeaa50b5a16fc0b921, 0x138718f6daa90b7e5e921, 0x21a31ed8ed5216c4e920, 0x97c6a942d6801922, 0x849d7f6dadf1ec4e922, 0x4d29af28ec4bb923, 0x20000387eaa423b549d94b7e5b9a924, 0x1026001fa2b925,
0x402caa0f92a806926, 0x805955000032a5927, 0x80000e07aaaaa190aabade9f9bcb7e5b9a924, 0x3b605acc9aa34928, 0x11e12aa5590801929, 0x40000037b403055629a92a, 0x13a8000dd4b92b, 0x80000e375d5554ce01b96cea29a92c,
0x20000384baaaa99c2aaeb7a7e096c4b9a92c, 0x5603a8ff2bf3bd1e92d, 0x15b8555526ace8fd54361b7bb92d, 0x426f47b6aaeb7a7e16c4e923, 0x656b592800592c, 0x469d5546e554cebdcb6b7bb903, 0x5c48520aaa643e0ac9192d, 0x478556521554ceaadcb7e6ea2b92d,
0xec8ece4b92e, 0x22ac254280192f, 0x8000f01aaa8dc2aa99d55b96c4b9a903, 0x849d7dded5c2f6a6fc0b8fa, 0x22a42d5a571be5bb92d, 0x4e1ed2bd937e5bb930, 0x2342d5a57077e5bb92d, 0x10000003dbf4a0a800e8fa,
0xa42fba4805903, 0x4067e54a92540267b930, 0x10938f7d5326ea0a6c4e931, 0x109f551badcfc496c4b9a932, 0x8000001edfa506406e922, 0x10000003dbf4a0802e930, 0x74a0e802931, 0x43684aaa64209d93932,
0x20077def64ec06d933, 0x2ddd7494d5584934, 0x36fdf757d93000935, 0x36fdf7bd93000933, 0x213ea05dd7523d62b935, 0x36fdf7bdb000892, 0x213ea7b955b796adcb7e6a9a933, 0x86d484baa96801935,
0x426f47af2eaf2770b7e6ab933, 0x1254a695faf2d936, 0x80000784dbf5e54d5e5a1a6d933, 0x6e5463494577b1412937, 0x100000f09b7ebca9ab8a1a6d90e, 0x6dfbeeae700090e, 0x5d644beca0d933, 0xa4952c89784937,
0x6dfbef67000892, 0x11f7eaa6bd2c94dc1035b8db, 0xdbf4b670008db, 0x4786a99c6e0f7b8dc, 0xdac8bb7e1d0bb95c665d90e, 0x47ddac8b2aebe1552bb95c66ab90e, 0x107c020403a0ab91c, 0x82d4847a09407938,
0x47ddac8c7eabe92bb95c7a0ab90e, 0x897bf918e54d4655176e3cab939, 0x1b0952a100022b93a, 0x11cab76a252550bf4eb93b, 0x84dac8c7eabe95b96c5a9a90e, 0x8a75bb95165cb56abc15ab93c, 0x11cab76a252550bf77b93b, 0x45addaaa8b2a6a34b55eb75ab93b,
0x1683d20393c, 0xbd5537f3363d71a5407938, 0x8fbb55518e54d4696a96d60ab938, 0x290ccfb206ca8f5ab93b, 0xdbf4aad00090e, 0x22fdbbbea6e14b556f75ab8e6, 0x109f5d1742b5d95e0d938, 0x22fef47bea6e1496556f75ab8e6,
0x8bfbd1efa9b85216c5ab8e6, 0x1f021aa94801938, 0x2ef20000c9193b, 0x1b7e941000034, 0xe803eb8db, 0x24840e0d8018e6, 0x411a40b93d, 0x20000003f4006c93e,
0x964166e93f, 0x10b5691a40b940, 0x1bf0c2d001941, 0x540eaa809a506d942, 0x2500000002f4044d943, 0xca9866264a18162944, 0xca9866264a01a2945, 0x4c5132506c14d822945,
0xe940006c34ba946, 0x45132506c14d82945, 0x36a6b374ab9cdc2a6800b947, 0x8a1ce4a0d82182948, 0x8a264a0d82182945, 0x83af06d948, 0x8a264a0d8203945, 0x4a6e15dc14ba949,
0x94a619e4752d94a, 0x4000001d281cdcdd94dda28194b, 0x1000001c51323294c33e8294c, 0x203f4b207592c801b94d, 0x45132594b8a0394c, 0x451325949606294e, 0x16a94a305954679edd94f, 0x40045001e42fd90b950,
0x36a6e594aaa4db2995aaa8cf4ab94f, 0x45132594960394c, 0x4900001e2899b2cf96186194f, 0x8a264a09603945, 0x74a08781931, 0x107405ab94f, 0x159282ad373836f1c14ba951, 0x4a6e17414a9a952,
0xca7c29481953, 0x1144c941000954, 0x74a07250f4046b955, 0x15372c86aa942a29e474ab956, 0x43313251c551c81b956, 0x10cc4cfb85aac57b944, 0xa9ae52af708324875eab957, 0x543b22dced491554729fb1b958,
0x4512e6500747b945, 0x4513253c06b944, 0x1d280003aa945, 0x1144c94000944, 0x1144c80802956, 0x20000038a266ca018212957, 0x8a265e0803957, 0xa9b9652a2c8764d95183ab958,
0x8a0a644b80a1947, 0x8a0a64780a1947, 0x13000007e94000d4ba958, 0x8a264780a1947, 0x128000017601e5404ab959, 0xdbb41e5900195a, 0x8a2647803947, 0x24800009d281aa8002957,
0x8000003a50b26b2736824495b, 0x8ae102102c72ab95c, 0x1f0cc4c85000957, 0x80000003e770a5211dc052ab95b, 0x400001efca6a2bf5747e00addab95d, 0x402000002f6199c6e49b65c0152ab95b, 0x10cc14c8500095b, 0x10cc4c85000957,
0x5400045ab95b, 0x36a6b37ab4134047a95c, 0x19d29a9be7e11dc047a95d, 0x1144c85000954, 0x1144c8002954, 0x8000006aaa59172702c7b956, 0x13405ab95c, 0x1d282e2800295d,
0x74b62640047b956, 0xe940d5400c6b959, 0x74a0e83c160ab95e, 0x74aa3e400c6b95f, 0x4a00000001c044d943, 0xac941501c05ab960, 0x1d29a85eabdd4054ab961, 0x7d435a9a134047a962,
0x21b1c295001963, 0x15929aad5ef03414a9a961, 0x8000003a5039b929dda28194b, 0x74a0723325c046b931, 0x5554ae36460046b931, 0x74b6264007b931, 0x800005ab652a2ee7e41c14a9a94b, 0x2000016aa994a87b580a1a9a951,
0x29903ba8069b4ab955, 0x6cf2000a9864733d956, 0xd9e52ad17540aa8e4733ab961, 0x2ae794ab53a11bd5472db4ab961, 0x2aa6794a80ac3521a9a962, 0x16cb449badc51414a9a964, 0x100000b554ca545d9c3c14a9a965, 0x653eb4f81966,
0x400002d54cf29501580a1a9a951, 0x10000000585dc0414ba962, 0x9e84fa5003964, 0x8362656002b951, 0x7cc06a4807955, 0x8674c01874da9a961, 0x1b3d9d4ddfcdc20940e1a9a967, 0x4000000210972596aa85e02968]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x1064a6bf81969, 0xe9de4abb259d008f521ab96a, 0x83625ccb23000b968, 0x2500000000c044ab96a, 0xd9cdcb51f3a03feb96b, 0xd9cdcb50d533a0bd5b96b, 0xc81b3a0a8c5b52ab96c, 0x1569ba56640d951813d96d,
0x55cf2959299d533a9950e1a9a961, 0x2000000ab9e52b273ab8ca2bd21a9a961, 0x836264b23000b96b, 0x2000016aa994a8bb01414a9a965, 0x836264ab000b965, 0x10000120d899b4ab4106b96c, 0x836264a4801b944, 0x3260a64007b94b,
0x1573ca564e0a862bd21a9a952, 0x41b1323c506b952, 0x8362647800b947, 0xa523544ab961, 0x100000bb3ca46a9a8ef0ce1a9a965, 0x124034d96c, 0xab85cdd2a2c84d7f94ca39a96e, 0x1933d9d5ef30905a9a965,
0x3213bad9047e7b4ab96e, 0x1933d9d64ef3141c4a9a96e, 0xd9ecea6e5374bafa840e1a9a967, 0x23301d2500196f, 0x836264007b931, 0x9800000181944, 0xca6ceb253749bbdc0e19aa947, 0x329b3a8a577040d219aa94b,
0x194d9d64a6e937140e19aa947, 0x100000b94d9d5b27570540e19aa94b, 0x6ce7b569be9642a9ed229c951, 0x194d9d64a6eb7140e19aa947, 0x2aa6794ab4dceaef7a9ed229c94b, 0xca6ceb25375bbdc049aa94b, 0x329b3a8a577040c59aa965, 0x194d9d64a6eb714049aa947,
0x329b3ac94dc114049aa947, 0x1397a16546fdd94b, 0xab9d32ad4ee85550a29c951, 0x2ae7054dca61982f550a29c951, 0x554c2f2957beaab81aab5229c965, 0x6d46a84a1fe283967, 0x7d400f1a80addd96d, 0x554cf29569b9d5417aab5229c965,
0xaa99e43ad99082aab5229c96e, 0x194d9d64a6e3dc049aa951, 0x2ae73da9acdca92803965, 0x17b5512a17f2a4a0a87d9c970, 0x2f73a605c80fdd971, 0x5ee4c1f9537f975aa6c0c0d9aa96e, 0x329b3ac94dc14049aa947, 0x106c4c8002947,
0x974000434d951, 0x1005a8d500c074d965, 0x2ef0eb64033c8396e, 0x15537a564a6e9007449aa970, 0x5561a8674032d83972, 0x1572da552ee915432d83973, 0x2aa65b4abdd24abcb6a5d7a973, 0x1bb01c2d001974,
0x15532da564a6e903449aa970, 0xbcd9595ae540454d973, 0x15532dfdab4dc01449aa975, 0x177875b20ed40454d976, 0xd82264006c970, 0x22c9baa04ed47a975, 0x23043a2ae472aa0ed47a976, 0x8d5a028654054d977,
0x1000a01a356875b2b580414ba976, 0x4c05a820b96804977, 0x800005ca8ecfe55b2b58049aa978, 0x1000400000375e4049aa979, 0x1951d9fcac94dd60019aa978, 0x1951d9fcac94dc0069aa978, 0x190b06d979, 0x1957db33aa565a0009aa97a,
0xa55c0d4843c09c97b, 0x14d9c4c86c706e5e469c97c, 0x10aaab9c0ead90b5dd4d97d, 0xcabed9ac32b217502459aa97c, 0x211eb271d410492d97d, 0x20956a18197e, 0x847ac85d7aaa354152d97d, 0x55f47ac85d7aaa354529c97d,
0xabe8f590ba9f42449aa97d, 0x1595bd54054d97f, 0x520b255965c24339aa980, 0xabed84ca92a12d52d981, 0xa980006952d982, 0x800005cabed9ae665642ea0019aa97c, 0x800005cabed9ae66564ea0019aa97c, 0x4d69dee974b3212a69aa97d,
0x926264006c978, 0xaaa8c354a9bac10ec72ee952d97a, 0x2b2a75a9801e952d97c, 0xaaa8e56ad375821aa65c629c97a, 0x9626520802c16a, 0xaaa8c3569b8742eb6469c97a, 0x962644802c16a, 0x15936564eed04150454d967,
0x20000001dfd35cad5f2671454d980, 0x555472b53b9b9d43d2a83ba29c981, 0x4b03320b50741c967, 0x801d6472b530c68f5c1ddd52ba981, 0x4a0d21983, 0x4fab5007086a984, 0x10006801e5472a751468f5c1ddd52ba981, 0x418b9d26469c985,
0x4b03320f0741c967, 0x20035400684981, 0xa8d53e4002986, 0x1951ca9d4095a2fe409aa984, 0x2a14b9161ae47c987, 0x96066402c1c967, 0x451c86a14ed414ba988, 0x2000000d5409722c30ec2c989,
0x10006801dfbf2a28d9359ec54ba980, 0x960664006c967, 0x1555186a95370b22a65229c980, 0x555461ac94dca973c6f32f629c97a, 0x2aaa395ac854dca973d33f629c97a, 0x15551c8779162a647c97a, 0x151aa9591ebd4054d97c, 0x4b1320f07c97a,
0x2a09796bc30c7c97c, 0xe84cbb98d2154a674ba1980, 0x155518f79161ae47c980, 0x2b231d5400ed989, 0x96264006c16a, 0x97a1b4d967, 0x3aaaab7a99ddf4a16c16d9deab970, 0x10000f555bd40965a1b0d61a9a97c,
0x2aa70d52ee315d2014a9a970, 0x2000016fd3aa4154094a9a97c, 0x20cd4ab980, 0xa8d501c034ab984, 0x193e9d45286f27e183a9a98a, 0x327d3a8a50de42183a9a98a, 0x193e9d52ee352014a9a970, 0x20000001c51b214d4a9a97c,
0x800000000708108198b, 0x10000001228e40414a9a98c, 0x193e9d5ee352014a9a970, 0x74000434ab98d, 0x156c8d9f1f414a9a97c, 0x2ab0d403f7c7a98e, 0x327d3abc00b4a9a970, 0xcfaefc4ba98f,
0x2396cb44ba990, 0x332a6b44ba991, 0x1f482d3ffa3ed992, 0x6cfd2c927eb212aa44a9a993, 0x55542ac964bf59156fd20a9a993, 0xc9f4eb2592c722f8e0a9a98a, 0xc9f4eb2591b22f8e0a9a98a, 0x193e9d64b236418e0a9a98a,
0x55e004a5d23a993, 0x1d2846feaddc4ba994, 0x15513a70b143af72a9a995, 0xaabd7a5026390baf5a9a996, 0x546a807a9c7a997, 0x327d3ac9c2c04a9a98a, 0x12c4c8002970, 0xa800607594d98a,
0x5d546ead7b8776499482a0d995, 0x54ee014a805d29c996, 0x367d3abdda0020ba995, 0x277535b4dc504142ba998, 0xfa80a952d999, 0x1b3eada6e7f0120ba99a, 0x2a681c200099b, 0xaeb54d9593aaf406d99c,
0x1b3eada6e75003d2ba99d, 0x367d5b4dcea0060ba99a, 0x13ba9ada6eb2c142ba976, 0x1375b3a552b2930d80ce09aa998, 0x3a2640165976, 0x15d6aa7664748072d99a, 0xa9baa5552b332b29358120ba998, 0xda6ceb332b2b003d2ba977,
0x1b4d9d64a6e00dd2ba977, 0x7413ec801dc29aa998, 0x22640165976, 0x248000001c59281977, 0xda6ceb332b200bd3ba99a, 0x206cd612800399c, 0x1b0ceb33a6e00bd3ba99a, 0x106a52640164a99d,
0x649df26400dc29aa99e, 0xc92b2641c58399f, 0x80004cb8a95968786d525d4ba9a0, 0x4000175c63dd595484b55aad4ba9a1, 0x2d6c800a099a, 0x44c800a099a, 0x10dc00034d99e, 0x32b20f3e839a0,
0xae80008352d9a1, 0x3a09f66564029429aa998, 0x8091a00f77b432b20a3454d9a2, 0x1000009b4d9d432b2002e5f2ba9a2, 0x800004da6ceb332b200bf2ba998, 0x3a1e56402e839a2, 0x54073aa829d4d9a3, 0x8005000da01211646d9a4,
0x1000a0097573aa54501f5e46d9a5, 0x80096405002cd9a6, 0xa96552a281acd64f2ccd9a7, 0x100000d7529baa5432b205ac52ba9a7, 0x8400f0152d9a8, 0x8013bab0941ab009a9, 0x80a0000d52012b50c14d9aa, 0x2000026564fd959ab,
0x1000009753baa5432b200df452ba9a5, 0x801d50ea800fab6ecd9a7, 0x239a534006d0c1cb, 0x200001367d3a8656401872ba122, 0x44c80021cb, 0x800aba1e564028152d34d, 0x4000001684998, 0x1001b46168001d9a2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x401ded5e566ec13700bbad2d9ac, 0x400aeaea392a9acdc028529c9a2, 0x4013aa35f2cdc028152d9ac, 0x1300f210aca8f4b320169579ad, 0x80995d0aca8f4b3201721579ad, 0x8101da029a5340d9ae, 0x366aa30ffe401853c9ae, 0x10964c805594eaecd9af,
0x36ea30ffe401853c34d, 0x3a15e8a0196c92d9ac, 0x1080350254c8e38019ae, 0x15776aeaf966436e4f45dec9ae, 0x6dd461b6401853c34d, 0x217082953701ff454d9a2, 0x1b7386d90797493c2a2, 0x212f5b20f0c552d9ad,
0x36e70db200f493c2a2, 0x6dce1b6401853c34d, 0x84066e02f8352d9ae, 0x46aa1564018352d9b0, 0x1000007d7db6a84a01856d29aa122, 0x965aa0a6eaa9a4cd9aa, 0x2b332a0b8b56879b1, 0x2a04ab332a38e556879b1,
0xddcb54144aad864cd9b2, 0x80000b95d2caa9566656412aa379ddd52ba9b3, 0x1000009b7f992acccac836f7c929aa9b3, 0xa8a06751454d9b4, 0x400001d75b2559995904ab6454d9b5, 0x6dce1b640073c34d, 0x2ba0d5401ced4d9b3, 0x1000396740d9019b5,
0x6dce1b64006c34d, 0x12e9c00094d9b6, 0x800000d5c6d55d9d02ed4ae59aa9b7, 0x36a6a303f204da83c9b7, 0x1b73b5577dc01b829aa122, 0x1b739c199026d566c9b8, 0x36a6703f204f83c9b7, 0x26f6aadc037839b8,
0x6dce07e40383c122, 0x802742384a01cf52d9a4, 0x6dce07e4006c9a4, 0x10965426ea7f00f3ed29aa9aa, 0x366a72caaadc03839aa9aa, 0x366a72caaadc0069aa9aa, 0xea820d77839b7, 0x10000169076b7b600a5d4ba9b9,
0x6dce3e4006c34d, 0x2512aa1081bc1ddd4d9a4, 0x155d0775566420607d4d9aa, 0x4900000000780819af, 0x12434d9b6, 0x800000eaba0865564dedc0069aa9aa, 0x252bed75fc00c59aa9b9, 0x6c708105b7c7a9ba,
0x376fe12aaadc01069aa9a4, 0x100001eaba0865566420f50c49aa9b9, 0x36e5b2aaadc0069aa9a4, 0x1b729f5b20f0c659c9aa, 0xdb95eb253707bb469c9aa, 0x332aad69bb40d7b2ddd4d9b9, 0xdb96d26f3b20f508c49aa9bb, 0x40875b201f0d414ba9bc,
0x1b72d9564a6e0f1c49aa9aa, 0x4affa1564002dc9bb, 0x4ae5768656401308c49aa9b9, 0x36e52daa54dc0130c49aa9b9, 0x36e57aa54dc0130c49aa9b9, 0xe8a0ed7839bc, 0x80346805c8babb2ad9056a6544ba9bd, 0x36e5b2ab4dc0130c49aa9ac,
0x52001ad65321d4d9b9, 0x6dc2a1bdc01508449aa988, 0x36e57ab4dc01508449aa988, 0x36e5b2ac94dc01449aa988, 0x5664a0d993829aa, 0x8002dee0e77b059ac, 0x113e95079bb, 0xa941736059bd,
0x22e845d7074a8d4d9be, 0x1002db96caa6e537004fa7f39c9bf, 0x2005b72d954dca6e009f4e29c9bf, 0x1bb7795642a6e038ec59aa9b1, 0x2a6a545701a8ba952d9c0, 0x36e5b2ac94dc07039aa9b1, 0x1289508501340d9c0, 0x19591553a96929d042d19c1,
0xdb8164006c988, 0x4fa6cac80039a4, 0x8e765ffe64a0d591409c9b1, 0xcc94b6b332b20d53409c9b1, 0x2a2ca9971a3c6c9bf, 0x3b32bd0706d9c1, 0x2a6fdb4aae180dcc0c9c2, 0x4249b29026c1c9bf,
0x2a684b9fb026c1c9c2, 0x499382ee3c6c9c3, 0x4c99d59026c1c9c4, 0x840b29026c1c9bf, 0x212cb9d0e3ec1c9c2, 0x425972063ec1c9c2, 0x84b2e4006c1c9c2, 0x2106a12b477877a29c9c4,
0xa812a8410926bb0c0d9c5, 0x10e8eed432909295b0c09c9c5, 0x840b203cec1c9b1, 0x108164006c1c9c2, 0xa841670d46c9c4, 0x4d9051a7fc9c5, 0x529d94c8e38019c6, 0x294eca647017a19c7,
0x9c95246aa8a5933d9c8, 0x124207040b4d9c9, 0xca996b2b2a5559046aaa826b4d9be, 0x840b203cc6c9b1, 0x840b29700c6c971, 0x840b2f00c6c971, 0x1081640046c971, 0x408745786e3253a19b1,
0x10941c0d839be, 0xa9a9569bbc371c829d4d9b1, 0x158997bd470d839bf, 0xa8d69569bbdea9905229c9b1, 0x217955eef031449aa9b1, 0x10c49bbc37ae454d9bf, 0x1997955eef01c49aa9bf, 0xcc877b83d36a5d4ba9c2,
0xa4016ae14b5219c7, 0x13f03cbc33bae47c9c8, 0x1081641a00c97d, 0x15352af74aa8209bc69c985, 0x56c3172f041145c985, 0x1081640305c9bf, 0x1081641601c9c8, 0x849364006c9a2,
0x6c092a87735219ca, 0x108164006c954, 0x200001602a2d9d60b9bd3a1971, 0x2001400e26545b3ac73507a1971, 0x2000017e5ca8b67011c39aa971, 0x4000ebe7bf551aa0397d, 0x2000017e5ca8b6701069aa971, 0x100000b30fa2a555c31b987d4d985,
0x200001626545dd550148229c985, 0x745d287751c39c988, 0x263f42fc842c279b1, 0x112b0cdeaa8d507c9cb, 0x980328b73839aa9cc, 0x224b9bd550107c985, 0x449736150107c9cd, 0x2fdd16655c17b6e834d9ce,
0xbf745db57011c39c9ce, 0x1000f957be94a33a9a94d9cf, 0x449736a1010643c9d0, 0x259725b0107c9cd, 0x12cb978eb780c9ce, 0x20964c80039d1, 0x12cb978eb07c9ce, 0x25972f0107c971,
0x8fcbd14007aa9cd, 0xc83210673405c9ce, 0x4eb0972e1709033c9c3, 0x400005bc3fba2c85c2569d4d9ce, 0x291972e170904c9d2, 0x1d6cce81d53454d9d3, 0x12cb970b9556704c9d4, 0x25972e1709033c978,
0x1d15ce6a0029c3, 0x12cb93b848ed3c9ce, 0x74570ca40e952d9d2, 0x401d6afdd6ccfc82e18e952d944, 0x965cffa408ed3c9d2, 0xa5c0d4d9d4, 0x25972e091c4c944, 0x259720f1c4c944,
0xe8a0e08f4d978, 0x1d15ce7fa2ea953a19ce, 0x25caa57eb047c9ce, 0x25caa57eb07c9ce, 0x259721c907c9d2, 0x259720f047c9d5, 0x259720f07c944, 0x200075082c480c971,
0x11f8002d06aa9d2, 0x3aa6829e7292ba2d9d5, 0x1d5353a1e70ac82ba2d9d5, 0x40b20f903c129, 0x40b20f243c97b, 0x168997905ab8caa7c131, 0x3e0f20b5027c131, 0x3fe2b40187c7a9b3,
0x5fe0f20f07c131, 0x3a1320f145c9c8, 0x32aaa495448169a94d9d5, 0x195556e9540c0cddd4d9d6, 0x2ad0543f81ba179d7, 0x32aab7d2a8029ad29aa9d5, 0xbc0b20f07c131, 0x755a0a87017a179c8,
0x540806d2589d90d9d5, 0xaaaab65542a94814ddd550d9d6, 0xa8d53c08069d7, 0xaaaab65542a9034ddd550d9c8, 0x40b20f07c129, 0x47e0d5ee0f079aa131, 0x25b1caa5ee02f0d414ba96e, 0x2ab183d369db4973,
0xacb83c352edfba97a, 0x8001f6597207c83c97b, 0x10bf53a025b0ca49c987, 0x6c692e4006c987, 0x36704b2b20f57839c8, 0xd8c0e40106c9c8, 0xd8c0e4006c96e, 0xda8d21bc8142d4efdd987,
0x9ca8c157b83d36a5d4ba987, 0x8c0e4006c96e, 0x54925640383c987, 0x5493640383c987, 0xa81640383c944, 0x117ca5908397b, 0x20161933e54500afbaa8454d9a2, 0x20161930eaf702daba9454d9a2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0xa8164006c944, 0x854a1ba801b6e79a2, 0x4936403184c9c8, 0x8000059daa64b392df1dfba9d5, 0x41fe403184c9d5, 0x10000001a500b4d9d5, 0x4000001f457162aa894d9d6, 0x816403184c9bf,
0x20014017a02c3dabd4ba19c8, 0x43a7b2a8beaed95517fc49aa9cd, 0x400007865412a8be32eaea956fc49aa9cd, 0x40000786547e5517c60857dd55fc49aa9cd, 0x8006dabdc03b2839d8, 0x81640284c9bf, 0x2b23c145c9c8, 0x40b23c07c131,
0x8164006c129, 0x9cb8157ba5e4ae5229c16a, 0x2af70359f9454d944, 0x42055ee3c11c49aa16a, 0x7ecaf7538eaaab4f9e6c954, 0xab99d6ead94aaaace6a019c954, 0x7ca931c03a049c9cd, 0xa873756ca55556d548629c954,
0xdc80a501c39c9d9, 0x49957b8f1bca7c49aa9da, 0x1d54a9422d9db, 0x323000012d9dc, 0x2318072d9dd, 0x49957b8f1fa7c49aa954, 0xe96117a19da, 0x6c0d2a83f25219de,
0x102af71e0a7c49aa954, 0x12c8029b00c09c9df, 0x118509643366c9fa29c9e0, 0x231ed5ee97effae5229c9e0, 0x2300432abb0ba8d32a29c9e1, 0x2302aa70d55576173a8229c9e1, 0xd80108132ba19e2, 0x323411c5c16a,
0x41371c3615b3e83954, 0x100001c13729a15b3ea819e0, 0x137079d6454d9e1, 0x42ca8595072029e3, 0x932b25376aa8edeafd76fd9e4, 0x126564a6e3b551dbd5fa1f9c9e3, 0x815929b87b36a8721f9aa9e0, 0xe8ad53749faa6774919e3,
0x9ae06ce839e4, 0x55a6e09ecffdc3ba90cd9e3, 0x2b25370f66d7d5dddd0cd9e3, 0x8000007ac9ddaa0f85f4fc2c9c9d6, 0x23301cd19e5, 0x40000b52bfd56e154a8564919e6, 0x200005af85daa7b0a86542b24c9c9e6, 0xa4eea53469c9e7,
0x815929b87b368f21f9aa9d6, 0xab4dc213d9ff87a4c9c9e0, 0x152bfd56e54974919e3, 0x467759db0c0e9c9e6, 0x1953c919e8, 0xab4dc13d9ff87a2ac9c9e0, 0xab4dc3d9ff8f22e9aa9e0, 0x102b25370f66d1e409aa9d6,
0x4398e01d792839aa9e0, 0x115c0d4d9e9, 0x8569b899368f23d9aa9ea, 0x255929bbad19eb, 0x20564a6e026d1e409aa9d6, 0x56764dc3ad936bb40ed9ea, 0x102b25371326d1c49aa9ea, 0x7d4a76b5705c19aa9e6,
0xaa8e4ed9ec, 0x7d4f6b51dc19aa9e6, 0x3202d1c5c9d6, 0x1569badb6ab1c49aa97a, 0x26e03950c54d9ea, 0x321491c5c97a, 0x16cf94f2a35414ba9ea, 0x320d1c5c989,
0x9b21e54045c9ed, 0x9b21e4145c9ee, 0x321e4145c9ef, 0x4000003d45f197411449aa9f0, 0x4000003d45f1cec11449aa9f0, 0x4000003d45f26c11449aa9f1, 0x40000000b2032ad47a9f2, 0x19697c145c313,
0x84a0e51c54d9f3, 0x3207c145c131, 0x2f70ea4ec11449aa313, 0x7de65b3aa3547a9f1, 0x323c145c313, 0x8eca192807b19f0, 0x32be7366c318c49aa9f1, 0x432a3c8045c9f4,
0x4325c8045c9f1, 0xe8b2bb2a134ba9d4d9f4, 0x86418045c9f1, 0x219b163c5c9f4, 0x43360245c985, 0x86400c5c131, 0x100580a8106d73839aa985, 0x80146055efab3a384b37dd531ba9f1,
0xa84aa4dc2b26ebb996c69aa9f4, 0x8c2aa4de556555451b9edc39aa9f4, 0x1000001d509ea159f5, 0x2017f2e0764a508faba1f9dd550ba9f5, 0x1002cd8153792eacac8faba1f37dd550ba9f5, 0x150e702baaa1e457dd959f6, 0x1904b7cc4c9bf, 0x2012ee06a1f70e9e197839f5,
0x2302a1f74aaa87730cc39aa9f1, 0x32092cc4c9f1, 0x802ec3a8652a7ebef9dc66309c9f7, 0x800b4200784ed79f8, 0x1b006a06c228002330, 0x2aa0600156406aa35e, 0x40e400cc4c330, 0x80d5908f1765540751c96e,
0x6400cc4c330, 0x6400c5c96e, 0x4003e564ee95550dc2a1829f7, 0x3275550dc01c9f7, 0x3275550c04c9f7, 0x80000ea82106d19f9, 0x80a7700554360e95a36c9c5f4, 0x521d4322a9fa5069fa,
0x1014eedbb4c9faa86c1b32a546619c33d, 0x255f083de4b7e5000317f, 0x1274257c73a54c80145356, 0x3235406c179, 0x2a14070d80117f, 0xb5a5593ba43b1ba83a952d33d, 0xdac9de5005356, 0x4000ebe7bf9586a039df,
0x402dad2ac94dd33a37686ea94d9fb, 0x40f93cbd21c1c33d, 0x802193c872f41c9cb, 0x10f599f7d28775b0c09c9df, 0x193cbd21c1c33d, 0x15992a65eb5507409c9cb, 0x193cbc3c1c9cb, 0xdb42c2939fb,
0x32797800c9f7, 0x80192dc826c2c9d0, 0x32f7800c9d0, 0x2d49ef9be8eda671454d9fc, 0x2d49b94df476d338ba94d9fd, 0xb5325373c82e9507409c9fe, 0x64a4800c9fe, 0x19b69e404c9fc,
0x19b06164fc9fd, 0x54ad90c819905219ff, 0x2553df3795182e6717521a00, 0x3360c2c3c9fc, 0x1599d374b8ce71454da00, 0x32342c3ca01, 0x15929ba5c93dac54da00, 0xbfe46800ca00,
0x7e46800ca02, 0x646800c9d0, 0xe8a077b682a02, 0x1595f3a5fca0bb4e29ca03, 0x4b954f8d03ca04, 0xa8a9515a382a05, 0x200075f784d7d6255c229ca06, 0x3b3eb9d5355b2fbcb21d33da07,
0x5c3277f001ca07, 0xb864ee000ca07, 0x43259d002ca08, 0x47597f9f001ca09, 0x1682aaaa554212952da0a, 0x1020b2a94801a0b, 0x9dbeeba679590ccea855649dd4da0c, 0x800edd95f3cfcf967743bdd52baa0c,
0xb65657fe67e7cb22c59aaa0c, 0x1000fd141da02a0d, 0x3ab2a65a4ae7555505a0e, 0xb865ce000ca0e, 0xb865a000ca04, 0x86552000c9ce, 0x432592c03ca07, 0x432d2c03ca03,
0x2001f2af2790b86e255c229ca06, 0x865a000c131, 0x1000f950941c039c9ce, 0xb7654ff6646a1c8564c7dd52da04, 0x2dd950ecccff9677413bdd52baa06, 0x2dd9599d993f9677413bdd52baa06, 0x932fd3803a07, 0x9c9dd9903a875e957a08,
0x972e700c7ca04, 0x169542599575f2aaeaac92952da06, 0xca81eee7a08, 0x12e5ce000ca04, 0x2d2a84b2350e7556437dd52da06, 0xa8000a9550da09, 0x168b15a2803a0c, 0xb6ed433b270e43a6d57dd52baa06,
0x197396d05ca06, 0xb5572a004a0e, 0xeccab8f3a3583a0f, 0x32e72c03ca03, 0x65ce000c9f3, 0x32d0506c6fd, 0x2000750941c084c971, 0xbda19596b64bd00a04,
0x172b821680052da06, 0x65a000ca10, 0x656001ca11, 0x2f632aeab55574baae357682a12, 0xd8cab2ab20bb820876952da12, 0x2003b4ab215375b820876952baa12, 0x2000757be94a33a9a94da13, 0x5e402c1c129,
0x6402c1c9cf, 0x642402ca12, 0x64006c9c5, 0x32971dca0a60a14, 0x84652dbc96cf2ccbaa15, 0x8ee3892ccda16, 0x95664b2ab723b7509e0daeba17, 0x11ababb2a954aeae8fabd9d3893]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x25593bc8dc959d0533a9a893, 0xa9573760a17, 0x108b02a4aba18, 0x2e6e3734a0a60893, 0x172a4a555240ba19, 0x202a152542a01a1a, 0x47a425d54b4340ba1b, 0x4d23ea9542095413a551a1c,
0x2e69734a0a60893, 0x12945529f4a0a15, 0x1b1c02a6ba1d, 0x4595460ca179f02a4aba1e, 0x207cdadac2a1555591460a1f, 0x80000003e775ddea55990e0a20, 0x1d503ecb84de552a559f020a21, 0x5cd2e020a60893,
0x1529d642a1f, 0x1000003b2ea63285a03a20, 0x6c36ba35b72b5401a21, 0x21484b2304209474da22, 0x9557f5c36e15555f2e6752da21, 0x5cd2e0210a1a21, 0x151612a141212ba23, 0x455484a104a3a9e2ba24,
0x24a42508250d542fd90ba24, 0x15001c27aceaba25, 0x106c0e0d801a26, 0x80173323aceaba27, 0x5eea12a141212ba28, 0x43002642fd93a29, 0x5cd2e020a1a2a, 0x11434aba2b,
0x2a603eeda2c, 0x3a4872100a2d, 0x8c330647eeaba2e, 0x118660c8f4a9aa2f, 0x40000b7bc8d5d8d4a9aa30, 0x26eeaba31, 0x5cd2e00a1a32, 0xa7c29481a33,
0x17bad5e1a4f4a9aa34, 0x80a0000048629e5c14baa35, 0x1282cb554260647aba36, 0x25502643e08692ba37, 0x8d642aeb3643e086370aba37, 0x13caca8a1b1ae9cae55461dfaba37, 0x15182cffc84a5304a38, 0x6565455af84e572b7a1dfaba37,
0x210596aa84b08c0ba39, 0xcaca8ab5f09872b7a1dfaba37, 0x875616155507a3a, 0x27ca556466ea155550790d, 0x4c60b20cac98100a3b, 0x2a242e6e7d7d990acb94d4a3c, 0x890b9a423b0fcfb4a3b, 0xb9a4332d6cfb490d,
0x2af24c27dfda37, 0x84faa9dec3b69b2dfaba3b, 0x130ae4ec2704a3c, 0x173486624fb490d, 0x207579d875f2eeaba35, 0x20bb6aea19f07eda3b, 0x12a8f579da4e7eea9aa35, 0x2e690cc49e190d,
0x20baebe1b59da34aba35, 0x11aad8566fdf27eba3b, 0x2e690c59e190d, 0x5cd21812197c, 0x22f74516642e094795a34, 0x899591f846a1df0ca8ce94da3d, 0x12aeea8254c84014da3e, 0x8bdd50674332175ac74da3f,
0x864d529d561a40, 0x4abeb66f2350ef865473e94da41, 0x923484a54a5c1284a42, 0x955a6f2350ef855575e474da22, 0xb830dbb9f03a7caeda41, 0x828d43a142aaf4baa41, 0x12abde46a1df4bc74baa22, 0x955ef2b219550a855557e94da3e,
0x4aaf79d75795bf0aaa8e474ab249, 0x5e4052ceba3e, 0x11416a2a405451a41, 0x1737d71b41a1249, 0x10f9568ff332ee34ab32d, 0x20b72a3bf0ca8e474ab32d, 0x105d75d7bf0e86ab4aba43, 0x2e6e33c1a1249,
0x11ed8256032d, 0x1d536557c6aba7204295ba22, 0x10a12a0940292ba43, 0x5cdc610161a22, 0x43829fd542736505a44, 0xca9d72abfeaa131be47aba45, 0x87cd95900da46, 0x5cdc60161a3a,
0x6c55f5aac7aba45, 0x8f292aa96b0aba47, 0x100b8f4dc755992dccaeaba48, 0x40fdc7e12af4aba47, 0x29f95f1ca8e47aba48, 0x20033a0f4f95a49, 0x10000019494e92ba4a, 0x204c84079017215323,
0x955ee373b5559309f59990ab009, 0x2557bb957fc2434ab009, 0x40dd4155d6a8e4e190ab323, 0x5cd20161009, 0x2557bb7c12ab234a9a6e3, 0x2557bb7c12aab4a9a6e3, 0x5fc1aa8c2f214ab97c, 0x179d00d40ba24,
0x2000000099175425855b59d93aa48, 0x252c84a006ceba4b, 0x290aa84a0dadceff4aaccaba4c, 0x1732412b65959b2, 0x3fa03bb5b6c34aecda4d, 0x1fd0d59f79d71f97d211a4e, 0x3e02f835b2412a4f, 0x56037f06b7b3ee352aba4d,
0x57c2e1df7eaad8e957a4e, 0x800b42692952da4f, 0x5290965554b33a092952da50, 0x131f3a07ae84a51, 0x52550fbccac967575564d32e6790da50, 0xcbc08ad1405555a52, 0xbad5a168001550da53, 0x2557bb4f412ae6790aba50,
0x1732412af9597c, 0x2e648255e16e3, 0x17d505d026047eb97c, 0x5cc9048616e3, 0xbdc3a128039b2, 0x42556ed46e0ab84733da4c, 0x4086aa536d06a4e, 0xa8350aa8dd54bafca8aa533aba50,
0xa857d746ab3aa971ca8aa533aba52, 0x41accaa9abbaa971ca8aa533aba50, 0x411a425d92aa5c1284a53, 0xd86150aaac6bbaa971ca8aa533aba50, 0xf994619005a54, 0x106a155df7d559d54b8e54fea533aba1b, 0x5cc075861a1b, 0x4084aa9546e0986474aba50,
0x3e02aa435d00a52, 0xa9e12d6801a53, 0x11f4252ad6a9864733da55, 0x1061321554b54c332f4da55, 0x109559d51bb54c332f4aba50, 0xb9800861a56, 0x5ee770824152a9aa57, 0x5cca70121a57,
0x13c805592800da58, 0x10fdea10005a59, 0x5a550b542b2595832eeaba5a, 0x192be9941c13b3a5a, 0x8d406aba5b, 0x5cca301a1a5a, 0x5cca01e1a5c, 0x800016f791ab1c14a9aa5d,
0x2f71d56b1c14a9aa5e, 0x2f74faac0414a9a98c, 0x100002def23404152a9aa5d, 0x413800aba5f, 0x2af74adbc0414a9a98c, 0x5e7350a7aceda2c, 0xbcee01aceaba5d, 0x46aceda60,
0x1593b965412db9b8952aba61, 0x1569bb6c365b5783954, 0xac94de42aae1b7c84f52ab954, 0x8032a87732d21a61, 0x55ef215572bca4d52f2952baa62, 0xb9bbc2ae384f57954, 0x9c50eb641c5ba62, 0x151642ad994bbc152a9aa63,
0x85ab3213469aa64, 0xabde42ad990b8e0eea9aa65, 0x3af2153454da66, 0x17377ac05593954, 0x4004a784e9550da63, 0xaaadd2b633549e0acea9a9b8, 0x54d0a9521347aa65, 0x173778c0d5939b8,
0x13f450581b0aceaba67, 0xd8d5512aa003a68, 0x11aa99e75555554381b0aceaba69, 0x24ee932ba00421a6a, 0x11aaa675555554381b0aceaba67, 0x1146aa085555540bcb67c21a69, 0x555332b2aaab5538d0aceaba67, 0x258d5646e195501cb3a69,
0x218d5646fab2aaa1da1d1eeda6b, 0x215556f2ab2aaa14df1acea9aa6b, 0xaaafd4ed557e1347aa6c, 0x2748333290247a6d, 0x875506432a14cb56acea9aa6e, 0x5556f3aaaab5539a0acea9aa67, 0x32000032da69, 0x1146af70ca8db2832aba6b,
0x7c0948184e9550da6c, 0x1f0e6f4e35d90a7be7fe352a9aa6e, 0x564ef2ab2b217c3fe352a9aa6e, 0x5cdf756aa70d593a67, 0x15154a698006a6b, 0x40337032aac85a352da6e, 0x134b81c80181a6f, 0x1737780f593954,
0x4c01904b7e52609b8, 0x2a0004eeaba67, 0x4103737780f21d3a6e, 0x754ec050fb406133aba70, 0x403737780f21d3a6e, 0x3a33e8b73bf00a71, 0x4260785be07d0eba72, 0x210157bc856dabdf3ee9fcaba73,
0x403737780e9d3a6e, 0x8c0393a8eb5f8260959, 0x210404e5c2b6d592edb3a74, 0x1d00ba01c26a75, 0x9e13bfe7543bef8f60a76, 0x74309dfe5bd095f7cab3b3a76, 0x100e5c2b6d592eb3b3a74, 0x403737780fd3a74]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0xb86001d31e33aba76, 0xda4f419bc84b4b4b2333aba77, 0x43f1abfc2b614b7b09dea9aa78, 0x1902c2040422da79, 0xf8573778502bd3a77, 0x10373778502bd3a77, 0x1037377850bd3a77, 0x104061f6a5a3549deda78,
0x1db00006aba7a, 0x4ffd5fa0a93a7b, 0x6dd44a9a15b6be8137ddd09aa7c, 0x6c4a9b5e4fd575ba0844a9aa7d, 0x5d44abde42aa4eb54322ea9aa7e, 0x20b737785069d3a7c, 0xa9b8d57f854c548a329deaba7e, 0x2ee1355ee195780d43a7f,
0x1737785069d3a6e, 0xca4357f854748159deaba78, 0x3a1c21da7c, 0x17377850bd3a6e, 0x55ee06b09454ab944, 0x360b7368ab093b3a77, 0xdbadc00075ba78, 0x944a85bbaae1b3e94d9c0,
0x20b73778247d3a7e, 0x2af7035aec54ab944, 0xa9a951aa042b7be1dea9aa80, 0x15b0db253795d971c2b2a36d9deaba81, 0x17374b80fd3a80, 0x1737780fd3944, 0x422d4d0a9cb40333aba77, 0x6554c50b0bcb40333aba81,
0x11980fd28240ba82, 0x116a6854e5a524733aba77, 0x1594aa8209800454a81, 0x75ea3541a83, 0x9bb8364eaaed597c65394a84, 0x541037374bf835421a85, 0xaa8206e6e9702ca60a85, 0x84055ef215b6d8749319cfaba73,
0x65c1ae6ef0e18ca60a84, 0x4c0197081b6994a85, 0x3b3a06e6f70e18ca60a86, 0x5c1ae6ef0e18e60a73, 0xa9a9593ba555630acc86594a84, 0x41ae6ef0e18e60a73, 0x25b0002521a84, 0x1b58406a487a86,
0x4ee696e6ef1c260e1a87, 0x4ee0773778e13b1a1a87, 0x41ae6ef0e18e1a87, 0x20264a001b4792ba88, 0x1034b2001b476ba89, 0xeeaa802081a1a8a, 0x8dfe45574bd45eb47571ba81, 0x10165007aa4b474aba89,
0x400004aab5e2ba8b, 0x2018dce2aba7c2b61fc823abfaba81, 0x8dc1ae6ef03208e1a81, 0x43a50373778eaae28e1a8a, 0x219006aaa8ad0dfda8c, 0x42ee0773778eaa58e1a8a, 0x5c1ae6ef03208e1a81, 0x9803209b0413949b8,
0x1295ed4a8a, 0x5c1ae6ef0248e19b8, 0xd855342b66b9960dfa9aa81, 0x75dc02ed83d21a85, 0x5dc0ee6ef049461a8c, 0x5dc0ee6ef048e1a74, 0x5c1ae6ef048e19b8, 0x17590e4c87429960dfbaa74,
0x177682af790ac853b0414baa8c, 0x1735382af790ac85315c14a9aa8c, 0xe84ad7b8003a8d, 0xca8757bc8564298ae0dfa9aa74, 0x2a6855c39d820dfa9aa8e, 0xca8757bc8547398ae0dfa9aa74, 0x322d5ef2151d2d9756dfa9aa8e, 0x645abde42a3a5532e0dfa9aa8f,
0x2fe5f0601ef4da90, 0x864001ebb4a91, 0x32e155a6f215b69ccee17dfaba92, 0x191ef703ab9e643da93, 0x645abde42b615b2e0dfa9aa8e, 0x5414133a82a5556d4a92, 0x65c2abde42b6184dfa0dfbaa92, 0x32005fbec0faba94,
0x41ae6ef048e19b8, 0x1f07a4da6e, 0x1704162ba74, 0x1df0000214da87, 0x99c1214da8e, 0x130e1b9be4d7968e1a95, 0x10e1b98ffa992c8e1a93, 0x9abd2af74aadc705da96,
0x21c3731fc592c8e1a97, 0xa81957ba557e14a414a9aa98, 0x8757ba5562cbc54a9aa98, 0x261c3730ba9929e19c0, 0x261c37379def2061a93, 0x4c386e617532061a93, 0x4386e617532061a8c, 0x870dcc28b2061949,
0x3a5254cdf50ec903a95, 0x870e428b2061949, 0x36602d5321b9034aba96, 0x5c5808a1b5c7aa97, 0x4c38723cd32061a96, 0x438723cd32061a96, 0x17350eaf7ab4c90c4a9aa8d, 0xb8a7d2807a98,
0x3624393e943978a1a99, 0x870e40532061a8d, 0x870e4132061949, 0x1000000058740414a9a949, 0xe87ab962, 0x54c05ab98c, 0x17df371be5e3aba8d, 0x940d2ce83d2a8d,
0x128fdd2501a96, 0x40ae815d3d400a99, 0x12400034da9a, 0x3a496100a9b, 0x107a647aaa9c, 0x125563800e412a9d, 0x2a694c200a9e, 0x11555e183a9f,
0xcaa8d0b2a5aa0, 0x36702c0baa1, 0x24864e000212aa2, 0x47d6a840da0aaa3, 0x6417a0033aa4, 0x250690a87aa4, 0xc816a0037aa5, 0x14a47d55aa6,
0x1d01693aa7, 0x118da12baa8, 0x14943ca006aa9, 0x1508cea50baa9, 0x7d4016ebaaa, 0xcef80ad1aab, 0xa4a10aa8792c2a5aac, 0x93ba4ee83907abaad,
0xe8017701daae, 0x40000085743ebaaf, 0x14abc484ab0, 0x1494002c51bab1, 0x3a06cebab2, 0x12d812950240bab3, 0xa87d16a91ab4, 0x9257800add4ab5,
0x7403ec808991ab6, 0x2080022ab7, 0x4103abab8, 0x2a52de2b44a9aab9, 0xef8d4ea95452a9aaba, 0x66c03d9281abb, 0x2a3de61a544a9aabc, 0x2a3de61b44a9a994,
0x11aa0c9452baabd, 0x2a3de2b44a9aab9, 0x32115643c52abe, 0x11aa0875410803abf, 0x36701a12ac0, 0x32a751aa05ac1, 0x479f595294aa05ac2, 0xa85d656eca550e0fbac3,
0x8e755552854aa05ac4, 0x100003cceb2b767eaa151d6640ac4, 0x2399f55215d552e640ac5, 0x86e7c3d0cee0dabac2, 0x92e3d2c9b8e4fcacea9aac3, 0x29952aa9b8e4fcac9dabac4, 0x4c000000781ac5, 0x4c00026da050bd2b2abac6,
0x960a94dcde43a339cbcaddabac6, 0x6e7ec298e3dabac2, 0x6e7c798e3dabac2, 0x4680002d4ba08d94dac3, 0x11a0ba07c12ac4, 0x9545599d036a0ecac6, 0x6e7c798e3ddac2, 0xdcf8f31c72ac2,
0x52014a7c12ac7, 0x6e7c7986cac5bc, 0x6e7c7986ec5bc, 0xdcf8f30d25bc, 0x8ab21e5ec52ac2, 0xadd94dd5ae12adace9fbac8, 0x1755779ba8262adeffbac9, 0x810abb8c3d4a9aaca,
0x932a0e5ec52acb, 0x400451e42fd90bacc, 0x4007229a4752abacd, 0x6ce3cc5f5fbac9, 0xd9c79835fbac9, 0x15d69ba8269f33ffbace, 0xd9c7986fbacf, 0x2a4caae87f6a0ecac6,
0x47aa042d412ad0, 0x11a8150c9472a0ecad1, 0xdb840437ea0d9cad1, 0x36181432501ad2, 0x8b0eb641e44ad3, 0x1b00e192bc12ad4, 0x44854d9d592bc12ad5, 0x5d6000b952dad6,
0xa42b2d9504c3213fd9cad7, 0xd9c79922ddad1, 0x80002db86470cea6dad8, 0xd9c7986ddad1, 0x1b38f30d2ad8, 0x6d4592dcac2bead9, 0x2506d1ada, 0x251802d1adb,
0x1f1b47a5d5959597a5dd, 0x85eb641e40cadc, 0x2000163414d081add, 0x10a1bba103ade, 0x373e1eac9742beadf, 0xd9c79ac5ead9, 0x815d596ca801adf, 0x800782dd596c946bb2ba6eae0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x41e44c835900ae1, 0xd9c798326acae0, 0x407226470c84ae2, 0x41dd955d5264f084ae3, 0xf82d408fbae595591ae4, 0x5ea7ea2ca8269570aeacdcae5, 0x9f93250a9320d9e3cae6, 0x15757530e65203ae7,
0x21264a1551655b6f0aeacdcae8, 0x24c942aa2ca86a5b0aeacdcae9, 0xad9de09862facae5, 0xad9c79862facaea, 0xf99a3955125aeb, 0x82d4086bbae595591aec, 0x103eeaf6a61ca8269b0aeacdcae9, 0xd9c79926acae0,
0x3ee90c201ae9, 0x1506524b84aea, 0x20d5201aee82aed, 0xaa4d9950d5665479aaee, 0x12cc06a4802591aef, 0x128000e6ebaf0, 0x40aed4199504e42ae0acbbbaf1, 0xd9de0986e6eaf1,
0xd9c7986e6eaf2, 0x4995072f66eaf3, 0x11aab4a166eaf4, 0x1731fa5003af5, 0x7caaa2a82576a54692baf6, 0x99c55592ccaa55d2a75d52baf6, 0xa4a15592cca86554d2a75d52baf7, 0x360e74aa04399953acaacebaf8,
0xd9c79926eaf9, 0x10d4000bad1afa, 0xa8e0005d0edaaafb, 0xa40949545a82afc, 0x104aa75556d29f590edaaafd, 0x1b5165434facaeedaaafd, 0xdfc8f302eaec, 0x1b38f302eae5,
0x12c00010ec9cafd, 0x424000c954134d55d3c2d0cafe, 0x2049596caae9e170ec9cafe, 0x9800058001aff, 0x1d9482b07dd162cb00, 0x21518248508d774751cb00, 0x4f0d50212d2db01, 0x5a6001e85d991b02,
0x4f4000ed2db03, 0x4b7e076a37ae9f6a7caff, 0xd9de09b4e3caff, 0x12f86acb4ecba4eeaaccabb04, 0x105acb4ecba61ddb6cabb04, 0x89000060b5969ba826ddb6cabb05, 0x5c0649f874c6e1b6cdb06, 0x202b6675564732b272abb07,
0xd9de09b4e7b05, 0x3677aeae84256cabaca, 0x12eb6675742bb6dcb06, 0x1b3bc13067b08, 0x23810941ca2cb09, 0x1b59bb1be827e7723c9ef, 0xd9c79bca3c9ef, 0x8241993c2b0ec9cb0a,
0x150000ed7b0b, 0x85955032aa03b0c, 0x1b38f3063cb0d, 0x404a69741e867b0e, 0x11f54abb55550cc86556cbfa12a9ab0f, 0x83b596c9f854c9b6cabb0f, 0x83b596c9f94c9b6cabb0f, 0x1076b2d930cc9b6cabb0f,
0x46d0d49e7db10, 0x11eb2d930cc9bd0cabb11, 0x1b38f3067b0f, 0x1f095a190521b11, 0xb400eb672bab12, 0x2255e30afba47ab13, 0x47fb596c9426e95797cabb14, 0x42dacb65ee6f6997cabb14,
0x2e7daaab65ee6fa1f1ecabb15, 0xb855596caa87675c2aa3db16, 0x54ae752756df6565c251ebb17, 0x5de752756df65555c251ebb18, 0xb9f6a29bbdcdc397cabb15, 0x150bae2806b16, 0x10b6a29bbdcdc397cabb14, 0x54dcfb95682a105b15,
0xa9b9f72ad91dee4752db15, 0x17902b2e1f28dc6fe79ab18, 0x205cfb5557f379054ded2b2abb15, 0x2000000023ab855597f3f50ea9b826b2abb19, 0x85b38f3702bb15, 0x10f5083daba7aceabb18, 0x1724dd42eb4deb6ba771aecabb18, 0x2726deb6406b2bb19,
0x2616d453714d459f0cabb18, 0x985b38f305bb18, 0x956657c6a7e6ffe7faeff654ebb19, 0x42d9c798d7bb19, 0x42d29643715bfa77b9550abb1a, 0x6dd4d5d590001b1b, 0xb82eaeba31aac9665536bbb6d2a9ab1c, 0x23aba8538cdc75ddb33aecabb1c,
0x5d42da810acbbc10cabb1d, 0x475752ece02ba74aecabb1c, 0x85b38f305bb1c, 0x24cb1e, 0x14a4ef6dfbb6bb2b690e9ab1f, 0xaeb6ff55fe90ebb20, 0x170842d68332784b2abb21, 0x92a51554ad9512d7b22,
0x5c21d52c87553b2063ecabb23, 0x3666d9c79a8b7ab22, 0x1254ab5b1c06d7b23, 0xfad54c6bb514dcabaeed4aacca9ab23, 0x2e10f3b4defd6c32b6d2abb23, 0xea981faad01b24, 0x266d9c79a8b7ab18, 0xfaa815596c8a6a19fcaeca9ab1a,
0x13ece3cd6c997aa4d, 0x754fb514dc535b49edaeca9ab1a, 0x27d9c79ad817a04a, 0x1355523b39675ddb4aeca9aa4d, 0x27d9c79a8b7a04a, 0xeac99eb2e1f9d1b8dc7aa04, 0x2f67d9c798f7aa04, 0x200d47e80108355a4d,
0xacafcced8ce6e9d3ffb33aecab445, 0x427d9c798f7a445, 0x7d4fb516675766ec6a9aa4d, 0x19700ba1905b18, 0x27d9c798f7a04a, 0x202aaa1d92a96cf4ba445, 0xa87b5556c957665290ca9aa4d, 0xd9c798f7a04a,
0xe94d3182aba4d, 0x1316b2d97b9932e0bab15, 0x2a2564ef22985255a9ab1a, 0x153ed54134c61f7cdb1b, 0x116ba48574557935e12bb1f, 0x2ba48577fcdd6d7646fe1d52bb1f, 0x2ea1541937504c679d1cbab1f, 0x23d2a03a432eecabb20,
0x1b3d85306ab1f, 0x200eb21d957282ae5d2abb21, 0x1b38f306ab15, 0x3671e600b19, 0x20990413212db1a, 0x655a0f8572a0bab1b, 0x80eac93ab203b1c, 0x101d503aa2d40b21,
0x841fa5003b22, 0x200d52001aee82b23, 0x102aae1707abb24, 0x8000cc8ed2abb25, 0x107c2344bab26, 0x9eba344a9ab27, 0x820eeaa807b28, 0x401caa53ea6ab29,
0x82020821954a7c0ab2a, 0x82d50caa4ba4ca9ab2b, 0x207caa53f24ab2c, 0x82f084ed2abb2d, 0x3200d4081b2e, 0x642ac800ad2db2f, 0x13c0d458427ff2abb30, 0xb85d0ba1905b31,
0x20082003d0eb3a11b32, 0x8012e8a12c866f4baaa93eea9dcdb33, 0xf806a50039055276ecabb34, 0x1002098612c866f543a0deeea9dcabb34, 0x40d458427ff2abb30, 0x5a004c84ed2db34, 0x13780003a11b35, 0x14b800064ab36,
0x5458427ff2abb30, 0x9c9d5ab704aa675a0abb37, 0x8000006168273d56395029d2bab38, 0x3231546a8b084ed2abb38, 0xd94000a94db39, 0x2b1546a8b084ed2abb38, 0x1481d05c9d6d75a9ab3a, 0x12a803ceefed2eabb3b,
0x10d5d471a804ff217bcedb3c, 0x955cb38064ee5d0eceabb3b, 0x23d46a8b084ed2abb38, 0xf941641281b3d, 0x14b96700c9dcba1d2abb3a, 0x14bbc300ca8dcba1d2abb3b, 0x2eaf0ec0668c12b3e, 0x17bc3054dd30b821d2abb3b,
0x135a826f04aa4ba1d2a9ab37, 0x407a8b084ed2abb37, 0x2026640f08030bb38, 0x100002ba2b47d55b3a, 0x153b83a15560436dd2abb3b, 0x27704ec8e467d5bd0ecacabb3e, 0x2e00a8b084ed2abb3b, 0x56004c847d7b3e,
0xa5e9481b3f, 0xa8b084e1d2abb25, 0x168f4081b3b, 0x8f084ed2abb40, 0xbd4000a4ebb41, 0x3a180002abb42, 0x5a5010b4a001ed4b43, 0x2019545ac8020ab44,
0x74dd5e795550003b45, 0x7657367b46, 0x800000b32ca9283b47, 0x157001d7b48, 0x2a48030eb49, 0x9722b4a, 0xb8dd05a6b4b, 0x4a590940726b4c,
0x2f6ee6af949ab63bb4d, 0x5ed64d6cb291632bb4e, 0x400003deddcd5d3219284e39ab4d, 0x400003deddf410c9427f49ab4d, 0x200001ef6ee6df9427f49ab4e, 0x1000007bb871ddce4ab4e, 0x1000007bb8735ce4ab4e, 0x7434193820b4f]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x27731d3b2fe09debab50, 0xbb8735ce4ab4e, 0xbb8735ce6b50, 0xfbd5259b51, 0xffbc91b52, 0x10ac84b290726b53, 0x190094c86cabb54, 0x10019e4fea50cabb55,
0xd9a5340db56, 0x2f2742eedb57, 0x10001054fad1b58, 0x157015907b59, 0xa84d53016a503b5a, 0xa8408559514aaa103b5b, 0x8138b021f24ab5c, 0xbba83364a6b5d,
0x416b214fdaf7c0bb5e, 0x10d539b2fd55c3ea54aba4c, 0xac35df4b364a6b5f, 0x5decd364a6b60, 0x203bb87364a6b5f, 0x3b61eefaa164eb6b639ab61, 0xbb87364a6b5f, 0x435df4b34763bb61,
0x401f2b6c8b3b62, 0x435df4b35a3bb61, 0x1021aa6a989bd5d0cabb63, 0x966001e1d0ebb64, 0x86bb8737423bb63, 0x800b7f39cd20b65, 0x2ef669beb63bb60, 0x9a01a0461d0ebb66,
0x86bb8735a3bb60, 0xc9e01604f4db61, 0x1726435dc0bda9c613b0cdb63, 0x2e0435dc0bda9c613b0cdb63, 0x9af06db67, 0x19b003c087a1b68, 0xece81fea820aa834eaa2ea, 0x4017fbb612ab2a0a9555555e10ceaab69,
0x802c7b0955950565de55ee610ceaab69, 0xb92016047a14db6a, 0x200b021aee2ebbcabdc612aab63, 0x800028000aab69, 0xdb9642342f21ebbcabdcc212aab6b, 0x361869fac84a0aa834eaab6c, 0x12e83670d2ce83d2b6d, 0x37fb2ba1ab214c964ea94eaab6c,
0x26d86bb98535a6b6b, 0x96a016046d4db6d, 0x4386bb8735a62ea, 0x64c9b01ba9a15904229cb63, 0xc9b9a1af23f8c50eeedb6b, 0xc9830d793ded566ce94db6c, 0x19326c35dc0bdaa8c613b49cb63, 0xd98fa1aee2b5654763b4db6b,
0x86bb8735a62ea, 0x3ad900bb82ca8d434bab63, 0x10000790d5d2cce801b6b, 0xbb98535a3bb6b, 0xbb98535a6b6c, 0xbb8735a62ea, 0x15901d5b796b64ebf690ab50, 0x526907551a1b5f,
0xc805c69ab76a39ab63, 0x47a094ceb3f2ddd2b6e, 0x19590155956a84ceb3f2ddd2b6f, 0x1034b201b4076bb70, 0x1900b8d354aa39ab63, 0xb80d7cee6b55384b6f, 0x17055557973b801b71, 0x101ba83c9d4aa39ab72,
0x81095bb56b556357b4db73, 0xb8d354aa39aa1e, 0x85caadfca87fdeb6b2639ab72, 0x85caadfca87fdebf2639ab72, 0x82df5a5355239ab72, 0x105b925355239ab72, 0x20435d57aa1b63bb73, 0x10fc35d57a09c5d3abb74,
0x1483014db75, 0x105b8d355239ab72, 0x20435d57aa07d5bb73, 0x22825d47516a73b33abb73, 0x81000fbd42e639ab74, 0x11ec3ec71fbd4e639ab74, 0xb9633546e39ab74, 0xb963355239ab73,
0x11c017e79fdd0cabb74, 0x1060aaa9950801b76, 0x4702aa76dffdea73b0cabb77, 0xac80efadcbfc9557f433d0ab78, 0x11c12ea2f964ea734f9ab79, 0x407b8d355239ab77, 0x3203ab7ed73c9d5239ab50, 0x213ab7ed73c9d5239ab50,
0xe82aaa9654205d4abb79, 0x3e73701955575b92c9557f5290ab7a, 0xb8d355239ab50, 0x9d41bfcb4e39ab77, 0x25ffba5ce39ab79, 0xb8d35a39ab77, 0x8dde555505b79, 0xe8ea2841c24ab7a,
0x4d3fbaaa10e8c10c260b7b, 0x4b57b94ff87da2aab7b, 0xbc6baa62b803b7c, 0x5ee093ae7426b7d, 0x2e359553f3bb9d557e7426b7e, 0x2a7f23bfda4ab7b, 0x5ce62bfda4ab7b, 0x4755d284cbfd0eeeaab7f,
0x2aaaee2b667f422aab7f, 0x29d5535753ba99d5565e74361b7e, 0x5d22bfda4ab7e, 0x77c2a6803b7f, 0x7c55014db80, 0xee86fba5508176b81, 0x26b950b2590c16b82, 0xba4535a4ab83,
0xa9765cea190aaaac8f61b84, 0x10002cbaaae75d590aaaac8f61b84, 0x2a7d55751aeacb876a7d352c15c, 0xab8d0eda4ab84, 0x99f55d4ed0aaa8d71db85, 0x150e5907b86, 0x3eb7baaf65ddd550964ab87, 0x2b0ab556407b3b88,
0xa5732ad5d7d074e3b3b89, 0xa86aaea329e83ba1d4aab8a, 0x4e35595556aea9e8baebba60b8b, 0x21ab8d35a4ab85, 0xb97555d7aa5509e4ab87, 0xab8d35a4ab84, 0x10058152571daaab3ea19bb4b85, 0xb8d35a4ab77,
0xb8d35a6b4b, 0x36694addd2abb77, 0x200751ca5eeaaedb83, 0x173e5fdd272aaedb83, 0x9a01501aa90abb85, 0x1001abfa10abb87, 0x12a80adf2c8f212bb89, 0x2a02b7ca5acdbaeabb89,
0x154bca501b8a, 0xb9f2fee9dd5edb8b, 0x130000000181b8c, 0x4784aa5a1ba12bb8d, 0x200000f71b9d5764aaf2aee94b8e, 0xa955aabbba75ddd4b8f, 0x20202594d2ab90, 0x234255fd64aaaefa15b55ddd2a88c,
0x235fd540bef95576542beaeab1bb91, 0x234255c725557795b75b5577dd1bb91, 0x11a12abef25f296a6bb92, 0x109573e5fdd2b2ee3d88c, 0x109573e5fdd3aee3db8e, 0x177016a6bb91, 0x173e5fdd3aee3db8e, 0x2ae7cbfba7740b92,
0x406a96400014cdb93, 0x11e1021003d740b94, 0x115b2d6cac54b95, 0x168c0002ebb96, 0x23000b77bcabb97, 0x203ba4ee83d4b98, 0xb8a7d287b99, 0x25483287b9a,
0x29f0de9e8ab04ba82b9b, 0x53e1bd302e55500ba8a0b9b, 0xa7deef41ace06ebfa5b9b, 0x2a50a942f0ae4ee15d41fab9c, 0x29297574359c0dd5691b9c, 0x24a855600022b9d, 0xcb96d3e495546ac9f1b9e, 0x5252e8359c0dd56918d1,
0x150e59007b9b, 0x114759007b9c, 0x52528f59c0dd5691b9e, 0xa4a0359c0dd5691b9e, 0x4a0359c0dd5691b9f, 0x1d27c20006ba0, 0x4a550a5d287ba1, 0x4e90f549dc5a82ba2,
0x853fbe0001ba3, 0xa8d535405a82ba4, 0x1256c21ebba5, 0x41d2a6747aba6, 0x1683c91ba7, 0x520049276ebba8, 0x108ab20fd4e4aba9, 0x109421dbaa,
0x1bb2c04e2cbab, 0x765ce9592ef469cbac, 0x19716d64345bad, 0x13a574084e2cbac, 0xa574084e2cbac, 0xa57404e2cbae, 0x5d640449c9ed, 0x800000cd28081baf,
0x82534c66ebabb0, 0x870115b61e9cbb1, 0x43e833a78c49cbb1, 0x4f7d3d7ce2cbb1, 0x106afaba0641cbb2, 0x7ca694a03696abb3, 0x1f0ba59d0bc66e9cbb0, 0x2dd3d7ce2cbb0,
0x5ba78ce2cbb1, 0x4990ab2b5dcbb4, 0x5bb650ce2c9f2, 0x2dd574bce2cbb5, 0x5baae1ce2c9f2, 0xeb45533ced47abb5, 0xb7404e2c9ed, 0x2dbd6a832684e4a9f2,
0x8eb2d506477d59f5fabae, 0x21d5daac8a76a75fabae, 0x3e90a9a7e75dcbac, 0x24ac8a7e75dcbac, 0x64022ac83bae, 0x92b2284e2cbac, 0x93a284e2cbac, 0x57e7238449cbb1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x80000002dabb5534ed4e4abb2, 0x171ca16cdbb4, 0xac0a684ca4abb5, 0x7ef5a75b55d0427f5abb6, 0x9204fce2cbb1, 0x124084e2c9e1, 0x576eb3d83bac, 0x5abb5595dd2acbcfefabb2,
0x1df5d032d29cbb6, 0x49548bf22cbb2, 0x4969fce2cbb2, 0x42953fce2cbb7, 0x4953fce2cbb8, 0x920fce2cbb0, 0x12404e2cbb9, 0xcc8d78d6547abba,
0x2df79f449cbbb, 0x2174e2cbbc, 0x1b07404e2cbbd, 0x12f404e2c97f, 0x7404e2c97f, 0xfcca9aa0ed4e4a975, 0x15975d7aa0ed4e4a9ea, 0x10e1404e2c9ea,
0x26ca86f20fc49cba9, 0x800024d3ff17c0c9cbbd, 0x21404e2c975, 0x8eeca1da81ba9, 0x5ec04e2cbab, 0xe9320fc49cbbd, 0x404e2c97f, 0x45694e750bd83bbc,
0x84b2f17ce2cbbe, 0x9ae917ce2cbbe, 0x8000024fd56dcfecaa4e2cbbf, 0x1d56dcfe9fce2cbbf, 0x400162ca4a3ff2d83bc0, 0x17bb0a86542ea36a9543cbc1, 0x4d7594a7d462cbc1, 0xe82eb207ce2cbc2,
0xe82fa07ce2cbc3, 0x82eb0833e2cbc4, 0x22c9542a59590a85c56bc5, 0x8000c94e94dbc6, 0x405e839506cbc7, 0x84aab77b6b77e7b212cbc8, 0x84aab77bf77e7b212cbc8, 0x1164aa152e9d9da85c331dbc9,
0x116755556554bbf6aff320c9ca95, 0x94fd071bc9, 0x3a0ba9f7e75dca95, 0x4709d354e90abc8, 0xa5667555542ffbf7276ef249cbca, 0x234ef33aaaaaf6ff2be5bd97d9cbcb, 0x546b677557455b1cc39c9ad, 0x11ad99595555996a9c8e6f249c9ad,
0x741753efce2c9ad, 0xe82ea27ce2cbc2, 0x564aee50324dcbca, 0xe82e37ce2cbc2, 0x20ebf9fe74ecbc3, 0x4709d0754ca4abcb, 0x4590aaacaa974e54bf24c9cbcc, 0x210aaadde827e75dcbcc,
0x1d5554e86527f3cbcd, 0x210aaadde87e75dcbc5, 0x41d7f3fce2cbc3, 0x15d92800dcbc5, 0x9a6a37ce2cbbe, 0x767429d83bcc, 0x178c13a42339cbce, 0x8da603e74ecbce,
0x94195d9003bcf, 0x2165755432354319cbd0, 0x541635431babd1, 0x200002a9281d2132b, 0x80240bc861d59ddfd49c2d1bd2, 0x2000aa09765566577f7e4d7c0c9cbd2, 0x8da60ffce2cbd0, 0x26a37ce2cbab,
0x103f46e9f95dcbd2, 0x749955955003bd3, 0x190aaa75f5d275dcbd4, 0x81fa084ca4abd5, 0x642aa19d2aa42e2cbd6, 0x233f54a4a8d29cbd7, 0x216556554252a94659cbd8, 0x4f506643c2900bd9,
0x8c06ea8629d491bda, 0x134204212484d40062ef, 0x87a1a13554ff55dd4d643e6ab20ea4c9c2ef, 0x2aa1d5537535979aace84aa35795dc2ef, 0x4c00024c80c91bdb, 0x8100019322856a2acdbdc, 0x54d5077e75dc2ef, 0xa9aa0efce2cbce,
0xa9aa37ce2cbce, 0x12c83c4cbd7, 0x100009aaa2a466cd308, 0x2600026407ad1bdd, 0x2a00f35d642ae73fce2c31f, 0x2166dd5c232a94659cbd8, 0x815f3fce2c31f, 0x102a37ce2cbce,
0xad4003575566ca07e409cbde, 0x42bb26eb543cbdf, 0x54003575566ca07e409c5f7, 0x80001f5d03f3e2c5f7, 0x94070001529e1bde, 0x4a000148e9528da1be0, 0x100003eba07ce2c5f7, 0x3eba07ce2c5f7,
0x520004acacafceb5e52ee49cbdf, 0x80000aefda7c2e2c2a2, 0xcca941d2543cbe1, 0x150a0b501f54f68faa7be2, 0x150a0b02f574368fa5cbe2, 0x1076000baf9955996ca0c9cbe2, 0x1000015df0fc2e2cbe3, 0x4a02955d7f9da81574ecbe4,
0x1000015d697c2e2cbe2, 0x66479750a8fce2cbe4, 0x200574f51e5cbe5, 0x1000b3756cf9695553eabd653aa5cbe6, 0x195553eaaca8c7eb2a5cbe6, 0x1b38256657e9020dcbe7, 0x200002ba07c2e2cbe2, 0x800000398159585fd462cbe2,
0xaee8beb722cbe2, 0x80121ab72b2a53eadca8ab722cbe3, 0x46f9b856657435b34722cbe8, 0x1000067f2aaaaa13eadca8ab722cbe3, 0x26eaab2759f90a543cbe8, 0x5656543548eb25cbe9, 0x800eac813aa7bea, 0x411aeade9fd462cbe3,
0x982fe9ed62cbeb, 0x11aefe9fd462cbe3, 0x2a90755ad4dbec, 0x405e8b529c09cbed, 0x13eb4beb722cbee, 0x13a8ae0e7574303ff22cbef, 0x413eb4bff22cbef, 0x400169587aeadb7f764b24dcbf0,
0x980fa4db4be7b22cbf0, 0x14db4bff22cbf0, 0x21b4bff22cbee, 0xea43a5f9c8dec6d4bef, 0x4303ff22cbe8, 0x2d3802083bee, 0x4378fce2ca00, 0x299029cbe4,
0x15482567fc5cbe6, 0x15092acb45cbf0, 0x2b505a1cbf1, 0x15280fe7fc5cbf2, 0x1280fe7fd21cbf3, 0x1280fe7fc5cbf2, 0x250067fce2cbf3, 0x1482567fd21cbe6,
0x12470c98c2a10bebf4, 0x20d45077555a9b4cbf5, 0x12e54175de5a9b4cbf5, 0x25cb8e5cfd042dcbf6, 0x6f657742aa4ebbaa85d3cbf7, 0x41a8367fc5cbf5, 0x830067fc53cbf8, 0x10aca42e9fd4a1cbf9,
0x128033fe7ecbfa, 0x8304067fc49cbfb, 0x972e3550baaae7d594bacbf4, 0x8304067fc5cbf4, 0x830067fc5cbf5, 0x250067fc49cbf6, 0x1283ae7fc5cbf8, 0x1283567fc5cbe6,
0x10000d0f4cb45cbf9, 0x472abb1bcb40dcbfb, 0xacaa5555386dfd5321d1acbfc, 0x412ceaaa8faa0c21cbfd, 0xb4aa2ef5de5a94bacbfc, 0x40a8d59550412a5bfe, 0x133d2ab617b0b4e14dcbff, 0x4a950941521cc00,
0x2501067fc5cbff, 0x102d57755543b4e14dcc01, 0xd870655776543b9ce4dcc02, 0x20030803c210615c03, 0x2eb22ae9e863aca9421df90eedc1ea, 0x250067fc5c1ea, 0x1d0a62f5546a330bca8d3c35d, 0x1d0a62f5557ce6179501c35d,
0x3a14c5eaa8c2e6179501c35d, 0x20074a2de7fe41c35d, 0x74a2de7fe41c35d, 0x228e9283be6, 0x822de7fe41cbf3, 0x822de7fc5cbf3, 0x10000100000c56ca547abf6, 0x104067fdc2cbf4,
0x104067fc5cbe2, 0x10067fc5c1ea, 0x9800003801be3, 0x85eecb4b0cbf3, 0x10e61637903cbf6, 0x542632a4a954bebf8, 0x9ec06dcbfa, 0x20000001634b19beecb45cbfb,
0x1152555b55ebbcb45cbf7, 0x67fc5cbe3, 0x1d555d3d91e8a674dcbf3, 0x8032a87739d211bfc, 0xb84061d590170a40cbff, 0xc954107749dd087cc01, 0x2abe0cfe94dcc01, 0x100b2aa14bece35d7c02,
0x2f0f5d817345c04, 0x807997572dc2ff24dcc05, 0x25006d1c06, 0x655404fe674dcc05, 0x1b557b4ee8a94dcc07, 0x55404fe94dcc08, 0xaec921045cc09, 0x2a003d0fad1c0a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x80b7d31fb2aa1b074bbe67c9cc0b, 0x19557b2dd7d7c0dcc0b, 0x32aaa765ba8fc0dcc0c, 0x32aaf65ba8fc0dcbb1, 0x655425ba8fc0dcbb1, 0x1d2655666c344cc0b, 0x1d00ba045cc0c, 0x1bb1fe56dd529047cc0d,
0x9a50b2aaeea9dd2845cc0d, 0xda821d2812e83c0e, 0xd8a1952812e83c0e, 0x1010aaaaaeea37dd284c4cc0d, 0xc84b2ab2aaba93b1bcdc1cc0f, 0x9c0acaabd8df75fc26e4dcc10, 0x655425b9fc0dcbb1, 0x8086429dd145cc0d,
0x1b316a5003c10, 0xcaa8409fc0dcc11, 0x232f8d421ad5d4eefe31c9df, 0x1701590ab2005c12, 0x100012a8e9550dc13, 0xfdf82aaaaaa0655de6fe2cc14, 0x7ecf55555517655de75dcc14, 0x10ab228656408d7ad509cc15,
0x97f2055555543b9fe4109cc15, 0xf9a05354c54ac16, 0x3e365545b9fc0dcc17, 0x7c6caa809fc0dcc14, 0x3b605655544a9fc5cc17, 0x4bdb33d656470b9fe409cc18, 0x1080bd00529cc19, 0x3b6056555469fc0dc9f4,
0x5a06a520012a55d1bb1, 0x2019a119a2ea84106d1bb1, 0x8200005e81fcc17, 0x92090664f0cc1a, 0x149ed6c1b, 0xbd61e957c1c, 0x36f2aaa14acae82bb72c9d3, 0x195550dfe85c36bb72c9d3,
0x22832dc1d, 0x4635b0a9db4abc1e, 0x805943929e1c1f, 0x32e2800009ac20, 0x80006094062801abc21, 0x1384a597db5d03e74bc22, 0x84e346abc23, 0x13a44ac6abaca,
0x27fee5085376af274bb14, 0x11b80c92abaca, 0x116f1524ceabc24, 0x1480c92abaca, 0x13b4e3473abc25, 0x800003ca123435abc26, 0xa741c6abc26, 0x1480c6abaca,
0x2b550c722866ed7ca0c27, 0x102c73abc28, 0x96902c6abc29, 0x10302c6abc29, 0x200000000902c6abc2a, 0x138146abc2b, 0x8202cabeb29ac2c, 0x929b5a8569ff3acebc2d,
0x10ac81677c2e, 0x5d5627c6abc2f, 0x6cb0d1bed2ac30, 0x10a7141c6abc2d, 0x270941c6abc2f, 0x27141c6abc26, 0x2702c6abc2d, 0x66c02197481c2f,
0x27e591d85376be74bb14, 0x118246abc31, 0x102c6abc24, 0x22de0aaa452a9ac2a, 0x4227efc52abc2f, 0xa6554a1d0afba7c0ac32, 0x3b6aed0b57665e1b3ac33, 0x455319aec32f72fe74bc32,
0x8ae51432f7fe72abc32, 0x320032abc33, 0x9650b2f7fe72abc22, 0x96132f7fe72abc22, 0x5a2a8dc52bac32, 0x213f7fe72abc22, 0x21b16e5f6ac34, 0x213f7fe5abc35,
0x40fbbe53abc36, 0x4a16d53e5abc37, 0x426d53e5abc37, 0x16a542f2eb3be5bac38, 0x173a54f2faefe72bac38, 0x173e554081c39, 0xa872429d2abc3a, 0x250b337be72abc3b,
0x427d3e5abc36, 0xa876555744bac38, 0x8000000024f0a6429d7c3b, 0x82a9685766426dd2ac3c, 0x29929affba53c3d, 0x11ffa9d3e9d7c3e, 0x75c0fd55c3f, 0x108e1905c40,
0x84b9baa8452abc3b, 0x84cbaa8452abc3b, 0x84cba9452abc3b, 0x84cba452abc3b, 0x46f5da99c52a9ac3c, 0x84fa452abc3b, 0x2000005a4055481c41, 0x84fa944abc42,
0x84fa44abc43, 0x1091c4abc44, 0x800007bdb8fc6192845529ac45, 0x800007bdb8c10c94265f49ac46, 0x4aba2ea94a72b474abc47, 0x825f59932955e19990abc26, 0x15f1f73a49fabc48, 0x3ea3256ca0c9fabc26,
0x231f73a0c9fabc46, 0x231f73a49fabc46, 0x86d6dc73210a4edd19ac48, 0x3ea3eca49fabc26, 0x463eca49fabb4d, 0x8b7b19c3c5bc45, 0x3ae10eb5fc14abc46, 0xfebffaeb5fcc37c48,
0x75c7ab9414abc46, 0x8c7ab9414abc46, 0x323b4a82149d520ac48, 0x8c7ab944abc3d, 0x1f509526f7daeabc46, 0x3ea2a4de0caeabc3a, 0x544aaa41e0ac49, 0x7d47aac4abc3a,
0x1b9f3adef5abc46, 0xebf9d6f7feabc46, 0x540eaa40553ac4a, 0x8fc0aac4abc46, 0x372d92bbcc32dc4b, 0x8c7aac4aba5a, 0x84f1d944abacb, 0x153575505665c663570febfabb1d,
0x1080d944abb1d, 0x100aac4aba5a, 0x102a9c4abb83, 0x2000001afb9fe522b47ac3a, 0x102ac4aba57, 0x46d6ca8dc4bac3a, 0x8612aa4d4eba04c34bc3d, 0x119843944abb4d,
0x7d5416f52dc3d, 0x12ade5554aa90892bac46, 0x8e6c3944abc46, 0x118c3944abb4d, 0x52192fba944bac46, 0x1184944abc26, 0xd9667654dd26ebac47, 0x118344abc3a,
0x103c4abc47, 0x173e5fdd3a3acdc4b, 0x21d3de5c2cacabc4b, 0x21d0c72957c9dabc4c, 0x10e9ef2e77ceabb8b, 0x2041ea105c4c, 0xa57432d001612c4d, 0x451fcaa53e597aebbc9dbac4d,
0x333a09652e29da9ac4d, 0x10874dbac4e, 0x21d3de5c6ea9aace, 0xbd9faf27cacacabb07, 0x9c04cc8010bb8b, 0xbddc9f2f4aaaacabc4b, 0x80fcea11e5e9550abc4d, 0x2700ce94a58541ebc4f,
0x17b2d75e43acacabb07, 0x43a7bc81ea9aace, 0x545dd58362ebb07, 0x2f053421ebc0bc4b, 0xb4155553212d4bd93c4d, 0x20000010fb8ef2a5bbceabc4d, 0x1682aaaa64209d93c50, 0x4155553210ddd90bc51,
0x4251de42fea9ac4d, 0x8142f20dd2eabc52, 0x422de42fea9ac53, 0x36030fb8ef21eeceabc54, 0x845bc860ea9ac52, 0x190280db990abc54, 0x80c3e92b8e19550abc55, 0xe82aaa82102eaceabc56,
0x845bc81ea9ac52, 0x1b01845859b70abc53, 0x97c001ea191c55, 0x116c2542801c56, 0x3612a140aa191c57, 0x6c06117e7dbaeabc53, 0x404ca9aa5847a50bc58, 0x22d80c22fcf2aca9ac53,
0xbbc004856a50bc59, 0xb8001c2b52aebc5a, 0x422fc5ceabc5b, 0x1500030856a50bc5c, 0xa9a03efbc5d, 0x82a000c2b4eabc5e, 0xa80a95505c5f, 0xade40b2c80cb3e4be2abc60,
0x4b01aa072c06abc61, 0x104099d02a9a1725abc62, 0x1f18000697de4ebc63, 0xf80b282c717dee5abc63, 0x290165058ea7962abc62, 0xa640f5bb901967962ab299, 0x10c000a00e0abc62, 0xaca02d8c0723adeca76ebc63,
0xadc01badc80cb07cb6cabc60, 0x8207addc80dc53cb54cabc61, 0x8207addc80dc53cb6ca9ac64, 0x2a505b8a0d3dabc65, 0x1040f5bb901b8a7962a9ac64, 0xadc01ddc80e433cb54cabc66, 0xadc01ddc80d473cb54cabc66, 0x8a02c86095dabc67]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x3a0020b09082dabc68, 0x1583c5015473cb5dabc68, 0x41048a301967962a9a299, 0x228c0004c9c60, 0x14b800000c2a5343f, 0x2e00e4a0bed4ef959d28732e, 0x8245180e437841b54cabc64, 0x1d900986f54a04abc66,
0x200e764072185eae5ebca9a32e, 0x8245180dcc33ec1571cab32e, 0x3a040b5b900326647abc68, 0x56be07dc80193336152eab43f, 0xbc01ddc80cb07e46154ca9a43f, 0x8245180dcc33cb54cab32e, 0x178245186abaa7c0aa543f, 0x8245180e433cb54cab32e,
0x8245180cb3cb54cabc61, 0xbc12283ec73c2b570dabc64, 0x1048a30196796a0abc61, 0x33b20131d4a014abc64, 0x1048a301967962ab299, 0x8a301b982054754cabb72, 0x2e701c8205ae2cabc65, 0x15b406e60bc6d7954cabc68,
0x1bb90099324c83abc69, 0x8a301b98204b54cabc68, 0x1048a301aaa65c0aa2b43f, 0x2282d4929b676ebc6a, 0x54a0028f27abc6b, 0x1048a301c804b54cab32e, 0x1048a301c804b6cab32e, 0x207addc84d8c1ec16ca9a43f,
0x1048a301824b6cab43f, 0x2f75b901cd83861dabc65, 0x15bb901c820646da9ac68, 0x20914603900962abc6c, 0x7c0030847abc6d, 0x2a590192086c4ea9ac6e, 0xad82ec07c3d3dabc6f, 0x45180ede06c53dab912,
0x209146030496a0abc61, 0x2091460304962ab299, 0x8a301c8206c16cab299, 0x8a301c8204b6cabb72, 0x400d8c072187c369954cabc61, 0x854d010a841a31bc63, 0x81d4b058a0f5d2dc69, 0x125540caaaeaae9d20c6c,
0x8a301c8086c16cabc61, 0x10cc613736a5d28d4cabc69, 0x80024085f6e3954cabc70, 0x12d40006abc71, 0x45184dc806c16cabc70, 0x8a301c806c16cabc70, 0x8342aa1904d53729aba6eb576cabc72, 0x20fe8ad591d20c73,
0x82a301c804b6cabb04, 0x4001e117eed96cabc72, 0x40d59d058425cc36cabc72, 0x800155c2587c396cabc74, 0x6d564a1d55955550d20c75, 0x9406aa3b77f0c7cabc76, 0x45180e463cb6cabc75, 0x8a301c805c56cabc69,
0x8a301c804b6cab32e, 0x2b3b2032410d82a9ac69, 0x820d4cabc74, 0x206addc80ec3ec16ca9ac75, 0xad80a357c3a5cabc76, 0x206ace82ec3dcc36cabc72, 0x40d59d90185bc83cabc77, 0x8a301824b6cab43f,
0x114603900d822ab877, 0x11460304d822ab912, 0x114603900962abc65, 0x8004866301dbc0c83abc67, 0x170054da9ac68, 0xacec80d5e520f82da9ac72, 0x11460304962abc67, 0x219b3f8de76ce4bc72,
0xa6d4203919646f3b67b1ebc72, 0x8e10cc936e61efda51bcabc75, 0x275d9901b980855c23bca9ac75, 0x4e9901b98086c16ca9ac75, 0x2a1039edd400ebc76, 0x4f901c8086c16ca9ac75, 0x4f901c8086c16cabc78, 0x41f901c806c16cabc79,
0x14fcc80e41f3416cabc7a, 0x4f901c8206c16cab299, 0x29f086a9aa05b1ebc7a, 0xb8f2001a16cdc7b, 0x23c8174505eb571cabc7c, 0xadb82eb9c2a12c3ebc7d, 0x566406aa9b2acb54ca9ac7e, 0x4f901c806c16ca9ac75,
0x4f901c806c16cabc75, 0x5c00b0843ebc7f, 0x85200c87a3582abc80, 0x8e42b6000b5fb1c81, 0x8701c8086c16cabc61, 0x36d04a9252a411dcdc72, 0x3659080e41792a416cdc82, 0x1b68073a7d2a411dcabc83,
0x8701c806c16cabc61, 0x2f253f8de76ce4bc70, 0x27c86a992086c16cabc82, 0x2e3b5084a9fccfb96aeebe2ebc83, 0x536a10953f93b976ea7b1ebc83, 0x27c86b92086c16cabc82, 0x4f90192086c16cabc69, 0x1b041811cabc78,
0x8f2a0006ccabc82, 0x4f901826c16cabc69, 0x10cdd84b5a594ea3ac83, 0x8ef612593bac36ea7b1ebb9e, 0x8701826c16cabb9e, 0x675e90b1abc84, 0x4179901c820647cabc85, 0xa43e012de52300c86,
0x33b2039b6ca6e745bac87, 0x4f901c8204b6cabb72, 0x41f901c804b6cabb04, 0xdff8435e4352ac8c36ebc79, 0x2f6d9901c861c3b1cabc7b, 0x6c5901c804bb1cabc7b, 0x108656640732b07cbd0cabc64, 0x6c5901c804b6cabc64,
0x4f901c804bb1cabb72, 0x8458eab33abc7b, 0x4f901c804b6cabb72, 0x2fbf01c83e5851abc64, 0x2d00e74e1c31dcabc7c, 0xaa85421a779653dcdebc7e, 0x42a10d79972a8436557bdebc81, 0x8701c804b6cab32e,
0x6cd2c86cabb66, 0x8701824b6cab43f, 0x84356c75bd847a50bb72, 0x10a52908c1d203c79, 0xd8b2039040d822ab299, 0x9f2039040d822ab299, 0x9f203900d822abc75, 0x106c02e9184201c7e,
0x10e03900d822ab877, 0x27aa80e41f2c6dabc61, 0x4f901c820646dabc61, 0x27aa806c769c1ddabc75, 0x4f901c80646dabc75, 0x4177750955bb6c866cf70fbc81, 0x9b84354ce30327fdabc82, 0xb4e12a9928367cfddc85,
0x17195d4026b97f2c3594abc88, 0x104e039040962abc82, 0x10e039040962abc61, 0x417080e433e4d0dabc81, 0x67540736a5073caceabc82, 0x417080e433e46dabc81, 0x5200a9aa05570fbc82, 0x10e03900962abc65,
0xfc80ede06c5dabc75, 0x127c264a77586dd4e909ac81, 0x49d3709549dd52f36eb23ebac82, 0x4f90d53240d822abc88, 0x1284aa4ef29507c89, 0x10d64dc34d6de086c4ea9ac8a, 0x11e6434d6de086c5dabc8a, 0x4f90d7240d822abc88,
0x9f203240d822ab299, 0x8701967d822abc69, 0x3ba5b0955d9bd79909ba532c6e, 0x82ef612a193badec239529fbc7e, 0x8270d704d822abb89, 0x870d704d822abb89, 0x10e0304d822ab912, 0x22bccb873bc3ab41a9ab83,
0x1085addb89, 0x2b200003abc69, 0x9f203240962ab299, 0x6c95501d821ca39dabc61, 0x9f20304962ab299, 0x10e0304962ab299, 0x80000000b4912, 0x1dd9280e4706eece4bac8,
0x3203900962abac8, 0x168000843ebc5e, 0x12ec0723976ea754ebc59, 0xbce0391cb08c0bc67, 0x12ec0723976ea7577bc6f, 0x203900d822ab877, 0x101c804b54cabc53, 0x101c804b6cabc59,
0x5e701c81f82dabc6f, 0x320000ea53c75, 0x203900962abc65, 0x5cc186852c2a754e9ac6f, 0x8a04d87a81cabc7e, 0x86b826c154cab892, 0x86b824b54cab43f, 0x6cd2c55cab892,
0x80ecd0d35caba1c, 0x400085743ebb9e, 0x1b2858cfca0f1ebc78, 0x100001ca126399d37905f5411e9ac79, 0x101824b6caba1c, 0x2f386bd8f09e0abc79, 0x2f386bd8782dabb83, 0x1284a9fcb85e657676d6e0ac61,
0x4286bd8f082dabc7e, 0x2a0435ec3ec5dabc82, 0x100029bab5248eefd61b84d0dabc83, 0x80014dd5a023f7bf0faaeb846dabc83, 0x10d704962abb83, 0xbc0008423db3abc82, 0xfb80b3ef29584c83, 0x20304962ab299,
0x406a8a072416a2bc82, 0x407e9640f2aff2fd502bc88, 0x150196a02d4a0c8a, 0xeb64c79f926a8e556ac8b, 0x249ef5951742d20c8c, 0xe984a1ef23986e153adfeb99b, 0x3a5b0f6030a8b56ac8b, 0xceecd87ab8d26395579d3adffac8c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0x74b602030a8b56a947, 0xb824b54cab99b, 0x10f83cb32000c9c3cab11f, 0x8095533c81c2fd54f0cab11f, 0xb824b6ca9ac8c, 0xb824b6cabc8d, 0x21b2003abc8e, 0xaaccec805e405adefbc8f,
0xaaccec805c3944facdabc8f, 0x104962abc8f, 0x7dc35e47990c8c6a6bc90, 0x5c35c2427dfca9ac91, 0x4e039010862cabc67, 0x86bc80844fcabc67, 0x9c35ec784f4cabc79, 0x54000a4abc92,
0x26b8068d7f62ebc93, 0x435c2427dfca9ac94, 0x9b86bc80843dd2abc95, 0xfb80d7ef29584c96, 0x11b4003412dc97, 0x10b8ea354201c98, 0x9b86bc8084f4ca9aac8, 0x56dc355a150963d4ebc7d,
0x232d801cbbf1ecdc99, 0x27ab801cbbf7cdc9a, 0x1b708ea482abc9b, 0xb86bc8084f4ca9ac91, 0x270d5309083cabc9c, 0x9ea017901087abc9d, 0x86bc8084f4ca9ac80, 0x4c7f7092c9dc39b755eeebc9d,
0x86b8484f4ca9ac79, 0x800c83b657ea9c94, 0x10d709083cabc94, 0x2b1a86bc8090fcabc9d, 0x20fc80e4b4f83cabb04, 0x270d790083cabb04, 0xfb86bc81f893a9ac87, 0x9b86bc804f4ca9aac8,
0x2b6e1aad0ac95d23d1bebc77, 0x205c35e463cf4ca9ac77, 0x40b86bc804f4ca9aac8, 0xb86bc804f4ca9aac8, 0x4d7501c96902cabc77, 0x5435e4027dfcabc7d, 0x20d435e40c3beecabc91, 0x86bc804f4ca9aac8,
0x429011da49486bba0ac53, 0x43b86bdbddaa72195dd1e9ac7d, 0x86b824f4ca9a43f, 0x2002d0c5c9ac8, 0x325018c054aecabc79, 0x1958000d555c7d, 0x2d0d70483cabb04, 0x10d70483cab43f,
0x2e030483cabc21, 0x96e000159b5bc80, 0x2030483caba1c, 0x2050903cabc91, 0x20500174cabc9c, 0x10483ca9a01c, 0x10483cab11f, 0x210402b22bb63,
0x2e1ae78526152eaefbc9d, 0x170d7901087abc95, 0x170d7089087ab906, 0x170d709087ab906, 0x2e0309087abc95, 0x8435e475bd847a50bc9d, 0x5d425527791bab87a50bc9e, 0x15baa541d50cb66426edd9fbc9f,
0x10d7090893abc61, 0x10d7901087abc9d, 0x270d709087abc9e, 0x10d7187087abc9e, 0x10d709087ab906, 0x40000e57750931c9667764e57779ac7e, 0x43284b4ef29507c9e, 0x20309087abc7e,
0x1701cd83866abc9e, 0x2e03900866abc9f, 0x2e0390087abc52, 0x2e0304893abc53, 0x2e030487abc87, 0x14806d5da1ba53c9f, 0x101c85b893aba4c, 0x5e901cdaa432d41ca0,
0x203900893ab88c, 0x4b750950a1ba2bc61, 0x6743bc866abca1, 0x5435e6d4596b20abca2, 0x2aa014a404abca3, 0x5d42552a9958eba2bca4, 0x101cd83866abc9e, 0x101cd8387abc65,
0x20390087abc5b, 0x20304893abb8e, 0x2030487aba1c, 0x3a15901d5fb6c964ea2aaadd94b, 0x1d00f2b2174d9001b78, 0xc85b893ab162, 0x1900893ab17b, 0x6d6676402a6350569f559d4b280,
0x805b5999590d571a82b1d40b2fa, 0xcd83866ab280, 0x10482b2ab2fa, 0x190087ab280, 0x104893ab42b, 0x10487ab2fa, 0xb84dcd9de52b325acbeb501, 0x2f65ec82eb94c,
0x9210dfbb1a4dd641d4eb950, 0x12bdc25565de65dd7575554ed5971ace, 0x24aa855a15d5087b78, 0x5c07361ec951fcab950, 0xb80e6db237591dacdacbebb92, 0x4a4ac82ebc4d, 0x5c07361ec93fcab950, 0x1501c808351fcabb92,
0x407361ec93fcabc6e, 0x102e0aaaaebe5593b77d372edebe9ac9d, 0x5c15556c359d77d374cdebe9ac9d, 0x406aa8079016a5c9e, 0x80000b4a14ac91ca1, 0x81e9503e54a503596cabca4, 0x406ab41e08060dca5, 0x2e0ab72af78396ca9aca6,
0x2e0c2555ee7dd4bbef610ebe9aca7, 0x5c156e4378396ca9ac9d, 0x2e0b2b6b61550765c3e9aca6, 0x5c17e4378396ca9aca8, 0x80e644833fcabca8, 0x2b195451ca9, 0x9f8dcae31fd40a852bb34fbacaa, 0x5c17966c78d2a0ca9acab,
0x1701c80833fcab950, 0xd84aa955212b2d1cac, 0x101c80833fcabb92, 0x8370954b4142d1c6e, 0x5c2552d054f616ebca8, 0x2e1ae3682b3f616ebcac, 0x13b84afdb756dcaf616cdcad, 0xb80e6c39616cabcac,
0x102e137278cbd52ccab32e, 0x29786a9aa05b1ebc7a, 0x2e18002491cad, 0xa867764156e7ca5142b91a9acae, 0x106e137278cbd56ca9acaf, 0x2e137278cbd52ccab32e, 0x2e137278cbd56ca9a32e, 0x556c34a9adceaa12bcb0,
0x4906aa52b16c91cb1, 0x130e1aa94fe942eb20cdcb2, 0x5c26e404bd56ca9acb0, 0x3ee0d0cebcb2, 0x12bc3ca0fd2acb3, 0x20dc26e46d184fcabc66, 0x20dc26e4f184fcabc66, 0x5c26e4f184fcab32e,
0x24c86aa52b15c2dc66, 0x55ecbb213732e4bdc3611ca9ac6c, 0x5ced09b9fd90ad9e4ca9acaf, 0x168f40801cb4, 0x1397dc156e7d4215142ea11ca9a939, 0xb4ee13732ed394eea1ca9ac63, 0xb84dc8084fcab32e, 0x1701c8084fcabc6c,
0x1d50d5036103ebcac, 0x2a1ab7ab58cdc6ebcb0, 0x1d00aa52b141ebcb5, 0xa84dc809616ca9acb6, 0x101c8084fcabb92, 0x4ec17790a9b6e76a979f0fcaebbabceb2e4, 0x1350edc26e6d52595d9790eacbeb5bb, 0x150edc26e6d52595d9790eacbeb5bb,
0x27b84dcdaa4d97550eacbeba4a, 0x674b6e1372eabf65ddf9b5377d71c67, 0x36e1373e1be10fcab5bb, 0x2e1373e1be10fcaba4a, 0x2e1373e1af0fcabc67, 0x26a1db84dcdaa4aaabbf210cbebcb7, 0x4c7b709b9b54b42f2aa10cbebcb7, 0x47b709b9b54b42f2aa10cbebcb8,
0x6dc26e7c1610cbcabcb8, 0xabb9dd5dc2520a852faabba0acb9, 0x12542f0015a2cba, 0x4d43b709b9b54b42f2aa10feb2e4, 0x4c7b709b9b54b42f2aa10daeb2e4, 0x11edc26e7c1610fcab2e4, 0x6dc26e7c1610fcab2e4, 0x11c612a968015bb,
0x5c26e7c1610fcab2e4, 0x5c26e7c0b0fcaba55, 0x10000000936e1373732766cbaaaeeacbebb6f, 0x85701afdc1584c67, 0xb84dc8090fcabb6f, 0x327af5d32771cb7, 0x42b84dcdaa41d3771cdacbebcb7, 0xb84dcdaa41d3771cdacbebcb7,
0x21db82faa8e13aa91cb8, 0x11c60ab73e506429376ca9a926, 0x2e1373e1be0fcab926, 0x49b709552aa533af2b6eba4a, 0x1365c26e6d46e08e56d1c62, 0xa8425a9590cac82ebca7, 0xdb84dcdaa533af2b6ebca7, 0x24c8499559d03cb7,
0x85709b9b51b95675e646d1c62, 0x5c26e6d525555d799b96ebc62, 0x8a0b51a535451ca7, 0x200ee77642955d76e011efa9ac76, 0x170614b72aa2e45593bca9ac76, 0x25a8550864ed594ca5, 0x12afacad0cbfd677cad4cb9, 0x11213732e1611fcbcabc76,
0x11213732e1611ffcabc59, 0x5c26e7c160fcab2e4, 0x2e3800142d1926, 0x2a2426e65c29216ca9ac59, 0x493184aadaab95653b3676e9ac62, 0x2498c26e65c13416ca9ac62, 0xecec8a771c76, 0x92630d18692981ebca4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0x5c26e7c05fcaba55, 0xb84dc8120fcab2e4, 0x2e03d5dcb249216cabb6b, 0xb84dc804fcabb6f, 0xb80e6c093fcabc59, 0x41b829ec82c16ca9aca4, 0xfb829d99e12d41ebcb9, 0x1495492b432f971cad4cbb,
0x20dc14f640c7b96ca9aa3b, 0x1701c8120fcab2e4, 0x361800142d1a3b, 0x1701c804fcab2e4, 0x3aa014a400ebb74, 0x419750d73850e13aba1e, 0x8ec027eaa9074676ebc59, 0x80005b298c26e5cdc13416cab877,
0x2a1373eb5896ca9a877, 0x80e7c05fcab877, 0x101c8090fcaba1e, 0x75426e743896cabc59, 0x83ea02c9400ebc64, 0x2303ce80e2cabc72, 0x426e6c07fcabc72, 0x3a1802abc7c,
0x22a82ddcb249216cabb6b, 0x101c804fcaba1e, 0x74c0001ebb6b, 0x54c0005abc59, 0x1592c81e6cf20c211dcabc6a, 0x1bb02cd80216cabc6a, 0x740a003abc88, 0x102ab66406a0abc8d,
0x20c0abeb73203f3abc8d, 0x55555fd54a6f584ca4, 0x66d405fcab952, 0x1d90c10002c8d, 0x373e1a7fcabc9c, 0x7640aaaaa990801cbc, 0x6e7c05fcabc9c, 0x1dd902acaa554216a954cbd,
0x67c05fcab952, 0xc804fcab952, 0x1f57b0f23fd3dd96b, 0x1dd91323fd3ddc6a, 0xe9406c00ba0ac9c, 0x2902642aad161fdabcbd, 0x277a080e7c68f3aba4c, 0x1042e0390093abcbe,
0x250df573b801cbf, 0x24a84015043ab2a1eaeddcc0, 0x23abb80e7c69e13abcc1, 0x4757701cf81613abcc1, 0x86a72e12aa1551b8b3ea50eddcc2, 0x6e424ee9d8c10ddcc3, 0x4000140b84dcbaaa43bf5f57ddca0, 0x47b701cf81613abcc1,
0x1494234a7eaad0741cadabcc2, 0x47b701cf80b3aba4c, 0x8f6e0390093abcc1, 0x9ee12aa53b8b5fd3ddcc3, 0x2e0390093abc52, 0x203950053abc9f, 0x86a08757461d5d2ca0, 0x10520320a54903cbe,
0x26e11bb27eaa342dedabca0, 0x203909013abca2, 0x10a5574015043ab2a7aeddcc0, 0x101cf80b3abca0, 0x20390093ab88c, 0x2aaaafeaaa16aacd1dc9f, 0x6f6656c2d56d5d46ed99f55dacdd94b, 0x20f00003d9959011641465d0dba96b,
0x213ad85aadda8dc59f55dacdd94b, 0xce80eb3b96b, 0xa54614dc6a, 0x190093ab94b, 0x1709553d755f7056fd771ca2, 0x1709b9575482b1eebbebca4, 0x5c26e6d46922cabca4, 0x932127775f472dcbd,
0x1705f772ea3cb7bcabcab, 0xfaa80952abcc0, 0xb84dcda80a2cabcab, 0x5c26e55d7ed76755ebbebca2, 0x5c26e6d4686cabca2, 0xb84dcda804cabcc1, 0x151202aa240d46cc2, 0x1012a925516a0022e0,
0xb84dcab80922cabcc4, 0x24db84aa5b612cd1cc5, 0xdb84aa64b612cd1cc6, 0x3ae12a992801cc7, 0xb84dcd8086cabcc4, 0xb84dcd806cabcc8, 0x1509552aa400cabcc9, 0x84dcd8703cabcca,
0x3a0006cebccb, 0x84dcd806cabc72, 0xa47325dccc, 0x2d01cd806cabc79, 0x101cd806cabc79, 0x574ef21aabef255dd7bf5573df7019, 0xe85fc0beeaa55dd7bf5573df49a968, 0xdcd806cab019,
0xcd806cab968, 0x23db82aaadf9556ebf5d71eba37, 0xd8ee0aaab7e555beffabebbbebccd, 0x5c26e7c6922cabca4, 0x14942c51bcce, 0x36db70955b972aac1572bebebccf, 0x2605c26e7c686cab939, 0x205c26e7c686cab905,
0x6dda105555bf31a95dfc2e571e9a939, 0x5c26e7c686cab88e, 0x4f04a165d4c9b, 0x40b84dc8586cabca2, 0xb84dc8586cabca2, 0x23db84dcf83051caba37, 0x23db84dcf8071caba4c, 0x40b84dcf830631cabc9d,
0x866574dc26e7c5514e51cabc63, 0x40b84dcf83051cab32e, 0x40b84dcf8071cab32e, 0x42b82a89057e90eba37, 0x40b84dcf804cab905, 0x10b8e1373e6f1c8e71cab939, 0xb84dcf8071cab32e, 0xb84dcf804cab905,
0x204726e56748d1cab019, 0x1709b90051cab019, 0x1709b9003cab939, 0x84dcf83051cab8f7, 0x109b901051cab8f7, 0x109b90051cab8f7, 0x84dcf804cab877, 0x109b9003cab877,
0x876e0ad90cfe82b61777718f7, 0x2e03901051cab8f7, 0xa5544a8cb9005905, 0x2e0390051cab019, 0x1d240d4352d2e4, 0x2039003cab877, 0x19003cab905, 0x1387dcf8dedcb5fd3dd91c,
0x10fb90055ab91c, 0x20990055ab939, 0x104cf8c07aba1e, 0x104cf80a6aba4c, 0x2099f000aba4c, 0x2099007abb17, 0x9b61aa674d9cc2bd3fbb20, 0x20390055abb6f,
0x190055ab94e, 0x101cf8c07ab94a, 0x175095533a53276ebd29fba1e, 0x2039f000ab94a, 0x2039007ab94a, 0x19007aba1e, 0x1684b5520a86eba50, 0x15d006a160d41b20,
0x40b82aaa9de8dcaeeb32e31acbebb92, 0x5c15554ce34291afcabb92, 0x920d59d54b96cd3fa371c5b, 0x5c2554ce34291afcabb92, 0xdb84964762fca82c62, 0x5c2554ce345afcabb92, 0x4fc6e5718fea05577ee522cbac63, 0x218c12196b4c94fcdc65,
0x27e372badf6aa055774ee522cbac77, 0xb84aa99c03afcabc65, 0x1709553380753abc52, 0x170955338071cabc53, 0x170955338075abb77, 0x41b84a864762fca82c52, 0x5c2554ce347fcabc62, 0xb84aa99c05fcabc62,
0x5c255ec5687d4352dc65, 0x2e12aa67000abc62, 0x2a76d0861aabba84b3aefb36aae35971911, 0x8d505aa0ac54c77, 0xa9db6dc1555ee64b23b9f5971acbebc7b, 0x54edb6e12af733ef23b9f5f1acbebc84, 0x153b6db8235f55d5992a92754acbfab94, 0x2a76db7095d5955f75dbb9975971afcba8d1,
0x21fa6caaab42c228414c, 0x20dc255ce0ec91afcab247, 0x85709549dc153848d1, 0x9dc9420c2ea1d4a86f2eaaafa371950, 0xbdb6dc38d756557dd4199755571acbfa950, 0x5c255ce3491afcab247, 0x5c255ce345afcab247, 0xb84ab9c68b1cab247,
0x24e92fb53f556aaeeec8c1d813, 0x24ec84a9adad9d5774ec72953ba813, 0x17095738071cab32e, 0x17095738075ab32e, 0x2e12a6b6bb6cfca8288e, 0x2e12ae7000ab950, 0xb84aa9dc9de4773ea0ebeba4c, 0x15242013ac25451a55,
0xb84aa98c30f8691cabb4d, 0xb84aa98c3d9231caba4c, 0x5c2552d054e14febb71, 0x17095531808b1caba4c, 0x17095531808b5abb4d, 0x20dc257564dcabaaeeb3372e31cbab77, 0x565765236557565afe76b32f2dd2a14c, 0xb84ab8c3d8b1cabb77,
0x1285ea8ca003b92, 0x13b92842119ca2abbaee9d4571b92, 0x106e08cebab26feebabba35571ebfab94, 0x1709571808b1cab247, 0x1709571808b5aba4c, 0x170957018b5abb4d, 0x4fd764ae397daa8155dd3b94edfcbab94, 0x10864a0bed57554d6abba7722dfcbab94,
0x4219284aaeaa9ad5774ec60afcbab94, 0x557554ec2abba7723bf1cdc21, 0x4219284aa98cc358d1cabb94, 0x1b0950aa9d85577764691cdc21, 0x49284a9adaa9a9d5774ec60afcba813, 0x4219284ab8cc358d1cab813, 0x170957180b5ab32e, 0x17095700d5ab813]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x2e12af723b6cfca82b04, 0x2e12ae0302ab88e, 0x2e12ae003ab813, 0x3a003ab950, 0x4484aa5a169f1a37, 0x4207abdc8ad1543b04, 0x890d53180aa2caba55, 0x1949546eaeacaa5757764b954b1d,
0x890d718084b1cab14c, 0x46bc7904a0fd2ab04, 0x8a01e107a2bb1d, 0xda4aa0765575664b3a6ae54ebebe9ab73, 0x10ea3755ee4ef3bab3360ebe9ab73, 0x8b0d700a31fabb8f, 0x80003ca40dd75667dd75754376a3954b94, 0x8b5d59697764bd4c21,
0x1000357291babab33eeb2abab3376a3954b94, 0x86b8c1ad85231cabb94, 0x86b8c3d85231cabb77, 0x10d718085231cabb77, 0x2315421dcca64aa49a31bb94, 0x12e9c0006abc52, 0x815d534209400ebc53, 0x23095426eaa67dd42eeb3272acbebc62,
0x86b8c1f84b1cabb73, 0x2704001a0abc62, 0x238426a8415b8a6ebc63, 0x10d718084b1cabb73, 0x10d71808b1cab247, 0x10d71808b5aba4c, 0x10d7018b5abc63, 0x890d71804b1cab14c,
0x8755d0ee652d5309da11beba55, 0x86bbe805231cabb77, 0x86bbe804b1caba55, 0x10d71804b1cab14c, 0x10d7180b1cab14c, 0x10d7180b5ab14c, 0x10d700d5ab247, 0x21ae30102ab32e,
0x21ae3002aba55, 0x21ae0302ab32e, 0x21ae00e0ab88e, 0x14800184e957b60, 0x6c05d021294db77, 0x4fd0207b24ab8f, 0xdb8f36565452aa85a94db5b, 0x21ae003ab813,
0x5c06e000abb5b, 0x21f20141abb94, 0x406e000abb94, 0x260001ae12956abc6eab6e971c72, 0x406003abc79, 0x11808b5abc84, 0x230102ab2f9, 0x20302abb66,
0x100d5abb70, 0x1007cabc31, 0x2003abc54, 0x92095d3b751add57fa371c88, 0x4901daaaefcb95dd57fa371c94, 0xb84aca9d87b9f594acbebc88, 0x54ec0a645d55c94, 0x57429e3d183420c9d,
0x4a05dd28f40c9f, 0x2e1ba761ee47291cabc88, 0x32a7605ee675c60dca0, 0xdb4555281ca2, 0x365494069d4ca4, 0x12aceec874b2b4acfdca6, 0x4ab2a6ea16855556953dcaa, 0x255f750b4aaab4acfabca6,
0x15316a1503cab, 0x255d3750b5d6d556953abca6, 0x255d3750875d6d55695abca6, 0x3a7605ee4ae95abca0, 0x4000005b459281caa, 0x3a764b8e675c60abcae, 0x9d85d5503caf, 0x6c1d295ad7dd592acb0,
0x237d950874c72574efa9acb6, 0x2e1ba761ee5691cabca6, 0xb84ae9db57675b5d4ebcb6, 0x5d60eec87cbd, 0x17095593b54aeceb614ebcb6, 0x12d54aa150a955ea5554cc0, 0x5542aa150a8555ea5554cc0, 0x321daaaeaabdcca87645f51b8a6,
0x43565dd6fd76ee460afcab8a6, 0xaa849481b75b73, 0xb83badaba8dc2491cc0, 0x2a13554aa50aeca8b54cc1, 0x26aaa854b32baaab27fb94cc3, 0x11d6e57555ec0b54cc4, 0x2e1ba6ae1ee460afcab8a6, 0x2a3540c20cc3,
0x86aaacaaa764d45b0dffacc8, 0x2e1ba761ee460afcab8a6, 0x213554aa50aeca8b54c6c, 0xbc90c921903cc1, 0x135542aa150aeaaa8b54cca, 0xdbc03287ccd, 0xb83bca9ab9a59975b3cabebcc0, 0x5c374ec3dc8c11cab8a6,
0x1d3b02f733b271cab968, 0x3adb70b8f2ba0a9ac88, 0x1061eb2b2b321aa4faa91cb6, 0x20395375082f72e732afcdcca, 0x41b8c3acacacc86a91a9adeefaccf, 0x170d95375082eeb2e7350bbbfaccf, 0x5c374ec0bdc831cabcca, 0x1d3b254c733b214cabccf,
0x10f59595991eaaa4faa91cd0, 0x203d3b3e5d64b271cabcd0, 0x10808210e943da2cd1, 0x21732b2aab26d5552cbcaebafcdc9d, 0x41077640bd4cd1, 0x23a4948e954cd2, 0x32994c84193820cd3, 0x521d54949461954cd4,
0x407b2aab2f555797f951afcabc9d, 0x100156a55c77feea5cd5, 0x407b2aab2f555797f93afcabc9d, 0xe8ec0aba2bcd6, 0x2094a990564b61a579acd7, 0x1d01e683cd8, 0x2e1bb2abb65555797f93afcabc9d, 0x4072b32b2f5552cfaeeecdcd9,
0x45a765575eaaaf2e751becabcda, 0x49004c9ed7cdb, 0x5c3765576caaaaf2ff271cabb2a, 0x5c374ec3dc831cabb2a, 0x5c36d6c0bdc8c1cabb17, 0x56c066744dc9d, 0x2ebeb9bb51dca6, 0x7c132095e0acd0,
0x4a5dd2a805cda, 0x5c37ec0bdc831cabb17, 0x81f6abefef5dca6, 0x49d955152ad281cca, 0x5c37ec3dc831cabb2a, 0x2e1ba62ded566c11cab7af, 0xa95b29918d56542a59504eba94c9d, 0xabdc374e6dab2199b9dd1cab019,
0x127749dd1f40cdc, 0x2e1ba615cd6e66c11cabcdd, 0x2e093ba09757ba6acde, 0x8f2b24a4ddde4b5dcdf, 0x2e1ba615dee66c11cabcdd, 0x2e0b2aa552eaab8fd411cdce0, 0xb82caccc99c2afaf37295abce1, 0x15815d02ba01ce2,
0x4482aaaaeca42aeeef37671cdce3, 0xb82aaaaacca42afaf2eb671cdce4, 0x2e1ba62dee66c11cab7af, 0x2e0b2aa67297567c5d48a6, 0x17049593b3749757a1ce9acdd, 0x3ef2bdf95754df74c9631ce0, 0xb82cabd9ba7dddd664691cabcdd, 0x9ae0bce760fbe946face1,
0x9ae08aaaaa760fbea846face5, 0xb82aaaa9dca7dddd664b1cdce6, 0xb822caa9dc8674dd67656d71ce7, 0xb82cabd9ba7dddd664b1cabcdd, 0x24aaae8215d507ce6, 0x2e1be2dee66c11cab7af, 0x1000000af15af5a9acdd, 0x56392aaab33a93705dd23ace7,
0x407904afd4ce8, 0xac73566676de4ddd7a91bcabce7, 0x11c8e057640757d2dce9, 0xac7356664eede65ec3aa51bcabce7, 0x2e1be2dee64b1cabce7, 0x252cae95aba01ce9, 0x4e90640e5d4cea, 0x95aba50eaeca44baceb,
0x1f9b24d6e5cd1cabcec, 0x2f164af5a9aced, 0x32994ca805cee, 0x1f9b25ee5cd1cabcec, 0x77cd50cb65401cef, 0x2a193b04d57dcd5abcf0, 0x5c37c5bdc831cab8f7, 0x203f92d4c733af1cabb17,
0x95aab3b21d0ca44bace7, 0x94593b90ca9faaa40ca9ace7, 0x654a264d2edcf1, 0x7745aaaceca54d66efd25cf2, 0x7efcd55592a54d65fe5d25cf3, 0x36bb2994c8107cf4, 0x29f35667652a6b2eb7e91bcabcf2, 0x1b2a42a524fd71cf3,
0x101ec9dcbe6e5cd1cabcd9, 0x20329dcbe6e5cd1cabce7, 0x77cd50c8abe02cf2, 0x26a864ed2a7aeaafef1cabcf2, 0x233eeaaed2ad281cf3, 0xb86f80dc831cab8f7, 0xf80dc830ddb2a, 0x86f80dc8c15ab7af,
0x8b257efabcbc, 0x80000b9257646c9466acdd, 0x155509d99cdcd57a91bebcf5, 0x1f16f733af5ab968, 0x403e03733af5abcf5, 0x401ea9aada9542bacf6, 0x1f192f72fef5abca0, 0x542ca98ff5dcf7,
0x9d21ac965f237f7efabcf8, 0x453543b2f9b97f7efabcf8, 0x80543b2f9b97f7efabcf8, 0xca640c80edcf9, 0x1020b2a9481cfa, 0x40d4a95552aa466acfb, 0x3600b548e2bcfc, 0x114a9d9d94f8dc74ebcfd,
0x8a549beecdff8dc74ebcfe, 0x403e33ee4af5abcf8, 0x150c9d82ebefef5abcf0, 0x86f80dc835ab8f7, 0x8076b5f420cf8, 0x1d0102ab3b252cb5c760cfe, 0x11c735556764a59d5774bafebcfe, 0x8e35aaeec9c87e5565c5591bcff]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x542634aae87d00, 0xb8236bacec9c72aaaaef4cdd01, 0x17046b2ecafe5564b5abcff, 0x1706b2ecafe5564b5abcff, 0x20acec98cc7333af594d02, 0x4a135556764c6ebeaba2dbcebd03, 0x100001628d6abbb2736feaaab22dcbebd03, 0x80698cc5bacfabd04,
0x1146b9dd939b7f55559d4dcbebd03, 0x10d2ecafe5564b5abcff, 0x193564a634a845b75d03, 0x2e09a5d9264de4b5abd05, 0x40724a6dd2ad06, 0x21a5d9264de4b5abd07, 0x5c1187bb37afaaaab2ef4cd986, 0x2e09a5d926664b5ab986,
0x209a5d926664b5ab986, 0x437c720664b5ab986, 0x2e09ba6be19d564b5abcfe, 0x2e09bebe19d564b5ab939, 0x150d54a9400cab939, 0x209ba6be19e64b5ab019, 0x170d5533bf97567c5d411c, 0x4635e942aa8f54345,
0x1704d975f7795565d41591b5b7, 0x75fd2190835abb73, 0x42b51aa2d20b93, 0xa8150829507c9d, 0x209bebe2664b5ab019, 0x21bebe2664b5ab019, 0x1f0aa11e6d4362feb5b7, 0x7c0aaccab872ab3362febcc0,
0x437c62664b5ab019, 0xbac4cba82cc0, 0x168654c3761a85de2bcfe, 0x3fba4ee8f684cff, 0x9be1b26664b5abd04, 0xf9ba33b5542f7b5bd05, 0x26aaacc99cb2aa1b5dfebd05, 0x170459553b933fbcaa85c0be9ace5,
0x26aa9d8215d507d07, 0x4137c2e64b5abce5, 0x2a76f761a85dd229ad05, 0x11a1b26664b5abd05, 0x12d42a866641efdd08, 0x179eb2133b64de4b5abd09, 0xbbc755552a7de6665c55dce0, 0xbbc7957199ffe664bb0abce0,
0xbc7957199ffe664bb0abce0, 0x437c2e64b5abce0, 0x10d54aceb665cd5abd09, 0x43822aacbfaa84bab2f3ba194d0a, 0x209bfeb3a2c835abd09, 0x10d5ff9d165e4553ab8a6, 0x3e65aa9d974103f1d0b, 0x209aa779d165e4553abd0c,
0x209bebf3a2c835ab2e5, 0x4137c73a2c835ab2e5, 0x26cacdde8bf2abb5b7a6, 0x104dd993bd6cf8e0ab7a6, 0x1355ee4ef5b32e6efab8a6, 0x1355ee4ef4bab2e6adeabd09, 0x80000005042e975ef2f24dedd0b, 0x4137d7a2c835ab2e5,
0x1d9d906665cd5ab8a6, 0xf952aab32b254a85b94d09, 0x4a555553777929557cd591bd0b, 0x4d5931cdbd565cd5abd0c, 0xf9eeb320a55a9bf1d0d, 0x2a6f254ab44bad0e, 0x4dd31cdbd565cd5abd0c, 0x3e723aacc801b94d0e,
0xaec755995003d0f, 0x7ec7559956965a9b94d10, 0x3655294123d4d11, 0x5d42ad29bc92a371d12, 0x4dd31cdbe65cd5ab8a6, 0x8000034afd3b9b0befd2acb0, 0x4df1cdbe65cd5ab176, 0x32aa15ffd50cb4d7d554e354cebd10,
0x413555664ec955f955dcbebd10, 0x100001605566469b9523acdd, 0x104d9530ddbd565e45591bd10, 0x41374d60641efabd10, 0x1504075907d12, 0x826accc9d92ab2fab2eab7a6, 0x1f2b6664ec1ad229ad13, 0x41374d66ac835ab7a6,
0x826e9ac0c835ab7a6, 0x83d23a75e95b65, 0x826fac0c835ab176, 0x4bbe39032fef5a9a2e5, 0xce80f9077a6, 0x1955f797f090acc9a0ab8fb, 0x86f8e40c835ab2e5, 0x55557de5fc12b32b7d1bcab986,
0xbcf50c9d9332fa0efab986, 0x203a4257efbad0c, 0xbcf50c9d9332e6efabd10, 0x226490caa854715eb253d13, 0x1955f7ff090acc9a0ab8fb, 0x803a865e0946b210abd14, 0x23d0e55433a2ac9b8ee10abd15, 0x179ea193b2665f415ab986,
0x2a1bb97b9550c8d72ab26abd0aeabd15, 0x179ea193b065565cd5abd15, 0x2796eedd4aab2fef5abd16, 0x179ea193b25565cd5abd15, 0x86fac0c835ab176, 0x25164af5a9a986, 0x21aa957f165e4553abd10, 0x7de0e9557820d15,
0x3e0eca84ce0a85b72bd17, 0x104d50c9cfb67f560abd17, 0x209aa1939f6ccb8e0abd17, 0x25b3d4327230aaaac83b0abd18, 0x86f85c835abd10, 0x7d46dc9414dd17, 0x65c678e7414dd18, 0x854ff4dd19,
0x4a2cec9aabcadda8dc63a9ad1a, 0x191814d081d1b, 0x101512a54ca9cda8dc66ad1c, 0x25d91ee5cf33abd1d, 0x254ecec9cbcaddac8463a9ad1e, 0x367caccac8754aaa67abfbad1f, 0x5e12cac82ebee7abfaba62, 0x41c596432f37a72e34fabd1f,
0x25d91ee5e474aba62, 0x7c67dc854abd1e, 0x2000078f6caaa6f2d0bada85574d1f, 0x432dd16e14dd20, 0x138ea165401d21, 0x1d37c06e64d4abd22, 0x20000680b04b726ad23, 0x20000792555379d085d6d64d574d24,
0x9a1549665401d25, 0x27a864ec3f3732ee3f4dd26, 0x7c06e64d4abd22, 0x54376951a5b1bd24, 0x27a864ec32a5557fb9f4dd26, 0xf80dc854abd26, 0x82984eaba6064e33abd27, 0x170e0a4a840214dd28,
0x82cdaebaaf8194f9cfabd29, 0x1059b5d79f12a19cfab88c, 0x82cf8e40c8ca3abd0a, 0x82cf8e40c8c5abd0a, 0x82cf8c4c8c5abd27, 0x86f8c4c8c5ab323, 0x86f85c8c5abd27, 0x10e92bb33a1529be8290abd29,
0x741e5285c54d2a, 0x10aa5959266674214abd29, 0x12e8a5995938e5565a14abd01, 0x5290a9644c8770c, 0x251259592655674214abd01, 0x42f42e973a02d2b, 0x21e9b2b25ceb46b22bd2b, 0x862765de42f3667dd55fa9ad2c,
0x25125d9266674214abd01, 0x86f8c4cc82ab019, 0x2000007bd1d56646b421b2ad01, 0x20000073da764ee436aeaaadd50dfab959, 0x12ec852ab2fe3f4ab959, 0x26354cacecbd864fce1fb4a73, 0x1d283f302d29, 0x9ed32b3b2f693ff71fdfbad2c,
0x5499dd908527b7fb1bd2d, 0x104d2ec85332fe3f4abd2d, 0x10d2ec85332fe3f4abd2d, 0x400000e0a6564ee4f6556e4efaa1b19ad01, 0x86f8e40c86ab019, 0x86f8c4c86abd01, 0x5432764cc9414abd2e, 0x86f85c86abd2f,
0x23852a0eeae9d522d30, 0x41e951e9d77bcabd31, 0x4b2a96ca541edd4d32, 0x20001590ccabd33, 0xfbaaaa841959dd9356fd2dd34, 0x21b6796ebd8c15abd34, 0x86f8e448c5ab323, 0x1f5f93ecaf5abb73,
0x4193ec1fedd34, 0x8c255f753f0925d7dd4d35, 0x10a65dd6643abb2a51eefdd36, 0x932eeb321d5dd7f1eefdd35, 0x4374c720ee835abcb6, 0xecec82eab7eef5abd35, 0xdec94197b7f7efabd36, 0x86e98e414835abcb6,
0x9567765407d4d35, 0x86f8e414835abcb6, 0x86f8e44835abd34, 0x400016506fe54b3a76832dd36, 0x100001892ca966557552a7f6752dd36, 0x4a4ccee85fcc3abd37, 0x437d7e41486abd36, 0xdedfdececbdeaa42abfda73,
0x414cacec8757eca0dfbaa04, 0x1b9d287574de0dfbaa73, 0x8177b253c2b2abfabd37, 0x45e9643aaebeff723abd38, 0x1d9d907eca0dfaba04, 0x25d907eca0dfaba73, 0x6ca50e84de3f90bad39, 0x8d0532b3b210b4272b2dd3a,
0x3b3b20fd9414abd38, 0x86f8e41486ab00e, 0x86f8e4486ab00e, 0x43552afe1d8c5aba73, 0x2772e29d42f72bad36, 0x2175523ac55ad3a, 0x10df18086aba73, 0x810e8a1d0da2d36,
0x85d08ba10da2d3b, 0x22e4b2d9550c8557bb9f97b0abd3c, 0x801290c8c0bd3d, 0x2d055550cb75555436797b0a9ad3e, 0x80ac8a15908da2d3f, 0x1684ae9875555dfdbf5a9ad40, 0x86fac48c15a9ad3e, 0x86fac48c15abd40]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x86fac48c5ab323, 0x437d64864b5abd41, 0x437d6264b5abce0, 0x102150e842087d41, 0x10000345929067466ad42, 0x20000b18b50ce856b72ee3f69ad43, 0x100003ca6accb42903d44, 0x86fac4c82abce0,
0x150c9d83a76fef5abd1f, 0xeb9ef0f81d43, 0x203a4d6caf5bad45, 0x150c9d83f6fef5abd1f, 0x2a193b0eae8fc14abd39, 0x2a1bb4a8d7f6bd46, 0x3a61b0eab8dfc14ab445, 0x543765a856552abd47,
0x1d30d87552ff674abd48, 0x3e1b07edfc4abd1f, 0x86fac486ab00e, 0x4356664cffb2375f771fabd48, 0x2a12aa94ac5fd4cabd49, 0x4374c04737ee3abd48, 0x4374c04737e6abd48, 0x21bed14737e6abd4a,
0x437c04737e6abd4a, 0x20aaaa194869550bbefabd4b, 0x20000509550cdf863755b771fabd4c, 0x86accc9cf863755bd1fabd4c, 0x105957b933869550bbefabd4b, 0x437c0737e6abd4a, 0x415574c2be6ca3abcdf, 0x82aae980e6ca3abcdf,
0x13e85d07a0ace4, 0x86e980e6ca3abcdf, 0x86e980e6c5abcc8, 0x86f80e6c5abce3, 0x10d599933d54c32977750a9ad3c, 0x21aa1939f0c32a5775abc50, 0x10df018c15abb6f, 0x2301590ab201c50,
0x19555994aeaac9ea6ad3c, 0x43555666fd755555eaee369ad40, 0x41caa521ea6ad4b, 0x10df018c5ab94a, 0x10df0186aba47, 0x43565ec166c5abd4c, 0x10ba85e30ccaa4c484d4d, 0x9ca0aa6ea3666ca3abd4e,
0x9c12a6ea3666ca3abd4f, 0x8095492a8b54d50, 0x416655754b3bab3299bd4d51, 0x25d0aa15297766c954d52, 0x21baf63666c5abd4f, 0x434763666c5abd52, 0x4a75eca8a7b3e1bfd1fabd53, 0x12cadc8e576dca7e7fbbdcbcabd54,
0x15081953b94fcb1aceaccabd55, 0x15081959f7285b37e950abd55, 0x2ae0974a852f4d56, 0x100001bb605ebc954d57, 0x2512b2e0f337ee3abd53, 0x10bf540801d54, 0xfa80a9507d55, 0x1072ad2ca54fdd4d58,
0x810a9a152ca06d59, 0x2784aab4a68c750abd5a, 0x43565c1e66ca3abd5a, 0x4a246e03337ea4abd5b, 0x4375c1e66ca3abd5b, 0x21ab2e0f337e6ab910, 0x43565c1e66c5abd4c, 0x4000d3425d099f432537dd599bf7bebd5c,
0x8000120aab2ab3259dd599bf9bd1bd5c, 0x4375c1e66c5abd4f, 0x9448c1e66c5abd5d, 0x868c1e66c5ab11c, 0xcaaee94bab3e9dd4d52, 0x20caaae825d507d58, 0x8f15532a14340bd5e, 0x12d86aaab320a9c737e6abd48,
0xacb2aa045903d5f, 0x202aaab24a83337e6abd60, 0x8095492a8b5004796, 0x11a5bf7f595555f394323f7d1cbad61, 0x20b2b248b337ee3abd61, 0x21ab248b337ee3aba4c, 0x190e2aa6542801c5b, 0x4356491666ca3aba4c,
0x46bc35d59140b62d08, 0x25032b248b337e6ab910, 0x4a0656491666c5ab910, 0x21d557410aeac83d4d52, 0x41656491666c5abd60, 0x4356491666c5abcc9, 0x2702f47b9a8c6e6cdd62, 0x23542ca805dd2dd63,
0x83132241c2482d64, 0x54694d50a8b5004d65, 0x85d2c87657554a3ab42482d66, 0x17d51f657554b2ab53545b5357cbad67, 0x41caa52001ea6ad68, 0x404aa49545a802d69, 0x46eca942ab2b232b8cf36f2e3abd69, 0x128195997b9337ee3abd6a,
0xb805d5003a5d6b, 0x2f2a79e3dd002cdd6c, 0x4f1aa340ca482d6d, 0xa80d50a8b5004594, 0x11bf9d4206542194f37ee3ab5a0, 0x11965032a0cbf336b6e3ab5a0, 0x11a5032b21b336b6e3ab5a0, 0x8d50a4ab2b2349736f2e3abd5d,
0x46a85955003a5d6e, 0x2e6bf212954a3aa80a971d6f, 0x5f4bd95d552aaaaedabf4ce37974bcdd67, 0x11a5032b21b337ee3ab5a0, 0x4e286aea8ee0ba31bd5d, 0x25032b21b337ee3abd53, 0x2340ccac8a1d052dd67, 0x2042590eca854a3a9a9082d65,
0x2074eb54a3a80326ad69, 0x17d51f657554a3a9afbd557ca9ad65, 0x203d027a280e802d66, 0x234a06564d0666ca3ab142, 0x5c2395e3d99b507bd94fabd65, 0x2386407a80a1d45cb, 0x234a065643666ca3ab142, 0x321c5548001d6f,
0x8750a000eb26ad70, 0x3e02aa435d000566, 0x2f02103e280e802d71, 0x2b765d2abbadfaca8d55575c2671caceefd119, 0x8f28195997b9337b23ab119, 0x200d5201aee8025a1, 0x2e2654001ac806d72, 0x208d56eaa9daa5425aaacae83be4eb259,
0x224261a97c2932aab21671fad73, 0x43ba854aaa6eaa95990d555565741df32efab259, 0x1fd52aa9baaa56652b6aaab2bbab70cbbefab259, 0x12e40002cab58f, 0xc872d97f56556d556552b70cbbefab259, 0x4a065643666ca3ab259, 0x5c5d08ba114e04d73, 0x425ffdae566453bac82ee5d73,
0x84751d72b2683337ee3abd73, 0x1702102116e01d73, 0x1089fb0d6645bac82ee5d74, 0x8471a5eab2683337ee3abd74, 0x10bd0427a0e80a802d75, 0x2fe638de7532a7b83336b6e13abd75, 0x1089f356645ba92ee5d76, 0x5fc94c8b2b2683337ee3abd75,
0x5c238ddfcaaaaba48327b7dd4d77, 0x5fc949b2b2683337ee3abd75, 0x8473d8b2b2683337ee3abd78, 0xbf920b2b2683337ee3abd75, 0x46e4ffdae565496a92ee371d78, 0x8e1fb7aea83db5adbbdfcabd79, 0x12774f735706f1d7a, 0x8a61fb7aeaa9fb61b5b771fabd79,
0x114c3f6f5d553ce1b5b771fabd79, 0xb8706d72b2683337ee3abd74, 0x1196ba7fa555908a482ebd7b, 0x987f5a914baab36b6e13abd7c, 0x8a61fd6ae9b7b7336b6e3ab7af, 0x8dc5087532b2683337ee3ab7af, 0x8dc507532b2683337ee3ab7af, 0x170e08b2b2683337ee3abd5b,
0x8dc51e86b2b2aa2b56417dd4d74, 0x4e387c7d006dd4d7b, 0xb8470f8f2b268523f1efdd7c, 0x2e11fd7435555d24199fb7dd4d77, 0x170e0b2b2683337ee3abd75, 0x1098b08bb33a1bb8c17bcabd77, 0x170e08b2b21b337ee3abd5b, 0xb840b95903ae39b79d4cdd7c,
0x1254a4a9475004d7d, 0x9f4a03f40ba0a5bd, 0xbf923595655554fb7a199b797d5dd7e, 0xbf923d0d655554f2b7a199bf7d5dd7e, 0x15512aa2400d46d7f, 0x2fae28f435959551caaba5647dd1bd80, 0x42155609fed903d81, 0x170e0b2b21b337ee3abd75,
0x27707e2e845ba9efc0d7c, 0x9c7d5f0d65642cb8c6e6cdd7e, 0x2e1c165643666ca3abd7c, 0xa4504595936cf337ee3ab7af, 0x148a108b2b21b337ee3ab7af, 0x365faf83aa01525c0d78, 0xca80f506165d79, 0x11a08b2b21b337ee3ab7af,
0x336e28f4354807dd4d5b, 0x64e5477f9401e2d78, 0x195021f0f54001d82, 0x11a0b2b21b337ee3ab5a0, 0xf8faa1042116e01d5b, 0xcf8fafe0ae845ba9efc0d83, 0x234165643666ca3abd83, 0x96d5a3f042ab2b5ee8ef1d84,
0x208b2b21b337ee3ab7af, 0x675d411e8e9579f37ee3abd76, 0xad411e8e55579f37ee3abd85, 0x15db684d65d5029e3dd86, 0x420dd60e865d182ee91d87, 0x32f63ebacbbbe49e41771bcabd88, 0x3211f54d655959901593dbeefabd89, 0x195809903d8a,
0xc84709acab2b3202b20beefabd89, 0x10e0b2b21b337ee3abd75, 0x20b2b21b337ee3ab5a0, 0x2b147e06554366ca3abd53, 0xc847d7f056555656b775997bf7d771d61, 0x42f6400039d961fb, 0x373b29d2a874759d0d9d954d88, 0x46aa150ea4a3e5641120ad89,
0x41165643666ca3ab7af, 0xb98d4ba3d0c13d55907f1ecabd89, 0x2b175f434aafaac80bfbeecabd8b, 0x83daa2d55a282d8c, 0x10f2e054dd4ec2a10eaad1fa82d8d, 0x2a000030be4ebd8e, 0x9541c002ac8020ad8f, 0x21f2eaa4ae9d9872bb7aaaabe7a3f5d9dd1bd8d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x21c2165643666ca3abd86, 0x21c165643666ca3abd75, 0x4165643666ca3ab62b, 0x80ac8a7fba2fefd7af, 0x23145929ad40b6b4cabd86, 0x21c5929ad40b6b4cabd86, 0x435643666ca3aba4c, 0x17d58b651eac809b1cdd5a,
0x10b78f65541e7571cabd5a, 0x11dd256e8a3d56425082d8b, 0x1590ab2140e404d90, 0xc8452a5c72aaaab61503aa7571e9a120, 0x67c72bc72aaaaa175646a3bd1bd91, 0xe80b9fa002e2d92, 0x8c61483b21729242156a5b6, 0x29950c8653b250f29242156a5b6,
0x940195d90003d93, 0x9e68400ca9082d94, 0x42adfa765764a10d80a1d4d95, 0x234a065643666c5ab120, 0x6c2eaaa4ab2aaaaa1756b571eb142, 0x426ec799551202ae2d91, 0x4a065643666c5ab142, 0x8fc595555559d7567d762259,
0x5f561d53d1e542f1b66ce2ab910, 0x2e1c165643666c5ab910, 0x21c165643666c5abd5a, 0x642ea9ef956575ea939bd831d75, 0x200e4203ccc802d7c, 0x32174d74fd5b0c8eb51abefab5b6, 0x10d0aa00e26c2ab6ce, 0x234165643666c5ab120,
0x1fd9550a80f5493a556a5b6, 0x36f3e9a9eb2b323555013abefab5b6, 0x4165643666c5ab120, 0x10a30eabaaa68565a7d4142, 0x13c7a287764bd45b6, 0x435643666c5ab910, 0x5564cc9d61903a4c, 0x851e8f26eab2758665c5d1ba79,
0x10a30726eaaab2e65d4e71bcc9, 0x1036f2aa0777c5d4d4c, 0x19d00b51806d60, 0xb8e11e9e6eab2758649bd4d75, 0x20b26eaaab2e65d4e71bcc9, 0x416743666c5ab120, 0x10a13d3e576520c83d4a79, 0x4284c59baccb4ff56641bd4d81,
0x4284c59baccb4ff5664b594a79, 0x2f3f43666c5aba4c, 0x43743666c5ab910, 0x10f40002eba79, 0x3a7a96e2c83d4d75, 0xf82b2abab72eacf84d81, 0x8c582666c5abd83, 0x10a552b5540801d96,
0x86e542801d97, 0x8682666c5ab11c, 0x809555555243f7367b5dd98, 0x42e9ae9eb2bd02bbefab62b, 0x42ebe96ab2a7d02bbefabd99, 0xcef824903d9a, 0x10a3d1e56562e6c5abd9b, 0x10a3d3d6562e6c5abd9b,
0x23d1e5664366ce2abd9c, 0x13703a6ba1aaaaaad809fe2d9d, 0xe81f5d1e5664366c5abd9e, 0x842aefa65655f649c3a31d9f, 0x81f5d1e5664366c5abd9d, 0x1528000a43cabd9e, 0x1f5d1e5664366c5ab62b, 0x17703abe1acaca92148c11cdd9f,
0x420d4d695559555db74ef7a31da0, 0xd811e8f2b32f3e6c5abda1, 0x5cb1e8f2b32f3e6d43abda2, 0x2606a1555749d548dc2dda3, 0x9bdba87754cae5951f5ef66e5fa0a14f, 0x5cb1e8f2b32f3e6c5ab14f, 0x43aa919e00fae34d76, 0x811e8f2b32f3e6c5abd8d,
0x19063d1e5664366c5abd7e, 0x26b25eaf84f2b32f3e6d432abd5a, 0x4b1e8f2b32f3e6c5ab14f, 0x11e8f2b32f3e6c5ab14f, 0x23d1e5664366c5ab14f, 0x23d3d664366c5abcdf, 0x20f4a4035dd9916d72b1, 0x2174d7c159595f919854bbefab11e,
0x217d7c595955b902d2bbefab11e, 0x93ba4ee855ef11e3, 0x21754fc1955d51cae0c0d5a, 0x2a0421065566471c7fa0abd7e, 0x21460e5664366c5ab11e, 0x131e5524aa001d5a, 0xa805aa97e02a5d7e, 0x4238ad595592757cff96d88,
0x3ea0e5664366c5ab62b, 0xa83840847935e0abd8d, 0xb8109f832ab2aa32b5ab71cab6df, 0x460e5664366c5ab11e, 0x462d664366c5ab14f, 0x10ce1e9500762b, 0x23077eaa3ec60efab6df, 0x21755a5359c0dd5691d53,
0x23d3f64366c5abcdf, 0x10a13f254dd664dd306a371d8d, 0xf92eeaaa174ee5ee91d98, 0x462f64366c5ab14f, 0x10be3f64366c5ab629, 0x21bb21b37e6ab6df, 0x2143764366c5ab119, 0x43764366c5ab119,
0xdb6c290314f, 0x74b5502a483d4629, 0x159375143a77367b5db9f, 0x555564a50fd8c11cdcc8, 0x10d0066c5abb9f, 0xaaea9feabf3eaa10cabb55, 0x8c1cacc82c8c1cabb55, 0x217564a5955950345cdf,
0x569000d4aaccabce3, 0xaadff228585974aecabd48, 0x8c1cacc868c1cabb55, 0x80d550f22d541d4a, 0x10c830e15512aa380d62, 0xa87015959551e5d564f36a14abd65, 0x10155559553dd5554f36a14abd65, 0x8c1cacc868c5ab11e,
0x859504baa03541b55, 0x82cacc868c5abd65, 0x1b55b3d5eb694dd6a, 0x8f4b50a97ceaab26b3ba16ad72, 0x82cec868c5abd72, 0x6f546ac9e3abd8d, 0x119235d5505a76f2335f69ad9b, 0x10d55555552c85554ede4667bd9b,
0x86ec868c5abd9b, 0xf8b2abab750caacfc820d9c, 0x2aabaa10a8555567c55a9ad9c, 0x5575473ea2bd9d, 0x10595082c8c15abd65, 0x10d5082c8c15abd9f, 0x2aaab252856ec7e35dcc8, 0x10d50868c15aba28,
0x5aa2a8467b7bda0, 0x4f950ad5591c20da1, 0x10d28a0c8c15abd9f, 0x20aa90854b76355dd5a9ada2, 0x9f2a556aeeae9d522da3, 0x10d28a48c15abda2, 0x10d2868c15abda3, 0x2a2c255420f8c3b5994abda4,
0x105957b3fdbe876a14abda4, 0x4355dd450caa9c74abda4, 0x555674150caac9d7420da5, 0x33326ea508655656b4bada5, 0x10d28a0c8c5abda4, 0x10d28a48c5abda5, 0x80ca854213586b6a4abda6, 0x10d2868d43abda6,
0x10d2868c5abda7, 0x1098e5508c15abda8, 0xc8009395e4635abda9, 0x10e1a008c15abda9, 0x21a008c15abb6f, 0x754c3df434abda9, 0xdb98e1550873abdaa, 0x20b36757b30332b614abdab,
0x852712ae7fa1dac, 0x21b6e6d90ff4614abdab, 0x10d04c8c5abdab, 0x1000bab0caaaeddad, 0x21a008c5ab94a, 0x822caaaaaaef54fe65e47631dae, 0x3aba2eae87aba2daf, 0x10000345a8d52c86a6adb0,
0x406ae9e106ba5db1, 0x1095d91426b732f366172abdb2, 0x1095d9142f732f366172abdb3, 0x812a15025425db4, 0x200014731e0bb9281db5, 0x10000a382aaaaac8a135b99d9535d1fadb6, 0x212bb2285ee65c66172abdb3, 0x4166555577aa199779dbd2adb6,
0x212bb2285ee65c6615abdb7, 0x822caaaaaaef57567e4762db8, 0x4128556555576135b9799759b72ddb9, 0x10555d91426b73f2ea6172abc88, 0x10555d91426b73fea6172abc88, 0x10555d9142f73fea6172abc88, 0x40000a582aaaaaaaaef57567dcb60adb2, 0x10555d9142f73fea615abdb3,
0x20aabb2285ee7c6615abdb9, 0x1035d6555429af82ba5dba, 0x212bb2285ee7c6615abdbb, 0x4000160b2aaaaabbd57b9f7d5fd2adbc, 0x10555d9142f73fea372abc88, 0x4166555576135b99779db5badbd, 0xdb9d613643adbe, 0x200003c1556555576135b9f79555b5badbf,
0x416764509adcffaafefabdc0, 0x10555d91426b73fea35abdbf, 0x252ac8a1595928c20dc0, 0x10555d9142f73fea35abc88, 0x416655557617b9f7d55b72badb3, 0x2582aacaaaaec26b732ee5b5badbd, 0x5e0332aefb6b0996fe5adc1, 0x41556555576135b9f77755b5badb3,
0x20aabb2284d5d665c635abd74, 0x200005f492b3a4a8de7d26adbc, 0x20aabb2284d6e65c635abdbc, 0x3367aaaa86d7aeaeb3e353d5abdbd, 0x20aabb2284d5d67c635abd74, 0x20aabb2284d6e7c635abdb3, 0xa66d61595552beeefabdbc, 0x20aabb2285ee7c635abc88,
0x5d6555429a8f2b2a3adb9, 0x2eb2aaaa7b09da86eaaa0ddba, 0x101fa504d57ca5b5badbd, 0xbacaaaa9ec26b725d55b5badba, 0x23d551d84d5d64a13d53badbd, 0x3a00f65555e192d43dbf, 0xbacaaaa9ec26b725955f5badc2, 0x1019550a8426aebbbe35fb0aba28]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x7656564a13fd592ea9eacfdce9, 0x80352854616ac3d11, 0x40657655ec26b66afbe35fb0ab00e, 0x212bb2284d5d67c635ab00e, 0x8555410dffb9aba9eefab14c, 0x1095d91754d6e7c635abce9, 0x212bb2284d6e7c635ab00e, 0x21eca86421d0ca5f40ce9,
0x212bb2285ee7c635ab00e, 0x1f1ec2903a28, 0x1006baa5aea9eba5ce9, 0x5a2a494ab5e0ad74, 0x17ec8d5595551754ed64a6ea615badb7, 0x1059d91754ed554219b5abdb7, 0x6ca694ab2aaa6ab8faba5dba, 0x20b3b2284d6e419b5abdb7,
0x20000b055955551755dd64beba0adbb, 0x416764509adc8235abdb3, 0x41676450bdc8235abc88, 0x4376450bdc8235ab00e, 0x20000b01550aabdcf7255fd72dd84, 0x40d57571f9eba4d540acec865a557ca9a161, 0x1281a550f2010be4ebd66, 0x206a9aab826b2f3559155676432df757ca9a161,
0x200d55c13591ebacdad542b3e72d793552dca9a1e9, 0x81aa6aae3f7f59555b02ba10c8153ce9ad66, 0x100ea39e8f5d66d4a73aab3e6aad793557ca9a161, 0x101639e8f476bb273aaa73557997f3557ca9a1e9, 0x20bde765ee135579fb53f4cab1e9, 0x4039663d156576e5ae73e93594fdd66, 0x36b26e1ebe8cebb215ee54e2fabd89, 0x20bde765ee135579fb7f4cabd89,
0xeee942b32aa15d7caaa1d2a9ad8f, 0x20bde765ee17579fb7f4cabd89, 0x41676450bdc835abd84, 0x5664dd04aa3adb3, 0x101faaa91fbcfaa5db7, 0x214619542aa168565a65d4142, 0x4376450bdc835ab142, 0x1095d914f72d59b5a9adbb,
0x1d52654c72bfb72ddbd, 0x1528b2a7ea1fdefabdc2, 0x2a915642ad3597b56adc3, 0x2f010aeaaa8beaaeaa9359757559adc4, 0x20aabb229dd6419b5a9adc4, 0x2097429dc5, 0x6c109528b2a6b5bcdefabdc6, 0x6400022cabdc7,
0x4a6929174cf235794acabdc8, 0x20aabb229ee419b5abdbd, 0x6490aa9ad1dc4, 0xea667655329903dc9, 0x109a95855565beab6a9d3757d4dca, 0x20b3b229ee419b5abdca, 0x495d5517e47d3571fa9adcb, 0x92a6fa4a955bae6adcc,
0x20aabb229ee411efabdcd, 0x104aa6fa12aa9564bafa2dcc, 0xaf42e83d684dce, 0x415576453dc8235abdbd, 0x84d50cb65401dcc, 0xd87aab2b72ff36dd3571bca9adcd, 0x9967727695b9756ebeefa9acd9, 0x9a76ab2a95b9756ebbbefa9acd9,
0x1376764d55e56ecefae3a9ad0d, 0x8083d73bbba9bdcbcabdcf, 0x41676453dc8235abcd9, 0x10dd914f720cdefabd0d, 0x21bb229ee411efabdbd, 0x21bb229ee419b5abd0d, 0x4376453dc8235abcd9, 0x115755541c96baa371dbb,
0x10dffa99756dabdacfabdbd, 0x3e4aacaaa832a06d20dc2, 0x11d3ad73ca87bffbb54ca9adc6, 0x200068fd0dd56655659579f793b54ca9adc6, 0x410dd5665eff2af2f5751bcabdc6, 0x6c0437fc82a9f55d6ca9adca, 0x212bb229ee49b5abd0d, 0x17d70df741a37507dbd,
0x2e3f8f52bab248dd45757fadc6, 0x470455999072ead55751eca9adc6, 0x42576453dc835abdca, 0x4376453dc835abcd9, 0x200003c11665555761999f7959bd2adb6, 0x2000025c11655555577ab333ee6bf60adb8, 0x2e0b32aaabbd5999f72defddcd, 0x20b3b2284324defabdb6,
0xbc06655df6d6132ca5adcd, 0x416764508649b1cabdd0, 0x94d29555555469ab2a72dd1, 0x416764508649b5abdb2, 0x2eb2aaaa1f9972b2a3adb6, 0x43764508649b5abdb6, 0x474929094da0adb8, 0x400007b4059281dd0,
0x1900e50340abdd2, 0x2000121cdea0acea8a76a76b3ee61d5a9add3, 0x100000039de94de4ecadcec85a757df1add4, 0xccadeeaf48e164e2bdd5, 0x41676450865a75abdd3, 0x20aaa51432ab2bdd5abda1, 0x1dd252595a359b3abdd4, 0x1045555d51754dcddaeeee0abdd6,
0x82cec8a10c835abda1, 0x5e7ec8a10c835abd13, 0x42ea81d53c20dd3, 0x5d755470c96ba0abdbf, 0x7c90aaa807ae5dd6, 0x86ec8a10c835abdd7, 0x2043a2ccac81ba5dd8, 0x22aaec8ba76ab257fb5abdc3,
0x22aaec8beaeab257fb5abdc3, 0x400000b25e85592b4d46dd9, 0x3aa3804fa9d6de0aba94, 0x200009057155764f4fa6b2f3ee6afa0aba94, 0x415576450649b5abd0d, 0x1f593affbcb4aae0adb2, 0x4376450649b5abd0d, 0x800092359b3abdb6,
0x434555955524b2773b77b5bdc3, 0x21a61ccac8076ef60dda, 0x82cec8a0c835abd0d, 0x86ec8a0c835abd0d, 0x1342f1800da0addb, 0x109595550df5ee4a63b5dddc, 0x10ea6840e4502ddd, 0x151b2ba5bf9cb2a35badde,
0xbc395d5f2ab83733befabd5d, 0x5e5aec93aeeb3f2e75a9addf, 0x1786aabb2fbdd59979f3db0abd5d, 0x5e3aaec93aeeb3f2d5a9ad5d, 0xbc755d9275dd64ed5a9ad5d, 0x74b4a9fa5d80, 0x10555d9275ee4ed5a9ad5d, 0x192809ddc,
0x20aabb215ee4ed5abd5d, 0x24bcaceb9f5dd64afd4ddf, 0x3eb3a4bbac94aa91de0, 0x20b3b215ee4ed5abde1, 0xbc7995553047ab25599b5dde2, 0x5ea1aaacaf55f4d469557d5a9a5a0, 0x178eabb24e9adc8235ab5a0, 0xbc755d5792acee4ab23d4dde,
0x178eabb24ebdc8235abde2, 0x20aabb24ebdc8235abc88, 0x800011f4f65d55d7edbbe83d4de2, 0xe8c7555555536a8ddd64aabd4dde, 0x2a58c32ff2edde3, 0x5e3aacaaabd5f5ee4aae5d4de4, 0x208abaaaa4ebba82571e9ad5b, 0x20aabb24ebdc835abd61,
0x82aacaaabd7d54ee4ab261d4c88, 0xbc7555555536a8dee4aae5d4db5, 0x40ae815d3d40dde, 0x41557642bdc835abc88, 0x4167642bdc835abd5d, 0x20b3b22ee4ed5abdb5, 0x10a12aad281de0, 0x2bb21bdcdc83a0dde1,
0x40b55696ca0ade4, 0x10aa8e1552c2a5de5, 0x455d5550ded55d5aaa14fade6, 0x23bac5d5590ded55d413597e9ade7, 0x822aeaaa86f6aaead57f4e9ade6, 0x102159142b2001de7, 0x104555d90dee5d65254cabde8, 0xf942ab2aa6dc872fe5de9,
0x45e85d072a02dea, 0x415576491dc835abd61, 0x178e191d766e4aaea15dde8, 0x2be5085543c873765de9, 0x10afa50741cdcbb42deb, 0x8ca15d55507372f73765de9, 0x41557645dc835abc88, 0x955654eeaa7ea1d59771bca9ad61,
0x4167645dc835abc88, 0x252ee95a683d5d, 0x437645dc835ab8f7, 0x1000000401e4afd4c88, 0x8000003ecabd466f33eefd4db5, 0xaaa9d5547333eef594de8, 0x437432aaaaaaa60bc8564159b3ddeb, 0x108359872aaaaa7c9aafb60dec,
0x80003841acc395555525e6d43aeeb360dec, 0x400000c12576430afcfebedfcabce5, 0x84aec82c835abce5, 0x11e654a31e4a3d594db5, 0x86ec82c835abce5, 0x17b83bd772efa35abd0c, 0x17b83adf6f2fa3d1bdeb, 0xbc755d9274d5f7c635a9ad0c,
0x178ea15f59c6ffe1d2adeb, 0x178eabb24e9abe8235a9a5a0, 0x809d0c, 0x2b0c1495081deb, 0x179fb24ebbe8235ab5a0, 0x2f3f649d718235ab5a0, 0x2f0d5becb655ddec, 0x2f3f649d4835abded,
0x127749d35730f1dee, 0x20003cef29517747b526adef, 0x2092baab6fd3597eebefabdf0, 0x24ee932ba01df1, 0x8fd0ba0d642df2, 0x437649d3518235abdf0, 0x437649d718235ab5a0, 0x127749dd314b1df0,
0x10001e770545dd1437ff2ba92adef, 0x21bb24ea411efabdf3, 0x8dc9559557a64ab952eabdf4, 0xb66e5c087c3675fb7d5370aeabdf5, 0x437649d48235ab5a0, 0x127749dd302f1df4, 0xdb93ba4a47b4e90abdf5, 0x415276455d39f90bfebbcab343,
0x200002ac847d77c1, 0x8006281554dcdcba6795553790e8e5554021d19a7d9, 0x437649d33835ab343, 0x27bbb0f2a1cafd48b2, 0x437649d4835ab8b3, 0x4b93280e3394da2d66, 0x86ec922835ab8b3, 0x2f0d5becafd4d66]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0x2f3f46fd835abd66, 0x2f3f4f6d835abdec, 0x49595551fcf47bb2a371ded, 0x4000160a82abb36d5b3591fdbbbefa9adf4, 0x4004aab5e2bdf5, 0x80002c1515766daf26b234bbebbca9adf6, 0x2092baab6df3591eeebefabd98, 0x2092baab6df791eeebefabdf4,
0x1006baa5ad9acb8b2a371df7, 0x2000155955717cd642b951bcddf7, 0x4000160a82db06de42b7d5a9adf8, 0x455d9530e557653afa2df9, 0x2092baab6df3597eebefabd98, 0x2092baab6df797eebefabdf7, 0x80002c15055566475b3b34cdbbbefa9a018, 0x20002870540e96550232badf8,
0x10dd92ed3291efabdf4, 0x8000a1c600e54697f57ebdfa, 0x21bb2153291efabdfa, 0x1345555555514fcec3b957d4dfb, 0x2a2aeaa98bf2e15cabefabdfc, 0x21bb25da411efab018, 0x800086462cabdef, 0x40007b4568001df7,
0x437642a411efabd98, 0x3200000994eddf8, 0x20534d255666c3b6a7dcaeceabdfc, 0x1257556dbfe10dcaecea9adfc, 0x201a01c8743a10dbbecacab152, 0x2baa5aea9eba5dfd, 0x22aaaaaaa8a76a6be99577772ddf9, 0x2092baab6df3590f9debfeabdfe,
0x870541555d51ed4ecd321775a9ad88, 0x21c124aa7332b21950ccbabbecacab152, 0x80078108108001dff, 0x10000d9a0a8653a7ab2ba5503a0a11e, 0x8000438fca52a8d65cdec57f5777be00, 0x2092baab6df3d0f9baebfeab11e, 0x4150957556dbe7661995777772a9a152, 0x8349291c3202d88,
0x2092baab6df3d0f9debfeab11e, 0x86ec8548235ab11e, 0xbe40002cab152, 0x40581aaeae0bcbaeaa94756875255771ca9a5a0, 0x81aaeaed579750a8b56865a5574ca9a269, 0x200005473d7d19d4a6abaab3e72a9793f75ab161, 0x1483ed21542a2d5a11ba0a269, 0x5204c84bbeea1570ab3b2106eba0a1fa,
0x43764299e4b5ab161, 0x2065545d552fbabfebfab1fa, 0x21bb217764b5ab269, 0x437642a64b5ab269, 0x86ec854835ab269, 0x86ec86835ab365, 0x124382d592, 0x11e99d7efab5a0,
0x14ce954ef5525d1efd6c5, 0xa94ab69b97fd1efab7ae, 0x8694286411efab7d9, 0x86942a411efab7da, 0x80000f797eea2eaa4a6a95d8b2, 0x40000786945d548235ab8b2, 0x10d28a10c8235ab8b2, 0x10d2850c8235ab7d9,
0x4bf77dbedfcda28b2, 0x10d28548235ab8b3, 0x9daec297f55ebcdb45, 0x2ea1525b2efabce5, 0x10d2854835abce5, 0x11ab9d7efabd68, 0xbabdfd657efabd71, 0x428d657efabd84,
0x6ecab77e37fd1efab7ae, 0x8694341efabd71, 0x400007bcbf75166d46fef5ddec, 0x80000f095937517e4657feddec, 0x109528a0c835abdec, 0x2170080eabdfe, 0x10d28a4835ab8b2, 0x7dd43584af5abda2,
0x25593b7fab4b7762dec, 0x10d286835abda2, 0x54c3caf5abda3, 0x158c2a4946be00, 0x21a00835abda2, 0x400058f2d6557c2af2aa1994ecabfbae01, 0xa8d556aa4e0e02, 0x4796b2aab61579550cceeecdfde01,
0x1759555934d47d959b4e03, 0xf860b2ad5081e04, 0x12ae55655532aa95098420e05, 0x869590641509820e06, 0x23cb595555abeabdcceeecdfde01, 0x805a83951e5e07, 0x5e5aecbdc2f7329d1fabe08, 0x11d56557c2af2aa72f32ef2a5b4e09,
0x96b2aab6157955397997795bbb4e09, 0x25acaaaaaaa65552a129d9cfde0a, 0x4b595555abcaa9fccbbedddfde05, 0x8000090c1641281e09, 0x27caaf5e555764baf4e0a, 0xbcd6a0803e0b, 0x96b2aaaf79550ccbbedddfde05, 0xbcdd565556d726e72f32f6761b2aa81,
0x96b2aab732af26e72f32eea761b4e0a, 0x12d6555472af26e72f32eea761b4e0a, 0x96b2aaaf79373979977dbbb4e0a, 0x4006a8743ebe0c, 0x1142865756ae72e9f79ddb4e0d, 0x5e5aecbdc2f73297faba4c, 0x40000160b299281d13, 0x11a0bad5081e05,
0x832b2aaa39579557b950eecdfde0a, 0x17abacaaad846aae75ddd9b4e0e, 0x404959555b0abeabdcceeecdfde0e, 0x4049595555abeabdcceeecdfde0e, 0x84aecbdc2f7329d1fabe08, 0x42e5565553a084cba0e0e, 0x401b0a8b552c0a9ae0f, 0x5601742b5413b4de10,
0x2000007959553ebcaa865433e1de11, 0x425765efaa6b73297fabe12, 0x425765efaaf73297fabe13, 0x32b2fd75590ca85c54e14, 0x21565f72aaaa7b99e4761b4e15, 0xcbdd565556d76e6abf2f72a1b19ae16, 0xcbed65556d76e6abf2eeb2a1b1be17, 0x92b2aaaf7b735579977dbbb1be17,
0x42fd765756ae72e9ffddb4e18, 0x84aecbdc2f73297faba4c, 0x400000f2b2aaa3d7d5999509820e17, 0x36b2aaa58ccb5d97ae18, 0xb9dd26eab2aa4a64fafb21e19, 0x8f755d915dd666652b20abe1a, 0x84aec8f5ddd43329d1fabe1a, 0x84aecbdddd43329d1fabe1a,
0x24800002c059281e1b, 0x84aecbddec3329d1fabe1c, 0x404c5b5d52fd2aa553cfabe1d, 0x202a09b95494c9c74d9b8, 0x24a47b5d58c3332aa557fabe1d, 0x84aecbdddd433297fabe1e, 0x84aecbddec33297fabe1f, 0x10953b914fce7daba0abe20,
0x1b7924321501e21, 0x100002c5bacc995c295081e22, 0xea8d2eb2aaab2e330b98b7b60e23, 0x84aecbdf543329d1fabe24, 0x425765efaa7f3297fabe1d, 0x84aecbdf5433297fabe13, 0x1095d97b843329d1fabdfa, 0x1095d97b8433297fabdfa,
0x3a5bdd8d4de13, 0x740aea8d4de1c, 0x10195d97b85ee41d1fabe1e, 0x47daecbde65d7dceba0abe1f, 0x36e0429501e25, 0x47da9dc8c61355b5f957d1fabe03, 0x1095d97b85ee41d1fabe03, 0x1906e3ad40fa7e521e1e,
0x40000e12bb2f709adcb8a1abe26, 0x1095d97b85ee417faba4c, 0x2000070195d97beaccca983abd2d, 0x11eeabb22bbaccc82b20abd72, 0x23d5d7647ae6b727e0edcfabda1, 0x1095d97bbba8641d1fabd72, 0x10003c6a8babaa71a4d5bb4abda1, 0x4d07dd993820dd4,
0x1095d97bbba86417fabe1a, 0x84aec8b2ab27ee75db3ab11e, 0x976a6eaaabfae76b27e5357d9394e20, 0x1095d97bea8641d1fabd2d, 0x2000007959553ebcaadbc94e1dd72, 0x1095d97bea86417fabd2d, 0x212bb2f7086417fabd2d, 0x8a1d5d2803dfa,
0x2000071a1d9929beabdc826ab00e, 0x40000e343b32537d50c826ab00e, 0x40000e1bb32537d50c826ab00e, 0x40000e1ba129bdbbdc826abdd7, 0x21bb2f7086417fab00e, 0x437645086417fabe11, 0xcaa87ef56fdfe0de1a, 0x8132ba15aa5ddb4e20,
0x83ca85953c22819ae23, 0x8000b12056566c372aa675577373f9b1be24, 0x20a40aecd95e554ceaa53f1fabe24, 0x200201555577aa953afcdfde27, 0x4000585d956566c372aa955d373f9b4e28, 0x84aecbdf54d6e6451fab1e9, 0x8000026c2aaffb55f7f93f94abe08, 0x84aecbdf54d6e4d1fab1e9,
0x4ba52aec8b2aaa6bf27f1fab1fa, 0x84aecbdf55ee4d1fab1e9, 0x136540aaaac9aaeb57ffb69ae03, 0x10000384aecbdf54d6e5fa1aba92, 0x84aecbdf55ee47fab1e9, 0x14c8e7da92, 0x40000e1bb325379550caa82abe03, 0x3aba59d4c84e41be24,
0x10000386ecc94df54fe5e7ab142, 0x10dd97bea8647fab142, 0x1950ad4e03, 0xa87d03f60e26, 0x10aaa8b6e6abfef9b1be29, 0x776df2ba7ea875c1931be2a, 0x499093211e402e2b, 0x17ddbb2acaaa9eeead739f9b1be2c,
0x212bb2f70864d1fabd89, 0x100000785547af6e7f253977b4abe2a, 0xcacebde4dcd6e4b67b4e2d, 0x3732aa7ca9f214a9ae2e, 0x4600005740f555e2f, 0x2005901d755407550abe30, 0x14815d936b84fe44bfabe2a, 0x14815d97b84fe44bfaba81,
0x16a9d20a8c, 0x1095d97b84fe47fab910, 0x8a3ad64204eeaa9faba81, 0x212bb2f708647fabd2d, 0x21bb2f708647fab9f2, 0x43764508647fabd2d, 0x80002f521d0b398f52dd89, 0x42565555eeeea6b365d2dfde2a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x15d5516554d5c1d2abfabe2d, 0x1015906f2abf6aa97fabe31, 0x2ebaa71e8d2abfabe32, 0x2b04c6a3fecd95cdd54cf297fabe33, 0x84aecbdf54d47297fabdf6, 0x80ace8ef2aa6aab6eb7fabe12, 0x175d55175e542b2abfabd37, 0x1095d97bea9a8c17faba4c,
0xec876e04e12, 0x764d77014de1f, 0x10dd97bea9a8c17fab00e, 0x80010e84e95d1d98, 0x86cacbdf54d5ceca0dfde2a, 0x20000b0195d97bea9a8e43fabe2d, 0x1095d9d4eaa47fabe33, 0x56098d42ecbdcfccffed2abe34,
0x10555d97b9da9a8e4a1fabe34, 0x10555d97bea9a8e4a1fabe2d, 0x5545d5355ffd53dfabe34, 0x1095d97bea9a8e43fabe35, 0x10000580c949d53555b7fb3dfabcf6, 0xaa8baa6abeb53dfabe34, 0x1095d97bea9a8c7faba4c, 0x8fd96caaa5437a1dcf6,
0x10dd97bea9a8c7fab00e, 0x1000038ad50aaabdedcd556fc65b1bcf6, 0x1b28c165552be08, 0x83aa895507206e2a, 0x1000038a2acaaabdedcd556fc655719acf6, 0x2000070192a8f5edcd66cb3214abe08, 0x80a9555ef6e6b365753dfabe16, 0x80c85547af6e6b365b3dfabe08,
0x6c2aa36ca9f2152a9ae16, 0x42a8f72aaaa7b99e4761b4e15, 0x11eeabb22db9a8c7fab5e5, 0x212bb2f709a8c7fab5e5, 0x15841549081910, 0x21bb2f709a8c7fab343, 0x8d24a8d52c87a93, 0xbc94ac9daf2abf7297fabcf6,
0x101dd1de5556ee43fabcf6, 0x6d7556d7aaa723dd2dfabe08, 0x13936bb22eaa98e43fab1fa, 0x1095d97beab8e43fab1fa, 0x40001660f4ab22eaac9ba414dcf6, 0x5e4a6575437959b7bfd7fabd89, 0x10195d97beab8c7fabcf6, 0x13ac8559017ad89,
0x42ee85d03ed4e08, 0x546aa8002952de15, 0xdaea93aaa6aa1fd2dfabe16, 0xa47b5d917554fd5a60faba81, 0x77c24c80e100e2a, 0x1dd242aa2eaa9aadbcbc9fcdbcabe2e, 0x7745599550aebefeaa1d2abe34, 0x11f6bb22eaa98dce1faba81,
0x1095d97beab8c7fab1e9, 0xbcaaa8a1531946b1fa, 0x400001e35a92955559387f52bba6aba81, 0x400016032ba3bc9badd86aba81, 0x5276baaa2854cea92dfa9acf6, 0xea4ec2aa2854cea6dfa9ae16, 0x21bb2f70b8c7fab343, 0x4376450b8c7faba81,
0x9ec2a6965765efaee7f297fabcf6, 0x80caecbdf54cf297fabcf6, 0x400017a1403b281d8f, 0x10195d97bea99c7fabcf6, 0x101dd97bea99c7fabd37, 0x1b595551754dd4c7abfbadf6, 0x100003c53b5595515ecdcce552dfa9ae16, 0x109aeab2aaa28dcc97d952bae1d,
0x100003c53755595515dd4ddc692abfa9ae16, 0x8f755d915dd4cf297fabdf4, 0x200078d5175754e349aa552abe16, 0x8f755d91754cf297fabdf4, 0x8fb5d91754cf297fab6df, 0x1b076baaa5eb9a8e9550a9a6df, 0x21747b5595579daa54abfa9ae11, 0x10555d97bea99e4a1fabe11,
0x10032aa7fd539ffd53aa9fabe16, 0x10555d97bea99e43fab161, 0x174812957df4, 0x170aa8ba0152abe11, 0x2000780a76baaa28dcd5d952a9ae1d, 0xdbef7576baaa5eb9a82e952a9ae27, 0x249f576baaa2beb9a84ea552a9ae27, 0x8405e805d52de28,
0x4000f014ed755451b9aa552a9ada1, 0x10ba3fea860b952a9ae1d, 0x20546aea96156a10abe2c, 0x12ec9bb5d557ca5af9550a9ae1d, 0x20000907276baaaf71b996952a9ada1, 0x40d2803d5065af990abe2d, 0xacc9ceade54323599550abe2e, 0x1095d97bea99c7fab161,
0x10dd97bea99c7fab161, 0x100005a46aa89557b281cf6, 0x20000702aa86e1557b2980cf6, 0x10195d1dede5ec7fabda1, 0x36f2aabf5d90a84c5bdf6, 0x21bb2f70a47fab9f2, 0x4376450a47fabd2d, 0x4995595274d554395d94abda1,
0x41564e6e543260fde31, 0xa4995592a74d555e5a11fabda1, 0xa4955955174d554395d1fabe32, 0x406576753aeb72d0ebfabda1, 0x406576753aeb726ebfabda1, 0x3aaaa04d55d450cdfde32, 0x1382cad86a5fabe33, 0x32a2564e6e54321fde34,
0x80caec8baeb72d0dcfabe35, 0x80caecea75d6e4d1fabda1, 0x1926dd46dfde35, 0x41564e6e54321fde31, 0x956676553299281e36, 0x80eecea75d6e4d1fabda1, 0x3a0a74e6e54321fabe36, 0x80eecbdf5d6e47fab142,
0x985e5fabcd9, 0x4000007c943b2cc94b4da1, 0x3b24855a0dfde37, 0x101dd97beb9c7fab142, 0x400000dde555646aea599509820d37, 0x1577955593ba96654260efbe38, 0x203bb2f719c7fabd2a, 0x2002002611e98979952ddcf,
0x1b0aa8ba6aa0bc9fcabfabe39, 0x1b5d55174d541790cdfabe39, 0xdaeaabdf4d54790cdfabe32, 0x2baaa52aaba87994abe39, 0x80081baaa31ca98f9952ddcf, 0x13041e4ac54e3a, 0x1095d97beba8cd1fabe32, 0x891ceaaa305554b2f294de39,
0x47b5d55795541794dfabe3b, 0x32004eab4fad1e3c, 0x8072a83972521e3d, 0xa47b5d978cd55f5a1fabe3e, 0x1095d97beba8c7faba4c, 0x101d6aaf2ca8b94a9ae3b, 0x12c7fecea75d57da11fabe3e, 0x100f608f79d9954ed8d54631fab307,
0x10dd97beba8cd1fab307, 0x5606dd46dfd33f, 0x15a80d550da76, 0x45b7955515556c6aa1ddfde32, 0x891ceaaa0d554b2f294de3e, 0x65e55545d3555ff73ddfd9c0, 0x20ba4903e3e, 0xa8d50a80b54e3f,
0x10dd97beba8c7fab00e, 0x976baaa2e9ab8a0dfab307, 0x203a1741acb47a2b33f, 0x12e46aa2fab9b9b20ab9c0, 0x10dd97beb9c7fab142, 0x6d42a2adab9b9a33ab161, 0x3235517d5cdcd9b3ab307, 0x26ba494c8f3d9c0,
0x21bb2f719c7fab119, 0x101e65543b9f952a2b161, 0x8fb5d91764df47fab307, 0x1d0001907abd2a, 0x205947ab7c20abe40, 0x6c1f6baaa2e9b99e94a9ae41, 0x8136baaa2e9b9a96194a9ae42, 0xd821ab2aa31e9ca839952abdcf,
0x290002d740f550de43, 0x4078200f5681b6c4, 0x47daeaad95f4dcd5c2cdfa9a6c4, 0x2247b5d557be9b99e94a9ad2a, 0x1095d97bed8c7fab1e9, 0x10dd97bed8c7fab00e, 0x9a0000035d955593ba94de4a6eb5b1e9, 0x10dd97beb47fab00e,
0x9a0000035d955593ba9664a6eb5b142, 0x21bb2f7247fab00e, 0x437645247fab119, 0x4b3b0b252d75643f2e357142, 0x277a4caea96bab21f97b957142, 0x2032bb2284d5f7fc20ab1e9, 0x4065764509a8ffc20ab307, 0x80cacaaa8a1357d7f97b94d142,
0x4065765ee1351b420ab142, 0x740ae8eb4d1e9, 0x1377072b2aa06d6e4a672ed307, 0x8000aa2d54b2f96b6c4, 0x4065765ee13519a0ab142, 0x2032baaa284d5c7e65b4ab9f2, 0x926726576453abcb40aba4c, 0x493d07250779397377bacabd2a,
0x9263e4aaf70baaf9cb9ecdeeabd2a, 0x2032bb2f709a8fc7ab5b3, 0x8d4680a87ea0414abd2a, 0x8cb3840aabdcea5f3b31aceabdcf, 0x4065765ee135186ab142, 0x84000b4323aceab5b3, 0x80a8d508384e9579f2, 0x80caeaad95c2a6e3f37eeaba4c,
0x4aa2d5433e19550abdcf, 0x4b5b06aaa26653e195eabe41, 0x12fc1aaae9b32a5fd595eabe41, 0x406576450a9af9a0abdcf, 0x407567f75e74ee4b3eabe41, 0x1b02522d27dd4abe42, 0x1d0009483abe44, 0x11b80b50df6d5ae65b4abe45,
0x10132001d53e9550abe46, 0x56502aa9f54ebea997fb52abe46, 0x46480caacadeeb9d5432e65b4abe45, 0x800947aa84e957e47, 0x80caacaaba5ceaa19732deeabe45, 0x4065765ee17186aba4c, 0x6d755450bb8fc14abe45, 0x6c2aaf4aa94e94a9ae48,
0x19d18e554aaad9d375e49, 0xcac8c732f72a4ccaede4a, 0x12c3764509aaf9a10abe4b, 0x425765ee135186ab5e5, 0x1026d565542a9a942e933a9ae42, 0x8136ab2aa154d4a174eea9ae4a, 0x20239d544a9a97e521e4b, 0x425765ee171b40aba6c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x425765ee17186ab5e5, 0x43765ee17186ab343, 0x55415d5770414abe1d, 0x855421509aa7c14abe4a, 0x5f5d56136521e4c, 0x86ec8a17186ab343, 0xf8ce952ab992, 0xa800d4ac13dcf,
0x8555efeaae3f374eeabe4a, 0x92a0219d1c8e54fe526ab52abe4d, 0x57555efeaae3f37eeabe4d, 0x212bb2f73beb40aba6c, 0x212bb2f73be86ab00e, 0x42576453be86ab00e, 0x4376453be86ab5e5, 0x8274aceab5e5,
0x8d406a86fa73e9f7d4aba6c, 0x84aec8a71b40abe41, 0x1090aa8ba72b69355aceabe4a, 0x12825426a99e5a5370abe4e, 0x1006a15b25554ab29baeabe4e, 0x10195955266d6e542e3ed307, 0x84aec8a7186ab307, 0x5f549954a97410be4a,
0x86ec8a7186abe4e, 0x26b4b50a815377793f975f57e4f, 0xaeaa8aeeb2b37e6e1952abe50, 0x12c1d755453575d37b97374aecabd48, 0x575545775959bf374aceabd48, 0x4bd1aa157a5dc32f2959329e, 0x3ba057555fa3bdf90caceab9f8, 0x1277755b32b22bde9a9a32ba9f8,
0x84aeaa8aeeb2a3f374aceab9f8, 0x84aeaa8bab2a3f374aceab29e, 0x960eab2a4a477d5d2ab9f8, 0x423986d0b2a82e952d9f8, 0x1d2c1d75491b9c2e1952abcdf, 0x2618abaaa2beb9942e1952a9ad48, 0xa8076150340a9ae2c, 0x26399f5bba6b8cca174aceab9f8,
0x2a39c5d5d50e54aa19974aceabe4f, 0x983aeaa8aeeee65f374aceab6df, 0x2583aeaa8b2aee7f370caceabcdf, 0x2a3408543f503294abd48, 0x23010942c1284e27, 0x109922f5406a1997fb57e50, 0x983aeaa8baee65f374aceab6df, 0x8751642d4aa19f4aceab5b3,
0x84aeaa8bab27f374aceab29e, 0x425764577533b420ab5b3, 0x494e9a9e575545719872933ab6df, 0x1001529652d4a19f8, 0x24a75b2bb22b97dab3ab6df, 0x464a47b5d375dc2d5deabd21, 0x425764577533b40ab5b3, 0x1081d54ca474b9de521e23,
0x40657645d533b40abe23, 0x4257645d533b40ab11e, 0x4257645d54b40ab11e, 0x492a92551ca629e, 0xb855490aac83d3ba5b3, 0x84aec8a14b40ab11e, 0xacaade832a19d7d9550ab6df, 0x42002d2fd52bacb,
0x4bb253aa0e97caaaeabd21, 0x84aec8a14892ab6df, 0x402eaa9c192cebeccaeabd21, 0x521501d05d6a84d5a0d47, 0x9e12ef65463d53737903e23, 0x84aec8a1486ab6df, 0x817d996eb4a65b4dd47, 0x86ec8a1486ab269,
0x3aa1d6c723d933abd2d, 0x84aec8a486aba94, 0x5f54264d2eabd21, 0x3b24855a7b4de19, 0x437645d7386ab9b8, 0x437645d686abe23, 0x866e6f2aa495664bd3bae2e, 0x86ec8a486abe2e,
0x2000f1a021a99281e4f, 0x7e542aaaec847252ae50, 0x80002c06521a57cb294abe51, 0x4257642b8c7faba81, 0x400007a949dd557aafb8e5d4abe50, 0x400007a8d95d557a8dc7d9d4abe50, 0x2032baaaf51b8e6f33abe50, 0x212ab2aa18dc7379deabe42,
0x102522d27dd4abe4b, 0x84aec857186abe42, 0x74bbd3484e5e50, 0x40001602aaab4adf8ceee53abe52, 0x1971ff4b0c8dec6d4bef, 0x212bb22df4e4fabe37, 0x80728793c0abe52, 0x12801ad2d21e53,
0x2047d505e54, 0x42576458ce4fabe37, 0x86459e1902a04ca6e55, 0x84aec8b19c3abe56, 0x10000580ca430c8cb2674abe57, 0x20802aa14e5d42cdfde58, 0x20000b090aabd43232aa9fcdfabe58, 0x3e0214abe59,
0x1090aada43232aa9fcdfabe58, 0x212155b486465553f94abe58, 0x25000003c055481e5a, 0x21742eea86956e5b, 0x80005b5a0202aa5c16e5c, 0x84aec8b19a0abde9, 0x80007e80ca4348cb2a54abe51, 0x42576458c17fabe51,
0x47b5d90c32fad33dfabe58, 0x42576458c7faba81, 0x84aec8b186aba81, 0x8105321dd06a1426bef, 0x93238e40075bd71, 0x21550f55d42fe5fabde9, 0x8000001819f65e5dc26b7d, 0x2041d175654f50af673e37,
0x20e8bab2a1caa93af670be51, 0x2668e675647136ee135be51, 0x84aec8686aba94, 0x86ec8b186ab8f7, 0x2000000612d55281a81, 0x86ec8686abb7d, 0x80000061741281d9b, 0x406574d09adcc82abdd7,
0x406574d1adcc82abde9, 0x4106e5e14aa871be37, 0x42574d1adcc82abe57, 0x10816040292abe58, 0x40043a61f990c864d6420c9565ed7a2ed, 0x4005a0cc864326ae61064ab25b552aacca9a414, 0x81fa2ae5b66eb79d, 0x75e60f6a87e58,
0x401a0cc864326ae61064ab25b552aacca9a414, 0x40d5f563d5351c82ab2ed, 0x207aaa7574e6414, 0x4374d1adcc82abe57, 0x4374d3dcc82abd4f, 0xa98e49522be37, 0x52012aa7ca0e57, 0x1f2a83211b2b51de5c,
0x406574770bbac86aba4c, 0x21b1c29501e5d, 0x363d1954b27f3e1abe5e, 0x13759550bebcaadbca84e1dd72, 0x4065747709adc86ab142, 0x406574d09adc86ab142, 0x23e544ca9aca74daba4c, 0x65463e9cdca84e1aba4c,
0x406574d1adc86ab142, 0x19529a6303d72, 0x406574d3dc86ab142, 0x23adca95ec0b54a4c, 0x75a55d2cc803dd7, 0x16ddacaa9fa43aaaa59dd4da4c, 0x130001687a11dd7, 0x42574d3bac86ab00e,
0x23d5ea955fce1aba4c, 0x11ec2a2d54bf294abde9, 0x42574d3dc86ab307, 0x40774d0bbac86abc1e, 0x1db2ee55754fc2a0414de0e, 0x40774d0bdc86abc1e, 0x203ba6ca9faaab83abe5f, 0x2faa7abd4a4e3be60,
0x40774d3dc86ab142, 0x23ff42a9d50aa86abc1e, 0x4374d3dc86abc1e, 0x219553d5eaa6746bd01, 0x4374ddb1c82ab2ed, 0xbaea9f84aeb21f9fb4abe24, 0x809deaeaa75d5cc3e7b4abe47, 0x40774ddb186ab142,
0x4374ddb186ab142, 0x2f72aa7a34b574e3ba4c, 0x86e9a7186aba66, 0x21d53d5ee8a7763be0e, 0x10caa9fa755253bbb4de47, 0x7fec9281e5f, 0x4374dd6826abe60, 0x1d53d17e5ba75be61,
0x432aa1bfb79094dc2be62, 0x81ea5284ca6e63, 0x86e9a0c86abe64, 0x19553d5eaa7dce41bac2, 0x4374dd6c82abd01, 0xbdea86de74766339db4de5e, 0x4374dd686abd01, 0x86e9a486abe60,
0xa9e80a7be65, 0x86e89686abe66, 0x10dd0286abe67, 0x20cea0c94c3de68, 0x86945d2c86ab8b2, 0xc8c2a4946bda4, 0x106552943d46e69, 0x8689d686ab8b2,
0x3e75b3c944de6a, 0x10d120c86abe6b, 0x10d12486abe6b, 0x86bc7686abe6c, 0x104a61c9414de6d, 0x21a0086abe6b, 0x1006bbc5bae6e, 0x1001b66d43a9ae6f,
0x4c17367a84ed5abe70, 0xb6403aab6bd950c34abe71, 0x3b36bd68c5a9ae72, 0x746bd68c5a9ae72, 0x74dd68c5a9ae72, 0x74dd68c5abe71, 0x4000121a80d59281e73, 0x2198359b5eae974ce5e74,
0x4327566d7b6eb32ee77a34e74, 0x13400160abe75, 0x7556d7b7733ed5abe76, 0x40406150962e77, 0x2000090b555555176dd667555c22e78, 0xeaadaf6ee64b5abe40, 0xecdaf6ee64b5abb17, 0x8e02b550120a9acae]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x1340005abccf, 0x200d18c5abcf5, 0xe9a48c15abe78, 0x8a0308f22e421e79, 0x107aa8674e48594a75e14ab42e, 0xe9a48c5ab336, 0x1d028c15ab338, 0x406148e2815999d147a90ab42e,
0x100877664f2a90a19136d4ab42e, 0x3b327d1e42aea19df5d79bd3f4ab42e, 0x36a340aacaaa86faaaa01a18, 0x1d028c5ab42e, 0x3a0b501a5a18, 0x41750e1d5591754ed64a7a11cdd62, 0xe9e0fa2b564a7a1d4d8d, 0x20255599175d5d554eee11cab9b8,
0x255595276dd554eee11cab9b8, 0xeafaf6dd64ee71cab9b8, 0x2601a107a0abc37, 0x864aa840db9ab20abd62, 0xeafaf6dd64ee75abd8d, 0x6c3295766d72bf6995d4cabe70, 0xeafaf6ee4ee75abd8d, 0x15d5276ee5c2b211cab307,
0xb8b2aacc8bb6eaaa7ff5abdca, 0xeafaf6dd64ed1cab9b8, 0xeafaf6ee4ed1cab307, 0x26001fa10ab9b8, 0xeafaf6ee4ed5aba6f, 0x800055b8a039ee4b2a3d4c8b, 0x2000090b995276dd554ab235abdca, 0x1d5f5eddc8235abdca,
0x10000398715545064a94cabe76, 0x10000ab714f555914eeb2ff265d71e7a, 0x40000035595276dd65c6e55ab00e, 0x1d5f5eddc835ab00e, 0x258f2b322e84eceee11cabe40, 0x2ab2a4e84eceee11cabe40, 0x80e4a84da2e7a, 0x6c325766d7b6a5f95d4cabe70,
0x1d5f5ed8ceee11cabe40, 0x1d5f5ed8cee71cabd8d, 0xe95c3f5645d1d94d64231e40, 0x1d5f5ed8ced1cab307, 0x137556d72b721f370bfeabc91, 0x4337556d7b721f370bfeabc91, 0x1d5f5ed8ced5ab307, 0x15bcb4b555555142f365d35dd4a6f,
0x3abebdb18235aba6f, 0xdaaed6c12ca9d55540bcaedaaeefabc91, 0x57ed2d764e54e179b7aaeefabc91, 0x3abebdb1835ab307, 0x3a35eddc835abb17, 0xada5f6381b2a, 0x10400160abcf0, 0x746bdb1835abb17,
0x24c84a5909e3287cf2, 0x12b87acaaadaef6e4b2a3d4c8b, 0x4000fd587ee8a17b9f735ddd4cf2, 0x9eb2beb3dc8235abd66, 0x10003f56393ba285ee7ddf40d87, 0x3abeb3dc8235abc8b, 0x20005d829eaab22854ee4b65d4cf2, 0x10003f405555555516f6e4b265d4cf2,
0x9fabeb3dc835abd66, 0x3abeb3dc835abcf2, 0x21ebaa0f653eba91d4f, 0x32b05a80dd2dd87, 0x757d6718235ab95f, 0x9fabeb38da75aba6f, 0x3abeb38da75abc8b, 0x321d14002cabc91,
0x250d4c942d200d4f, 0x13f57d671835ab1e4, 0x757d671835ab266, 0xe8d671835ab95f, 0xeeb8dc2303968, 0x74a9241fedc38, 0x1d2d864eac8e11ea91d4f, 0x24aacaaea76c6d5d1bcabd66,
0x135655753b772d5d1bcabd66, 0x75e192b2aaaa0cab972ba91d79, 0x4db0f655553a7372dd51bcabd8d, 0x13755753b772d5d1bcabd66, 0xeac727555565c7a0d4615d79, 0x26eaaea76ee41d1bcabd66, 0x4dd55d4ed8c1d1bcabd66, 0xf85555d79bb9519a91d79,
0x74b6192b2b26d973aa91d4f, 0x1016a06d540d8e, 0xea9271835abd66, 0x13e54a938cafd4d79, 0x4df7d4bea8caf5abd8d, 0xe9ae11835abb73, 0xe9a71835abca0, 0x4104caa8e3132a91d8d,
0xcbc0034ac91dbc, 0x402ea9e107a5dc9, 0x5efdf4aaacada565eee4b37a31dca, 0x263fed213c66703dcb, 0x20b8be9559555b2acbddc9654631df9, 0xe80f8fa003e2dfc, 0x9fabe0bd8c11efab284, 0x25d05320940e4045f5,
0x19772a5f56c1df55d5597032171cab5ff, 0x1f1763ceafa66ccef2efabdf9, 0x4fd5f05ec6d3efab1fb, 0x8200a8d2e82a1915ff, 0x936a255423cea97a4d831, 0x8ff7d5b2aaaeafa96754b3d71fd831, 0x9fabe0bd8c1efab1fb, 0xc8009d2ac91284,
0xe81eada555654f0dcb4e25ff, 0x7dabaaa5ae8daa31cab5ff, 0x96c094c87831, 0x96baaa5ae8c11efab018, 0x41a8d516ba045ff, 0x13f57c108c1efab1fb, 0x13f57c08c1efab1fb, 0x1d90c2045ff,
0x27e8c08c1efaba6f, 0x4fd18211835abdcb, 0x4fd1811835abdf9, 0x74a69972b36990d93a371e40, 0xe8c108c1efabd73, 0x1d18211835abd62, 0x20bfc9595550efee41d4cdde1, 0x757c08c1efab1fb,
0xe8c08c1efab1fb, 0x1d1811835ab1fb, 0x4fd06118235ab018, 0x2a1546aaaa85e11e5266, 0x4fd0611835ab266, 0x1d06118235ab95f, 0x1d0611835ab95f, 0x238520a64afd4a6f,
0x94d3a81ba84571fad4f, 0x1d031835abcf1, 0x27e8c108cd4cab8f7, 0x1f501abee90a4b21954bd4f, 0x4fd06119a0ab8f7, 0x1073f46b708e7b4abd4f, 0x76752e1186abd1d, 0xa838b72aa14e9554b2a65551bd62,
0x87ba54e9554b6a5554d73, 0x13f4d70dc86abd62, 0x1901cd081d73, 0x27e9ae1186abd4f, 0x4fd061186abd77, 0x2246b0bbca414abd77, 0x25058a508994abd7a, 0x6c070c8e954dca,
0x74d70dc86abdca, 0x1bd53f49e6dcfe1abdcb, 0xe9ae1186ab949, 0x1d061186abd1d, 0x20b55b5cadbab414abd77, 0x4fd9b5eddc9a0ab8f7, 0x55c1043aa9323f281d7a, 0x8000053f57d671961abddf,
0x4fd9b5eddc86abd62, 0x9fa35eddc86abd77, 0x2a0e3e85954dffafaceabde1, 0x1045aadae56e6ca994abde3, 0x2a3821d554599494ba1e24, 0x1501aa6caa53eaa6e40, 0x202c96d72ab6a1f3f7b4abe41, 0x9faab6bdb186ab1e4,
0x9fb36bdb186abd46, 0x13f46bdb186abd46, 0x27e8d67186abd4f, 0x98000006f0c1281d62, 0x540d5595265529dbb4abd77, 0x1d55b5eddc922abd77, 0x1d55b5eddc9a0ab8f7, 0x8000007abeb3dc961abc1e,
0x1d55b5eddc86ab00e, 0x224fd591af6e6cd1fabcf2, 0x3aab6bdb19a0abcf2, 0x4000120b55b2bcaaa4a53b52abd77, 0x8001eb2020cacead5e646f2ef37e19c7, 0xeeaad86f6c72b6fab9c7, 0x665616a82156ce81d7a, 0xeeaadaf6c72b6fab9c7,
0x1015a8609b4a9ad7a, 0x640c3eb9513252dd9e, 0x1d55b5ed8c7fab9c7, 0x3aaba995d080eabde3, 0x755753a3bf97dfaba04, 0x1d50a65766457b4abdf9, 0x2587cace806335be24, 0x3aaba995d0854abe42,
0x10bc354081e70, 0x11610a657664ba6abe73, 0x3aaba995d086abe42, 0x3aa14caecc86abdf9, 0x7542995d086abe5e, 0x74c637485cd5ab8a6, 0x3a54caecc86abcd3, 0x74a995d086ab8a6,
0x40d6472aebef32574efdcd3, 0x76753210835abd2c, 0xe953210b40abd34, 0xe95321086abd34, 0x1d03676d72bb3257efddf6, 0x7409599515557664a6d7bdf9, 0x3af0c19595551dd765bbb60e73, 0x3af039595551657664a6d5b0bdf9,
0x3aaa2caecc835abd0d, 0x3aaa2cae841efabdf6, 0x365b2f94004eabdf9, 0x7554595d0835abd0d, 0x43f556d72bae1f4ceeabcdf, 0x4ffc1ea97e76, 0x1595002b22ca81f9b52de7b, 0x43f556d72bae1fdbb4abe7b,
0x15903766f7e54619739db90abe46, 0x3aaa2caebd80eabcdf, 0x3aaa2caebd9a0abd48, 0x3aaa2caebd86abcdf, 0x10fd55b5caec8594abd48, 0x5e1e15b5cae8b2a533abd77, 0x7554595d086abd0d, 0x754995d086abac2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x3a615ca8efe43abd1f, 0x74d95d086abd01, 0x7554590bd835abd2c, 0x400018e0b55b5c9f84a9d2abd48, 0x7554590bd86abd2c, 0x105aadaefe64af5abd48, 0x11c16ab650fcc9520abd77, 0x20424954cdf3521df6,
0xe8109b32a722f9aa535be06, 0xeaa8b21086abd2c, 0x1d53d5dfcb44abe06, 0xea9321086abe42, 0x80000d034ea0c94c3de46, 0x74d90cc86abe4c, 0xe9b21086abd42, 0x3abeb93f0944de5e,
0x20eb2aaa34fe655dcc14, 0x80a49dd0945ce60, 0x21faab6b9084bb61da7f, 0x43f556d721094e1de73, 0x3aab6b9084bb61d9df, 0x1b316b2aaa2ebb9fce19ca7f, 0x7556d721094e1d179, 0x56555470835dd29ce73,
0x12c1865555437b8433e109cbff, 0x1d16aaaaaaf1eb87cce109c9cc, 0x7556d7210944de60, 0xcaeb8e4e5deda952de73, 0x24caa85d7e574fe7762ce7b, 0x755459084bb61d9df, 0xeaa8b21094e1d179, 0x201e5554d535777caeebf9c9df,
0xeaa8b210944d9df, 0x8b0a520f2906a7f, 0x102e823d000fa7c05, 0xeab8613554fca85c2d28fa17c0f, 0xf86b2a0574001d34, 0x7554593f086de60, 0x469294ab3a3a92682e73, 0x4d55d2aaaeaeaeba9268c21e7c,
0x81f4a3f4ba082e7d, 0x3a1976555765436aaa0eab5439ce7e, 0x26adb98d554ed7575d4935361e7c, 0x84caaa8b210c82de7f, 0xcaaa8b210c82de80, 0x1356df65554ed75565d4935361e7c, 0x81d42a2d493524ae81, 0x21adbecaaa99e5555d42730b54a19ce7c,
0x209d320d307522ce82, 0x15734f2aab61bdd0c59ce7c, 0x1d143a28402c521e2, 0x42655557721086d1e2, 0x9c151aa7e8754ec9ce7c, 0xcaaa8b210846d1e2, 0xcaaa8b21086d1e2, 0xeaa8b21086d5f4,
0xcaa932108c5dd2c, 0x7cf4af05643ae7c, 0x4066421995d094e19ce7f, 0x1955081098c49ce7f, 0x6554995d0961de7c, 0x10000fd53d1f5d695952baac3, 0x6554995d086de83, 0xcaa9321086de5e,
0x40003ddd4de1d50b40bae7f, 0xea9321086d5f4, 0x1555994acacabadc4c9d3, 0x100003e81a57a1e7f, 0xca9b2108c5d9d3, 0x40003fc7d3d944de84, 0x24a4c790e9efa184e85, 0xe9b21086d9d3,
0x1d0318c5dd42, 0x811aaaab22cacbf94ca2ce85, 0x4918fb2ba2eff94ca2ce86, 0x9c97072b2aaaa2ecbda94ca2ce86, 0x2aaaaaa2cacbadb84a19ce85, 0x64c7bb5242aa003e86, 0x155555551654dcdc7f3e2ce87, 0x2aaaaaa2cacddb84a19ce85,
0x4085642ac9ae454de88, 0x40000081e494ca6e89, 0x124124945ce8a, 0x492a92a150345e8b, 0x129ab2aaaa2edaf96430ce8c, 0x109b3792eecabe5d64d7b24c9ce8d, 0x10c0a9baaaa3eca960cdce8e, 0x27d02b2556a83e8e591e8f,
0x8f55555b5cacdd9ca19ce85, 0x155555b5cacdd9ca19c9fa, 0x458459571a4cb61e85, 0x8bab2aaa6abaaa87cc39ce8d, 0x2aaaaaa2cabac87cca19cb33, 0x2a6eaaa8355550439ce8d, 0xa9b2aaaa1d647e4f9ce8e, 0x2aaaab6b951d9ca19c9fa,
0x9c2e85dd505d9e, 0xed8ff2aaa6fdcb8439ce8e, 0x2aaaab6b9569ca19c9fa, 0x405a81007d08ed7e7c, 0x101e81005c847d7e8e, 0x13ad2b2aaa6ac9a97cce09ce8f, 0x7cdca69740a1308329ce90, 0x41aaea1803ecc84fa17e90,
0xf9c860752a7ba9cb987cce09ce91, 0x138fab2aaa6ac9a7cce09ce8f, 0x555555459592b84e09ce8f, 0xaaa875529c209ce91, 0x102e82003d0fa7e92, 0x55555545956b84e09c9df, 0x5555554595929ce09ce8f, 0x405a8b55165e93,
0x2aaaab6b9569c39ce8f, 0x32aab6b9569c39ce94, 0xb81a502540de95, 0xeaaa83951d4209ce96, 0x19555b5caffb839ce97, 0x32aab6b956b839c366, 0x2000d505d1c2a1656d7cbf22c5fd, 0x10006a8d4f0615952656d7cbf22c5fd,
0x2072aab6b9535869c5fd, 0x32aab6b9592869c9ea, 0x32aab6b956869c5fd, 0x5555545956b84e09c9ea, 0x9a150b2a9283e87, 0x544aaa875529c09ce97, 0x5555545956b8439c9ea, 0x20000000b65555579554ebe71f9cb33,
0x1080b08791a9430ce85, 0x5675555551654d557d574c90ce34, 0x55555459569c39cb33, 0x6555459569c39ce32, 0x8d45d555d4caba8dfd429ce34, 0x5555545956b839c366, 0x81ceb2aaba93b6a85429c9ea, 0x5555545956869c366,
0x20b954946d0c9ea, 0x655545954a869c366, 0x655545956869c366, 0x1d5f7d995694c4c5fd, 0x3aa7ab956869cc0c, 0x12a9baa8432494c4ce34, 0x43abaa19954a9c39cbd6, 0x65549956b8439cbd6,
0x655499569c39ce34, 0x1955994caa54bed0c716, 0x250caacfdcca9c9d75541c9c8, 0x40194390c63e, 0x200000907a192952bd5950d4109c9ea, 0x406a8095537fb3c96ad3c9ec, 0x65549956869c87f, 0x20000d680cd0819c8,
0x237f46a1503459ea, 0x400033161bb6a81dce839ec, 0x1162caacaadcaacfca9ac9ddc109c2b1, 0x800001f55555545904e6d9c9ec, 0x11abbd59555f5df95350cdc09c2b1, 0x1000003eaaaaaa8b209c39c2b1, 0x216494c90c9ec, 0x2f2b3619e86efba19fa,
0x65556d7209c39c2b1, 0x6557d7209c39c9fa, 0xcaaa8b209c39c2b1, 0x85a50b4bed69fa, 0xcaaa8b20869c2b1, 0x43aba595515656c529fa, 0xcaa9320869c2b1, 0xaa8d1aaa0540819fa,
0x2075551656fd263d4aba0c, 0x32aaa2cab5ceea3db33, 0x82d55efa7372a1990dfabc0c, 0x32aaa2cab5c2e1fda62, 0x2a022865556d72aaf21f3797b4ab343, 0x432aab6b956b85c0d00e, 0x8655545956b85c0d00e, 0x32aaa2cab5cee5d1e4,
0x655545956b9c0d00e, 0x655545956b83d1e4, 0x32aa4cab5ec6d1fa, 0x1d53d5cab5e47ab343, 0x1b152aa10803a62, 0x65549956b83d142, 0x54703aaa8b2a084c7a1343, 0x1955518f6ee55211fab343,
0x6555459569dc0d00e, 0x6555459569c3d00e, 0x65554595686d119, 0x32aa7abdb1c82ab1e2, 0x1501152aa0854081343, 0x20195472ac8022b7, 0x42120c841c106262, 0x6554995686d119,
0xa80595508664f57fdce3b1e2, 0xcaa98f2086d283, 0xa8059550a64f57fdc1b1b1e2, 0xce9c094aa872b7, 0xcaa9320a8e1d2b7, 0xcaa93209a0d2c1, 0xcaa932086d1e2, 0x2f64cab4a5fd2c1,
0x5ec9956944d2c1, 0xea932086d2c1, 0x654d956c82ab2d1, 0x654a995686ab2ed, 0x654d95686ab142, 0x654d95686d2ed, 0xca9b2086d366, 0xe9b2086d414,
0x800024e042aaa6bb2ab6bfe159fb52ab422, 0x805779016ba4a94e952d445, 0xcaa8155719463ab602, 0x1000049c085554c32ab6bfe159fb52ab422, 0xcaa815b19463ab422, 0xcaa815b1944ab422, 0x65540ab6744ab445, 0xcaa8156944ab602,
0x20007a8e3d2aaa1dafbc854ba16ea, 0x26cea4b3a0c50679d, 0x4dc777bf5ceca8e2fcacbcfecd8a6, 0x173540292a818f7, 0x40066e3bbdfad576547ff3ecbcfbfd8a6, 0x103d95502b7733a7f2d8a6, 0x5aa3540a2c839a5, 0x21f2aa056ee674e1d6ea]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x2a383855543b5f0ca7618a6, 0x43e5540ad8e74e1d8a6, 0x4001e19142565540a96674e1d9b0, 0x806401d2d948ab2a1ed7fe74dc59c7, 0x20265540ad8e74e1d987, 0x200069e032936ad8de4b2952d9b0, 0x8001ae48dd0aa8f56d4b33a7f29c9c7, 0x10000580ca943b1bc965260a04,
0x100b2aa056ee674e1d6ea, 0x8000eee4d835d9551ed64e6e74e2c97a, 0x20165540ad8e74e1d97a, 0x8d0d9551ed6d5e674e50c6ea, 0x765540ad8e74e1d88b, 0x360d5d2851674588f, 0x65540ad8e74e1d6ea, 0x65540ad8e744d122,
0x20fb684ccacaf96f4d5d54b26ee19c88b, 0x8700b694f4d890, 0x102432aaa1dada96d4a7618a6, 0x40bdd950ed6c6ff3e19c34d, 0xcaa815b194e1d2a2, 0x801c55d0b2a019d550a8134d, 0x4955cbe40a6836ea, 0xcaa815b1944d2a2,
0x42d5db40176d134d, 0x65540ab6744d122, 0xcaa8156944d602, 0x4d1a9d0ed654ed665650c88b, 0x43206eaae83540d8a6, 0x109a6fbceaaaac2d409c97a, 0x100baaaa1dae866c59c987, 0x3fe04acaaad87aba0eedfd9b0,
0xfe86341ed6575665619c9c7, 0xe866fb9beaaaaf461041c9cb, 0x2d29ce9ca555eadfe6c3254a04, 0x1fd0ff75559555186f54fe6dd434a4c, 0x804caa8156c82da66, 0xcaa8156c82db17, 0x800e8675375009cb33, 0x3f2e04acaaad87abad577d4babb1,
0x4d0a8d5dd283bc1, 0x42b25daca9ec726bd6, 0x80f5a502d4a075cd116f, 0x40265540affb40d5da, 0x65540affb40da66, 0xa854ab9065501c26bde, 0x150a94242b2aa1daca85eeda0bde, 0x65540aff86dbde,
0x9c2a8d5990c2bdf, 0x116407e0400142d1810, 0x103a5543a8a0e82be0, 0x85a50b4a01ed41e6, 0x23e96ed64a53b40aaaa8408c2d17cb, 0x1f59294a723b25555565420ed9eefc9c5ae, 0xcaa815686d119, 0x32aab69b318cf5c7cb,
0x4000001f55c15caa961a9abd6, 0x6d4302d675a5d75dd0cd16f, 0x401caaaaada6f54cbaea949aa16f, 0x32aab69b314f49cbb1, 0x1955020b83dbb1, 0x32a24b5d555eab7cdec3250ca04, 0xcaa810cc8c34d9b0, 0x10ff75559555186c27f36eba74a04,
0x4077732aa70d84fe6cd0c5da, 0x195502108c34d5da, 0x1000005a5435acc944ba9b0, 0x19550210854d9b0, 0x15955021086da04, 0x1955021086da4c, 0x2009ba8546874be2aac0c, 0x2000f4803baaa06575567641aac1e,
0x8003d638a555d53ee426f3b2d7c38, 0x8000907eeaaa8772eaf33b295aac1e, 0x24a809fe8ff2bb211cddf9cc38, 0xcaa814c854dc1e, 0x1db03ba8003c38, 0x19060d095ca6c8b, 0x2000f48032baaa0742aabb3e2aac0c, 0x1955020854dc0c,
0x195502086dce0, 0xfa94950aa86d4ccf2, 0x74079503ea682d18, 0x332aab23973d5b5194219ca00, 0x40795555ffabaca9d609c642, 0xca850ae8549cd1e, 0x155553795acfdf4349cd1f, 0x2aaaa6f2b59baa8c349cd22,
0x2aaaa6f2b59bc8c349cd23, 0xca850ea8549c88b, 0x1950a108549c88b, 0x1950a10854dd1e, 0xca85d5086dd1f, 0x1950a1086dd1f, 0x1950a08549cd22, 0x1950a0854dd23,
0x1950a086dd24, 0x5ec75bda1dd26, 0x1f34001c2dd46, 0x1d502108c5dd4f, 0x1d5021086dd61, 0xe9834aa8c5dd8f, 0x40f5026d085c2d1db0, 0x77c008641ad4dddf,
0x57c017556d06cde3, 0x260e8000c2de01, 0xe850cc8c5dd8f, 0x1d0a108c5dd8f, 0x1d0a1086dde3, 0x4000124804e0a, 0x1d0a086de14, 0x740755d55b9d50ac2761fde24,
0x416aaa5286caaada857da3b356fd42f, 0x2b2abe1552c761fd42f, 0xe80eabaab73aa1584ec0d5d4, 0x56557c2aa58ec0d42f, 0x56555eaa58ec0d42f, 0x2a12a80015605d4, 0xeecaac8299d61ea4cd6c8, 0x7c079500af9529a6,
0x1b53d0c14df5437a046a4cd6c8, 0x6540a0caca9a1555550c2b43, 0x1d01cdd555427d558ec0d6c8, 0x101cde5542e1d558ec0d6c8, 0x6555eaa58ec0d42f, 0x4d0a9a152c66c8, 0x1081e9550d209a6, 0x17d38e5aaaaaaf8abeab7a37d4c563,
0x10e12d756494aabc26b43, 0x6555eaa58c5db43, 0xb40fd15e4084bdf, 0xe980b500b2a4dbe0, 0xf80755592ad56ea5b7d39ce24, 0x1080bd905e30, 0x1701d142c22ce32, 0x1950f5408001e34,
0xfe96be7accbfad56ea5b7d39ce24, 0x4ff3d6555ff5e45ddb7d39cbdf, 0x1f2546a87917a14de24, 0xcaa82e58c5dbdf, 0x2a03aac8ee6ab143ce24, 0x80bab229a9baebba1e32, 0x159974b9ad47b6b4ce24, 0x1680f32b6ea5399076d605d4,
0x407995577529cc83aebbe0e36, 0x94000be2ce40, 0x168d52852a1810ae41, 0x84b0a86529507e4e, 0xcaa8e58ec0d42f, 0xcaa8e58c5db43, 0x805e9650729cbdf, 0x404aaaaaa93aaaa0b80e36,
0x10816168e452e56, 0xe80b4c87e58, 0xbacd87ab69b5555955708edfc173b3f7e5e, 0x15db0c2ea73f55599708edfc17d3f7c0f, 0xcaabc18c5dc0f, 0x1955008c5dd4f, 0x3a03aaab4b72682e5e, 0x4075555539b29cc83aebbe0e60,
0x11849f90521e83, 0x80d5554d399075c27e84, 0x2aaaaa720cc9b6b39ce60, 0xa9ec80fbe0e85, 0x10a12aad2801e88, 0x404a73a85ecf0ce8c, 0x8cd2eaaa4654ce8f, 0xaca9658ec0de60,
0xe8c0b2a06e7df61fde94, 0x203caaa9cd94e641d75df3d5d4, 0xb80559296e7df61fde94, 0x1955539b3cc9b6b39c5d4, 0x23309e1283e94, 0x2a3b0e1283e96, 0x80593f24ac3e98, 0xca9658ec0d5d4,
0xfa94192aa86d4ce60, 0x55654c999b0e419c642, 0xbac01dd3e84, 0xca9658c5d5d4, 0x8000b0a12aaab3295dd085ca2ce99, 0x4000580d5555994aa4d6df54a2ce99, 0x1595028c5de99, 0x158ad1562ce9a,
0x195028c5de9b, 0x75470adfc4de9c, 0xacaa8e1586dda1, 0xaca9615854de9c, 0x20000340ea723b554af5de9d, 0xaca961586de9c, 0xacaa875854de9e, 0xacaa87586de9f,
0x10000007132d681ea0, 0x32a62ba96656b4dd2e, 0xaca8b586de4c, 0x11cb4149ce9c, 0x32ae2ced5526dcea1, 0x19775d57b09be855532e5519c9ee, 0x8386490c86d4cc1, 0xacaa84c8549c973,
0x1d2c1d655545d77d93f9ff29c9ee, 0x960c2aaaaaaaf71bb84e1d29cbff, 0x2b2aaaf785cf49c9ee, 0x565555eb508549cbff, 0x565555ef08549c9ee, 0xacaaa8d08549c9ee, 0x159550108549c9f5, 0x15955008549c9f6,
0xea8e5854a9abb1, 0x23092aab2a64dcaa986a590abbd6, 0x5655544ec854dbd6, 0x10f95557bbbf8663d4abbff, 0x2b2b85eadee8fde4a7b4aba88, 0x565554165a94d11e, 0xacaaa82c854d11e, 0x3aa7ab4cb4e1ab9f8,
0xacaa84c854d973, 0x10e16503521a88, 0x7d5e1f2aaaa49abaaabbc14aba89, 0xacaaa892854da89, 0x84ae2c2aab25bae982e952a9abd6, 0x212b9c509719a8e952dbff, 0x10b5955515ecdddf294abbd6, 0x941aaaaafabfaa67fd5f9550abbff]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0xacaaa86854da89, 0x1595500854d9f6, 0x3aaa3cdc84af5dbd6, 0x20ebaaa4865564b275dbff, 0x850bd553ee5564b275dbff, 0xacaa84cb40d6d4, 0x20ebaaa4865564ae95dbff, 0xacaa82ac86d947,
0x20ebaaa48666542e95da6b, 0xacaa84c86d6d4, 0x10d455955515ee5c75dd2aba6b, 0x2600f42d23dd52bbd6, 0x159550086da6b, 0x54c99b909414dbd6, 0x100001a006a0c94c3dc03, 0x32ee2865564aeb4abc0c,
0xa9b85529d561c15, 0x565646cc854dc0c, 0xaca82cc854dc18, 0x75dc50b426f529cbba, 0x75dc50a4b2952dc1e, 0xb8c1e195cae, 0xacac8d0854da89, 0x52550cbd94c4cbba,
0x2f39a7c20457cc1, 0x23a5ef4d47dd0a84c34bcf6, 0x1595050854da89, 0x159502854dac6, 0x3aa64cdc87dc4dd22, 0xda80d53036a503d2e, 0xeac727745d29dcd742086e, 0xaca892c86d86e,
0xaca86c86d95f, 0x429a47a0457d04, 0x3a002a5d22bd05, 0x15950286d6f5, 0xea8eb09414d95f, 0xcaa8eb086da4c, 0x19555267664bb4d119, 0x7c07d5003a5ac6,
0x1577955593ba9665426eb5bbb1, 0x6555492cc854d119, 0x6554d2cc854d119, 0x10ac84b290363b11e, 0xcaa80cc854d119, 0x86f2aa75fd52aa84c33c9f8, 0xcaaa8d08549c9ee, 0xcaa8084d949c9f8,
0x19550108549c9f8, 0x1955010854d9b0, 0x195501086d95e, 0xcaa84c86d2ef, 0x19550086d6d4, 0xca96b0854d95f, 0xca96b086d5d4, 0xa996e3094149c9f6,
0x830ba3d9664a3f4abbb1, 0x25d90a5564a3f4ab959, 0xca82cc854d119, 0x20bc903959, 0x10ac84b29163bbb1, 0x1375050854da47, 0x195050854d9b0, 0x19505086d9f6,
0x1950286da47, 0xbba8e75902db1b, 0xba4a590aaaaa874c36a, 0xa9a1955694e4502bb1, 0x57f7c127cbba, 0x43f45790ae1d0cdbd6, 0xae96b08561db5c, 0xae96b0961dc18,
0x154c83f50a16952ccd3, 0x2554c899550216a556cf6, 0xae96b0846dcd3, 0x15592854dcee4370edbcdcf6, 0x1d0b3aab2150a9b84a995afd15f, 0xae96b086d15f, 0x214355a5f14fad130b, 0x2ea6f76539066e3fd5e2,
0x850d56942491c18, 0x214355a504675cfdcf6, 0x5c0079dceb42771d14, 0x263155415503cd17, 0x41dd64155391bc0f9c6cb, 0xe96b086d5e2, 0xdba8d505c4c6cb, 0x74202e85a91a5cf6,
0x4c182ca9bc9bfda98d55afa6cd1e, 0x9fc072b212aa8554bafa6cd1f, 0x212aee35bfaab4c5dd1e, 0x3a1486e84aaa55047cd1f, 0x3a5d90d59379bb5550a94ecc59cd20, 0x4284aecc815084c5d2c3, 0x84ae8cf5084c5d2c3, 0x4000000a552945cd1f,
0x547155432950c8574c59c310, 0xae8cf50846d2c3, 0x4257546a87d45d310, 0x84ae8cf5086db5d, 0xae8cf5086dc65, 0x15d183086dc65, 0x1b013a54b8dc73bd52ba96d, 0x1480aca9b856ed5203d20,
0x1095d0150846da03, 0x2ea4940c90cd20, 0x41ca5295575574d4a309cd21, 0x4196d55592cea864a7bba19cd22, 0x8d5d695432501d2b, 0x203577caf508561db5c, 0x2000265640fd95442, 0x100f285ae964f0edeacc9fd160,
0x203577caf50846d160, 0x20c1e5642a5549f5219cb5c, 0x83079590a81084d21dd21, 0x406ae86f50846d160, 0x2100214a8b52d21, 0x8d95502a190a8b52d22, 0x80d5d0150846d160, 0x3a02875541ad7d2e,
0x15d0150846d160, 0x1095d015086d2a9, 0x15d015086d310, 0x206eab252ab8dc7dd52ba573, 0x256867449c981, 0x3a387e942384e957a03, 0x15d05086d981, 0x764272add892db5d,
0x10357770a96fed7ad2dc65, 0x10dd015086d2a9, 0x5f54b2550a5464aecb5d, 0x1d050846d2c4, 0x1d05086d2a9, 0x1d0286db47, 0xaca98527093eb5d, 0x403aab4b72682c65,
0xaca9675087cd21, 0x803a87551ea5d2e, 0x10bc0951d20d2f, 0x80b0aa8e53c2a5d38, 0x403867756a00061d47, 0x1999d5555ab4dd5d2a4e59991d47, 0x33a12aacca674759d5995246aad48, 0x5609502b5000fa1d77,
0x4605ddd5a395b2caceb86750cdaa5e6, 0x401aa52b5000fa15ec, 0x4c7974030e8004d47, 0x40f5d5a395bd9959d70c252ac5e6, 0x7c18000aca806620, 0x565529954b401d54a0771, 0x4c7974030801cd1347, 0x102decb959b799951d555656749d52fbac33a,
0x27584a00b246aa5ab, 0x40b7019bf990edaaaaeacbbb87a92ac59f, 0x940d901ea0c8b9d9535ab, 0x2900cb53b37f3a3aceace93e2bac347, 0x2b2a3acbbbc8f2ac35e, 0x1919eb2a3acebcac52ac33a, 0x159eb2a3acebcac52ac347, 0x4d29a506c0ac349,
0x8509550206de43a, 0x84aca97230874c59f, 0xaca97230874c59f, 0xaca96b0874c5ab, 0x327015555e6, 0xaca96b087c5ab, 0x402caa9ba8757040dac5ec, 0x843c8995614,
0x203574b9d7087c61a, 0x29036ecd2aacaa8493620, 0x574b9d7087c61a, 0x10010c807902c27620, 0x203554dcbbb705ac6e1, 0x32a156aca855536a92ac771, 0x32aeea73a855536a92ac771, 0x2aff29950aa846a92ac777,
0x290000c2d1d21, 0xb4485552afed48c0acd47, 0x2aee5ddbc8e92ac777, 0x575472bcc87c771, 0xaea8e57087cd47, 0x1007370dfed8e6e1595591d48, 0xae9657087c6e1, 0x33ab2599590aaaaa87c0c777,
0xae96e630847cd48, 0x800973b9242771d14, 0xae96e63087c18c, 0x2605c8790cd48, 0xae9723087c18c, 0x22b552d48c0acd77, 0x5faa042d4a0d87, 0xae96b087cdb5,
0x11a81e5bacdbf, 0xafa7c3dcaca941e6edca, 0x82766664790cdd5, 0x32b2aa93eb866474cde8, 0xbcf84cdf9, 0x56554fd708474c59f, 0xaa9292c0acde8, 0x6e5655547d50663bace06,
0x86ee8665c4ce0e, 0x268274abd0fba11e16, 0x2359550ddf5e53e6ace17, 0x86ebbcc847ce18, 0x2b2aa1eebcc847c5ce, 0x5545b9c74dce1a, 0x2b2aa7ebcc847c59f, 0x29182d15ce,
0x56554fd7087ce23, 0x54cb2565bace2d, 0x2078d654c0b9d8667c0ce2e, 0x56541ebcc847c59f, 0xaca83d70847c59f, 0x4000012280c9bf, 0x5754fd70c8c2ce2e, 0xd94000dd991e38,
0x81a152c20c25e47, 0x8e1ef42abcd9e70bee5c, 0x5754fd70c83ce62, 0x5754fd7087ce64, 0x20355649393e0dee66, 0xae83d70c8c2ce2e, 0x40749dd24e482e79, 0x372ab263abcab876670bee8a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x10e4a655e7c370b52d1e9d, 0x1b16b24ce1b85529d991ea1, 0x36a11c9b950aae34c83ea1, 0xae83d70c83c5fa, 0xae83d7087c61a, 0x372b2aa1cbba9da63dc8dd, 0x11acaa869708c6c8dd, 0xacaa869708c6c8dd,
0x1000005ebbcc8545cd2c, 0xacaa8697087ce06, 0xacaa8b7087c2b1, 0x542acdbccc8c0ac809, 0x11c3de85549e70bee06, 0x57545bccc83c771, 0xaea8b70c83ce23, 0xaea8b7087c5f4,
0xfe8e0c87d47, 0x103a8b524ea5e8a, 0xaca8f70c83c88b, 0x23543ac580, 0x8cc3d56c8533e6acea2, 0x5747bcc87c771, 0x11ae8f7087c809, 0xae8f7087c6e1,
0x159506308cb1cea2, 0x55554aff7e518611ea3, 0x1959506308c6cea4, 0xca9b3aa103ea5, 0x1595050847c5ab, 0x159505087c644, 0x9ac549255507a89, 0x12532af3e9b70b40abeea2,
0x6e55dcde6d336aa93959dabe7d5, 0x21553f94c9554336d4cea3, 0xcae8318666c2cea3, 0x8d56f56127eea5, 0x1938c03d903ea6, 0x6414caa8652ea770690a, 0x981fa040ba11ea7, 0xdcae8c1186647cea8,
0xdcae83186647cea8, 0xcae83186647cea9, 0xdcabb9bc8736a3b37359dabe7d5, 0x10b2aa041e42eaa, 0x195d063086c2c7d5, 0x6577c3aac8741cea3, 0xdcabb9f9832fb26bb693f12c3, 0xdcabb9f872fb26b67693f12c3,
0x1970c1ea503eab, 0x20caecaaccc956fe47676b3a1eac, 0x6e5764b1cc847c632, 0x13580a55507eac, 0x565f50caa52aed953acffdc746, 0xdcae831cc847c2c3, 0x4732aa0552103632, 0x1394059903746,
0xcae831cc847c2c3, 0x372af2585542a7b67ac13f, 0x195d0630847c2c3, 0x135eae82aacac2c771, 0x8e76dcf41ecb5607d5, 0x416552952d46b2ad19ff, 0x2651aa8564fec6ffb26baea93f19ff, 0x5dfd5757418e65f46cea3,
0xec8d575564fdaffb26baea93f1ea4, 0xb955757418e65f46c7d5, 0x97251e835c5ea3, 0x10765575564294ac35d591ea4, 0x2a7aaa87417aafab21ea8, 0x15d0630847cea9, 0xcaa9552a90bd4a0ead, 0x12c05990ca0eae,
0x895d050840fc9fd, 0x15d05086c2c9fd, 0x2135432d909c6bad1eaf, 0x15d050847c160, 0x16800a29c2d1eb0, 0x235d05087c13f, 0x2786b8d4b4fdceb1, 0x12eb665ef4c9b6dceb2,
0xaef87087ceb2, 0x9fcb55d559165c6a4eadfdceb3, 0x195d063087c2c3, 0x15d0630874c771, 0x4ec950aac852a6a37cb9daeedaa7d5, 0x324aa56429b6eedacaeedaa9ff, 0x362aa85564fcb2e374feaeedaa7d5, 0x15d063087c18c,
0x195d05087c1e0, 0xda42aa194ac842fb6e52ac2c3, 0x15d05087c160, 0x2165412ca85925cbbb1e0, 0xea9aa71d420072c3, 0x8d616b7453d7666400627, 0x46ab2a1aceb8436df1627, 0x8d5654359d7086da0644,
0x236daaaa8192aaae877d5, 0x8d565479d7086cb1627, 0x465aa8aa109f74879ff, 0x108ba11743c502776, 0x8338c32ab2be155995704ceae277b, 0x8d565479d7086c6644, 0x46ab3ed9d7086c6cd3, 0x178654945db5,
0x2a25555554728b7aaa12bea4, 0x8c755555550d4a35f596febea9, 0x231e55655daa5f55fd6febea9, 0x8c755555550d4a35f594beebea4, 0x2d1aacabb5674ffa5ebea4, 0x12e5d4e572ea9, 0x2786b8b2e7bceeaf, 0x46ab2a3ceb87f467d5,
0x8d567db3ae1037d5, 0x11aacfb4ae103cd3, 0x11bdd8e928c0bbea4, 0x9e350eeb181bbeb3, 0x11aefb4ae103eb4, 0x11aefb5610315f, 0x835280793741fa53015, 0x2e14a8aa6b332e3aaaeaecaa42a0baabbb015,
0x1000003ca9509a52d4534ed11ef, 0x42950954d432e3aaaeaecaa42a0baabbb015, 0x80a5454a8b50021ef, 0x42950954d52e3aaaeaecaa42a0baabbb015, 0x202c94390016d11ef, 0xaa7d56555d53b2b6b7e6aa5bbb015, 0x11aacada6cf5d56666cb11ef, 0xe97235184aa06d5f764aaa12b350,
0x4b9518c32aa12f6fcbe7a35c, 0x25c8ce195555924e55d4b2f6aaa129a350, 0x8003b8e1dd33eaa85f2bb2a1908235c, 0x4000a0c6a30cac9e656ce55d56ded4353a35c, 0x12e557ed542b2aab22adaba97c6ae2639, 0x21c990974b929fa1790, 0x20c670caaaa86aea72aeaa193557950bf9a35c, 0x11aacada6cf5d56666c6639,
0x8000d56ea5fa537a8, 0x8275a1007d34ed18a2, 0x805aa96b2b6b7e6aa5bbbeb5, 0x11acaa96b2b6b7e6aa5bbbeb5, 0x980f4a80216ebeb6, 0xebacaaab82bb6b6f2725bbbeb7, 0x11aacada775d56666cb11ef, 0x1f2e5450aaaaacaba5ddced5ff24b627,
0x1f2e490aaaaacaba5ddced5ff24b627, 0x321f05aacaaa813a72eb8, 0x11aacada775d56666c61ef, 0x261e675ef2555087639, 0x8313225c2482eb9, 0x235595b175d56666c61ef, 0x235595b175d7666c61ef, 0x46ab2b62eb8666c6644,
0x5c00000780ceaad5d7dd5665d64beba, 0x13c6ab2b694baaccb84cd3, 0x46ab2b605d5665f46eba, 0x46ab2b62ebaec8c61ef, 0x2600001ecb6e34827eba, 0x11bda9a55508c0bbebb, 0x11aeada5cd655e43365bbbeb5, 0xc87c16a6eb3e097953fbebc,
0x2353b5b4bbcabc866c0bbebc, 0x11aeada775e6666c6ebd, 0x235d5b175e6666c6ebd, 0x139dc827ebe, 0x13b5b4b84de665d47bebf, 0x8d756c5d70c8c61ef, 0x8409e35955005eebd, 0x3ea3c9e3599577bcab8764bbbec0,
0x9e355555b4bbcab8767bbec1, 0xb845810e9720467ec2, 0x11e5fb55595552e55c357d54ebec3, 0x405e7955005eec4, 0x11e5fb555955515e55c3bd54ebec3, 0x23cbe35955577bcab8764bbbc04, 0x2355555b4bbcab8767bbeb8, 0x46ab2b69dd70cc83ec1,
0x4f1aacadad5f5d32767eec3, 0x17faaaaaad86d4d5cd5f26ae7bb04e, 0xfaaacadad5e55d33a7bbec5, 0x11aacadad5e55d33a7bbec5, 0x108b2c82c502ec6, 0x8d5656c5d70cc83644, 0x1b5553755515e55c3bd54eb7d5, 0x3eaa76a1bbcab82767bbec0,
0x2353b5b4bbcab82767bbec0, 0x46bab69dd70cc83ec0, 0x94153b516f5c1357d54e9aec1, 0x1f553b5155e55d32767bbec2, 0x1d75d5b5deb82767bbec7, 0x8d756c5d70cc83644, 0x46bab694bcccba82cd3, 0x8d756c5d70c87644,
0x1700003d5f691523aeba, 0x7d5754379b7086c6ebd, 0x21ee556ca356c8d1ebf, 0x11aeada52e1083ebd, 0x24875cf95995b0ce9d77bbbbec0, 0x11aeada52e103cd3, 0x8d754551b9e6bbec0, 0x235d5176dc3977ebbec8,
0x235d5b02e103ec9, 0x1000192c8e591eca, 0x1121c6ba0dcd53e7219bbbbecb, 0x10001969c2591ecc, 0x8d77d3bae1182ecb, 0x203574b3a1ab212becd, 0x20f9085eb82552cebece, 0x10ba6aaae995f66d5e57f2a12becf,
0x11fa590cae9af6f5e527eaaa131becf, 0x46ba639dbd708e46ecf, 0x11aef8bae1182ecf, 0x200002af8e44943eed0, 0x235df02e103ecf, 0x235df0e10315f, 0x57574ef05bbed0, 0x8d757429a7bbed1,
0x46baa02103ed2, 0xae9f9c04eed3, 0x20294852725615ed4, 0x8d74fc61d72c0eed4, 0x200163cd5cb2a053d70c79aed5, 0x81a359507ae1043ed6, 0x2359507ae1043ed7, 0x4584b219579f0ddc73bd6ebed8]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x479e35539f1bdeb843a7bbea1, 0x412a8539fd4e7ed5, 0x4085290a4e482ed8, 0x81a35d07ae1043ea1, 0x235d07ae1043ed4, 0x235d07ae103ece, 0x12a6574fc5b38fc0bed9, 0x235d1ee103ed9,
0x46ba0a10390a, 0x1502766ce7eda, 0x940555903edb, 0xe8072baa7ceb84272f252bedc, 0x1d022d5555564bd7084e5c359f, 0x2143c2e103ed6, 0x201e57543dd7084fc359f, 0x203d7543dd7084fc359f,
0x27e93ba1146e1038dd, 0x2bab69dd7084fc3594, 0x10caa02f4014e59f, 0x13805d141e4084248, 0x2bab69dd708fc3594, 0x11610213e64005b1, 0x193872f55be, 0x13f42e83292e16ebea1,
0x5756d3bae1182cd3, 0x577d3bae1182cd3, 0xae8fbae1182ebd, 0x131d4a4a5765ddc0eecb, 0x5f66c3aa85c724ba19, 0x26d8f56ab2aaa1dd765ddc6ecb, 0x20eb2aaae05d5667743a19, 0x4f0bba1146e103edc,
0x119e0575674d2aec827edd, 0xda41e9481ede, 0x1595557175d767743a19, 0xd9230be42001edf, 0xd86e3784abeb2ccc87ee0, 0x6c30fabb2ae97531855743eee1, 0x521a9e155d551d75cfe7743ee2, 0x10615595551d75cfe7743ee2,
0x4d1ecebaaa385cde557ec3ee3, 0x40d57543dd70ca43e20, 0x41d7543dd70ca43e20, 0x57543dd70ca43ee2, 0x42e85955012a5ee3, 0x20eb2aaae1fbaacce81ecb, 0x41d65555c0baacce81ee4, 0x2785d595952f5d5664f655ee5,
0xa80abaaa134c6bb3aea6eee6, 0x4d37d529237095c6ee7, 0x100fcec94035555d529e0ebe6e6, 0x7e76665403555595529e0ebbb6e6, 0x2b14b32951ea19094e57e, 0x7c04fe4a1548a3aaaaccec9eeb1e16c, 0x2baa1eebaec877ac, 0x1343eaecaba6cf5cfe743e810,
0x41d7543dd70c87810, 0x100002ba2c8b9555e20, 0x57543dd70c87810, 0x2a0d4087cab7c7ae62, 0x20014d0faab2aaa49eba8fcaa3aee1, 0x400010e15955524f5d47fb2a29aee5, 0x41fba95cb6a6351cb1ee6, 0x21c2b2aaae19eba8fc3bbee5,
0x835354aba3aed8fc13eee6, 0x21a7595599531575d75fcd40eee6, 0x15595551d75d565ff43ee6, 0x15595551d75d75ff43e21, 0x1595557175d75ff43e21, 0x107595551d75d4619b50cebee6, 0x2b2aaae2ebaebf81ee8, 0xd94a92a8005ee9,
0x128eab096f4e7ae6f2fe77a12beea, 0xaaea8767ae1043eea, 0x10ac8a51523aeeb, 0x4030635a83e4b2f96beec, 0xaea8767ae103eea, 0x201856655cbabae6f2fe6ae5bbdc1, 0x3e0c2ab2aaa29aeb9f94dd43eed, 0x2b2aaae0aeb85ff43dc1,
0x2019b64a84aa385ccb32f0bbbe21, 0xaea87bae103dc1, 0x870a94a52cb4d46e64, 0xb8390a4290f202eec, 0x15959294f5c33aee3d4eec, 0x2b2a6efe53d7097462eec, 0x2331cd1eed, 0x2b2a6efe53d7095e2eec,
0x43b411abea416ebeee, 0x421957ddfc2e30823d4eef, 0xae8fbae103eec, 0x3aab32a35db8472f24bd30, 0x25a9a10329276ebd4c, 0x17080001d52beef, 0x10659555186edc3555b50cebef0, 0x2a6b85feaec87ef1,
0x10b815dcaa0ed42b2ff992bef2, 0xc80540816a4a47abbb11a, 0x36a6e14b85f4baaaca957745aabbb11a, 0x40d754fa9708e56143d, 0x4f0baa5385fde646e16ebef2, 0x8107abb273fb846e16ebef2, 0xb854273aaeaacbca2ef3, 0x270f6b5c280a802337,
0x13e4591acadeea975ae691bbb352, 0xaea877ee1182423, 0x2041eeea8a370ac643d, 0x8f555555571edd7675dc35db, 0x20f565555455f75d9dbb54eb605, 0x9fba4ee8e51fa11a04, 0x4c1ecaaaaa876af63facaacebecb, 0x5cf0bab3a3bfbaacc827edd,
0x159555256dd7674e44ee7, 0x2a06b2aaaed2baece811eb4, 0x4f0bab3a3bfbaacc842d1ef4, 0x150a6d3ecaaaaa876af63adacccebef5, 0x105595552555dd56676c4ef3, 0x105595552555dd7676c4445, 0x54599368d56741bd664d92baf2, 0x54ff3260d66541ad5664e792baf2,
0x93225540529ca2ef3, 0x2baa1dfbaec87140, 0x2aaaaaaa4adb9fca43445, 0x100385fbaaaaa0d5cffc36a12b281, 0x57543bf70c87281, 0xaea877ee103281, 0x2b2aaae0bdbaeca43423, 0xb96e1595551dedd4b6b36a543d,
0x202b2aaae0bdbaecd8243d, 0x202b2aaae0bdbaec87445, 0x2b2aaae0bdbaec87445, 0x32379bab555324b5db, 0x565555c17b70c87605, 0xf8300f4a86a6e6, 0x1f71aab2aaa3bc9dea84ec300e, 0xb56551aba10a817ac,
0x11aab2aaa3bdbaebac37ac, 0x2ab2aaa3bdbaebac31e4, 0x565555c17b75d0431e4, 0x40546acaa8b4a86a3a423, 0x556555470baeba447ac, 0x565555c17b75d03445, 0x9ae02b32a3bdcf94c677ac, 0xacaaab82f6e10431e4,
0x15d50d2e103445, 0x15d1d2e1035f4, 0xae8ef0c87605, 0x5723e8f9037ac, 0x15d1de1037ac, 0x2b2aaae19ebaeca431ef, 0x565555c33d70ca43594, 0x2b2aaae2ebaeca431ef,
0x565555c5d70ca431ef, 0x56565c5d70ca431ef, 0xacacb8a30ca43594, 0x2b2aab27b9aba5594, 0x2b2b249ebaeca43644, 0x5656493d70ca43644, 0x10000243a4321beaec827810, 0x56564bd70ca431ef,
0x7549bf512a29a644, 0x10a5d73ef333676eb8dd, 0x214bae7de6646bbba19, 0xacac9630c87ac2, 0xa54533ec827af2, 0x52ad93d3c81ed02, 0x8701eb866ce7d0b, 0x54a33ec827d0d,
0x98c59903d30, 0x439a59166747ad61, 0x5764bd70ca43dc1, 0x5332a0bfa866cea2bded, 0x5ad931d743edfb, 0xaec9630ca43ded, 0x5764bd70cd828dd, 0xaec9630cd82e21,
0x576493d70c87a19, 0x5764bd70c87a19, 0xaec9630c87e42, 0x1d7bef5c336352cebeb4, 0x5e1f555d941c552ecf, 0x2b2b690eb866e46e2e, 0x8c2faaa167dd376b271beb4, 0x56541eb866fc3e2e,
0xaca83d70cd82ebd, 0x108939d70947aecf, 0xae83d70ce81a19, 0x92e030c9295ed7, 0xae83d70ca43dc1, 0x56e03d4d82e2e, 0xae83d70c875fa, 0x15d0630cd82a19,
0x15d0630c87dc1, 0x92996aac947aed4, 0x2ba596cc94aa3aedc, 0x95654ddd9928163b, 0xa8de7682bb86e, 0x67de533a982bbedd, 0x956776541a74ee0, 0x159507ae10363b,
0xb85e7682bbedd, 0x81e44c865906ee0, 0xae83d79903ee0, 0x15d07ae10361a, 0xd9ce52645507ee2, 0xae8be399182ee4, 0x32e002a503ee6, 0x801d54314e16ebee7,
0xd87328eaa0aa504e0eea, 0x411d765543b90827f1771, 0x4195764b1cc8fc3367, 0x10a90cb52103771, 0x472aec96399182a4a, 0x405640aac922d41ebb5e, 0x12aec96399182367, 0xaec96399182367,
0x15d06399182a4a, 0x8f2aaab740da54af9552bc05, 0x20eaee72f571ba544bbaf7, 0xa8019554801c05, 0x4055599554db872bfa2bc05, 0x22aec96308fc3ee0, 0x321507555575566eee7, 0x15d92c61182367]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x8504afdc5a82c96, 0x12aef8a308fc315f, 0x255d06308fc315f, 0x15d06308fc315f, 0x2ae35565de676d29551acaaceba24, 0x23cb25087474a839555a4b, 0x2ba0c6118215f, 0xe986a0e5c3bb367,
0x2d6a767dc3eaf6, 0x2ba0c6103310, 0x1066c0cbbc45, 0xb85546fd57799182dc1, 0x1136aaaaa1b5dec7ab743d, 0x80aaaaac877084c778dd, 0x11678f555453293b6a91c02, 0x15db0ae1098243d,
0xacaaa8e170c95431e4, 0xaaaaa9a370fa821ef, 0x15db0ae11821ef, 0x15db1611828dd, 0x15951ee10982c02, 0x25584b26bb864b7bd6c, 0x1595516e1182e21, 0x15951ee118288b,
0x842b2ddb7084c4bbe80, 0x15d516e1182d6c, 0x10fc7d5005ee0, 0x1b55e85d26f5667f59aee7, 0x8d55665553b7ab33fbce9aeea, 0x211bc296a547e9c2d1eec, 0x10000035b94219554995dd4e6e150cebef2, 0x170aaccaaa4dd6ddd66750ce9aef4,
0x15d1ee1098243d, 0x2047d5005c02, 0x15d1ee118243d, 0x84aa95520a8216ebed9, 0x8355d552aa5b33eae12cebef6, 0xb4fd0ba05ef7, 0x17a8a955005ef8, 0x7c95500f2a5cebef9,
0x2ba0a1182efa, 0x2ba0a103efb, 0x1f9555554dceb866ebbefc, 0xa4b62ebbefd, 0x207e81328ca66ebbefe, 0x9d656c5d7084c7bec9, 0x561907ef5642abd507ad1eff, 0x170014abdaa0f00,
0x9d6554bd7084c1ebf01, 0x9d6554bd7084c7bf01, 0x9d654fd7084c7bec9, 0x5654fd7084c7bec9, 0x9a17f5642532fa9c11bbbf01, 0x41e79551403ef02, 0x7e555542532fa9c11bbbf01, 0x42eb2a3cebcac14bbf03,
0x5654fd708c7bec9, 0x755c9d708c7bf04, 0x4cf3bb2694bd4f05, 0x9b96b7aaab32a29ada8157d4f06, 0x85d64c5dd384c1ebf06, 0x12e83c87f07, 0x85d64c5dd384c7bf06, 0x2000003b8c237bd0b8cea5f08,
0x5c486359bcaa8b54f09, 0x19555296e549bd54ebf0a, 0x9d6429bd708c7b1f5, 0x13ac981d708c7b1f5, 0xac981d708c7b618, 0x20e4203ccef06, 0x76c9d708c7bf08, 0xfaf81392a1cf0a,
0x23f9d555564a5d05c4c700, 0x2249fb595555592cbb9dd9d23c700, 0x1f2c9fb77d5773bbb9ab82952adcf0b, 0x1f2c9fb77595d1acacab83bba11410, 0x1f2c9fbdd577319bbb9ab8296dc700, 0x12ac0057c4cf0b, 0x87bdd576eebaec83c410, 0x11aba8170852a1c700,
0x1db716083f0c, 0xeab93ae1182410, 0x5dd55429bd1cc30be700, 0x126f412fcba46a6ef0d, 0xed93ae1182410, 0x12424fd9575541aab571f0e, 0x15843f8575553eb6b33e0cbbef0f, 0x81e15d554bcab846a0cbbbbf0f,
0xf9605fc2aab21cabd9c53ef10, 0x7554bd708c7bf10, 0xb843bd7554a05bbef11, 0x754fd708c1ebf12, 0xf9605fe657554a06f32ef13, 0x754fd708c7bec9, 0x2016545877f2a2bf04, 0x741087f9959555939f64bd4365,
0x2b087f9953b5593edec8771365, 0xe83d708c1eb365, 0x13e83d708c7b1f5, 0xe83d708c7b29f, 0x64fbd95590f55cd5954dc365, 0x11c66eb7485beaaaec833d9, 0x19507ae11823d9, 0x1d07ae1182618,
0x81d6de334eb211cc0, 0xcad9230cd82ec9, 0x1950630cd827d0, 0x964a2c009908140e2c9, 0x320115643c50256f, 0x87b5a00ed4aa1c4, 0x9a551aa2a81c5021c4, 0x1d0630cd821cc,
0x195f14611821cf, 0x195b9046118256f, 0x195b2461182272, 0x4d6abaa9197744ac410, 0x32a0c61182243, 0x7456ae9c4bb246, 0x4682cab4a0abad1272, 0x1956caaa9c93aeab3a1156f,
0x1df146118256f, 0x1000156a86d1570, 0x1d06308e46582, 0x54dedcab6aaea7dbd6dc63f, 0x2a6172ada82b2aebad16e8, 0xbbb9f9836abb7aeba7716e8, 0x3a3046118263f, 0xe9ae39551826e8,
0x1d0639551826e8, 0x80d530beaaadb774fa1777, 0x1d063991826e8, 0x4354aaa5b48edd1777, 0x4b9301ce957d23eaeedaaa4a, 0x3a0c61182582, 0x11577455d0363f, 0x2143bd56455246a6e6e8,
0x103aa8b24ea5a4a, 0x850e70a166eae7, 0x524a755666ce7e2d, 0x202f5555b2650b6a91e9b, 0xacf8708c60ebe9b, 0x77c384725ebe9b, 0x2143564ba909214ebeb0, 0x4c1d5665aa487ec9,
0x850e7955996aab667c4b17, 0xef8708c1ebe9b, 0x11f817092a1cece, 0x1df0e1182e9b, 0xbe845b38c7bee4, 0x17786a683f08, 0xcaabdae11831411, 0x1950dae11831411,
0x1951ee118313d9, 0xea866de74e5d5664d95411, 0x1d1ee118313d9, 0x139c02a4a803411, 0x3a0a1183188b, 0x3a0a1182d8f, 0x1000000b656aab43eeff, 0xef8bae1051f0d,
0xef8bae103f0d, 0x1df146103cb0, 0x1973491f10, 0x8508cfe4a4ebf11, 0x8c230be86740bbbf11, 0x118461d70940bbbf11, 0x3362daae9521f12, 0x3baa3b59d99032f13,
0x2003a125de6645fbf14, 0xe83d70c84bd37, 0x66de15505f14, 0x1d07ae100bf11, 0x1d07ae103618, 0x3a0c6100bd09, 0x3a0c6103f15, 0x47adc7b70940bbbf16,
0xadc7b70940bbbf16, 0x1df02e100bf16, 0x10a3b3c9540bf17, 0x3a16eeae82ebd01, 0xe8f7082eb3d9, 0x1d1ee100bd01, 0x1d1ee1036e1, 0x3a0a103d2c,
0x2bbe5577d38e43bb55, 0x2bbe977d38e43bdae, 0x1595f2babe9fd47bcc9, 0x11aa15baeaeaaa83d4ece, 0x80354e85c2482f13, 0x2246ea8aaeed182582, 0x2aeeb2d535d38e43bb92, 0x2bb2e5b7d38e43bcc5,
0x2aeea1f757d38e43b911, 0x2bbe5b7d38e43b911, 0x2bbef7d38e43bace, 0x25bc7d597aacea8fd46a529ab92, 0x2bbe9dd38e43bb92, 0x1595555b9ce9fd47bcc5, 0x5657ca1d38e43b1cf, 0x103d64ad329276ebcc5,
0x40f504b6114692bcc6, 0x157757b9ce9fd4692bb71, 0x577ca1d38e43b1cf, 0x577c5d38e43b1cf, 0x5c32a0965427ea8b60cbbb501, 0x10530d2a1b40054e7b0, 0x15152a2a400c561eb, 0x2bbe5577d38c7b501,
0x2bbe977d38c7b76e, 0x2b2be575776c94e27bb, 0x12c25754575d53c258ec, 0x2a0005d6ebb55, 0x2bab27757d38ec2b582, 0x2bbe5b7d38c7b501, 0x2bbef7d38c7b501, 0x148098ea150342e2582,
0x10e400052ceb7bb, 0x8268d4e169b8c6a7550cc84ab51eebb2bc, 0x41e4635db552acea8b61ebb2bc, 0x870fb56554fd5141bbb7b0, 0x116bbe9dd38c7b2bc, 0x22fc7555951e7545bd54eb7b0, 0x2bbe9dd38c7b76e, 0x103f409c9bd6eb7b0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x32aaaa29c9bd54eb8ec, 0x84950a10c87e911, 0x556554539d38ec2b42f, 0x577c5d38c7b1cf, 0x77c5d38c7b42f, 0x15595555dbe9e5ddc6259, 0x9fba159903198f42cbe501, 0x2bab69dd3c8c3b259,
0x8a7d287ace, 0x2ab2aaa2bbb9cb27d4b71, 0x2bbe9dd3c84b501, 0x80fd69d40eb73, 0x4180698ec3cbbbba2, 0x2bab69dd3ac70bc7b, 0x224359d59d729d4ee55ca2bbbbcbd, 0x116bab69dd3ac3b2bc,
0x6c02e8652f63ecbd, 0x2bab69dd3ac3b259, 0x2bbe9dd3ac3b295, 0x2b2aaa5e9dfcdc2b63b, 0x5756d3ba700b259, 0x577d3ba700b295, 0x377bb3af4bb63b, 0x8034842153b957f354dfbb76e,
0x57545bd394950b76e, 0x57545bd39492b61a, 0x3af0eca929376e, 0xaef8ba700b1cf, 0xef8ba700b42f, 0x1000028000e76e, 0xb92a5254a003b71, 0x891925506aaf3a35ccbbbb92,
0x2a02f41c8bd991c7b, 0x2e68d550a92a50e44cbd, 0xb9ae584a5eadec87cc6, 0x5cd70af5542a6badec87cc9, 0x190e9f5eb565becd3, 0x2e6b847550ad95e54d6f675c0ecc9, 0x2e0c3aa856caf2a6b7b3aea6ecc6, 0x8e0750366ecc9,
0x2254a2ca9f8366ed8b, 0x40d0aa87b24321d91, 0x2e04aa856caf2a6b7b3aea6edae, 0x155d50fdd6f64dd0bdb7, 0x20c07ea8ec3ce9adb9, 0x5cd1aaa1535d6e6c3ce9ade2, 0x103d542a6baab8cf0bbb91f, 0x5cd38eaa15254a01df7,
0x1735c23aa85459bbd281e74, 0x17ac6550a43d8ee76532ebd, 0x1017a0e52b9dd3ece, 0x2e958ebaaa15166ef4aee76532ed7, 0x174808557556e75e5d6e556bd32ed7, 0x2abaa1fbade85d0bdb7, 0x15d50fdd6f65a16bed7, 0x15d50fdd6f64db1bed7,
0x2bab692ade856b91f, 0xaaeaf97dd6f646a57bdae, 0xaaeaf97dd6f64e57b1fb, 0x2bab692adec890bdae, 0x20c6aaeaa9aeb7ae6dcebdb7, 0x40f55d55b0dd6f5ca91eb307, 0x2abab692ade80aeb307, 0x84b5d5bdd2adeac70b165,
0x5e57194a9354d6e53ad29a625, 0x8b5d5bdd2adeac70b165, 0x402ca8652f4e77c, 0x2bab7ba55bd010b165, 0x8ca5dd2807307, 0x5756d255bd010b821, 0x8c555d50fdd6f64e57b823, 0x54a35a9f952f1bdae,
0xaaea9f7dd6f64bd1b823, 0x155955535d6f5ca91ebdb7, 0x2bab7ba55bd00b165, 0xaeaa6fdd6f64bd1b1fb, 0x5756d255bd00b1fb, 0x577d255bd00b821, 0x2d519f2aa1f5aaab646a6e823, 0x202aacaaadae5d72faa76b823,
0x10155655545975aa890b91f, 0x4f16b2aaafa3975aa8dc0bdb7, 0x8b595557d0567e46b6bdbb, 0x813ba6bbd4a93ee74, 0x1d00ba043eed7, 0x860eb2aaafa3975aa8dc0bee8, 0x1595557d0567e4d6bdbb, 0x278b595557d1cbad54b7be9e,
0x2b2aaafa0acfc84b91f, 0x10075bd05554b2b5992b6c4, 0x80ab7a2aa8b9552bdbb, 0x2180ab7a0aaa9435992b6c4, 0x1595557d5baaa94f3bb6c4, 0x1280e4a85e2e9e, 0xd94a69544aab5542f4eee8, 0x4ab1c2ab2aa4cb9d54e91ebf0d,
0x4790eab2aaa31fefadc0bf18, 0x116bab7ba553adc0b2b0, 0x116bab7ba553ac3b2b0, 0x15d5bdd2a9daa2eb2bc, 0x15d5bdd2a9da4eb2bc, 0x2bab7ba553b42b2bc, 0x1500792b2ceb34c, 0x5756f74aa700b2b0,
0xa92977a81bb2bc, 0xaeada4aa700b1fb, 0xaefa4aa700b34f, 0x21d5665463955d02a7364, 0xa9461b5152a6b5db, 0x10eab2aaa35c9dec8c3b6c4, 0x10aab2aaa284ef4d25eb821, 0x2ab2aaa35c9dec8c3b821,
0x7cd5d5bdd71de9ac31b143, 0x8b5d5bdd4dec84b143, 0x10a1d175775bad1146, 0x15d5bdd4dec84b143, 0x2bab7ba93c84b146, 0x20c054a6c98d5c3631bbb165, 0x155d53efc9deb85b00e, 0x102565554db0b70e1eb,
0x2bab7ba93856b364, 0x5756f752700b00e, 0x45acaaa95326700b146, 0xaeada52700b146, 0xaefa52700b165, 0x372eb2f2a32d23a1fb, 0xbf42bb255d950e8546b295, 0xaef9aa700b295,
0x15595551facc9dec84b1e2, 0x103d54d7d6ebae7f5975f1bbb2b0, 0xaabbaa82b2ae79b975f1eb2b0, 0x400001e174128134f, 0x8555775505655ef6469d1b2b0, 0x10b2a11654201364, 0x14a43e782995683d4501, 0x42aaeacc95655ef5aa3d4501,
0x155d551facc9dec84b2b0, 0x15595551fec9dec84b1e2, 0x8d509aa12ca258c, 0x155d551fec9dec84b1e2, 0x57555f45bd00b1e2, 0x47904ba083d41fb, 0x4f3432a969c9f6cbbb2b0, 0x431aaeacc9566ef47ed31b501,
0x100000355754c35993bd00b501, 0x2ab2aa129dc9de8fc0b58e, 0x1559550bf9dc9de8c7b58e, 0x1f95d59929dd9c7ed31b2b0, 0x5756f45bd00b1e2, 0xaeade8a700b00e, 0xf980007fe1e2, 0x15d552bbeaa9dec872b0,
0x3b20ec9deb8755ca, 0x2baaa577d93bd032b0, 0x1d533a4100b5ca, 0x15d5b02700b00e, 0x15df02700b165, 0x5546eb97123a2b0, 0x1d9702700b5cb, 0x1df027040b6c4,
0x1df02700b77c, 0xea8693c84b821, 0x56555645b06ba591f, 0x2ab36f0ca523aa8b, 0x10152caaacaa74e5e525eeb17, 0x1b02a816e7dcfba1b3a, 0x1d50d2700bb17, 0x47904a0fd4ba2,
0x5754fd3c84b1cf, 0x754fd3c84b345, 0xea9fa700b5fa, 0x200007aa8239728a3a61a, 0xacaaac8b600e91f, 0x105a8b51565ba3, 0x40000587cb54aa543ba3f9b591bc64, 0x80000b0f96a954a877467b591bc64,
0x844aecaaa56557764f5b6df, 0x575543dec84b6df, 0xaeaa873c84bc64, 0xaea9233c84b501, 0xaea8b3c84b1cf, 0x17d516700b501, 0x1d516700b501, 0x2f9053208b5458e,
0x7d3b32b26eb2f5394b715ca, 0x1d1d2700b5ca, 0x24a850aeaae81ece0, 0xe83d3c84b345, 0x1d07a700b42f, 0x25aac846ea4cd825fa, 0xa8aaaab3290a9dbc1bbbc6c, 0x55664519e6c7b336,
0x22f830ec6c, 0x200001a12d77419e6f41b1cf, 0x2bb3669e6c7b1cf, 0x576439e6c7b1cf, 0xaec873c84b336, 0x17d1e700bcef, 0x23d93f5fb955483d4cf4, 0x2a4830ecfd,
0x937237c9daa9eed5fc0d9ee8e2, 0xe8f3c84b8e2, 0x1d1e700b8ee, 0x155d9b5e9adec9c48f3, 0x57641adeca43cc6, 0x3b2ea39adec878f3, 0x6565d47353c87295, 0x5dfd4773c878f3,
0x133c81accef, 0x77d4d3c87295, 0x565643dec94918f3, 0x565674b3c87336, 0x4aabaeeb5519a3a8f3, 0xecb813c87cc6, 0xef813c87cf4, 0x766cd3c87d42,
0xba84dda0c81acd51, 0x158d63a474cd5c, 0x1b97ff76ab4b66ed64, 0xe8cd3c87295, 0x65656d3c87336, 0xcac873c8741a, 0x5d423f5685523a58e, 0xe8f3c8758e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x11c2b2aaaa2e9c8cafea1c716, 0x1d5555906a70138f3, 0x10cacd92a70138f3, 0x11cacd92a703cc6, 0xcacd92a7038f3, 0xcacd9a7031eb, 0x17b92aaeeccb5575434ccc6, 0xecd9a703cc6,
0x195183a703d42, 0xbc04aee3b3b379791a41acd51, 0xebc02bb2557c961d972d79, 0xdea850c819972ad8, 0x9e422ac803d95, 0x13a45599d6a845aad9b, 0xca8edea703d79, 0x155d37d2a6ed43ed9b,
0x195192a7038f3, 0x19519a7035fd, 0x94a570faa41ac8f3, 0x126e4a56b54a7ced51, 0xb839294171a98c1373ad79, 0x1d19a703295, 0x19507a7038f3, 0x159590e703cc6,
0x19590e7031eb, 0x85542938d2bab2141a, 0x834a84b2494aa30c41a, 0x1951e70341a, 0x1d1e7035fd, 0x800380b702d8e546afdbd6dacaacebd42, 0x20100070034308d554e07cd2b54b34d, 0x1354aaaa39f336b54b34d,
0x46a859502726e9ab, 0x11d4aaaa39f32ef6bd29, 0x2aaa3b9332ef6bd29, 0xae85543c8e6642a5d42, 0x7dd490df3aa001d79, 0x3eea17e19d502683db7, 0x555477266456bdbb, 0x65477266456bdcc,
0x251cac9b2b20ca2e21, 0x655565ee1bcc862e21, 0xdca8166437be23, 0xca8ee4cc80be21, 0x2e0dab5509aa1e44e49, 0x3a1a0cc87e4a, 0x32a6932f6d6b823, 0x65477264d6b823,
0xca8ee4c84bdcc, 0x101aab4b66eebf, 0x106f71cca962b9de1edf, 0xc8e6840da102ee4, 0xb9a6e098d5556543750cb37a1cbd, 0xb98e698d2003ee4, 0x2000f1b93a18f740a64a0aacbbbe4f, 0x117435aaa9619b8554bd62,
0x82aaa39f32ef6be4f, 0x2aaa39f32ef6b34d, 0x7e400b0bc193acbd, 0x555473e6456b34d, 0x6ed7e4126ed29, 0x65473e4d6b823, 0x7e471cabb82c00d62, 0xcca8e7cc80b29c,
0xcca8e7c84b29c, 0xca8e7c84b29c, 0x1283c1d354d7ef66bb30a, 0x19502b85b30a, 0x17518026e823, 0x20005c019555950fd65bf26ac88f, 0x5c3a1565b2b66ed62, 0x19502c8729c,
0x4f2a0503cd3, 0x832a05380d62, 0x32a053809ab, 0x32a0503716, 0x1d061c84bdb7, 0x1503af204dbb, 0x8e7502166edc2, 0x19d500c84bdcc,
0x491ae9254bc4e21, 0xce896c84be23, 0x19d02c84be49, 0x171c162be49, 0xe8b5c84be4f, 0x159500c84bedf, 0x2350a0ea6eee4, 0x21bdbaeaaae87564f65ec4bbee8,
0x1d500c84bc21, 0x11aac9254bc4e21, 0x9d56654955dd0628be, 0x1d02c84b5fa, 0x1d02c878be, 0x3a0c300b918, 0x3a0500bc21, 0x3a05031d4,
0x1734aa528075fd, 0x2352aae874ee6542e94e640, 0xa84abba7732abba34bb640, 0x95a76a5907e21, 0x4990932100aa53e23, 0x11c86eef5665e646e5bbedf, 0x2a7eca9e5237b640, 0x41eca9e5237b640,
0x64bdd3c84b640, 0x23550420f24eee8, 0x15a9abdcadbeab876a53bbf0d, 0x27553bb384d5d37e53bbf0d, 0x7742087556664ce7f18, 0x155d2dcd5c337e53bbe5e, 0x7e540fcbaa8464cef19, 0x155d2e55c337e53bbf1a,
0x13ee5450801f1b, 0x150ffa94a11ab876a34ef1c, 0xfaaaabbdb86dced5fe34bbf1d, 0x27553b1fdb9ab87e34bbf1e, 0x4eaa760db9ab87e34bbf1e, 0x155d2dcd5c337e5bbe5e, 0x81095aab2500543f1f, 0x10f4012ac83f20,
0x2f6aaaaba0daaaba6ed541f21, 0x2485740fcbaa87daa0f22, 0x2755d2e55c337e5bbf23, 0x155d2e55c337e5bbf1a, 0x6d55556c67e124ebf24, 0x3eaaab630dcab87e5bbf25, 0x2d6eab4b255507f26, 0xfcaadfadb9b9beaa866c0bbf27,
0x10d8ec2c362f28, 0x2755390edcd5e437e5bbf29, 0x2aa1dcd5c337e5bbe5e, 0x4eaa1e55c337e5bbf23, 0x2aa1e55c337e5bbe5e, 0x2aba0dd9baec81e618, 0x2aa1f5c337e5bb29f, 0x2fb4cd8e66747a618,
0x265da47ba5bbe5e, 0x132ef5c33ba5bbe5e, 0x643eb86525bb29f, 0x6741b7b1c81ed37, 0x26f595025d287f1a, 0xc87d51c81bbd37, 0x9d54ec13bce6bbf25, 0x52f60deb866c1bbbf2a,
0x5574bd3c81bbf2b, 0xaa87d3c81bbf2b, 0xc87d3c81bbd37, 0x8024e3f7fabf2b, 0x40f3af5ab5a0, 0x8539e526abf2b, 0x54c05d37a0fabf2c, 0x54cb3b864e7abf2d,
0x2090a11c82abf2e, 0x821ba5d741bf2f, 0xc87d3c84b345, 0x45d0ceacaaaeaae9e55ab56def30, 0x554bdd3825bbf30, 0x64bdd3825bb5ca, 0xab4d6ab2a494a4b640, 0xc87d3825bb5ca,
0xc87d385bb640, 0xb54c9777694c3abf30, 0x1550fae1040bf30, 0x149b836e909520abf31, 0x190fae1040bf30, 0x203e874af0ddf32, 0x21daa762eaeca95c1abceb, 0x64773babbaffa6ab6c5,
0x4aa1dd2b4201f33, 0x190fa7040bc37, 0x190fae100bceb, 0x173b7b852ff67abf11, 0x774ad5d014df32, 0x4382762bbd8cb67abb45, 0x190fa700b345, 0x33a5baacec827442f,
0x674697d08c4bb42f, 0x674b7d08c4bb8b2, 0x2b3a31865564ed594b45, 0x40345d5fd4ebc37, 0x10d9d18dd5d55747eec7a, 0x33a348c337e5bb29f, 0x6746371847e5bb7d0, 0x674691847e5bb42f,
0x674571847e5bb7d0, 0x7c5950a42955753effebc7a, 0x674b1847e5bbca5, 0xcd8e1482f1bf34, 0x415556fd54273607f35, 0x6556c613902b6a2bbbf36, 0x2000324c8c0bf37, 0x555e91847e5bb19c,
0xaa871847e5bbf38, 0xc871847e5bbf38, 0x12ace95565ab2b52eeeca4, 0x1013ef691aa654612cebf39, 0x114075907f3a, 0x2143e5aa8ab1525d4f3b, 0x10a112aaa76553be8ea0eef3c, 0x100f21e547bf3d,
0x4286aaea76dd55756a0eef3e, 0x10a14aaaba553ba95d25d4f3f, 0xce96308c4bb8b2, 0x190e308c4bbca5, 0x10a86352cc9432bbf3b, 0x6574abafea6f25776aabbbf3e, 0x2000000fa77ee52aac95c0ef3f, 0x65574579b0822bbbf3f,
0x5574579b0822bbbf3f, 0x25354268c0ef40, 0x80001c2378643a6843ef41, 0x2000025e190ea85664ae90cef42, 0x104c82791727f43, 0xc86757542b333ae90cef42, 0x5574579b0825bb93a, 0x400000b368c2903f3f,
0x67457b90825bbf42, 0xce8ae30825bb5ca, 0x20280000b0415077d0, 0x2761cfa87dc3e93a, 0x3631bfa84b66ef42, 0x49550f2f66ef44, 0xce963085bb5ca, 0x190e3085bb5ca]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x17580c918b2, 0x4aa14bbb360eeeecc, 0x5e350a55087ef42, 0x2aa54c95655566c14ef45, 0x674bf318c4ef46, 0x41f82d5041aba2bf47, 0x1590e18c4bbf48, 0x13fca812eaae830ef49,
0x190e18c4bbf46, 0x800000b03611943bb63b, 0x190e185bb640, 0x43e4da9187e54abf48, 0xce8d2308fc0b42f, 0xcbd2308fc0b42f, 0x85abbf03abcc8, 0x42d5dc9e7abd9c,
0xcbd2308c7bda7, 0x43e4de17e54abda8, 0xc82247e6abf30, 0x81cde7187a74abf48, 0x190e308c7b243, 0x4125dcd87dc14df48, 0x26d4dcae9414abf4a, 0x1039b52309414abf4a,
0x540dcd84af5abd84, 0x41f54cb50c85fc4df4b, 0x197a46100bd84, 0x299042909414abf4a, 0x190e30856bba6, 0x1902f36100bd16, 0x2000034386fbb4aaa95e2f48, 0x190f36100bf4c,
0x3205c6100bceb, 0x321c6100bd09, 0xbdd8d90dd16, 0x8e9f3186abd1d, 0x4de177b19414abd84, 0x190e1856bd84, 0x192ddc300b6c5, 0x10035064af5abc03,
0x1d006c847d7f11, 0x3205c300b6c5, 0x104e1bed7d56654af53abf11, 0x10e09bed7d56654af5abf11, 0x321c300b345, 0x130562bd1d, 0x23f65455d9509f400f11, 0x65e34866c33bbf2e,
0xcbc6908c33bbf4c, 0x33a32e6664c4bbf4d, 0x153856aeeab3372a6e1ef, 0x32f2e666c33bb1ef, 0x10001033ea53bbdc1, 0x2341655e433033e932bbe2d, 0x172e4277d601d6ebf4e, 0x65e5cc8c33bbf4e,
0xce8cb08c33bbf25, 0x1059579ff732eb4351bbf4f, 0xcbcb08c33bbf50, 0x190908c33bbf51, 0x1173a31eaeac83d4f52, 0x33a31a6666c4bbf53, 0x42723c83367b1ebf54, 0x406f400573ebef55,
0x65e34866c4bbdae, 0x6553a15954a5e402f2e, 0x65e34cc8c4bbb45, 0x100000f41d90aaaaecc8543a69f3bbebbc61, 0xcbc6908c4bbb45, 0x4601655556562eec61, 0x1528ceb2aaab337294ef56, 0x19d1973337e5bb29f,
0xaca37055565e54ef57, 0x33a32e666c4bb1ef, 0x67465866c4bb1ef, 0x125652a6759555599b94eee29f, 0x2502a766e40ef25, 0x65e5866c4bb1ef, 0x179d19d66555541eee1fb, 0xcbcb08c4bb1fb,
0x26f49766c4bb29f, 0xc814847e5bbd7f, 0xb929d4aac83d4f34, 0x1902908e40bbca4, 0x4a52aaca5565e5594f34, 0x207469b95509556665566521bb31bf38, 0x1902908c4bbb45, 0x190908c4bbc7a,
0x11d610943bbca4, 0xc8e4946bca5, 0x19573e54081d12, 0x10000020806f34, 0x333a57b9084ba5ef38, 0x9d2a1bb5d957395e2cf3, 0x190290825bbcf3, 0x19090825bbd7f,
0x1492a524e6ef38, 0x190290c81bbf3c, 0x10a5e9500f4d, 0x66410c842f2f66ef50, 0x19029085bbf50, 0x2b3162bf57, 0x1909085bb5ca, 0x1902338c4bb29f,
0x643fd68c4bb886, 0x2f7a8d5252f4d37, 0xf8f2a1654001d52, 0x65756d6aaaba13b9e8e462bbef52, 0xc87e48c4bbcb5, 0x190248c4bb29f, 0x251e814ec83d461f, 0xc93ba4acacacac54b45,
0xf94095d903ce1, 0xc861c7e5bbcb5, 0xaaaae832b2b2b337294eb45, 0x6557526f2b2b2b32eb294eb45, 0x1f9142d4eacacac54d37, 0xc8247e5bbb45, 0x8fa0777664e5d4cb5, 0x19048c4bbd37,
0x101067743d75, 0x475f8e74a7d81, 0x4eaa152565de42b61def25, 0x4a039592856ca0af46, 0xa84a1953df9d7fdbbd12, 0x2fbfb5f38a12bf25, 0x80000b1bc2a5d94c943ef52, 0x1904c81bbd12,
0x1b6ad4081f52, 0x52aa2ecab4bbae2f58, 0x15504825bbf59, 0x56e6f5d96a94a49af5a, 0x1904825bbf59, 0x190485bb640, 0xc8266c7b243, 0x3a504612f2c,
0xacce821dbaf5b, 0xcbc58fc0b958, 0x21b18bbae9b6ebf5c, 0x360e168bbae9bd4a9af5d, 0x2b64aa54e3872a153cebf5e, 0xcbc58c36b931, 0xcbc58c7b931, 0x19048c7bb6f,
0x10106744dda7, 0x20faa65bcbde5c4df4b, 0x1978b040bf4b, 0x1904670856bba6, 0x19048256bba6, 0x1903ba1040bf31, 0x191ba1040bd09, 0xc87fad0840bf4a,
0x1903ad0840bf4a, 0x1903ad040bc03, 0x191ad040b7ae, 0x41d2aec8257efabf4a, 0x3209040bda2, 0x326d58ff67df58, 0xc81d6856bd84, 0x1903ad00bc03,
0x323afa964b61edcf9, 0x21005325fab4b7762f5d, 0x4ab3a552ab4b265d4872, 0x192c6d00b872, 0x191ad00bc25, 0x320900bcca, 0x5429d756a855cd6cb276a0aebce7, 0x4ceead52b8b7e5d0bcec,
0x150a46b635594376a5b1bcf9, 0x1253aeb2552b85ba4ebdec, 0x4299dd64aa570964c7bdec, 0x3a9000f9d6be6c, 0x15500ead5085f764ebea2, 0x5238dddb37e56bcec, 0x10a51a95db37e5d0bdec, 0x899571ebd801f48,
0x8000000fd074cac4ef58, 0x238dddb37e5d0bce7, 0xa853aeb2552b8b76a50ebdec, 0x238dddb37e56bce7, 0xeb6d43d903cec, 0x471bb9647e636bcf9, 0x20c0555553210db6e1bedec, 0xb4fc557b553f94bd84c33eb2d1f5d,
0x13b7eca3b56d95aaef2b6a61bef5e, 0x5e4a6521b5416af5f, 0x434a31bbb47e56bda5, 0x4a31bbb47e56bda5, 0x83eeaac9c12edec, 0x471bb9647e50ebcf9, 0x471bbb472e50ebf5d, 0x403b2a3b9319faa85aa50ebf5e,
0x2d30eeeaaa955086d57dd0e9af5f, 0x471bbb47e50ebcf9, 0x105c7a597df2ffbf5d, 0xeb8d6d5ea503f5e, 0x471bbb47e56bcf9, 0x3a9f51e666e43bda5, 0x8000000583a55666c4ef5d, 0x3a3a8f333725eb8dd,
0x2a3542ad51ed0d43f5f, 0x238ddf4337e2ebd5f, 0x86bbbb866ce7f60, 0x471bbe866fc0b42f, 0x471bbb66fc0b42f, 0x7471ecec82eb629, 0x471ecaaac831ebce7, 0x106eb6d43bbf5f7bebd5f,
0x21d9355755b210572357b31bf1c, 0x8e37768e5c0bf1c, 0x809d566cb9d284973ebef61, 0x5ef7fbaebdaac61d5757bebf62, 0x1684aaddac85ec201f63, 0x8e37768fc0bcf9, 0x87bd0654c2e90d2b6a61ebf1c, 0x82ab555421ebc0bf62,
0x97a3957db56c9acf67ab6a61eb921, 0x9c71e9666fc0bed5, 0x471e9666fc0bf64, 0x9c71eb66fc0bed5, 0xbce8ebefb3d5f36bebf1c, 0x471eb66fc0b921, 0x471cacaaac861ebce7, 0x11ab64c35285eed5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x2000219f596ebf1c, 0x541a80b95b59590ebf65, 0x41aeaaadfc85ec6195b59590e9af65, 0x1396799572e767754973ebef61, 0x3b2aeeaaa61790ae8c32b6a61ebf66, 0x8e3d68fc0bce7, 0x4d43485646cebd5f, 0x9c77856565ebf1c,
0x2e90c201f65, 0xdedb556190491f66, 0x9c77855566c1ebf1c, 0x20000003ddc0615582f66, 0x400000017740db85666ce7f67, 0x2d784fdb3724ceeaf, 0xbdab49422bf68, 0x108e6ceb2f69,
0x21552426b49422bf6a, 0x470cb9666c7beaf, 0x477b66fc0beaf, 0x800eb9726fab235b5d4ebf1c, 0x8e9768fc0bcf9, 0x8ef68fc0bcf9, 0x46a2841c0ef6b, 0x22f825b373e7f6c,
0x17707dd90d82f6d, 0x1552b55ddb3725ebf6e, 0x2aa56abbb66e43b42f, 0x21cbbda84a15770a86c4ef6e, 0x2a19d0abb8766e40ef6e, 0x44eb66fc0b42f, 0x1515ef4b2fb25ebf6e, 0x1132a9d0801f6f,
0x2f7352ef573856aaa2bebf70, 0x2f0191d7e02b22bebf71, 0x1780c8c6720d94beaaa2bebc48, 0xad824201f72, 0x542eb47e2ebc48, 0x83ecaaac9c2edec, 0xbdcd2aa6554062afbf70, 0x228c002c51bf73,
0xa85d68fc0b1db, 0x10184a16097451bc96, 0x42cc73ae5f7c0b345, 0x170150aaeae801f70, 0x8598e170df7c0b345, 0x1355ed433aad559d036c5, 0x5c085433aba1559d036c5, 0x89d68fc0b345,
0x170cbf9dcff55666d62bf74, 0xa80b66fc0bf75, 0x2074ea12bf76, 0x1502b904bf77, 0x10568fc0bd02, 0x27f213da866e43bf75, 0x2af51df866e43bf75, 0x400000017740adcb866c4bbf78,
0xaa8634866e5c0b8dd, 0x55e0cbaec9540bf79, 0x555ea34866fc0bf7a, 0x400000002b20856e5c33767bbf7b, 0xaa8634866fc0bf7b, 0xa8634866e5c0bf7c, 0x55ea34866fc0bf75, 0x54d1cbaec9540bf7a,
0xa8634866fc0bf7d, 0x855d7aa93b3275e5d643bf7e, 0x80795fa5031f7f, 0x42e8595480aa95f80, 0xa863266e5c0b913, 0x8529081794cac91f7c, 0x555ea48e6ed40b8ff, 0xacb52b2d4801f45,
0x92a5905208040bf45, 0x10000214a81c91f7c, 0x802bd40672e93e957aa91284, 0x100079d4336e18e6ed40b284, 0x55ea3266fc0bf45, 0x3365f5351dc87cd77ef1bf75, 0x1055552ac85e402f7e, 0x2ab7e1553559c975776af1bf75,
0x80099d2ac91f81, 0xaa863266fc0b8fa, 0x4ea9931f6434aeef82, 0xa863266fc0bf83, 0x8d55ea3247e2ebf84, 0x555ea3247e2ebf45, 0x80eece855433a107bfa2bf84, 0x552766325f65c0bf84,
0x8355d552aa5b33ea2bcebf85, 0xaa8632472e2ebf85, 0x43aa807db5954ebf86, 0x2baaaa671b8bfb6a2ebf87, 0x3eb7f5365203f88, 0xf8ce55345507f89, 0x2095755552aa1f14fad1f8a, 0xaa863247e2eb25b,
0x22c9565529f14fad1f45, 0x13a863247e2ebcbb, 0xa863247e2ebcbb, 0xfd83507f85, 0x1738a632a847e1fba48, 0x82aaabcbacdb801f8a, 0x150c648e5c0b913, 0x3255e8d333eb6aa1391bf84,
0x20aaaafeb36fe32521f7e, 0x150c648fc0b913, 0x154b56fc33725eba48, 0x1055552edbf8d4fafa131bf83, 0xca854847e2ebf84, 0x13ccaa9742a152ac54f8b, 0x212a9db7791a997451b8d1, 0xa854847e2ebc48,
0x215529dd6fd5666e40ecbb, 0x972155542a807f8c, 0x85dc1d203f8d, 0xa854cc8fc0bcbb, 0x150a908fc0bc48, 0x150a48fc0b1db, 0x894866fc0b42f, 0x972357542555fcc92591a48,
0x112908fc0ba48, 0x11248fc0b345, 0x2b3a8e3acc8e5c0b8eb, 0x55432c337e2eb8eb, 0x1375642a955b5f748737ed50b8fa, 0xaa865866e5c0b8dd, 0xfa92135a4a3cbb8fa, 0xaa862b866fc0b623,
0xaa865866fc0b623, 0x7749155666ce78dd, 0xa863a866fc0b8de, 0xa865866fc0b8de, 0xcaa5326be7db5954eb8eb, 0x1550cb08fc0b623, 0x9e1ea4a8795b596eb923, 0x150cb08fc0b923,
0x119d54308d4dd656ef1b94c, 0x1550e418fc0b94c, 0x10595355f4dae956a2eb877, 0x857d95533bbaaaa6754e574a1b55abebc61, 0x3b2aaf7555351cea9cae8b6af1b877, 0x1550c58fc0b623, 0x2750c58fc0b284, 0x42fba4805877,
0x150c58fc0b284, 0x495fd9787623, 0x5d5ffa07c0b8e7, 0x2008fc0b284, 0x2a38f76666c7b8e7, 0x43854715dee6cf0b8ff, 0xa8e31b866e43b913, 0x23552ac8403e923,
0x5471fab866c7b8c6, 0xa8e31b866c7b8c3, 0x5471ee866c7b8c6, 0xa8e34866c7b8c6, 0x54715e666c7b8da, 0x46aaaa976dc211d618e5, 0x82a84e2b866e43b878, 0x546aca99c6e0f7b8e7,
0x2685995f487cfcee6e43b921, 0x549d0aa95642166e92d, 0xa8e2b866e470b8ff, 0xa84e2b866e43b878, 0x2502555553210f4faad1921, 0xca8e2b866e43b91d, 0xa9a14b52af0564ee6e921, 0xa8e2b866e43b878,
0x105fcaffd87f54ecdce57b3d9, 0xa8e2b866c7b3d9, 0xa8e5866c7b878, 0x5b65866c7b8c3, 0x8e5866c7b8c3, 0x5477ecc8c7b629, 0x11a8a61a95e6e8da, 0xa8efd08e43b8ff,
0xc942556ed66dc212521913, 0xdb80aaeaaddacdb842b5bd596b913, 0x5a092bf7f27559d0391d, 0x202a8efd08c7b91d, 0xa8efd08c7b629, 0x11a8e1a95e6e8da, 0x9552e74aac875b8ff, 0x151cb08c7b91d,
0x11cb08c7b8ff, 0x40000007bea83215d0accd8294c, 0x811aaabfacdbae77cc4bb958, 0x42ee85d686d4afc, 0x151c6338c7b345, 0x8000000f7d5552aa42159182c61, 0x269feaaaa67909fdcb741b921, 0x2ad5156fd64e4026ec77,
0x151c538c7b921, 0xa8e3d68c7b345, 0x155552ac84aa50394c, 0xa8ef68c7b345, 0x130400162b629, 0x290e941000958, 0x3ef50a4aa3c102afc, 0x151c58c7b61f,
0x11c58c7b8da, 0x17d597f3b876666d62b921, 0x155507708c7b921, 0x22b9ca01f4b0cebafc, 0x15507708c7b3d9, 0x92635708ecea503c61, 0x137550e5e64278dde6ebcb1, 0x1955026eaaeea90955e5466a6bbcb7,
0xaaaa66ec211c7b3e70ccebcb8, 0x231aa9ef08c36bcb8, 0x32aa06554d49750aabea41bcb7, 0x2d9b1aa9ef08c7bce7, 0x5a31aa9ef08c7bcb8, 0x205416a503ce7, 0x11aa9ef08c7bc61, 0xaa9ef08c7bcb1,
0x11aa812a95e6ecb7, 0x55436666c7bcb8, 0xaa961cc8c7b8d1, 0xaa86cc8c7bcf9, 0xaa86866c7bd02, 0x4195490eb4eaa6ed6c, 0x4195545085554edd2e3eda5, 0x42555e5f6dc1212bdb7]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0x8ee568aa90807ea2, 0x1550d08d45bd6c, 0xb4552ae841e2ea2, 0x1550d08c7b3d9, 0x107500cc8c7bc96, 0x1500cc8c7bcb7, 0x10f54e85c2a82d6c, 0xa894866c7b42f,
0x1512908c7b42f, 0x2a0108c7b6c5, 0x20108c7bda5, 0x10aa95ababab321dfd4eab, 0x1525dcde5754272eeeeaf, 0x2aa50bb8575664e54eeab, 0x11b3ae3aae95fa5031eaf, 0x1502c8c7be2b,
0x10dcabb2d552e84142d1eab, 0x15068c7beab, 0x7c25282bbb373f62eaf, 0x21294f6bab337294bbef1, 0x2057490aa7420550cebef6, 0x104c8c7bef1, 0x1186b5083c106ef6, 0x9616008c7bd6c,
0x216008c7bd6c, 0x2008c7beaf, 0x22f834de65dcad1ecc, 0x4e0c7a100bef6, 0x2a5d4aa8203f2a, 0x20de100becc, 0x36adfb7d0940ebef6, 0x7ec1b5f0940bbb618,
0x6d5bf630940ebef6, 0x2a396100becf, 0xa861ecc82ebd5f, 0xa82ecc82ebef6, 0x150c3d082ebd5f, 0x2a04213b00bf2a, 0x433a6bd82ebf2e, 0x1505d082ebd5f,
0x2f7acb5564a56e9aed4, 0x2a01082eb618, 0x8563d5590ecc94972ed4, 0x80000381081081ef6, 0xf92dd53b00bc26, 0x496e846bfb6da, 0x5402100b6da, 0x36653404ec26,
0x2a0cf00bed4, 0xa8e7ac82ebf2e, 0x2aa34100bf39, 0x151c582ebf2e, 0x2a38b00b63b, 0x2af50dd646cebf47, 0x1527646ebf56, 0x1502e82ebf47,
0x1501bcc84bf25, 0x15120c82ebf5d, 0x1504c82ebf25, 0x2a0082ebf25, 0x94dc159281f5d, 0x2f748649d946bf63, 0x2a05d00bf63, 0x540100b97e,
0x1061e82ebda4, 0x1029d82ebf25, 0x8e7e82ebf64, 0x102e82ebaf3, 0x2015d00bca4, 0x102ec84bd75, 0x205d00bf69, 0x20cf00bf6a,
0x2019900bf3b, 0x402100bf6d, 0x40100bf6e, 0x893ed657532ee772abe399f971f74, 0x13402a90a803f75, 0x8ce0c3d182f74, 0x8157b957542d7d077d4a60f78, 0x4e0c3d182191,
0x20c3d182192, 0x2ebb295555d990bea936e1bac7f6, 0x9d42ad4843526d211f78, 0x138eab0accd82e9d, 0x65740b55666ce7f79, 0x8ea5accd82e9d, 0xe92686d4e1cf7a, 0x113b2ff92aea45551f7b,
0x124bea7accd8214a, 0x4a06fc857652c9, 0x9467accd8214a, 0x8e7accd8233b, 0x1d1e683359, 0x1050accd82621, 0x102accd827c4, 0x138ef0ac8c4e7e1,
0x17f50c9215918a0f7d, 0x8eab0ac84c4ef82, 0x46ab2aab7eaa1312a6eacf83, 0x8eab0ac8c4ef7d, 0x8ef0ac8c4ef8b, 0x7d542a679f18ecc52acf8e, 0x402caa42aa0f46cf8f, 0x118d5aea7ac8c4ef90,
0x11a86a7ac84c4ef8e, 0x11deab4b21555505f90, 0x1f14f1865574f51e34cf91, 0x9f9baea99e7c6bf662fdcd18, 0x2176bacbfabaaacb82ef91, 0x1386a0fac84c4ef91, 0x1386a7ac84c4ed18, 0x32a1baaad8baea4dcf8e,
0x1386a7ac8c4ef91, 0x8000d94d474dcf92, 0x229baafbdf5c1ef93, 0x138e7ac8c4ef94, 0x86a7ac84c4ed18, 0x86a7ac8c4e6bb, 0x13f8d42aa91def66bbf1f91, 0x8ea5ac84c4ed18,
0xaaaccaa67556fcf2aebad1f7e, 0x8ea5ac8c4ed18, 0x8e7ac8c4ef7e, 0x11d56159182ce1, 0x11de159182f7d, 0x11a8a133ef814cf82, 0x1b51e47591831f95, 0x3e35d5554a7de6b66bbf1f91,
0x5c34c8299121f96, 0x11dbaaaa6757cf2f662fcdf91, 0x11d4b591831b84, 0x1d3f2a95437e555029c9ce, 0x105dcfd42b3aa1b2daaaa93209cf91, 0xa943fe59043cf95, 0x82ee7eabab3a5b2daaaa93209c316, 0x109d54759182316,
0x494c8ca35501c327, 0x416a9555a51ac7fa53665, 0x82d55595556a865d4eaf66bbd2126, 0x2ee15559555bf5518f75f56520d, 0x1d0aaacaaadfaa8f47af66bbd2126, 0x11d54759182126, 0x1505ab32a4ea80120d, 0x8ae01e046d4d316,
0x11d4b591821e8, 0x11cf59182333, 0x32a4aaadbdf5ca91665, 0x54a55553d1aa9c52ac9bd, 0x8de64137d4aaaaabd83287, 0x5e64137d4aaaaabd83287, 0x7e4137d4aaaaabd83287, 0x3f2183590982287,
0x3f218359182287, 0x32183591824fe, 0x218359182611, 0x2aaa0ae8655565ec5e684, 0x555415d0caaacbd83742, 0x4e79555504299552837f7, 0x10b2a12aacaaa8be2d2591f7d, 0x2aaa0abba55565ec5e684,
0x21654599950606e429cb76, 0x321aaab5574f6e57ec2c9c7f7, 0x643555055dcf6e57ec2c9cf91, 0x555415774aaacbd83684, 0xdcad455901ac742, 0x361a8042d1f91, 0x1553c759182279, 0x155500ac8c4e684,
0x2aaa0159182334, 0x2aa05591829c4, 0x1502eaac84533d9ce, 0x151575c6aab2f76d3db5a, 0x153c759182b7b, 0x15500ac8c4ef97, 0x1010b54216a80173e, 0x11e57642159535aacbddfeeed73e,
0x2aa015918273e, 0x1502ac8c4eb7a, 0x2a0559182b5a, 0x4dc22ac803b7e, 0x1f5d02959505f98, 0x477ab63ffaaabc0acf99, 0x23b537525565c6ab7b64dcf9a, 0x2702ac84c4e24e,
0x102ac84c4e24e, 0x1f770a9599700f94, 0x102ac8c4ef9a, 0x85c155954aaaaab8194f9b, 0x20559182f9b, 0x1483304cf9c, 0x7d5541b71ad9b41bac7f6, 0x75545b75dd0cc851d5f,
0x5554b6de8c4ef7b, 0x8d5413f4dd85ef9d, 0x2aa2db8753365bacf9e, 0x554391f66c4ef9f, 0xaa54db752565dcfa0, 0x8542ab2a3cbe75f44efa0, 0xacaa8723e8c4efa0, 0xcaa8723e8c4efa0,
0x5555f23e8c4efa1, 0x17a82add39b2565dcfa2, 0x22aa8723e8c4efa2, 0x1287a5d3926dca5bacfa3, 0xaa8723e8c4e73c, 0xfaaaa6429bb03fa1, 0x2750d547d182ad0, 0xacaaaaa463e8c1cdfa0,
0x1054b2abaaa05f4db6ec9cfa2, 0xaeaaaa9463e8c1cdfa3, 0x21550e47d1831fa0, 0x150d547d182126, 0xca8ea3e8c4e73c, 0x8799552e84211e42778, 0xa8ea3e8c4e73c, 0x7d555aa11bdb5640cad0,
0x151d47d18273c, 0x40ce81d77b1c982ad0, 0x150e47d182ead, 0x2a2aecc83f7b, 0x152c7d18273c, 0x92e39dc87ead, 0x1570d406dcfa0, 0x5c77bd09d8c0ecfa3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x1f3942854fd0611fa4, 0x13c7d182ead, 0x1500ecd82fa5, 0x7654d9d9553b0851fa6, 0x8000385cb0a7d4fa1fa7, 0x800f02155555554cea8b5b73ebefa8, 0x206f56f2a94954bea13ebefa9, 0x23ca33f46a7befaa,
0x4a33f46a7befaa, 0x80e552907abd7fab, 0x473f46a7befac, 0xe8e7bb8c1bef5e, 0x83d3210d77563afa8, 0xb7c61fa503fad, 0x7464a6521b4256afae, 0x9467e8c1bef61,
0xe8e7e8c1be26a, 0x22d4195556a845a829a9, 0x8e7e8c1be26a, 0x21e41eab4b60965c5ed5, 0x21c5eab4aae09555c5ed5, 0x24ecaa4aabbaa01f5e, 0xe875553f99d504c32b64c9ca42, 0x80d5552aa10c3b6d2baed5,
0x11cfd18311f9, 0x11cfd182a42, 0xbad4f09d211f88, 0x214ac2cfa6, 0x2a01d182fa7, 0x102ecd82fa9, 0x205d1831faa, 0x205d182fab,
0x4b016666474cfaf, 0x250d41ccd8a0fb0, 0x43592e66e4b1fb1, 0x124aa020cd82fb2, 0x923528e66d4b336ea7e721, 0x2a1ac8d4b33767e721, 0x1246aa13cf336ea4befb3, 0x543592e66c1be721,
0x493ceebbcb336ea4be577, 0x8f6b2aba3f3b19c2a4bac7e1, 0x43592e66c1be577, 0x86b25ccd831721, 0x99c084df367dedf6, 0x86a0e66c1be138, 0x10d41ccd831577, 0x9d4cf21d5345e611,
0x9faab65a0cd826bb, 0x8e0e66c1be6bb, 0x11c1ccd831721, 0x11c1ccd82df6, 0x248d470fb66c52efb0, 0x249c357b66c52e2f5, 0xa82b2395173762abefb0, 0x4c5a8eb066cd4fb0,
0xa64ab3a30a8f36a7dd1fb1, 0x1246ab951736a7befb1, 0x248d4351736a7befb1, 0x4f3a30d8336a1cde2d4, 0x2067409d8fe64f0cfb2, 0x249c351736a7be2d4, 0x1326e54041182fac, 0x1007486a92d21fb1,
0x1246a51cc9736e0ebe5e0, 0x8082e1b066cd4fb3, 0x49386a2e6c1be2d4, 0x1386a2e6c1be2d4, 0xbaac85321f0544c2f5, 0x1d5908de5eb7362fbac5e0, 0xebc02c877e1, 0x2a59b1736e0cabef61,
0xa86a2e6c1be5e0, 0x86a2e6c1be903, 0x9beaaa190cbd476ae4c9cf61, 0x5692521b4256afb4, 0x2350d45cd831f61, 0x270d45cd831fb3, 0x8beab2190c9b55b6b39cfb5, 0x800caa9a0aba12dfb6,
0x10d45cd831577, 0x10d45cd82fb5, 0x179d03bb77326752defb6, 0x138e2e6c1befb7, 0x4b375594cdb9daf82ae4bacfb8, 0xa8e2e6c1be5e0, 0x8e2e6c1be6bb, 0x2351c5cd831903,
0x271c5cd83194c, 0x4dd5652373b5f055c30cfb3, 0x151c5cd8315e0, 0x11c5cd831577, 0x292ac66a006bb, 0x40aba9a1dd28f0cd5f, 0x2351c5cd82a13, 0x271c5cd8294c,
0x151d21cd8218c, 0x151c64cd82d5f, 0xa8ef6cd82fb0, 0xaaaaaa8133aa6745fb3, 0x361cea77559d7f0b4bbb2b0c36c, 0x151c5cd8218c, 0x11c5cd8236c, 0x11aa8d047a6e5e0,
0x1590bebcb9cde432bba15e7, 0xbb5a59b7d31c7fa912df, 0x214a0eecbc3041c577, 0x4d795550ca4da5db53fdcdb0, 0xd952abbb29354d9ec1c577, 0x2350d458c1be2d4, 0x2351c58c1be26a, 0x44cab6c58d6532df,
0x9d8552abbb2936ba9ec1c5e7, 0x46a1a8b18312d4, 0x11a8a14acf839c2df, 0x46a38b183126a, 0x46a38391822d4, 0x46a38b1825e7, 0x13b0bebcbfdf5c3c903, 0x171c648c4ea13,
0x139462c67dedb0, 0x127cddae1955466eeee6, 0x277aa9936975d41cf61, 0x13cad458c24ef8e, 0x13cad458c4e2f3, 0x270d458c4e2f3, 0x271c58c4e2f3, 0x22dad0f0fbeccbe9ded597,
0x271c58cf3597, 0x13dda9bd8d3aa68364a, 0x4e38b182597, 0x3e2cf528dca08d65364a, 0xaaf41c8c4e64a, 0xa8a60e467de6ea, 0x85b6f2c8c4e6f8, 0x10eaa01976c1c931,
0xa8ea7c8c4e94c, 0xa8e0e467de6ea, 0x151c1c8c4e64a, 0x11bac05dc6f8, 0xa8e2c67de6ea, 0x20d755553210f9755c21cd18, 0x1954ac98c9182632, 0x151c58c4e632,
0x210e9befae6dc6ea, 0x8ef68c4e6ea, 0x9462c65fed5f, 0x128c58c4e903, 0x11c58c4e6ea, 0x1060550a6d2839ca13, 0x2aaba50bdff459cd5f, 0xab82ab2c8cf3345,
0x15554c87d74ba7fcce1, 0xab82a7c8cf3345, 0x4195d73aaa6790eaee9642d929, 0x151d4f9183126a, 0xa8ea7c8cf3345, 0x151d4f91821e8, 0x2a38391821e8, 0x9e3066755a1595957b3fd0caced26a,
0x42d46ac8ae54ec2d4, 0x2a138b182345, 0x2a38b1825e7, 0x238b18236c, 0x5555b67c8c4e597, 0xaaa8e7c8c4e597, 0xa4fdc62cc8474c61f, 0x1555082c8c4e721,
0x155502c8c4e721, 0x1501066c5d8da, 0x100750a6d2839c929, 0x116000975c29c94c, 0x2aaa059182334, 0xaaa8366c4e46c, 0x1555068c4e632, 0xaa80ee6c5d666,
0x859a5976c09ca13, 0x415557c61b19a8e9550db58, 0x2aaa0d18262a, 0x7e470950a0ba4d666, 0x32a9480aaaa7429d505b58, 0x2aa099182742, 0x2aa00cd8218c, 0x36195c66a009c4,
0x20aaa7e635d5df0740cb58, 0xfaa82a1dd15e410cb84, 0x5540118218c, 0xaa926c8c4e61f, 0xaa81666c4e719, 0x4b02103e94c77e, 0x1280f29e10317c4, 0x1044867541f5b9935bb6fbac9c4,
0xaae84c8c4e7c4, 0xe9615014c8f5209c4, 0xaa85d2c8c4eb58, 0x4b0a8994c8f520b84, 0x1550a0c8c4eb58, 0x12d36e256643e971cb84, 0x21242aa6f0ea9ad2fcce1, 0x12800ad1c2d1cec,
0x15502c8c4e61f, 0x9ac008405d6e9c719, 0x812aa0259182b58, 0x2aa02591831b58, 0x12c24af9d4de5ec74cb84, 0x20424954209acdf26dcd22, 0x2aa0591831b58, 0x17055996d62cd48,
0x2aa059182b58, 0x8b548567575336a6acd4a, 0x42aa12ac8f55b2a3bacdb0, 0x553a10ea66c0ace99, 0x17027a06d542a1d784325dc901, 0x2aa0d1825e0, 0x1f54e841c2c901, 0x1504c8c4e64a,
0x2a0991821e8, 0x54011825e7, 0x13b80e467de742, 0x8105950974c09e19c4, 0x20194b2e861b5a, 0x1282c8c4e665, 0x8aa95956a842491903, 0x2704c8c4e2f3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x104c8c4e742, 0x10f255430459c746, 0x20991821e8, 0x40118230b, 0xb923d3a1746, 0x100cc86d9c4, 0x11fc15903333, 0x2a183903ae7,
0x2a015903b2a, 0x2a05903e9c, 0x1d70d0f81ea6, 0x32a0d03ee6, 0x2a0d03f45, 0x4e0085ef7e, 0x104c85ef8b, 0x20085ef8e,
0x10f1c87da7, 0x209903f93, 0x200b45f94, 0x40103f9d, 0x1f559550dde6e432725bbbfa1, 0x1f559550f66e432725bbb015, 0x3eaaaaaa1e8e43272b51bbfa2, 0x3eaaaaaa1e8e43272b3bb350,
0xa85d55555915f5e436aab0bbbac2, 0x151a02a1524aa01fa2, 0x80e785995557eacb9ab872b0bbb337, 0x2e03d550d82fac, 0x850aaaad7775e436aab0bbbfb0, 0x10b20de542a4fb865cbbbfb3, 0x1557aee8e43272b0bbb138, 0x201eaaaaa86aeefb2193555fcbb5c1,
0x40e14ed8112b2591729343e, 0x260358c69480e80212c, 0x1340a1684006682341, 0x10dfacc9a54a1555567554df55d95312c, 0x2603a4a784ad0412c, 0x101d93764003e341, 0x97237aacaaaa86aeebf2193555fcbb344, 0x96b7aacaaaa86aeebf2193555fcbb344,
0x815db1f55564b91653e35b, 0x15354e3accac81a53e43e, 0x12d6f95555550d5dc72193555fcbb344, 0x15555550ddc72193555fcbb344, 0x1775b0c4aaaccaf94beaabb23ece12c, 0xeac9203ab2003341, 0x3b2aaaaa1c8e43261cbcbb12c, 0x1557aee8e43272b3bb138,
0x157aee8e43272b3bb138, 0x2aabaa2caeaa86a795344, 0x1d955555357554336b3bb35b, 0x157aebe43272b3bb138, 0x2af5d7c864c33bb43e, 0x102e04abda2574, 0x815bd42b32364326a777b5c1, 0xce9601aeeec9bf24b5d2,
0x1772d4e5eafaeeec9bf24b5fb, 0x2e5afc821e555161277d, 0x800fc857672836, 0x1d950f5efe4327290cbb5c1, 0x74b50810ebeacec9bf24b5d2, 0x207aa1caabd75d64ee4326aa4cbbefc, 0x1d957aeba6432724cbb5c1, 0x4b9243293e5d6efda2efc,
0x4b94843290f601fb0, 0x1957aeba6432724cbb35c, 0x3b2af5d74c864e40bb5c1, 0x32af5d74c864e40bb35c, 0x10e04a865da2627, 0x5dcb5b2f757d775666e57f24bfa1, 0x75e0dd0a9612fb7, 0x1d02a176557d775657e437e34bb19c,
0xeca9f7577e4327e34bb8de, 0x465ae93ba0210da10afa1, 0x1196a14dd56424cbba97d64210afb8, 0x981c9080fba072ceb438, 0x12d42c8eaabab2ef65bf6aabbbfb9, 0x1d957aebe43272e5bbfb8, 0x74995d5551fdedfa54bbfba, 0x3b2af5d7c864e40bbfb3,
0x20cff5d5550f65feec14bbfba, 0x1067faacaaafeaaceba964c10ce77b, 0x1957aebe43272e5bb015, 0x32af5d7c864e40bb015, 0x4e5aaaabf5df5d37674bb138, 0x3b2a1eba64327674bb138, 0x155551cc95d55eca74e35c, 0x3f2aaaa1bbeb87670cbb1f5,
0x3eaaaaaa1bbeb87674bb5d1, 0x32af5d7c864c4bb015, 0xd8faf05bb35c, 0x755555554254c864c33bb5d1, 0x85543d7c864c33bb12c, 0x56555423d94a93e296, 0x5543d7c864c33bb296, 0x4ec2316d5eeed21337,
0x543d7c864c33bb350, 0x85543d74c864e40bb43e, 0x10b41654e5c1, 0x85543d7c864e40bb5d1, 0x85543d7c864c4bb12c, 0x2b0c9219487b0da0a5d1, 0x961fd555654251b87294bb5d2, 0x1f5555552fbe4327294bb5d2,
0x5543d7c864c4bb1f5, 0x543d7c864c4bb015, 0x32a952890ddd550c982138, 0x2aa6eab2b7c864e40bb138, 0x1d5344e840eeaa864d5a2296, 0x2aa6eab2b7c864c4bb138, 0x134225aa54eeaa864d5a2296, 0x47d7c864c4bb138,
0x4082caae837207a1296, 0x3aaaaaaaa0aa643272e53bb350, 0x3aaaaaaaa0aa643272b3bb350, 0x1000000057074c864c4bb5d2, 0x5216f2a98121000025, 0x403f5d9d530257552a06555e9, 0xc9e741753bad6c2a55552ddfafdfbb5e9, 0x403f5d55d530257541e55025,
0x19048200791724b169, 0x8555554e34c864e40bb025, 0x856554e34c864e40bb025, 0x4b13ab2b22995d54373e7169, 0x856554e5c864e40bb025, 0x56554e5c864e40bb350, 0x856554e5c864c4bb154, 0x56554e5c864c4bb04e,
0x6554e5c864c4bb04e, 0x19003496c0bb350, 0x1b3546aaa5476e281de358, 0x9754e5c864c4bb425, 0x8d7545708e72e5bb43e, 0x46ab2b2d73a64c4bb358, 0x754e5c864c4bb5e9, 0x655555542954c864c4bb5fb,
0x11ee475704603, 0x85655634c864c4bb5fb, 0xa8d55550272144e6d2, 0x43e54793e5bb6e2, 0x2265555529391aa864c4e76c, 0x8565565c864c4bb5fb, 0x14aa89570476c, 0xcacaa54ad550c8377b,
0x857565c864c4bb7d5, 0x97565c864c4bb822, 0xfaaaaa8527244bb85d, 0x7d5564293daac4bb8de, 0x7565c864c4bb8de, 0x332b3271a64327e5bb922, 0x541cea816aaaec83ac2, 0x75e0dd0a82b2c61,
0x10732b3272e43272e5bb025, 0x199599bd2e4327e5bbcc2, 0x332b3272e4327a6bbd7e, 0x665664e5c864c4bb025, 0x423e9bc80a52b154, 0x33254aaac952336d4327c, 0x137959350cfa8de437e5bb922, 0x332b2f2e4327e5bb6d2,
0x66565e5c864c4bb922, 0x8565e5c864c4bbcc2, 0xcca84e5c864c4bb025, 0x665471a64327e5bbd7e, 0x665472e4327e5bb6d2, 0xcca8e5c864c4bb025, 0x1365655f72a5553cafc92d726d2, 0x10a8e5c864c4bb6d2,
0x138ebad2801924, 0x654dd75b2d550c80bd7e, 0xce8e5c864c4bbd7e, 0x128e5c864c4bb5d2, 0x27553bb385dd37e53bbd7e, 0x21fcaa9dd9d5dddd36b65bbd7e, 0x54271a64327e5bbd7e, 0x8d575ef2555081edff,
0xa84e5c864c4bbea4, 0x15978efe4327e5bbeb4, 0x2b2f1a64327e5bbdae, 0x11aabfaa41501eeb4, 0x4007e5eec24bbeb8, 0x5471a64327e5bb8c6, 0x46aafae96a966bbd7e, 0x49f555532ce5555e437e5bbdae,
0x3eaaaa6349cebc86c4bbdae, 0xa8e5c864c4bb8c6, 0x213b7e5764c4bbdae, 0x4272e4327e5bbdae, 0x84e5c864c4bb5e9, 0x476fc864c4bbdae, 0x8e5c864c4bb5e9, 0xcca837c864c4bbea4,
0x6754f7c864c4bbebb, 0x954f7c864c4bb015, 0x5555752eeaa55508c6639, 0x32aaaba9d54aa866c32b639, 0x32aaaba9d54aa864d2b639, 0x665565494c864c4bb639, 0x2b3a6ad7393e5bbec1, 0x15555935e9ecb27e5bbec2,
0x6555564d4c864c4bbec2, 0x665564d4c864c4bb639, 0x332ab2a977372aa864c4eec2, 0xccaac82c864c4bb639, 0xceac82c864c4bbebb, 0x7565d3eab249b967564c4bb8ed, 0x12ac82c864c4bb8ed, 0x92ab6d87cc7,
0x10b32b6fd54a9645bbebb, 0x332aaefd6aa8645bbec2, 0x33aaefd6aa8645bbec2, 0x12a86c864c4bbec2, 0x10a837c864c4bbec5, 0xcbdb5de7dd55eec4eec6, 0xccae82c864c4bbec7, 0x199500c864c4bbea4,
0x21500c864c4bbea4, 0x12946c864c4bb9ff, 0x2500c864c4bb9ff, 0x40d557437c864c4bbec7, 0x40d554f7c864c4bbed1, 0x6c9f550a94295281eefe, 0x5554f7c864c4bbed1, 0x3aebaa9b93c86422bbbeb5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0x555657c864c4bbc04, 0x554f7c864c4bbc04, 0x46a763bb74c8645bbeb5, 0xa837c864c4bbeb5, 0x5547fc864c4bbdae, 0x8d7553ae704c4bbeb7, 0x46ab325d0ea64c4bbebc, 0xaac82c864c4bbc04,
0x235157403eec5, 0x1500c864c4bbeb7, 0x17140e5907ec6, 0x837c864c4bb138, 0x100c864c4bb138, 0x10e04a87da22d7, 0x56555541fc86dc1bb5e9, 0x872265401a93eb5,
0x332aa1eaefc86c4bb19c, 0x665543d0fc86c4bb19c, 0x85543d0fc86c4bb77d, 0x9a1f55565431ec86c4bbc96, 0x232d56b909d3755083612ec7, 0x100f55565431ec86c4bbc96, 0x85543d7c86c4bb12c, 0x332ab2a2ffc86c4bb5e9,
0x332ab2b6fc86c4bb19c, 0x89d55555514dfdd5437e5edae, 0x42ab2b6fc86c4bb19c, 0x65555555456c86c4bb5e9, 0x755555565c86c4bb5e9, 0xdeace9501bb5fb, 0xdba9a590a2b639, 0x2aaab276a93da9d414bb77d,
0x8556565c86c4bb7d5, 0xccaaa9b8b3b2abab67b7b8e2, 0x17486aaaaa6ebb3b8f5414bbdae, 0x1486aaaaa6ebb3b8f5414bb921, 0x17486aaaaa6e57b3c3294bbd37, 0x572b2ba5087554fd235d2dae, 0x6555554dd416c86c4bb921, 0xcaee98c20a84b1ebdae,
0x1140003a150bed2, 0x6555554dc56c86c4bb8e2, 0x8572b2a04b2abab67b7b921, 0x32aaaaa77296c86c4bbefe, 0x665555e5c86c4bb8e2, 0x57743baaaabb3213d9141dbb19c, 0x1dd0eeaaaaecc84f6455f6adbb19c, 0x20d7743baaaaa773f66241dbb623,
0xeeaa5dd5554ee7ecf7e4ea5a9cbb19c, 0x82aaaa55426247a12b597, 0x85555e5c86c4bb19c, 0x1d571d5b36f65fbb597, 0x66554d5c56c86c4bb623, 0x195535b9bf6c86c4bb922, 0xccaa865c86c4bb025, 0x15554c85b275f4cdbb623,
0xccee976655238f54adbb8e2, 0x10aa865c86c4bb025, 0x10a8e5c86c4bb623, 0x95654e5c86c4bb425, 0x5f2b2a14c96554367b7b6d2, 0xbe7555a12eaea96128e2, 0x32b2aa6ed96c86c4bb8e2, 0xbdc032962cb8,
0x9574e5c86c4bb6d2, 0x956565c86c4bb425, 0x972b2a14c96554367b7b822, 0x214a8143628e2, 0x20f55c756c86c20cbb921, 0x654dd5d7c2c86c4bb822, 0x12a865c86c4bb6d2, 0x128e5c86c4bb5d2,
0xba9a590a2b822, 0x1350010cecc2, 0x1265654084201eb8, 0x13072ba52801efe, 0x9479d350c12e2f02, 0xcaaaac9a8615d508ae2f03, 0x933aa04212ca2f04, 0x332ab26b2eea86c14bbf03,
0xcee82c86c4bbf03, 0x12e82c86c4bbf03, 0x1156405bbf05, 0x2500c86c4bbf0d, 0x1097abe1aeaaa8b7034ef1c, 0x4b99042aaaaaaaa4fba94b4ef1c, 0x87f55555555adfba94b0ce1f5, 0x756050a8d026be59a,
0xaaaaaa80c86c4bb1e0, 0xcaaaa80c86c4bb776, 0x6554e5c86c4bb04e, 0x65565c86c4bb1ef, 0x7565c86c4bb5d2, 0x8d74d6695d44bb776, 0xe82c86c4bb776, 0x11adb8b25503e77d,
0x1056557419dd508785d, 0x118575525929541bf38de, 0x5e746c86c4bb8de, 0x85f3755b1db9becaa84b4ed94, 0xcc80c86c0cbbf1c, 0xcc80c86c4bbd94, 0x810e8a1d0b62f1d, 0x23593b27655fd234ef1e,
0x8d64c60ecaa84b4bbf1e, 0xc84c86c4bb8de, 0xa8e5c86c4bb623, 0x1500c86c4bb878, 0x81fc86c4bb8c6, 0x100c86c0cbb597, 0x100c86c4bb921, 0x8e7507bb922,
0xe8753a1d0a7d94, 0x4b27655d5d95501bbf19, 0x964b7cac4bbf19, 0x5cd7cac4bbf1e, 0x747f5555772ad3ab1aecbbf21, 0xa80b50654e286591f22, 0x8b950aaaa1d951aa747bef22, 0x2aabe1aaaadbbfa8d53bbe31bef22,
0x3be3aaaaecea9d3a1ff1bbbf23, 0x52d950b2a19005f27, 0x21d657c75550ce9d53a16fdef29, 0x80a8d51562ac3f53, 0x5554f7cac4bbf21, 0x554f7cac4bbcb1, 0xa837cac4bbf22, 0xbaa8200daefbf23,
0x49d950b2a14805d52, 0xeca85950eca9c500d52, 0x837cac4bbf23, 0x3aba12aecaab967f29, 0x77461729f44bbf58, 0x5557465cac4bbf58, 0x800003aacb54fe4a380f5f, 0x42aaaf1a6561fcbbf4c,
0x42aaaf2e561fcbbf4c, 0x65655e7cad557820f77, 0x9f6554d5d59557820fb3, 0x85555e5cac33bb19c, 0x8d554e4bf25503bbf24, 0x12aa9c97cb2abe6aecbbf4c, 0x5555e5cac4bb19c, 0x2aaaa765d55d95501bb1fb,
0x1555537eaaecaa8f2bb1fb, 0xaaa84cac4bb1fb, 0x200000b55559d552801f24, 0x546acccb55422d7c0bf4e, 0x21d31aeaaaceaa415f95f29ecbbf4e, 0x43e3559952aa956c595f54cebf84, 0x575556421656af3bbc86, 0x105952aa97c02f4e,
0x575556421656e5cbbf84, 0xaeaaac842cac33bbc86, 0x82ca9554a2c3ebed9, 0xaeaaac842cac4bbcf6, 0x556565cac4bbf84, 0x3aab76d0656aa5bbbf87, 0x10aa8465cad42bbf87, 0x10aa84634cac4bbf87,
0x10aa8465cac4bb8eb, 0x10aa8721cac4bbf58, 0x10aa865cac4bb025, 0x231aa8192aa8724e8eb, 0xaa865cac4bb19c, 0xcaaaac94a1d551d4a091d, 0xeaaac8aaa555501bbf1e, 0x4000016b2992801f87,
0xbc067755277b3adea82c89, 0x116555c1c32501fb8, 0x40797b5fb3f77571aa9956452ac89, 0xeaaac82cac0cbbc86, 0x19555593576aa5556bbf1fb8, 0x17b5dd3f70e57e5bbc89, 0xeaaac82cac4bbc89, 0xada2a8665749dd555306ca8,
0x2d266665564a54aaa9cb5203ab, 0x10aac82cac4bb3ab, 0xeaaa86cac0cbbc86, 0x32aaaaf2f2554aa86df1ca8, 0xeaaa961cac4bb8d1, 0xeaaa86cac4bbc86, 0x10aa86cac4bbca8, 0x2355930d403bbcf6,
0xaac82cac4bbf1e, 0xaa86cac4bb1fb, 0x400007cadc96a3d465a4, 0x4fe76a807cf9, 0x1500cac4bbcb7, 0xbeac35505bbfba, 0xf8433b0ed967fbb, 0x23eab4a5d905fbc,
0xcea8721cac0cbbfbd, 0xbbcaa9b9de4c72abf24accbb1d5, 0x12a8721cac0cbb1d5, 0x12a8721cac4bb1d5, 0x12a8634cac4bb9c6, 0x12a865cac4bb025, 0xbac829f452bb6d2, 0x32aa6f537378e5433bbe2d,
0x7dd5deee08e544bbe2d, 0x12a86cac4bbe2d, 0x2eeaed73755d95503e0f4c, 0xa8721cac4bb1d5, 0xa961cac4bb8de, 0x810e8a1d0a7f4c, 0x4a199d5954a7c500f58, 0xa8634cac4bb411,
0xa865cac4bb025, 0xa86cac4bb19c, 0x100cac4bb1d5, 0x557572ae955081ac411, 0x32aaaa1cbaa55427fdc6d2, 0x407eaaa8a375281ac8ff, 0x2aaaaab9751ba96c71ac9c6, 0x3aaab2b9b4aa86c4e6d2,
0x206475704f86, 0x1132aaab323d55aa846e72acfba, 0x1d55555550f65d5437a92efbd, 0xdbab8caaaaa90ac83d59d02aa52e782, 0x3aaab323d55aa86c52e347, 0x42ab2b957aa86c4e782, 0x2aaaaabf30adbdc1acfba, 0x3aaaaaabf35aa86dc1e5e9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x655554bff25550c83b5d, 0x1955559dff35aa865a5fbd, 0x85565721aa86c4e5e9, 0x9565721aa86c4e6d2, 0x9565721c86c4e425, 0x407caec807250425e, 0x43284dd376b2aaaa3ecba4f2ac25e, 0x9a548540b08062c2,
0x2058afdb799d59953aacacca93e652ac2c2, 0x40b079bf39b599551aaecca93aa52ac25e, 0x2ab2b957aa86c4e25e, 0x2aaaaab9751ba96c4ac2c2, 0x3eaaaaabf4aaa86c4e35e, 0x55555721aa86c4e1ef, 0x152c82907c2c2, 0x1f5559dff54aa86c4e35e,
0x5d65eb90a5411, 0x5565721aa86c4e1ef, 0x56654a519a6eac25e, 0x565721aa86c4e35e, 0x565721c86c4e411, 0x56654b3a3344ac425, 0xcaaaacbbb552aab5dfdc5ac, 0x1555931ce9855f6e4dac6d2,
0xcaaaa8ba6e15908c2c843, 0x6555564a573aa8e737591d, 0x15559d99d6aa86c4e5ac, 0xac861aa86c4e35e, 0xaaac861c86c4e5ac, 0xcac861c86c4e6d2, 0xac861c86c4e843, 0x32aaaaa6ef76aa846dc91d,
0x6555554db21aa846bac91d, 0xfaaaa9b8ad500bacdff, 0x657642ad870beec4, 0x555554db21aa846bac91d, 0x32aaaa5d3f6aa846bacac2, 0x55555db21aa846bac91d, 0xaaaa98399edc1acac2, 0x8de44c86dcb5d,
0xaaa8721c86c4e411, 0x4edc50e5eec4ac623, 0x55455776a46bac91d, 0xca961c86c4e411, 0xa961c86c4e623, 0x3aaab2bd7aa86e40e347, 0x3aaab2bd7aa86c4e12c, 0x21ed55555547eb751c0ac33a,
0x21ed555555415baa846bac33a, 0x5556477aa86c4e347, 0x65555755aa775508c0ac622, 0x81f2aaab2aad56aa844dac622, 0x32aaaba6f53baa8465bac315, 0xeaaaca80aa86c4e315, 0x12e6556dc76ad5508c0ac622, 0x75556565aa86c4e12c,
0x1b5550a827751c0ac5e9, 0x3eaab2aad56a96c4ac33a, 0x11aeb860e3de5e9, 0x7d55654156a96c4ac33a, 0x1246ab26e3f6aa86e40e5ec, 0x1246ab26e3f6aa86c4e254, 0x5556565aa86c4e1ef, 0x10b2ab252801254,
0x6555564a56aaa8679533a, 0xeaaac82aa86c4e12c, 0xaaac82aa86c4e1ef, 0x74504dd26b4dc315, 0x37229bd6ee450be33a, 0xa9baca82a3b04c30be33b, 0x137466ed0555ec65bac5d2, 0x654dd64dda0aa846bac5d2,
0x12e9c4c835ec, 0xca9bac9860aa846bac5d2, 0x525056ee75211700, 0xcac82c86c4e33b, 0x556477c86c4e5d2, 0x17480abd9a16d2, 0x85565524c86c4e782, 0xbce9ec197183795,
0xaaca80c86c4e782, 0x89799352dab56ec6bac7d5, 0x4f0b731aa8e795809, 0x13c2694c6aaf6357cbac710, 0x27879d55ecef1cc65, 0x13c269c6aaf677cbac710, 0xae9a9c13a1cc65, 0xaac82c86c4e5d2,
0x1b5d180a474c782, 0xac82c86c4e782, 0x237041042dc7d5, 0x32aaab69b56aa846bac622, 0xcaaaab8e0aa846bac622, 0xdaaaab8ca0a96450be710, 0xaaaab8e0aa846bac622, 0x82a50aa81368e2aabe710,
0xaaa86c86c4e622, 0xdd8e0a46dc710, 0x32b2b7e19372aaea8c31c77b, 0x2b2b7e193df5508c0ac77b, 0x24a5655293d52bc293843, 0xa86c86c4e710, 0x332ab27ab6aa8f4c77b, 0x655556430d5565fe843,
0xcaaaac861aaac4e843, 0x9d6742a7c72ff1921, 0x3a555955593d0eabf63fbacd4a, 0xeaaac861aaac4e201, 0x2355bd000acd4a, 0x11ae9f8c750c0acdf6, 0xaaac861aaac4edf6, 0x202aaab2597719ba92acdff,
0xaaac861cac4e5ac, 0x42ab27a754aaa8f4aadff, 0x972aaab263b554f46d3f1e17, 0xcaaaac82aaac4e843, 0x9f65525554a8aff1e17, 0xeaaac82aaac4e12c, 0x1b555593f282aa7a369fbe8eb, 0xaaac82aaac4e8eb,
0xaaac82cac4e5ac, 0xcac861aaac4e253, 0x19d56eaab55523fdc261, 0x19775bd3aa555562fdaac89, 0xcacac82aaa4c4ec89, 0x749d4facd1e5c, 0xcacac82aaac4ec89, 0x27773b915abf363fbac921,
0xecac82aaac4e13a, 0xf9bade9d52aabf63fdc921, 0xcac82aaa4c4e410, 0xcac82aaac4e253, 0xcac82cac4e410, 0xaac861aaac4e35e, 0x2ab2ba2acccaaaa5a53b11, 0x332ba2acccaaaa6c61cb11,
0xccaac82aaa4c4e661, 0xa976555dd742a15b6c9c2d1310, 0x80d559002ab25683, 0x10aac82aaa4c4e1d2, 0x7fc2aed0be1f3, 0x1f2cca855dd5507310, 0x17caaa52a92e4a0b11, 0x2f95593f4aeea8e3b4cb11,
0x11aab2ab22cecaaa86bac310, 0xba870fe5433ebf0, 0xccaac82aaac4e310, 0x101a64a2d5c2d1661, 0x151565dd5aa153d655c2d1843, 0x10aac82aaac4e1da, 0x10de7aeab265a98d547fbac13f, 0x57d74992aa86d2ac310,
0xaac82aaa4c4e13f, 0xaac82aaac4e310, 0xaac82cac4e5e9, 0x103a82f44ac843, 0x12ac82aaa4c4e257, 0x2e3ac3a6af0b6fbacb11, 0x5c22aaa852a5507aebba11c89, 0x12ac82aaac4e13a,
0x13ac82ca4c4e20e, 0x278feeef6b26ab50b6fbac257, 0x4d5d549557401738, 0x402ca3d562abeb11, 0x564d4aaac4e257, 0xac82aaac4e13a, 0xac82cac4e182, 0x3aaabaf2faaa4c4e20e,
0x10b2aa5950801257, 0x75554b2faaa4c4e20e, 0x42bf67610caaaa474c315, 0xd8b502caca42bac738, 0xeaaa961aaa4c4e201, 0x10aa961aaa4c4e201, 0x46aae5ffa8c66bac20e, 0xaa961aaa4c4e279,
0x150ab9e6552aaab3be9b3279, 0x4ef5a56aa8f4aa315, 0x3aaaae38ed557ec2bac35e, 0x85547faaa4c4e279, 0x1d555bdbd50caaaa474aa35e, 0x1d55571d432aabf63fdaa35e, 0x9ea05d5548ca0411, 0x10aa86aaa4c4e1d2,
0xaa86aaa4c4e13f, 0x2e48c201201, 0x15d55bdbd56aa87254c20e, 0xeaaa86aaae40e279, 0xaaaaaabcda84a150735e, 0xeaaa86aaac4e12c, 0x66557541559d51e42315, 0xa9fa82b329550735e,
0x10aa86aaac4e1da, 0xaa86aaac4e1da, 0x26142c29320e, 0x2eae26d557ec2bac24e, 0x5d5c0d557ec2bac24e, 0x80024b55595391aea875555f57ce0261, 0x8aaab32ad59553032aebad1310, 0x80001acca832aa1d55f957559f5b11ce,
0xa86aaac4e13a, 0x1486ebb8a7abbb3ae16dc1ce, 0x11801ea087a124e, 0x436375912154e841c2c255, 0x55547fcac4e1ce, 0x5547fcac4e255, 0x448555d230e98e65bac261, 0xeaaa86cae40e310,
0x400775a6ed9042735e, 0x2586e372a9529d375623, 0x3e78b3baaaa04142d1684, 0x75555e7cac4e738, 0x2583aacaaa95521d32edacffdc8d1, 0x7555421074cbb6b2ac1c8, 0xeaaa86cac4e12c, 0x8d5429b6975cc0ac310,
0x4000bf7073bdce8380b, 0xaaa86cac4e12c, 0xaa86cac4e255, 0x5761d5954a7c500310, 0x12a86cae40e310, 0xaecbb2ad3b4baea1eac35e, 0x12a86cac4e35e, 0x1000154c8693577]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x7cdd4914cbb2d2ac4fc, 0xa86cac4e4fc, 0x44899d95d94eeaa864790c5ac, 0x234f87b375955084ed79954ccbe5e9, 0xa837aaac4e5e9, 0xca99dad908c0ac61f, 0x64592aeeaa84f4c623, 0xfd98e34944e62f,
0xae82aa86c4e623, 0x1500aa86c4e61f, 0xa99da95550c0ac80b, 0x6c90cacb944ac8d1, 0x1500aaac4e1da, 0x1080aaac4e365, 0x100aaac4e5ac, 0x7c6a9e9e9161f,
0x100cac4e80b, 0x100e425ab9edc6724ce8d1, 0x100e425ab6dc66aa4ce921, 0xacaa53248401e4129bd, 0x10096a2d55a1982b11, 0x6754f1d2724ce8d1, 0x1006d74b573846724ce921, 0x9724855642b559d509555cc210ab7a,
0x412fe8e05d905b7b, 0xa83232ffcc7aa077c83bf0, 0x754f1d2724ce8d1, 0x1b0a1d555654630bb9aaa7b7a, 0x27f6aab7421e8154676f, 0x271b8d55ba10f40aae60fb76f, 0x954f705724cebf0, 0x465bd72b2a32aadfadad55c610ac86,
0x954f1d724cebf0, 0x6d654f7518b24ce921, 0x3607aa84614ad2a6bc86, 0x97270d55542619557f51555c610ac89, 0x232e5e646109f787ca7, 0x54f1d724ce2f3, 0x17ac2aaaaaa0854ed4291dfbb8d1, 0x42aaa68554cf0bfbbf0,
0x56435724ce63a, 0x12e67554dc52bba846e34bb8d1, 0x8e655554d4b08555ee5bbce1, 0x555dc52bba84690cbb8d1, 0x32a76ad09755741bb5ce1, 0x400003ca9bae966576bf92bfbce1, 0x400003e9bae966576bf92bfbce1, 0x1056540ceeaae87dd5,
0x57425724ce244, 0x2009505562b8d1, 0xa815724ce1d7, 0xa85fe55d5d17574d9b7bce1, 0x2b0bc35d5950aef6a971ebbbbdf6, 0x2b0bd72ab2b2a285dd5ec6e614bbe06, 0x12deb371d6756436e5f6aabee17, 0x8d61929af54a3dd5efda2e5c,
0x84ad27b6dc672e2bee06, 0x4ea1786ab2ba2ea9d9a34bbe17, 0x84ad27b6dcb2e2bee06, 0x100d27b6dcb2e2bee5c, 0x2175745d5d0b62e66, 0x576f33e1aaaaaebc6bb3bea91be04e, 0xaede67c355555d78d7674691be04e, 0xac32e10d565654509abd8634bb438,
0x8d76f2e14daaacca87570da0adf6, 0x217a6d5554f3bb946e31bbb04e, 0x54f1d72e5e04e, 0x32078547a8ae6be3df, 0x40385545a8ae6bedf6, 0x10e2555555478ae65be3df, 0xa9e3ae40e3df, 0x9eaaaa28abf6fee06,
0x555542572e5ee06, 0xaaaa84ae40ee5c, 0x56542572e5ee74, 0xaca84ae40ec81, 0x5643572e5e04e, 0xb8b2e8255c90, 0x2ab2528575574e54ee74, 0xac86ae40e04e,
0xaaac84ae40e63a, 0xaac84ae40e7c4, 0x2aaabb3a1085574691bbbd37, 0xae84ae40ed37, 0x1502ae40e1d7, 0xcc863ae40eeb1, 0x10863ae40eeb4, 0xacc84ae40eec3,
0xcc84ae40eeb1, 0x57564d0aa80a9cbbf01, 0xbc7553b59686ebdaaebf1f, 0xbc7553b596aca94adabbbf1f, 0x2a76b21d70a8bfa53f38, 0xea84ae40ef01, 0x4187dbdaa9b40bbf1f, 0x1084ae40ef38,
0x104ae40ef61, 0x9fa06cac83f61, 0x20990400f22e413f7d, 0x155955b16dc1b556adbbf83, 0x56552a5550a97542c21412127, 0xe9c056a8726e, 0x4385aacaa8902aa5e59c, 0x96b2aa12bf6cbe64a,
0x94e0009d2cebf8f, 0x13d555541565cbe64a, 0x2ab2aa5fbb94a7bbf95, 0xaaaa86e0ac0cef97, 0x4243d5953ea97d6a6ce6ea, 0xaaaa863ac0ce2f3, 0x170494785e4eb6ea, 0xaaaa863ac4e2f3,
0xaaaa84ac4e3df, 0x2aaab2508575574a70cbb64a, 0x239baac9666dcff9b0fbd08, 0x100000035e030a86c4ed12, 0xaac84ac0ce64a, 0xaac84ac4e64a, 0x655640bba84a2dbb7c4, 0x2b2ab324bba84a74bbd08,
0x15a8d5505d80, 0xcc84ac4e7c4, 0x2aab2b2d2bba84a70cbb635, 0x4790a3c1d4d08, 0x656545595caa0abbbe17, 0xcaca84ac4e635, 0xaca84ac4e182, 0x47553b596add4253f9cbbb78,
0xcea84ac4eb78, 0xea84ac4e182, 0xaaae84ac4ec81, 0x10782f0547be17, 0x20003de3cae9754a0d8212e5c, 0xcae84ac4eeb1, 0xdd8594a7ef01, 0x1084ac4e56a,
0x15592942baaba5fdef36, 0x155502ac4e12c, 0x23cac86ac4e721, 0x1d28030cef38, 0x11df4357e5ef8f, 0xcac86ac4e410, 0x41ac855215f082bfa2bcb9, 0x479502ac4ea44,
0x195500ac4ecb9, 0x19502ac4ef49, 0x2eaad28575574a74bbf8f, 0x1502ac4ef8f, 0x104ac4ef97, 0x16872b2aaa0fe76e40bbf99, 0x21aaaaca8c377f3b72b3bbea1, 0xac35d55551f42d991ccbbbf9a,
0x435555950cbf3b72b3bbea1, 0x4101ea6c4eef0, 0x1504ba60e54003f99, 0x1786aaaaaaaa6a9da94a93ef9a, 0x11d5565432f96c33bb11a, 0x47b8c19d5551977cf423cabe291, 0x54602a54bf26e886, 0x8c5559555183fef72aa4e291,
0x55565432f96c33bb11a, 0x2b2aaa6aea966c0ac623, 0x55565432f96c33e8a2, 0x55565432f96c4e352, 0x43e0e9640e5d48a2, 0x5556472f96c4ecea, 0xaaac8e50ec4eea1, 0x23aaaca870ec33bbed1,
0x555555541f96c33bb291, 0x55555543f96c33bb291, 0x5556543f96c33bb11a, 0x1016b32af73292e2cbbb291, 0x101af5556490bdbf4a28c2, 0x5556543f96c4bb8c2, 0x5556543f96c4e352, 0x954c71a94a5fe9c6,
0x4355559d68754b36a73bbf04, 0x11d55645f96c33bbed1, 0x125654c71f96c33bbf04, 0x1055556eda10946a73ef9f, 0x415555bb685dd4b3e73ef9f, 0x2355593b73ed8e65cbbbeea, 0x3afdb570ea487fb8, 0x12654a1559d92ed8e7a92bbc6e,
0x555645f96c33bb11a, 0x23aaac9890ec14bbed1, 0x125654c71f96c4bbee7, 0x55556464f96c4bbeec, 0x5555645f96c4bbeec, 0x555645f96c4bb11a, 0x66554c709add9433e9c6, 0x5555554c71fbc4ac8eb,
0x117215548756ed64ac9c6, 0x2aab22fcb7e5ec04, 0x55556edce1d5281ac9c6, 0x555645f96c4e1ef, 0x56654c719a5fac352, 0x32ab3ae74a954e3bac425, 0xaaac8b0ec4e33b, 0x3a584f572ab213e6eee5da12352,
0x40ea84155909290d465d2, 0x80aaaac8e17d3181bb1f5, 0x405555555540a9ba98d25bb352, 0x25f84355555d5a9cd5727e5bb5d2, 0x55556470f27e5bb5d2, 0xba8caaa1531845aeea8be6f32127, 0x55556470f7e5bb1f5, 0xaaaac8e1ec4bb438,
0x2d53750a832c9562b5d2, 0xaaac8e1ec4bb5d2, 0x55556545f7d3181bb8eb, 0xaaaaaaa80a96c4bb352, 0x5555654054b7e5bb358, 0xaaaaca80a96c4bb352, 0xaaaaaaabdd7575fe34e59a, 0x555565414b7e5bb358,
0xaaaaca8296c4bb291, 0x4950a832cd81bb352, 0x16a92aaaaaf70ae8f0ce59a, 0x92aaaa18d574c637d4eb73c, 0xaaaca8296c4bb352, 0x1555555994a875fe0dbb29f, 0x20ad2aad0ca8545ce59a, 0xaaaac87196c4bb8c2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0x555555424b7e5bb29f, 0x10000712aaaa7ea3b55d957828eb, 0x20001aed0aa87552a194d828ec, 0x15555373756ae84b7e1ce8eb, 0x555566404b7e5bb8eb, 0x55556424b7e5bb1f5, 0xa98b042fe8ec, 0x44aaaa95a5d29ca2921,
0x23055556741d96c4bb8e7, 0x555566541d96c4bb1cf, 0x55556741d96c4bb1cf, 0x5555674696c4bb1cf, 0xaaaac8496c4bb291, 0x46fab2aa62f4e6d25bb438, 0x27704ec1b2c873628e7, 0x13ba64ec1d0d8630ce921,
0xa8df55564c5e98d25bb438, 0x2aa3db5593756e95e5cbbbb11, 0x654a1559d92eda42ee92bbb72, 0x3fb6ba7720cac942fbbb7a, 0x555674696c4bb1cf, 0xaaac8496c4bb438, 0xaaac836c4bb89e, 0xaaac836c4e33b,
0x65645f96c4bbb72, 0xbac858d234bbb7a, 0x17b5512bb7765fbbc04, 0x27663c600c6e, 0xcac8496c4bbb72, 0xcac836c4bbc04, 0xcac8496c4ecc2, 0xcac836c4ece9,
0x1072abaa1085dd4bf273ecea, 0x2aaaaad08754b3e6bbd8c, 0xaaaaecedb84202118e5, 0x8b5555b7042129a1ea1, 0x155557f39ddd4b3e73e257, 0x645a8aa951645bbea1, 0xaaaa841f96c4bb257, 0xaaaa81f96c4bbd8c,
0xbaaa8aaaaba0d6cb7a6e1ef, 0x14caab5557dae16c4bbafc, 0x177591beaaaad8c230ec4bbc7a, 0x555547f96c4bb1ef, 0x3f27b5557793fdfa6bb1fb, 0xaaa841f96c4bb8b6, 0x43d46a81faa06c77, 0x20f52d9545a9229e2bc7a,
0xa8f7bafb57953d4d6ca6cfbbcc5, 0x406d5e542f96c33bb8e8, 0x151eddd647b6af2a7a9abe45bb970, 0xaaa81f96c4bb11a, 0xd927d281bb1fb, 0xaaaa9a46a1d03e8b6, 0x55555434b7e5bb29f, 0x2ff25d555593184abd5f35adbb73c,
0x5555434b7e5bb1ef, 0x23725250173c, 0xb8395283e32878b6, 0x24a655529b683de8e8, 0x554ec2aaaaaa67fb82ebe34bb1d3, 0x655554278cb7e5bb1d3, 0x55554278cb7e5bb1db, 0x5555478cb7e5bb1db,
0x2f5508554d6e4149a1fb8c2, 0x3eaaaaaaa12a8b52a8fa50b8e8, 0x21555478cb27e5bb970, 0x2155550eaaa9effbd96ebe5bb1cf, 0x32155545a8cb7e5bba44, 0x321555478cb7e5bb90e, 0x2b5aca84d501413958, 0x21555478cb7e5bb546,
0x5ed55543aaaa7a1fb837e0dbb90e, 0x4f2b21501ebfa50b970, 0x555478cb7e5bb546, 0x815555042ba1281e90e, 0xcaaaaea8421d531a40b315, 0x7f468d3362970, 0x2108e55e479918d3362a44, 0x655554d6c0aca98d25bb315,
0x21185555410857df5237b90e, 0x8435555d2842befa99b7ba44, 0x17f96cabab9421a1fbb50, 0x494c82990240b75d, 0x7d55aaaaa6ae2855ddfe30cbb919, 0xcaaaa8404b7e5bb1d3, 0x1086b2ba630aeeb96379a257, 0x843555579185775dbe379a257,
0x24a94a6bcda40b315, 0x655554354b7e5bb257, 0x8435555791842befa99b7b891, 0x655557414b7e5bb358, 0xcaaaa804b7e5bb1d3, 0xaaaa804b7e5bb1db, 0x2aaa2c6b3b7e1cbb1cf, 0xdaaaa9dd554f6d7dec77f7e0dbb1f5,
0x555458d4b7e1cbb1cf, 0x5554354b7e1cbb1cf, 0x5554354b7e5bb1cf, 0x207aa81b08a7de1f5, 0x20fd46352c81d9140b257, 0x7d4635553b2855edddfe09cbb257, 0x2aaba79cb7e5bb257, 0x5557414b7e5bb257,
0x430dac9755552aa5771b8a09cbb29f, 0x6d64baaaa67550abbd8be09cbb29f, 0x6d64baaaa72350855d77e30cbb29f, 0xaaa804b7e5bb1ef, 0x85950b2a1905257, 0x46377070cacec8329f, 0xaaa9c596c4bb358, 0x2a354a02d47fe546,
0x239d4a02d47fbb546, 0x155550096c4bb291, 0x8e115dc7948654df6c21bbb75d, 0x151ab203f5e4c14bb891, 0x555435676c4bb75d, 0x8195b570ea4878c2, 0x36aa377755539f1baa9536e6bbb8c2, 0xaaa86a96c4bb1cf,
0x15550096c4bb11a, 0x2aaaaaaa1d954a7cabf21dd90b1cf, 0x20b2a9550f9523dd90b291, 0x42ca804b7e5bb1cf, 0x85950096c4bb291, 0x168b255954a7c02291, 0xcaca804b7e5bb1d3, 0x2594d2fb542bfa50b358,
0xaca804b7e5bb1d3, 0xca804b7e5bb1cf, 0x1950096c4bb11a, 0x195016c4bb1d3, 0x2b2aee02a63bf96dc1db, 0x175d57f90ea86ec6bac1ef, 0x17595bf90eaea946bac1ef, 0xca804b7e5e1cf,
0x815950210966e1db, 0x2eb2aa3b0ea9a96dc1db, 0x2eb2a7b0eaea946bac358, 0x5d65410eaea94e3bac1ef, 0x1950096c4e1ef, 0x83055555006c4e358, 0x42caa8037e5e1f4, 0x42ca80b7e5e358,
0xbaaaaa9877f57de6a36dc438, 0xbaacba461f0544c438, 0xdaaaa8037e5e438, 0x9d9baae816c4e610, 0xecaa8037e5e613, 0x125e740ebbabfac98275d, 0xd9baae816c4e610, 0xcaa8037e5e1f4,
0x21cc752805438, 0x8b5a8555d204f6e724ac261, 0xbf655e0f7e5e7f6, 0xfa5552d48c0ac878, 0x7655e0f7e5e891, 0xeca80b7e5e5ee, 0x112f2d6801613, 0x416eab3aaad30db8c26e2bac7c8,
0x416eaaabaaad359a8c322bac7c8, 0x655e0f7e5e358, 0xca80b7e5e1f4, 0x45ad4fd55fec09edcc0ac261, 0x17eaaa9e41ec4e261, 0x855425591e83a6ac358, 0x17eaaabc1ec4e261, 0xeaaabc1ec4e261,
0x5545b70e99c2cbac358, 0x1555016c4e261, 0x1b95016c4e1db, 0x195016c4e1f4, 0x9e355903bb358, 0x5a0dae9e8652b4346c, 0x24ecac80fe5bb46c, 0xb4257d5cee2f451b610,
0x2a397b2b767059b0c9ebb611, 0x642f652168d4675d, 0x76567c13e5bb644, 0x56597b2b76708595debb7c8, 0x250400162b7f6, 0xad612f656ece10a1debb7c8, 0xecac80fe5bb7c8, 0x49d95906144bb8c2,
0xecacda8a144bb8d9, 0x1532f55564b3b33aa1018dc, 0xecacf8a144bb8dc, 0x1d95906144bb8de, 0x93b2a16542018e5, 0x10751aa1d5448e8, 0x4faf77d6cca86ab32fd52b8ea, 0x98b5d2b54038eb,
0xecacda8244bb8d9, 0x193f67764ab3aae95db2ceb90e, 0xecacf9415540bb611, 0x433cb65676406e6a6bb911, 0xecacf82640bb611, 0x10190ca66741e828ea, 0xecacf8244bb8d9, 0x98b5d02ba05911,
0x1d95901c4bb90e, 0xcacf8244bb919, 0x195901c4bb410, 0x4d25de54b32172ea3bb46c, 0x8ae2db2a2def451b91d, 0xeca9c50be5bb46c, 0x25a8d5054e908f1920, 0x24acaaa965576ce6bb2ab2f91923,
0x9805d7555b3b69087a192c, 0x3a5acaaa965576d2bb2aaab65592d, 0x1d9538a144bb8dc, 0x9f642823d7c0b930, 0x2041caee810e425cde958, 0x77656576574103f4aadbb930, 0x32955d0aaabc8edc1212b958, 0x3bb2b2bb2ba6a0df6adbb96b,
0x150aabcbed89df6adbb9a2, 0xeca9c13e5bb930, 0x22d5754955d51d6196b, 0x159555772856543ddf0ceb9c6, 0x3afd95bb358fbb230ceba24, 0x1d9538244bba24, 0x20d0aacadaad7d995a44, 0x24eca8b0b2e5bba44]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0x24eca8b0be5bb8c2, 0x420dbb5370db54bfa2ba4b, 0x7654b085f6fbb757, 0xeca8b0b2e5bb757, 0xdda9bad333be5bba44, 0xeca9610be5bba4b, 0xeca8b0be5bb46c, 0x17d9516144bb757,
0x1d9516144bb757, 0xeca8d20be5bb8c2, 0x2042a515542a01923, 0xeca960be5bb8c2, 0xeca81fe5bb7c8, 0x1d555092a153095448c2, 0x1758afaaaad2aaaa87b2a3fa8fd, 0x1d9503e40bb92d,
0x32b1d42be13ca947a5cbe930, 0x1d9503c4bb913, 0x19503c4bb930, 0x75555ed0be5e738, 0x24ecaa521347aa777, 0xeaaac830be5e578, 0x6c3aa87a5eecc4ac590, 0xeaaa8b0be5e46c,
0xafe80e7c578, 0x810af8572baa01590, 0x810aa865b2baa01738, 0x12f5555e6e43aaf5b39f6dc891, 0x6cb595534a5a854e9394d, 0xeaaa81f2e5e9a2, 0x2baaaa1990eb4a76e4e589, 0x74155552a5096ebac6d5,
0x1b07d76fbe9b6a5ac20f, 0x1b08eaa0083bba11a24, 0xeaaa803fe5e589, 0x21575555e6c60b6e4e1c6, 0xeaaa81fe5e1c6, 0xeca81fe5e46c, 0x5fd5e47cbac589, 0x1082a50aab4a0a2cbe5ee,
0xceaaacb424e40ea4b, 0xb870524a5a9c2d1ac2, 0x3eb9959555694fdbb1ccbeac2, 0xceaaacb42e40ea4b, 0xeaaacb42e40ea4b, 0x1055552aa940ad1ae4, 0x1d5559014e40e6f2, 0x1d555901e40e04e,
0x1d5551424e40eae8, 0xb6d561595556a84fdbb1ccbeac2, 0x1d555142e40e8fd, 0x1d55503e40e590, 0xa561a8d4dc891, 0x85950b2a0e4494d, 0x12d5faf2aece839a2, 0x1d95bd72acaca95263daaa4b,
0x80f675a1847d7a4b, 0x9cb59d93d72e85c36dd7ac2, 0x9deb4aa91c4aaae8, 0xeaaacf81cd42e6f2, 0xeaaacf82542e6f2, 0x7cbd555680dc1eac2, 0x1b096a0083bba11ae8, 0x1b097ab26b2acae83a4bacae8,
0xeaaacf8244e8d9, 0x1d555901d42e6d5, 0x1d555901c4e04e, 0x1d555083c4e1c8, 0x1d555034c4e33b, 0x1d55503c4e04e, 0x1d9503c4e1c6, 0x275b6fbfab87bac1c8,
0x8d4bbdd3c0e33b, 0x46ab263eaca9a90be46c, 0x155503c4e12c, 0x19503c4e1c8, 0x228e92b27c, 0x5d6760d8ce6d336233b, 0x4000005ccaa85552a1950a9610a632, 0x8556418d365bcbb6d5,
0x6655642adbc256f2, 0x5a5d54a5407777, 0x2155937554dafa98c5ce8b6, 0x2dd2aa52ba11e28d9, 0x10aac831a6c0cbb59a, 0x89f50aaeae8016d5, 0x10aa8b1a6c0cbb59a, 0xaac8319f40cbb8b6,
0x210211c5528d9, 0x21551630c0cbb8e7, 0x921ba10da2921, 0x1b75593b35aacaca846afa2ba19, 0x1b7559f5dbeb86555462b56f, 0x215590630c4bb15f, 0x2190a9da9df54d56562eb3ab, 0x5215d550acaaec9bea9aea47156f,
0x402ebaaad9db484f3bb6ab, 0x215538a30c4bb3ab, 0xb824aaba74aec8c0b3d9, 0x21551630c4bb3ab, 0x2ae005bb3d9, 0x12a86a6c0cbb56f, 0x2a52525296259a, 0xdbaa94295d528a2b632,
0x10aa86455d531a40b6ab, 0x9565405372b3bb6bf, 0x12aca80a6e40bb757, 0x492ac82a64c4bb75c, 0x956415372b3bb6bf, 0x82feb26e0e94b60dcbbb75d, 0x9564d4a6e40bb6ab, 0x12ac82a6e40bb6bf,
0x9564d4a6c4bb6ab, 0x12ac82a6c4bb6ab, 0x12a86a6c4bb6bf, 0x124aa1654201757, 0x10aacc8aaab2aa02175c, 0x2b65dbbdf5b4faee6bb778, 0x12acc8d0c4bb778, 0x4ab2e9b3aa038dc,
0x10fe5857766756437b32aa73bb611, 0x10e1a992aa5eae12ceb8de, 0xbd3e5857766756437b33273bb611, 0x2559050c4bb15f, 0x12aece8554ad0b2dfbb246, 0x2bb3a552eae8f2bba54bb611, 0x892a8687a6bb246, 0x12a8687a6bb246,
0x2550d0c4bb246, 0xbc8b1bc944ac3ab, 0x32f259f56ec6bac611, 0x224244c8e7, 0x10aa8a4a6c4e8ed, 0x10aa86a6c4e425, 0x5a50a55ad047aa878, 0x4b0a9543aa90466aa878,
0x1b75508c72b2aa021738, 0xdbaa84595955302ac738, 0x1f15c2ab24acea924abe43a, 0x2e1551490e40e43a, 0x21551490e40e738, 0xefce9333a1aaaaca828dc, 0x1f15c2ab252acea926be5ee, 0x2e1551490c4e43a,
0x21551490c4e5ee, 0x21550d0c4e04e, 0xa9a38c16dc425, 0xa9fabc83bac589, 0x200d521aee82738, 0x2550d0c4e246, 0xa9ed144e1ef, 0x159030cc0ce739,
0xa8092550ba190575c, 0x255160cc4e1f5, 0x25516144e75c, 0x2559014c4e1f5, 0x255901c4e75d, 0x25503c4e8ed, 0x5f6c4aeca85525bb8f6, 0xac831a6c4e1cc,
0xa8b1a6c4e43e, 0x56565865fbb15f, 0xac82a64c4bb782, 0xac82a6c4bb15f, 0xa86a6c4bb1cc, 0x76d4b3ea946bac6bf, 0x8d5649d595050be46c, 0xa86a6c4e1cc,
0x25f02dfbe81e6bf, 0xac8364c4e6bf, 0xac836c4e6bf, 0x15016c4e70f, 0x15906144bb710, 0x1d75572c2103e739, 0x1503c4bb710, 0x11aac85595050be46c,
0x15503c4e3ab, 0x1503c4e3ab, 0xc8f1a96c4e43e, 0x67470fa6c4bb46c, 0x1d5537d35754c77f24b739, 0xdaacacac8fd5dd5be73e5f4, 0x36ab32aee0aea9664a31b75c, 0x490a945953f0ad1757,
0xeaaeec8fd754b3e6bb5f4, 0x7557477a6c4bb5f4, 0x55743fa6c4bb75c, 0x755741537e5bb8b6, 0x82b2d0bba98ec33e8ed, 0x42bbad0bba6c33bb43d, 0x520ac9a12878f6, 0x9dddacb4212856318fd,
0xeaae82a64c4bb8fd, 0xeaae82a6c4bb8b6, 0x124c2f42018fd, 0x1d5500a6c4bb90e, 0x1dd92e82ff2ba0191d, 0x3bb2155b79955d549e57c0b8ea, 0xa9fa52aa9d09e5576fbb920, 0x3aaa1010c0cbb92c,
0x556b2aa1284f5955576cbbb970, 0x1d5508087e5bb7c8, 0x2a4e8553a13c5cbbb8ea, 0x3aaa1010c4bb7c8, 0x2b7b512aa11d46920, 0x82aa82a10f5ea1552b92c, 0x53aab3f6aba0e54613bb92c, 0x82aafabedb87bbaef1b610,
0x3aaa010c4bb5a4, 0x46ab6ddba4e6bb610, 0x9564149fe56c5, 0x557477a64c4bb610, 0x557477a6c4bb7c8, 0x46ba4e8537e5bb90a, 0xaae82a6c4bb75c, 0x155d050c4bb75c,
0x2aa010c4bb5a4, 0x74e466aea9645bb75c, 0xec837a6c4bb776, 0x1d900a64c4bb75c, 0x1d900a6c4bb7c8, 0x21755b77ba500389e, 0xc837a64c4bb46c, 0xc837a6c4bb11a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x1900a6c4bb1d3, 0x32010c4bb43e, 0x4f64b54e6ec4ac46c, 0x4f64b5e6ec4ac46c, 0xdd8ef042bac46c, 0x7ecc72eec4e5a4, 0xce82a6c4e62f, 0x19d050c4e25e,
0x32010c4e776, 0x42b2b2b321950956e771757, 0x7477a6c4bb11a, 0xe82a64c0cbb757, 0x4c7aa285dd4b7a54e8a2, 0x12e82a64c4bb43d, 0xe82a64c4bb138, 0x12e82a6c0cbb56f,
0x12e82a6c4bb43d, 0xe82a6c4bb138, 0x1d050c4bb138, 0xd9cf895281bb43d, 0x3a74eccea80756f, 0x5433b210a96bbbf27508, 0x9602ad0541a76ab, 0x43853ab33b32152d743ade6d5,
0x7552aaaaab2b332152d656460de6d5, 0x2a9559559590eaa9f2b2a7de1da, 0x106f0c4bb1da, 0x21e528fdfd96b508, 0x22dc1a9dababaa85ddae1d5cc9afb42f, 0x9da494940242935ee, 0x4107d50920f572936d5, 0x4ed2f4ad4ed44c85fbe550b5ee,
0x1080861fcbb42f, 0x191f55eec03b2b2e0dbb5ee, 0x21010c0cbb42f, 0x10d080866ebb5ee, 0x9d929257544ca857be936d5, 0x1080866ebb5ee, 0x4ed20006a7d52aaeb740, 0xb87d54eae826b2b3a3abbb740,
0x21010c4bb42f, 0x2010c4bb43d, 0x101d9559915dd7dcaa2bac5ee, 0x837a6c4e5ee, 0x52b2d6b8ec33e710, 0x6ce7da1d481ac740, 0x100a6c4e5a4, 0x106f0c4e740,
0x201ea7ea8f1757, 0x4f9512a1d574e95175c, 0x3a10104c4e7c8, 0x85b9f995d242a7aaaa8da11841, 0x210104c4e61f, 0x401652c89551756545a82841, 0xd94a925754aa0ca857be936d5, 0x82753f26652038a2,
0x1264d465d53b52aeacab5d6547a19918a2, 0x21010c4e42f, 0x2010c4e589, 0x210c040ce6d5, 0x42a108c044e6e2, 0x42a10c044e78e, 0x4a10c044e841, 0x1508463cc4e6e2,
0x3eab3a6ce9a57628a2, 0x2a10c044e1fb, 0x7c2ab320da8ba3be6e2, 0x210c044e191, 0x250608278b6, 0x1d9d500c4e841, 0x400000286b2d5f9c4e8de, 0x1d500c4e182,
0x118601a281de2e1, 0x32100c0ce7ca, 0x32100c4e8ea, 0x921ba168390a, 0x2100c0ce7ce, 0x2100c4e42f, 0x200c4e56a, 0x200000e0aa484d467ce,
0x100001faa1526fd6dd752590e, 0x40000e4eaccaa8bf6aaeeba99f2913, 0x21a4eeaaaa9376aad7f593d2920, 0xe87b4967564393af29392c, 0x10aaaaaaaa1ad54292aafbb1e0, 0x10000393aaaaaaaa355426fcbb1e0, 0x865d0bbaaaeebeb2351e913, 0x80034497aaab2aa2a55426fce597,
0xb8c197a191dce6d55a6ab95913, 0x40001fcbd55555553fd5426fce1ce, 0x116abaa1bcea8eb972913, 0x100001faaaaaaaa355426fcbb1ce, 0x2a528ee5011e0, 0x4001a2c9d59d5157dcc6b2ae3de597, 0x80034593ab3aa1dcf5d75c0bb913, 0x1b3c0c27cbc8459f2920,
0x21f42ace957d6412935, 0x2000db3cb0aaaca9aa96e74ce35fcbb6fa, 0x21559576be426fcbb1ce, 0x2266de15509b5d6ed546ccbe920, 0x1f7164a81c95ecceb935, 0x921559576bdfaa846b3bb970, 0x1242ab2aed74aa846b3bb920, 0x1242ab2aed74aa84d3bb920,
0x202a1536ab95546cfe5e9, 0x106b64ecaaaa8e5b50c0e970, 0x1b24ab2a1aefaa84d0bbb935, 0x13c2d0a84f2a45ceb9a6, 0x1b24ab2aed55aa86450bbb015, 0x4d5b2765555472da865be34d, 0x40d93b2aaaa3856d4fa5bbb35b, 0x1242ab2aed7aa84d3bb015,
0xb830979790e8135b, 0xea8f2aaaaa2abadc846b0bbb721, 0x17b0e094ba1d23ecceb809, 0x12f55555554552aa846b0bbb721, 0x12f5555555454aa846b0bbb721, 0x324fa9baaaa38545db52ceb920, 0x193c09507935, 0xad83ceb0037a859555030,
0x42ab2aed7aa846b3bb015, 0x42ab2aed7aa84d3bb030, 0x42ab2aed7c84d3bb030, 0x22ddcb3f50a8097e441ce, 0x253b5555555165757dc6a73e1db, 0x7555555546a98c6b3bb1db, 0xa8d72cfd42a2a54bf26e1ce, 0x7555555546a98cd3bb1ce,
0x8061555953552de9b99cd3bb1db, 0x42ab2aed7a4d3bb030, 0x75555555473a952532bb015, 0x85565437a4d3bb015, 0x1000031aaa50dc6e281030, 0x13f49dd08a3bbbd31ddce9a1ce, 0xcbb81e540184ea550b1db, 0xd972b2b2a1babadc846e2bbb352,
0x89705652a1bd32a90ce9a441, 0xe9e14cae843ca42752aaeb1db, 0x278415d5555d1bcfcae354cbbb24e, 0xeaaaca86ea55508c0bb1ce, 0xeaaaca86e95508c0bb1ce, 0x1d012765555472da84b4e24e, 0x6c351df8e65427fe9565740b352, 0x3213e90aa8e53c2ae2597,
0x12765555475aa84b0cbb352, 0x1500e59076c5, 0x1000b0b7176555541faa84b0cbb6d2, 0x101652a8e4126fa, 0x153c206554f99246a6b721, 0x755565437aa8464cbb352, 0x1f275555555435aa84691be279, 0x27e93b2aaaa3ad5425dcbbb34d,
0x24eaaaca86f5508c0bb16c, 0x1b121d55565432baa842691bbb279, 0x1d2f5555555435aa84691bbb34d, 0x13edc5d5d91caeb772aee31bbb57e, 0x5dc959b7156557546155a854691bbb5f4, 0x100f55565430faa846e5bb2c9, 0x807aaab2a1bd57546e5bb5f4, 0x100f55565437aa846e5bb2c9,
0x201eaaaca86f5508c0bb2c9, 0xeb9a4e800212b57e, 0xeaaaca86f5508c0bb16c, 0x7555654374a9464cbb29f, 0xeaaaca86e9528c0bb1ce, 0xeaaaca86f528c0bb16c, 0x1d52c2eacacabdf5dd4b2a5b79a1ce, 0xeaaaca86f5281bb16c,
0x10aaca86f5281bb1ce, 0x800345853ab32aae1cf6f43bb29f, 0x203000028d3abb2af752ce85d20a2c9, 0x80c001a2469d5d957a5cddcee94bb2c9, 0x85aed565555c399caba51e4, 0x80c0000a34ea94faea5285d20a34d, 0xeaaaca86f481bb1e4, 0x10aaca86f481bb015,
0xeaacaa9295281ac29f, 0x24eaaaca86f55081e2c9, 0xacaaa8d5318c0ac347, 0xeaaaca86f5281e29f, 0x10aaca86f5281e1ce, 0x10aaca86f481e1ce, 0xaaca86f481bb29f, 0xaaca86f481e1ce,
0xaae86f481e1ce, 0x12f55655545d847233bb2c9, 0x12f55655545ac7233bb2c9, 0x75554586ca93bb347, 0x5f3ab1cbcbb349, 0x855555545acd3bb2c9, 0x24ecaae8a71762349, 0x5d4552a955656547dd56852a94e1c7,
0x97aabaa1b8d573690cbb1c7, 0x22d5424aa842baee30fb1fd, 0x55574371bc64cbb1c7, 0x4e5a8d526437b1ff, 0x2e1d5674551ae431bbb2ce, 0x170ca1552f555721dcbbb34d, 0x3aaaaaaaa28d57365bbb34d, 0x890eaaab2a4dcd846e34bb352,
0x87555555517e56fa94bb35b, 0xaaae86e378c0bb1c7, 0x1555d0dc08c0bb34d, 0x556555451aaca70cbb35b, 0x42aa1d5573a71bbb416, 0x10eab2aaa28d573a74bb2ce, 0x10eab2aaa29d73a74bb441, 0x85543aa855ca71bbb416,
0x21d56555451aaca74bb2ce, 0x1555d0dc081bb2ce, 0x155d0dc081bb35b, 0x235426fae437b441, 0x462dbbba265767654da10a551, 0x8000028b6eeeaaa8fea773b2a557b29a551, 0x10b2ba1a955721dfbb441, 0x5557434be6c0bb1ff,
0x1000064ecaaaa8e155054e551, 0x235ab49dd0b085cda10a56d, 0x4593b2aaaa38cd56e2dfbb24e, 0x4000f0b2aaaa39556e2dfbb24e, 0x21d555555430aad84694bb352, 0x8597aaaab2a1bebac6e30cbb244, 0x46753ff402da2551, 0x97aaaaaaaa19556fae5bb244]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0xaaae86978c0bb1c7, 0x1555d0c38c0bb244, 0x216574352aae434bb2c9, 0x855470aaae434bb34d, 0x42c39955d55375c372b2eeb0a352, 0x21615eaacaa9baeb9d51dfbb352, 0x4bd55d5b4a95573aa34bb352, 0x5557434be45bb1ff,
0x216574352aadc54bb1ef, 0x855470aa86ca74bb24e, 0x406c2bd5d55375c37b3b610a2c9, 0x21615eaacaad87aeb7f51dfbb2c9, 0x4bd55d5b4a9556fea34bb2c9, 0xaaae869781bb1c7, 0x1555d0c381bb1c7, 0x155d0c381bb1c7,
0x89f257643c9b2e3c1ef, 0x2b2aaa3eaa9e93e1ff, 0x155d0c381e1ff, 0x372a1bfec4de244, 0x15950c381e244, 0x15d0c381e24e, 0x2abaf4da9645e2c9, 0x5575e1a94d3e2c9,
0x10000006842ad14f6f5229a2ce, 0x11f564376a6434bb33a, 0x159501481bb15f, 0x15950481bb2c9, 0x21743ac2ce, 0x4a2b4f6f43e33a, 0xaae80a645e347, 0x10752806aa50434d,
0x1555d01481e261, 0x155d01481e279, 0x155d0481e347, 0x7ced96a654a91a352, 0x15d01481e279, 0x15d0481e358, 0x5575437a9645bb35b, 0xaa8437a9645bb416,
0x5ed43b2a975229a416, 0x19243287441, 0x15086f5281bb35b, 0x2a6eaaf54b947cbb445, 0x15086f481bb35b, 0x15086f481e445, 0x4000037f2febbab9525bb57b, 0x2a10c381bb57b,
0x1550876681e57c, 0xaacaa965581ac599, 0x1b00865209ece59a, 0x101548aa90042d159c, 0x2aa10c381e599, 0x150876681e57c, 0x6e5540a867645e5be, 0x24dcaeaca6edee5a6b32e5d2,
0x2a10c381e57c, 0x3200ea53599, 0x2f6a2fff9d23a5be, 0x2000000d04ea6547a5dd, 0x36a2b7ef43e5be, 0x129cc7282935e9, 0x6d452ef43e5ee, 0x2101481e33a,
0x210481e5be, 0x800ea8b507aa75ee, 0x17cbbab7545aa9f2ab625ee, 0x475beaaaaeceaedaabc8b0ce5ee, 0x4000480b855576754eed55e74f0ce43a, 0x2a0c2381e43a, 0x292855250875ee, 0x2a0c381e2bc,
0x20c381e5f4, 0x44fff8d469a605, 0x4324cb7ee5469a610, 0xae87f481e611, 0x15d05481e623, 0x15d0681e62f, 0xb9c1fa4805632, 0x1503f481e639,
0x2a01481e610, 0x2a0481e63a, 0xe87f481e5ec, 0x81fa45ce611, 0x1dd30abcc7508255516bf, 0x103f481e639, 0x201481e5a4, 0x20481e6bf,
0x2e1420aeea82b61064ea52b6d2, 0x2150861f05e6d2, 0x150861f05e721, 0x3aaaba759b2aaa41cbb171, 0xbd63a8522986d5ce6a4cbb77d, 0x3aaaba7597aaa41cbb16c, 0x3aaaba759b2ca41cbb171, 0x103d6755f4b6ee6ef3e6a4cbb29d,
0x3aaaba7597ca41cbb16c, 0x5c0caaaabaee8dd3eeae2bbb244, 0x3aaaba759b2ca45bb171, 0x8301e14a86a244, 0x4b2aa5dbfd9540bb29d, 0x400052a7d6eb2af, 0x3aaaba7597ca45bb16c, 0x3aaabab97ca45bb16c,
0x3aaabab97bc2cbb171, 0x11bc2b2aaae1ceaae83bb424, 0x2f183d955927764f2ae2bbb1db, 0x3aaaaaaaae5ec9c62bbb1db, 0x75557572f901bb16c, 0x8557572f901bb16c, 0x7435fd38e2b171, 0x10aae86f901bb1db,
0x12f5555654559d53140e1e4, 0x215955514ef54d76e5bb261, 0x42aaaaaa2eea9aec0bb261, 0x80a42aaaaaa05ecd7aa5e1f5, 0x42aaaaaa2eea9ac25bb1f5, 0x42aaaaaa2eea9ac5bb1f5, 0x23e55649dd715c324c, 0x403d95595357ebb9a8a4ce17e,
0x2155555577eebac5bb15f, 0x8557572f05bb015, 0x149a5905407e15f, 0x10aae86f045bb16c, 0x10aae86f05bb015, 0x74379fc3ac17e, 0xaae86f045e171, 0xaae86f05e1ce,
0xeaa9baa8577901bb1e4, 0x8575437ca45bb1db, 0x10aea86f045bb1e4, 0x215086f045bb16c, 0x40000617f5cdcea8fcaa29a1f5, 0x855a129fd229a24c, 0x215086f05bb1da, 0x7c379fc3ac1f5,
0x15086f045e261, 0x15086f05e24c, 0x22d24c8554aae4cbb29d, 0x21d5674551da41cbb2a5, 0x807a9417aa504270, 0x75575431d364cbb139, 0xeaaea863a41cbb29d, 0x10aea863a41cbb1db,
0x890eab32a48cfb6e5bb29d, 0x2243aacca8aa30c1cbb29d, 0x8797556654c2a8764cbb139, 0x10aea863c1cbb139, 0x41807a5436e9a1db, 0x206ccaa92706e29d, 0x22400dc77765bbb2a5, 0xeaacaaa8a350c2bbb310,
0xcaa8d145bb344, 0x170abaa9b1f65bbb2a5, 0x85756d23c5bb1e4, 0x24ecaae8a71672a5, 0x403d55559527d4d5fce310, 0x1014929085e1235b, 0x807aaaab2a4fa9a4ce310, 0x100f55556549f502ce310,
0x9d5fe90523a347, 0xeaaaaaaa92302ce349, 0x2a165540f08435c, 0x10aaaaaa875046bb2c9, 0x2155d0c04bb015, 0xeaaaaaaa8b02cac1c7, 0x1d555590c00ce1c7, 0x149c6192832a5,
0x2155590c00ce1c7, 0x80001eaacaa8b50a1bac29d, 0x40000f55655479b21bac2c9, 0x2155590c04e1c7, 0x2155d0c04e29d, 0x155d0c04e1ce, 0x10acaa863c5bb139, 0x10acc863c5bb139,
0x135b0c04bb16c, 0x10a9baa8f046e1e4, 0x42a10c04bb015, 0xa9baaa8b06ac139, 0x11caf631c32f5fce1da, 0x54dd56c29e93e1ff, 0x2159550c04e139, 0x215990c04e1c7,
0x2b1ac0c34aa1da, 0x42a10c04e015, 0x11a997c1a5e1e4, 0x159550c04e1e4, 0x15990c04e1c7, 0x46bab2978726b32e1ff, 0x11a9aba82f06ac1ff, 0x2a10c04e1ff,
0x8d43367c3e29d, 0xbcca95407e2be, 0x1d4aa80832c9, 0x210c04e2be, 0x215063c5e310, 0x805954840aa95349, 0x215061e5e34c, 0x42a0c04e015,
0x15063c5e15f, 0x2a0c04e015, 0x20c04e2bc, 0x155550045e34c, 0x43aca6943e358, 0x12bfe64f21de35a, 0x8e400001329341a, 0x5e90b5cbcf60423,
0x4296a5dc280de35a, 0x12d9293424, 0x5e15dc280de35a, 0x86c7e0de434, 0x17ee813bcc8ce7444, 0x2f0afe680de35a, 0x5e14a680de35a, 0x10f3a1d80de445,
0x1d2ca1d80de56c, 0xb5653ed80de57c, 0x44aca1d80de57e, 0x85fd03baaf7326a5de58d, 0x40ed0d77423aaabe590, 0xa5bfaa658c3736a5de59f, 0x80ca1d80de59f, 0x56646a5de5d2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0xa5bef66b35b1afad42bb5f6, 0x5c16fbb23bbcbb600, 0x65532a15d79ff739d0fa2b616, 0x20275016a482644, 0x41a8d5154616a45021c4, 0x2b2a054ecce70b532d022ca, 0xe9dcabbcbddada84e6549f2eabbb1c4, 0x14a9460002550140e1c5,
0x150aa6ef2ddadaaf52972caabbb14d, 0x1702ab25280d737f29315b, 0x134272c000ca9021c5, 0x200000061564b6fb5b5194e3f2caabbb14d, 0x4000000c35f951ad1ccaa43e50be15b, 0x2065852a1343dde14d, 0x25852a1343dde14d, 0x1d48350715b,
0x15d6a8652aab36aaf1e1c5, 0x4b0a4a680dbb1c5, 0x4b0a4a680de1c5, 0x15899031d6, 0x80ca680de1c5, 0x234800de1ed, 0x12ca680de25a, 0xaca680de2ad,
0x27ceca6ec67de2ca, 0x199d90ec67de2ca, 0x21d90ec67de2ca, 0xdba403d952de, 0x3b21d80de2ca, 0x4a1d80de2ca, 0x200000001d5375ddebcc9c2e2e2, 0x3ebbb2aa11a924bde2e8,
0x1bb345bde2e8, 0x10b76680de2e2, 0x376680de2e2, 0x57fad509b955666d540e2e8, 0x21ca680de2e8, 0xb774958e46a5de35a, 0x4a680de1c5, 0x1bddd2642e72812ad,
0x7468d56e4a6de2ad, 0x7469d6e4a6de2ad, 0x746aee4a6de2ad, 0xe8d164a6de2ad, 0x81566467de35a, 0x8cc74944de445, 0x420a31cbd80156c, 0x75a6f6cc80de444,
0x75ef6cc80de444, 0xeac36cc80de57c, 0xe8d6cc80de444, 0x1d1a2c80de2ad, 0x118ce93444, 0x1341e59157c, 0x238fabb33e1de58d, 0xdb40b52adc59f,
0x747137367de5f6, 0xe8e26c67de5f6, 0x150c2f77a052aafa60a, 0x1dd02680de60a, 0x1d1a680abe616, 0x1d1a680de5f6, 0x176bd20360a, 0xfbdb42a37009ce624,
0x2115c24941ce63d, 0x7decee1bd70409ce63d, 0x11a68209ce644, 0x4292ec7e0de6ab, 0x8ea3c7e0de6ab, 0x47f7bca4d46a916d2, 0x400001afd990db9af8aa0abe15e, 0x11a2c820de15e,
0x11a6820de294, 0x8e3b9c7a1de41f, 0x2e38142d16ab, 0x8d1a1d80de2f5, 0x11a1d80de2ca, 0x11a680de294, 0x1b0116641babe2e8, 0x1b0116644abe2e8,
0x644c8b33267de2ad, 0x808c73367abe2ad, 0x10118e644abe2ad, 0x808b2fa7abe2e8, 0x101165c5abe2e8, 0x2022c80abe2ad, 0x200000006c82aa129ecb6f3a2e8, 0x84e833267abbb2f5,
0x19013644abe2e8, 0x6ce43875c7261cfe41f, 0x1013644abe151, 0x1013467abe2e8, 0x202680abe2ad, 0x10000f7590e11bca91a58d, 0xa81eec67abe6d2, 0x21d80abe2f5,
0x101ec86c4e6d3, 0x8726396467abe5d2, 0x9afa7abe5d2, 0x13467abe2e8, 0xba879165fcaa3a5d2, 0x2680abe2e8, 0x1164a6de2f5, 0x83a55666c4e5d2,
0x92aa1edac8cea53665, 0x22c80de665, 0x6c7e0de6d5, 0x2680de58d, 0x100000c70ea3457721, 0x46aac8408457742, 0x2f90fbe56cd778, 0x13c21d94a9377d,
0x11e1d94a9377d, 0x21d94a9377d, 0x12c8528d46193782, 0x1b31f2559d50964a78c, 0x1b0baaa559d50964a78c, 0x7ce75081e4a78e, 0x197354321595d08564a793, 0xd9f421d92193795,
0x5333761d9219378c, 0x4075aa15dd087c793, 0x833761d921932e2, 0x9c75f36c2670ced79d, 0x2d04761d9219379d, 0x5fa39b7ea74ed7a5, 0x65f43284d46193782, 0x104761d921932e2,
0x9b633fded795, 0x29f137ea74eba79d, 0x21557737086547e77a2ba7a5, 0x80002d3215243a17b7dbf4d9aa7a8, 0xa7ce1d929320d, 0x11b8a1d929326a, 0x148a1d929320d, 0x836a6840ca62e2,
0xbc84b21dd14d4b6178c, 0xde8215959509ca2aa793, 0x21695d20079d, 0x11a1d85293793, 0x11a1d929320d, 0x21bea74ed793, 0x21d92937a8, 0xc870c3675ed7b1,
0x20575525524577bb, 0x21f19daac840463d17ce, 0xc872ad87c63d7bb, 0x20296541769937ce, 0xb953a9bb011a7d6, 0xeb4e9bb011a7ff, 0x1548009809, 0x12ca9bb01325a,
0x215590953eaa1d5d80c, 0x11e9bb01325a, 0x2355523ac577ff, 0x23c3b01325a, 0xd833edb823d7b1, 0x2551ab2094e44821, 0x1061d94d1a821, 0x168e10ca1ba836,
0x20c3b011a7b1, 0x2e1c30879808, 0x119cf632beced80a, 0x5a1d8993841, 0x9e1514dc2067eb85c, 0x20e810edc215f2d85f, 0x100143b619550ab860, 0x21d8993841,
0x43b0132ca, 0x14980e192b7b1, 0x41610bdf2eeab85f, 0x4000003c8643e0aefbadeea9a886, 0x4175c72f7e0ad4a188f, 0xe8f6a48caa73886, 0xe8f6a48ea738a1, 0x1d02a48ea738a1,
0xe932a496738a3, 0x100000000cea0c94c3d8c2, 0x2000006a2cbd83df2eeab8c6, 0xeacea496738a1, 0x124aa486ab8d9, 0x10c2042784208fa, 0x211fea97ed6dd764ef3568ff, 0xe8f6a48c3d38c6,
0x40b9283fbfa0ab90e, 0x8a3b5d49b853b2615f9753d913, 0xe8f6a48cf38c6, 0x1d02a48cf38a3, 0x3a0549013913, 0x1d02694d0b91a, 0x168706d91f, 0x1d0269cb0b920,
0x37b3aadd9d5011a664, 0x106f1a658dc370b187, 0x3a04d010b187, 0x20c0219d90987f2a2d9d9aa73a, 0xace8a548cf392d, 0x834b864a6cc8474aa93b, 0x5eb3be7308e5ecc539c334, 0x14853214ea8bd296b,
0x92a5370a5654a3eeaa970, 0xace8a68cf3334, 0xee8a68cf3334, 0xa920fc006ad692d, 0x2354a4a9474c972, 0x9a013b0268e47398f, 0x9a013b0268cf398f, 0x8685b6946d4d9a6,
0x13b0268cf398f, 0x20374997f8cf39b2, 0x1055996d62c9c8, 0x406e817f8cf39b2, 0x80dd0268cf398f, 0x101eef639bc7a2de9c9b2, 0x1d0268cf3334, 0x3a04d01398f,
0xaec7d5059ca, 0x5fb2b2a65809ec9d0, 0x11a6580fc9d0, 0x46aeab97b30ff453a9a9ff, 0x8d5d572f661f813a9a9ff, 0x2000005856d7214ecb83aba04, 0x56d72f661cb813ab9ff, 0x800000003c849481a19]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x8000000062c84cb0139ff, 0x11642658cf3664, 0x20000001a455481a04, 0x22a4cb013a43, 0x234cb013a44, 0x800000f0ec2a0cb843aba48, 0xdad2a0aab813aba85, 0x5ed6952acc9c13da20,
0x234d013a85, 0x84075d91c20abd, 0x2083c903ac2, 0x209f450aaaaad4216aac9, 0x23b8cf3acf, 0x477013876, 0x4d0138c2, 0x92f046d9d5,
0x540acaa8cf3ad8, 0x21dd55f4f3ad9, 0x23555eccf3ad8, 0x23555f4f3ad9, 0x15280deae0, 0x4d55595013ae3, 0x1016556543083d5951ae5, 0x2badd955375013ae6,
0x209c0ae8, 0x16ecaa9ba8cf3aeb, 0x15084d653aec, 0x200d45ae8357aee, 0x201740c2795d52daef, 0x5c04cc80993af1, 0x29952f56df4f3782, 0x5a05096412a993795,
0x847492905ae5, 0x845ecb5203af2, 0x3a59d5f4f3434, 0x4055f4f3ae6, 0x855a9ed4cb61aeb, 0x7c1ab86a15094ca3baf4, 0x2d2aeab8a73aeb, 0x202d0bb26ff732b6e7dd2af4,
0x1f6a6555e5a73af4, 0x1f6a755e5a73af6, 0x33b3e731a46baf7, 0xcecf8dfec67b6baf8, 0x16a755e5a73af6, 0x2d4eab8a73af6, 0xce9dccc8554ecdfd65f72dd59aaf8, 0x1d3aaf55fcfa0af8,
0x42eab8a73af9, 0x6dc2ef32be1f9b97dfca9aafb, 0x4601b8f95977cceedafc, 0xbfac3f2af2f2eabafc, 0x3eb5eab8b3423, 0x2b5eab8b393a, 0x2b505a5afc, 0x40abbab8b3b06,
0x10ad0aacaa95253b11, 0x800000304c677535aa94c3abb45, 0xd9f4aba344abb50, 0x4d1865a9993820b57, 0x856956554a92ed944, 0x1142d2acaa95253b45, 0x20742ea975628655b5e, 0x871995fee555e5c32eb5e,
0x17d487a94fcaf4eb7a, 0x5e0aa0a943d2b7e, 0x15a8d516a28022b8, 0x74042ea8d53c20047df, 0x104ab1c02c21004b8d, 0x203f655473abfebcea8574036b601ee, 0x81c0aeab8b3357, 0x249546a9a8255b53515d4fca5575b51158,
0x2101f0c2003e01ee, 0x3e32eac96357504a95dd9f95e3112f, 0x1512aa6a0cd6d5beea7e54ddabe12f, 0x174806148e10214b, 0x171da0c321df753f7f4bfabe158, 0x895535066b6adf753f7f4ddabe12f, 0xe8d1ca41792bf5b158, 0x552529a54b52032b8,
0xdf8b59432d49b495b2d0, 0x54340aeab8b312f, 0x1906196a854fca97f32d0, 0x40aeab8b32d5, 0x40752eaa85ea02e6, 0xc810559d3b5508602e8, 0x2d5d9d0aceeaa85ea02e8, 0xa93b3aad1acab572a2b2e9,
0x5c0a85075917a2b357, 0x2616a075521bd4876400273, 0x102b2a9595bd4eacacab57a2b11d, 0xdf995fd5f55fcab60273, 0xdf995fd5f55ed4aa511d, 0xdf995fd5f55fcaa5273, 0x7c2eab86932d2, 0x8ffa109bea94c3ab2e8,
0x56a9016ed2e9, 0x1006ad5528c20576, 0x7c2eab8b32e8, 0x49ddb71bea946e5423, 0x1dd0a754a552ed581, 0x118cf907587, 0x3a4caab8b35c2, 0x1297656de577542a55d1e60b,
0x1d7deab8b317e, 0x8fa4eab8b325a, 0x3a4eab8b325a, 0x235642ac83d2423, 0x1056ea71f7556572adf4dd9fb581, 0x42eab81b3581, 0x42eab8b360b, 0x22abbb75d7d4c69d90b60c,
0x22abbb75d7d4c69d9360c, 0x24bbb75d7d4c69d9360c, 0x24bbb76fd4c69d9360c, 0x169e6757f9ff95160d, 0x5dda2a9a839360c, 0x2ed1554c5f9360d, 0xce972bee170caced618, 0xa84935d460d6ee,
0x19592ceae13caced618, 0x2eed155c1ced618, 0x1084c97954a94a4b79f, 0x5e0215d950a87e46a195957f37a1, 0x821ebb3b21c9ea9937a2, 0x2eed155cd7937a2, 0x400d54dcef36beafe993e7a3, 0xabbb7ceae3cede7df,
0x5dda2ab839360c, 0x4137953bedfa945760d, 0xb9c3b255508641281944, 0x210f7401993, 0x5f5a2ab835537ce, 0x5f5a2ab83937ce, 0x55767cbbf94aceaba95, 0x75a2ab839360b,
0x1371ab6790aae9c147a1a96, 0x9e80fa503ad9, 0x4dc6a86e55779f1c85263d33da96, 0x1f701b7a5de406eee7660ae2, 0x2e021b955de7cae7f7e6fa7660a96, 0x1070dcaaef3e573fbf37d3b3b3a96, 0x2b57790dc2ae17d3db3a96, 0x108bd9005ae2,
0x169c0006abaf6, 0xf8a02c9c05a9ab06, 0x20b6caa44db11, 0xb8fd5b22415384b45, 0x2e30368542b2b32e9d5734b45, 0x2303d42b3b365d570db45, 0xb8cf5590a655ab3fefdb7a, 0x2e33e4ef4fcfd43ab51fd9fdb8d,
0x2e33c08542b2b3363f750abb92, 0x2b1d6564dd55bb7, 0x4f0150a9dc8c6550abb92, 0x40f50a9dc8ca70dbb7, 0x2102568543ba3b0eace9abbd, 0x81ea1718c2a70dbbd, 0x119e78d43bb363fb0abbf3, 0x10aac9fa87ec633d750dbf6,
0x8c7a64fd43a76319eba9fdbf6, 0x467c99cfcfd4276f1cbd9fabbf7, 0x47a52a1718ca350d80c, 0x8f02a1718ca350d80c, 0x81ea1718ca350d80c, 0x81ea1718ca70db45, 0x104bd90003b7a, 0x1000001808081b8d,
0x89796b40340bb92, 0x29596b5dab93ebbd, 0x10e809b9c9e085bd4ab6, 0x86c2dd7d575640555bf3, 0x2732a5b55e0eeeab6, 0x6c1f3aaa5caa86951bf6, 0x1b07aaeaa972aba757b53bf7, 0x139952c17822ab6,
0xa81f565bf8, 0x4ae755842ab260de4ab74ebfb, 0x13993c17822498, 0x13993c178213e, 0x139d2c17861498, 0x21c985d552a15953c2075c, 0x4375b53f495654dc65f36a26d, 0x1bb5955482bfa5fb426d,
0x95dd56423a4fa1bfb, 0xda40ab2aaabaa584f2bbfd, 0x1390e0afe86126d, 0x956555209874be1b8b, 0x1390e0bee8611a9, 0x2721c11e86126d, 0xa6555210ced86161a, 0x2721c17861498,
0x103a8b34ea2b61a, 0x12a8523a4ea29a83f, 0x81f64496cae29abfd, 0x9cf920bfd82c04, 0x139f2412d82c04, 0x9cf920bcb575c, 0x139f24178275c, 0x81f4a3f560abc04,
0x7402ece83d00c05, 0x21f27676aa950e8f4ae5c48, 0x41d0193b3b55dd2aaaabc3a2c4f, 0x13ebc0056efdc57, 0x4a90c201c5a, 0x40d390e0bca3dc4f, 0x1390e0bca3dc48, 0xe84e843a1b22abc4f,
0x1390e0bc5dc61, 0x13b3b55d357f4f62c64, 0x2721c11e8226d, 0x2721c178213e, 0x74a696c5d26d, 0xdde80d5abc67, 0x1319960bc17bc70, 0x1319960bc7ba45,
0x26332c1782a45, 0x11ab2aa7f6eb2bf6aaab72bd773b49, 0x20276ebb272aaaac7d32e, 0x9975e5d5a82135, 0x137951420a86d4c32e, 0x9975e5d782135, 0x27aacaa83aa9555529821d2, 0x132ebc1782135]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0x2652c178213f, 0x2f930da0aac6c1d2, 0x2aa63c15498232e, 0x2a60bc154982411, 0x2a63c154982411, 0x11d99f5a9d50573e, 0x43c9979275c3a114ff, 0x3663c1549824ff,
0x263c1549821d2, 0x4e2a5664aefa71f6, 0x263c169822db, 0xe8baaa53db77d52d4ff, 0x9ac54c9aa46c182, 0x1010e9da9555ebba195dcb49, 0x190093204ec9cb4b, 0x41ef4c704d675522cb49,
0x98f4c9aa46c182, 0x98f4c9b46c182, 0x405d90f2abd35e9ab49, 0x98f4c9b4e15ab49, 0x98f4c9b4e17b05, 0x98f4c9b4e7b05, 0x131e99368a0b49, 0x1ddd68b5fdd529ab4b,
0x4c36a65ea77749ab4b, 0x29d6adecabd2bab81, 0x954edce09874be1bb1, 0x98f4c9b563ab4b, 0x105947a8430cabc72, 0x404c66a9555f6f4ac77, 0x83f4a1f569550dc7a, 0x132ca993680ac77,
0x131e993680ab49, 0x131e993682182, 0xb4b28192e3, 0x255d73974b6bd49ab05, 0x2649c13682295, 0x774a5569b4156ab49, 0x263c13682182, 0xa75a0ab9472bab49,
0x3ba50aaddebb6ab4b, 0x3bbb21516abb59abb1, 0x130e4a0bd63a933, 0x276b3b2154aaaa8b4aa73e, 0x130e4a0bc6aa73e, 0xe8332a0e54559ab4b, 0x261c941780a73e, 0x132ca0bc559ab4b,
0xaeeddccaceaaaaa877e0b8e, 0x132ca0bc56a500, 0x1955552ceccaeaae9ca2b4b, 0x265941780ab4b, 0x6cf25eaac77b8e, 0x37b725ebc559abb1, 0x46a3b2eaaac981e9aac66, 0x8b0c85290bc16c77,
0x260bc1780aadf, 0x75c59d459aabb1, 0x25ddd71ace87f47bc81, 0x263c1780abb1, 0x263c178211f, 0x1047bb8e, 0x131e2ac4ec82, 0x1303e3c4e7de,
0x131e3c4e41f, 0x1000001e721c782647, 0x2d390e3c77371, 0x100000000247aaa97ab9c72d7cc, 0x2721c3682371, 0x99e5546e1aa477647, 0x99e55521aa477647, 0x133caaa435482647,
0x26b7807260fdca14e9c7cc, 0x1000001f2bb2aa97ab5c2d7d6, 0x135bc0e5765553babb2a13f0ce9c9fd, 0x12a9226542a0801c82, 0x67540195d994a42ff3b773c94, 0x10333caaa436829fd, 0x2d96aa41c16c94, 0x133caaa43682647,
0x137aaa43682647, 0x137ca43682647, 0x137077436829fd, 0x2e335e96d6676c5c96, 0x131f743682c96, 0x25d52aa95432501c9b, 0x80a9a1548ca92ca2, 0x527d52aa554a501ca8,
0x263a43682cae, 0x4fda5bbf682adc, 0x986dbbf682cb0, 0x1b01d15c4ccb1, 0x32a9d085557766c2ccb9, 0x402d557766c2ccbd, 0x1b132a1550ebd5afa550dcc2, 0x899531adbeba55afa550dcc2,
0x6640cc95a6a2ac293cc5, 0x130da5f682cb0, 0x800d5d4ac293cb9, 0x1132a553f3b35dd05dc4cc2, 0x261b43682cc5, 0x6c990eabac69ccc6, 0x263c3682a13, 0x13047a57e82adc,
0x13b486541e82b5a, 0x8d01955b75359b43fde9c719, 0x9da94ff41e82719, 0x8d01953518777567eec19cb58, 0x13b48741e82719, 0xc96489d4db58, 0x1307a57e82adc, 0x260f4a5828da,
0x27614a5825ed, 0x263ca5828da, 0x2721c782adc, 0x94a552653a1b5a, 0x5212aa7756756474ccae, 0x137ca47482cae, 0x36d17756564533dcc6, 0x137ca4782647,
0x137824de82719, 0x26f049382719, 0x26f0478277e, 0x263c782b5a, 0x21ca383cc2, 0x8301055be34dcc6, 0x9d8c3d2b47ccd7, 0x5e931e4ca45ce0,
0x13b187a047ccd7, 0xe8fc1bce0, 0x1b02ba1054d0bce1, 0x1b1400db9ace9, 0x2f04edde509ee909acea, 0x27630f4083cd7, 0x5209d8a150c95640abce1, 0x433d99e150c95463abce1,
0x25f8cec09bf67cea, 0x219ecc6d0a864aa6eab64f, 0x20c0407ca0ce1, 0x833750cb4213c2cf6, 0x13b0ba046ab64f, 0x41ca9fcb407c2cd7, 0x65432dd50ffc2cd7, 0x3665002bbce1,
0x276174080b64f, 0x835682afb2a81cd7, 0x13b0baa683b08, 0x27617408364f, 0x87dd09540522b6f6, 0x101f17c4db08, 0x1f0603e5f1cd7, 0x2761740364f,
0x13b0a07f76f6, 0x276140e66f6, 0x4000005808081cd7, 0x13b4b421502dcf6, 0x13b4b421507cf6, 0x13b4b42507cf6, 0x8000018081081d02, 0x21b9edff5c29dd1d0d,
0x4373a874214eedcd11, 0x43bab9c210457d25, 0x276968401cf6, 0x118ca10522bd0d, 0x546f6c85d4b86e, 0x276142100ebd11, 0x4ec2842011d11, 0x4ec284101cf6,
0x4ec28401cf6, 0x81fc85d7639, 0x4ec28201d25, 0x4ec2801d4a, 0x263de02d5a, 0x131ed284dd71, 0x263c084dd77, 0x4c781012ad,
0x263c03e757, 0x4cf0801aa5, 0x4c7801bf3, 0xaec60822cedd7e, 0x15980f2dd7f, 0x5522b9c52dd83, 0x1b5b410452dd7e, 0x130000000000581d87,
0x97fc20ab452d1b9, 0x864a508011d8b, 0x2f303dd8c, 0x12fbc8410452dd8d, 0x361c10452dd7e, 0x4042b2593753bbd5a0ad8d, 0x20417409a56e3d1bcabd9b, 0x20c1774b32697fd1eeecabdb0,
0x200000bba59934bf8472ddb0, 0x82e8332693fadeeecabdb1, 0x1b4aac1052ddba, 0x3aa5999349fc172ddb1, 0x105d0427bbb2ee3d0ccabdc2, 0x406d2793782ecdcb5, 0x6d2793782ecdcb5, 0xda4f26f052dcb5,
0x95a153bbc0dddb0, 0xda4f2d5052ddb1, 0x1b49e41052dbb7, 0x2025d3797b53bbc5dcb5, 0x80da5ea77052ddb1, 0xda5ea77052ddb1, 0x41803e8d2aaba3ddc2, 0xa526000ae1d50abdc5,
0x20e1f790aa55e3accddc5, 0x20002b62cabdca, 0x200b5043cdb056b7ba11505, 0x4d7750fe555555aee4dcdcd, 0x4705dd4b2f6a95f0dadfecba505, 0x8e0bba965ed52be1b54ecba505, 0x10774bfdaa55e3ecd505, 0x2080425904aeecfaa604,
0x1077b2cb9c2afb54dd9aab32, 0x1077b2cbfa55e39cdbab32, 0x41c2592b4daa1abda9adc2, 0x81da5ead052d505, 0x4000015ecb2fe90cb1aa636, 0x8414590869f4aaccabdc5, 0x115a52cbdab4daaf550a9adcd, 0x6c62b4a59b75096a7d49add1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0xda5ead0550ddcd, 0x40000701bb2cbdac855f6a6a9add1, 0x200000af6597f0cac9c59aadd4, 0x100000577c977564e75dbadfb, 0xda5ead052d505, 0x20ba95509891eeecabb74, 0x1012fbc84df27f4ecbabb7, 0x2025f7909bdea1ecbabb7,
0x4682e8215e83d55db1, 0x80da5e082ecbabb7, 0x101b4bc1052babb7, 0x1908009ca3, 0x1b4bc1052dbb7, 0x808ab2191ba840accab3a6, 0x80d8e134b82ecd3a6, 0x20000052c85628210a66f,
0x100000245590a9ddd23ecd80c, 0x101b1c2b7052d3a6, 0x20af726eaaaf609eb814b80c, 0x20aebd0b564e3ecab80c, 0x4000015d7a2cac9c729aaa50, 0x15940952db95, 0x87ede1905db1, 0x2d06aac940157dba,
0x10003e7a3eaecddd1, 0x2000020aebd0b564e3ecd80c, 0x41421590abd2a1aaccda50, 0x101b1c2082ecd80c, 0x20363841052d3a6, 0x1781dbfe52c0b80c, 0x20361c1052d3a6, 0x86d940ead5ba68e,
0x41f231ba1b952ab80c, 0x40f26fae5f84352a9a80c, 0x83b95c6bc72ba80c, 0x361c1052da50, 0x43604201b32, 0x81ba9d5a098f3acbfb, 0x800001bfaa34d95954bc61, 0x103b3aaa410157bfb,
0x23307a1c61, 0x64b185d57dd4, 0xb65520a81d57dfb, 0x138e421b7013edfd, 0x9400000002ea6547adfe, 0x12c0cdcfbccacceaea966c0ee06, 0x103b91aa410157e21, 0x4a6f2b216a98ec33ea45,
0x96656420bc351e498, 0x103b5aa410157bfb, 0x41c3332a3f3b0c351bb590, 0x2581e6742d091acdfb, 0x20e199d9935abc351e590, 0xda52129a1dfb, 0x25811cfbccacceaea966c0ee06, 0x40db3b326b50151e590,
0x81dadad50157590, 0x103b5b410157590, 0x404fe639086525d549a5b5, 0x80b65ab70151e5b5, 0x405b2a96bbc3e352, 0x1b1ca8641015723d, 0x1b1caa41015723d, 0xbc1426e6fb6e61b702e352,
0x5a0a9379f73b24d51e498, 0x1b1cb41015723d, 0x1b5b41015723d, 0x1015ba6421302e352, 0x177380b62498, 0x80d86da1098d4e352, 0x80d86da098d4e352, 0x80d86da08f4e352,
0x10000024baab2f60a8b4e590, 0xaec8937055a7, 0x6deec7608f4e0e7, 0x6deeda08f4e0e7, 0xd86da08f4e352, 0xdb9baa641302e590, 0x84dd54b208f4e5b5, 0xeab64b1a40b605,
0x96415906277d, 0x80000f6ceccac2af95d90b809, 0x107d599d99042b60bdce9b3, 0x5e0ba084340ba45, 0x803bb2d584395d93bbd, 0x21599d9904a5bdce9b3, 0x20e1999590c2a1f4eebbfb, 0x42b33b32094b71e9b3,
0x42b33b3208f71e9b3, 0x4000078081081bfb, 0x100001e599d55958395d90bc5c, 0x1bb096410579b3, 0x14941654ec5c, 0x412c0bdd4, 0x8000000060eaa9badcc696cbbbe06, 0x800000006379d9904cb6cbbbe06,
0x4000000b05524204cebe21, 0x32599509d5ecb25bbbe2a, 0x23b9d99047bebee06, 0x800007992cec9b9bcd9577553e2d, 0x23b9d937047bafee2d, 0x100000f3259d95550995d90be38, 0x3259d9550774aa9cbbe38, 0x80000f7db9d95558395d90b809,
0x14c9450294bbbd, 0x23b9d99047bafee2d, 0x4773b3208f71e809, 0x1b59641057809, 0x1b5b41057bbd, 0x200003cb3b2f66b0291bbe06, 0x200003cb2ef2f6d0291bbe06, 0xd8dcb6d0291bbe06,
0x2d7f993baa8691bbbe2d, 0x85aa194a87d520ae38, 0x777de4daea01e42, 0x80000f0213a747a150be46, 0x10e9664eea1abebdbf9a279, 0x80000697e429282a53e4f, 0xd8c56a8f74b279, 0x4206940d5d52be2d,
0x20684a0d995d550be4f, 0x102edc99f975501932624, 0x6cf93ba8e974b624, 0xd873ba8e974b624, 0xd876a8e974b624, 0x800000002152c852bef595d49a63d, 0x80002f55a13ecbd40b9b3, 0x2000070aecc85aa4acabbdf9a63d,
0x22983876641a5bb9b3, 0x32be005a508656a2beca1, 0x36f639dd4954eebe2d, 0x205c807908037e4f, 0xd876a8f74b339, 0x4182d8704c6beeb33c, 0x5a709775356fef1bebbb624, 0x42aa090de42063b1e9a63d,
0x11e9416d2f02abbee9a4fd, 0x201000004aa95dea0355e7d49a6c1, 0x4a01000001baa94142b26399df757debbee9a6c1, 0x5d542a0b6d5e956c0beebe56, 0x4182d8707c0beeb4fd, 0x4182d87047beeb33c, 0x82d87047beeb33c, 0x125c1c2ad0aced96eb4fd,
0x200000000d0821087c67634bb624, 0x2f507bd5567d763d, 0x2183dea1fbd7776c1, 0x2eba1fae946bee56, 0x1b02ec39f847beeb4fd, 0x3605d870847beeb4fd, 0x125c17a6f25ad22bbb624, 0x1b02ec3ab47beebdae,
0x41e4a50954caf7e2bbbe56, 0x3605d9c1047beeb624, 0x3605d87047beeb279, 0x2016c32f8c7beeb2aa, 0x20edf70954d77e2bbb4fd, 0x2016c3f8c7beeb2aa, 0xd9c10847beeb624, 0x8000000ae0aab75aa109d6eb6f3,
0x43076bbaa8436e5b5b1bebbb42f, 0x402d8704b60beeb279, 0x402d8704a5beeb279, 0x402d87047beeb279, 0x2f5074086dc61bdd4b279, 0x2183de5fbd774b6f3, 0x16d870847beeb279, 0x6c13f8c7beeb151,
0x16d87047beeb279, 0x6c3f8c7beeb151, 0x8ee0eb603bb2aa, 0xd87047beeb151, 0xdb815694b74b279, 0xd875694b74b279, 0x40000780808133c, 0x3bab2594aeaea8361242f,
0x1b0e0854b74b42f, 0x216c204fd74bf6371bb2aa, 0x15800e38a91bb619, 0x800eab4210cb4362624, 0x1b0e094b74b279, 0x1b0e08f74b279, 0x10000386f5b8c35955a2aa, 0x80001c37b4fe55d5a2d7,
0x361c11834b42f, 0x5d27d1ba96c33e619, 0xd8754abc74b619, 0x5d53e0755d55483624, 0x103ea9a93fbe8ec351bb6c1, 0xd876abc74b619, 0x1b0e6575054b624, 0xba8dd4b6c1,
0x1b0ed5054b339, 0x361c1054b616, 0x1775682f77726752adc624, 0x109dc10c942dc6f3, 0x1b0e13f28193624, 0x1b0e13f0593700, 0x2eea61773a3ebac781, 0xbbbb5eeeb3b764dc810,
0xd8709fd8b7781, 0x20615358426f26fbe1beac810, 0x103b0e137931817810, 0x2036ead0bdeda46aa636, 0x1b0e137931817810, 0x24a6de97b0b4973a6, 0x1b0e135b28173a6, 0x1b0e13f2817624,
0x1b0e13f05720f, 0x7d49d59572aa, 0x361c105720f, 0x170b953014c59e, 0x1b0e1595306b21636, 0x1b0e159530f21700, 0x10d01a9b415ba781, 0x82f081d5950da2810,
0x4000007d8c55d5950aae2810, 0x1b0e159530e5700, 0x361c2b2a600700, 0x1b0e15950f61ad0, 0x41d65556b933ddae, 0xebac05bee06, 0x6c66187557c74bee2d, 0x200000028d7b5684a5160e5e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0x1000000004b25098e554d9932bbe64, 0x361c2b2a02134a, 0xdeb942a9075b643, 0x100000003decdcaf63c11faad0, 0x200000003d8c50eaaf9a2dae, 0x40f552a194aa9b6a0e2d, 0x1b18a1595182e134, 0x363142b2a300134,
0xdd9b942d0353dad0, 0x80000000f773b2eae50b53ddae, 0x1000000004b3b36ea195538aa0e5e, 0x10932194abdaa0e68, 0x10000000f1d57652555582a0e69, 0x1b18a159504de5e, 0x20000784b3a6e1306eaf32a2be74, 0x1bb9d909bd42f6b4ee74,
0x200d45aecee76, 0x6c7a935aa85c54ee80, 0x10000002c1bb2109d6ebe8e, 0xd8f527eb2a01e90, 0x1b1ea42b2a01810, 0x8552a1374a85336a0e90, 0x2a71a2be99, 0x363142b2a01134,
0x9d4cf323f595502ae2154, 0x1b1c215950a7154, 0x5c636947753f9553284546, 0x1b1c2bab2a01546, 0x105a0215d99b79555d287e46, 0x363842b2a01154, 0x361c2b2a01134, 0x3628cb2a010e7,
0xbdb5ef2a6020154, 0x26b010a66dcc51a034a, 0x42bb32137b8ee15b34a, 0x8fa4eea8b5d2546, 0xd85c2131eae8b626d9, 0x1b0b826395340b6d9, 0xe85d05c799, 0x361704c72a016d9,
0x290a6429d903a86, 0x400000007294dc2a90772bc71, 0x361704b2a016d9, 0x6ef64cea195d03c71, 0x4bb366afbe46, 0x3773b213df553700be5e, 0x6ef652595d03c71, 0xddeca4b2a01e6a,
0x259bb09b95574f52ee6f, 0x215957b937370aaa9b8352e8dd, 0x1bbd04b2a018dd, 0x36704b2a01e6a, 0x179b28b2a06059e, 0x12c9af84f5e55545fbbbe2d, 0x4b25098e5547cacbbe80, 0x12c9af84f5e5547fbbbe2d,
0x259284f5e5547ecbbe64, 0x4b26309ebcaa8f2bbe2d, 0xd8731caf87be2d, 0x1b0e639506b154, 0x361cc72a01339, 0x361cb2a01134, 0x84a59b750ea9e5aa059e, 0x3773b36ea1d04d59e,
0xddaaec8543a01e5e, 0x3766fb2f6b1414cae64, 0x6ee7642a1d03ee5e, 0xddcec8543a01e69, 0x4b259953bf853dc78, 0x4aaad950bb85ff1e6f, 0x964b32a17703f1d8d, 0x1bb928543a01c78,
0x1bb91543a01c78, 0xdd9aa1d03ea86, 0x6eca95ba99e591c45, 0x1bb3543a018fc, 0x6dd76526977340a86, 0x6f54a3378f7b352, 0x1bb71cba01352, 0x12cec84d7f5574f551ba43,
0x12cec84df5dc959ff1a86, 0x6eca92e9ab5413e, 0x25bb909c85ed5efaa0a43, 0x37654cee92ab6a43, 0x4a5909adabbaa8b56a86, 0x6eca92e9ab613e, 0x219d9098ddde7f75a43, 0x4b3b2131bb8ee775a86,
0x2283507b45, 0xdd9525d34313e, 0x1bb2a4ba0113e, 0xdd9a5d2c4590, 0x40c3aa1992bba9272e5b5, 0x86df0615dd5098f566533e0627, 0x25957b9931bb9a72e4fd, 0x4b2af732637734e04fd,
0x85aa1374a87ec6a05b5, 0x866a840da2627, 0x4b2639931bb9a73da43, 0x155300ea50ba86, 0x5e01bd5567b5bc45, 0x16825931cc97543f672bbc78, 0x825931cc98f4bf672bbc78, 0x25931cc98f4bf672bbc78,
0x1bb34ba014fd, 0x20003c08425d993f506fc0b590, 0x20ff7254d8af3a2ba43, 0x2d0a4bad92801c78, 0x4773b326377164e0590, 0x800bd5567755bc93, 0x325995095decab4bbbcb5, 0x4773b32637734e0590,
0x8e935420aaadaa0cde, 0x47732b32577524e0c78, 0x4773b32577524e077d, 0x98b929665401ec78, 0x4773b3257734e0590, 0x1b0e5d343590, 0x361cba0177d, 0x5cf72fadd5d75982916,
0x103a8b3479a61a, 0x6c518201809, 0x158a1555500d916, 0x4000079df643250c5da43, 0x1bb32c105cc8e, 0x805937931c1072c265, 0x1bb71c105c265, 0x1757534105c9b2,
0x175b34105c256, 0x1bb34105c297, 0xce9642784e53a36a, 0x193b916520115e, 0x327722820136a, 0xddcea41f01236f, 0x9e1264324a879b2, 0x36e952ca5747fb9b2,
0xddcea410f236f, 0xddcea6520115e, 0x1bb9d4820136f, 0x4000000b96b42f2d70d6ceb9b2, 0x377228201114d, 0x20e1370ac9d4df59992b1c4, 0x80b080790322c212ab, 0xecda8c2f640c8755599516b,
0x37a5298f34add959b7d3fb2ab, 0xecda8c2ddc4c8755599516b, 0x3766e2820116b, 0x377228201178, 0x2a0b75559d3b5ece1c4, 0x1bb52410f21c4, 0x4e17792d6d562ece2ab, 0x1bb3410f22ab,
0x3766820131d, 0x6c3820131e, 0x46f990c3e554fa337, 0x23b284100be337, 0xebccf8403e2d7, 0x23784100be2d7, 0x420ccb5554eed4d337, 0x3b216a8415075f2,
0x234b84150d1600, 0x23784150d1337, 0x4727082011629, 0x46f0820112d7, 0x3f652eebc87d78a, 0x741caf8d4207af327b3, 0xcaad8d4207af327b3, 0x46f08260078a,
0x46f08201170, 0x52b91fc84c2eaabe79eec285, 0x86fe5ecdcaabbe1fdd285, 0x43670f8d416fdd285, 0x86ce1f1a825dd285, 0x437f2137d955d0c202df, 0x10d9c3e35042d285, 0x3b2955d0257fcba2df,
0x159c3e35042d285, 0x9e870a85dd339, 0x3e1ae82ba52eecd34a, 0x8000000934a0ab47a356, 0x3fa382b672ecaca9a6f4, 0x1fd384150412d34a, 0x1fd38415042d339, 0x10d9d74217bcedfcd2df,
0x5675d0556f22cd2df, 0x567082ab794ecd34a, 0xace10556f22cd181, 0xace10556e6cd181, 0x159c20a826cd181, 0x2b384150412d2df, 0x2b38415042d181, 0x15fc867755ed5b32285,
0x84b22ed8e14d339, 0x57f210547edd285, 0xace10547edd285, 0x159c20a85dd285, 0x20ad3eb7502ab34a, 0x2b38415012d2df, 0x159c2b7502d34a, 0x9e3df1a8458c10b3a2,
0x4f1ef9c22c60ae9a3a2, 0x2b3841502d181, 0x2b384150734a, 0x4041501e588, 0x12dc20ab46b5f2, 0x12dc20a80eeb2df, 0x32909fccaeae9e12629, 0x25b8415014b285,
0x400015f53abaaad09f9feb20ab2df, 0x12dc210a85fb629, 0x12dc20a85fb629, 0x25b841504b285, 0x25b841507263, 0x254941503c340, 0x2192a7656d6d33ab5f2, 0x43254ecad8e14d600,
0x32b1eaaacac7a116f4, 0x202fed7b2a8e76fa73a, 0x2042d551a6073a, 0x10216aa8ff17c6, 0x2042d551e07c6, 0x20420a8fd22df, 0x4084151e05b5, 0x4084155831627]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x4084155822df, 0x408415071b9, 0x56dd0542a344d356, 0xe8a1593bc4d356, 0x1f6b84100cba6f9, 0x100000003d767dc2109b41cd7dc, 0x77641908727d85c, 0xccd85c210f85ba181,
0x190dc210f81cba181, 0x321b842100cba181, 0x21696ca003a2, 0x190dc20847dd62a, 0x321b84104ba181, 0x12dc2087dba4b9, 0x26f275caacabc59c62a, 0x12dc2d504ba62a,
0x25b84104ba67f, 0x2042b704ba6f9, 0x475e82554bb563a7dc, 0x4a2aa741280187c, 0x4554e82a13f43eb87c, 0x4074150aa5f42b4ca9a7dc, 0x494e82a10f7541e9a87c, 0x404084100ca9a7dc,
0x4084100ca9a87c, 0x8300184daa73dab905, 0x4084104a9a953, 0x206042087dba680, 0x436000bd29c789, 0x2060420f960ba7b3, 0x40c0841120ba591, 0x1d54cb830c820ecbd4a2c049,
0x40c084104ba049, 0x469aa7ea590ca62d7, 0x99c9d952a9feea8e7c9c591, 0x408410e1ba2d7, 0x4084104ba049, 0x4084104d356, 0x8108201591, 0x404103e604,
0xc97c1180164f, 0x101569bc7a64f, 0x202ad047a7b3, 0x1040bd93903, 0x4041047a9ae, 0x8675ce089d49a9b2, 0x8675ce089d5a23d, 0x10bfb9c178213f,
0x800000b4eb9c130ee0a9b2, 0xa75ce089756a9b2, 0x76554c1aaf8e0d9b3, 0x212b9c1123a23d, 0x53ae704c3b696b295, 0x1095ce0987536113f, 0x212b9c107a13f, 0x42abaaa59d5555f000e7,
0x219d92a657f47b0e7, 0x433b254cafe82295, 0x102a105b20d4aaaed77b, 0x2129ac10e2aa442, 0x24cc9554a08f430dc6cc, 0x214eaaaeaa40553a6d6, 0x212b410e31aa6d6, 0x800000003e3ca85a557680a77b,
0x212b410e2aa442, 0x212b410e4a0e7, 0x10964a0bd721295, 0xcaec81a53442, 0x212b4107a295, 0x210eecaaeca84ff36cc, 0x210eecceca84ff36cc, 0x2172c10b2a6d6,
0xb80cc84131eae5a273e, 0x101086fe4bab9f97b9177b, 0x421bf9f1bd4ee3143f, 0x21da4bbca847a10dd77b, 0xca532a1d0da28bc, 0x9421bf9f1bd4ee243f, 0x2172c1123a135, 0x32a1bfb7bdca0ab43f,
0x210ca4210aa29a6cc, 0x42b39bc5b7571fa6cc, 0x81e30075474ac2aba50b77b, 0x42b39bc5bb71fa6cc, 0x3a28665554531ef9c1777b, 0x2159cdfe7d9775a77b, 0x25810cc8137ac60aeb8bc, 0x210cabc9cdfe1f594eb912,
0x210cabc9cdfe17d975f1912, 0x42b39bfce571fa77b, 0x210a4ce6f09229a912, 0x842b39bdec94e9a933, 0x258404c79f975374cab9b2, 0x842b39bc2d594e9a1e3, 0x10856737841971fa1e3, 0x405cae8e92e541285,
0xc85a8d52ca2819a7cd, 0x4619f539bc5d37e9a14d, 0x8c2b39bc5d374e9a14d, 0x8567378a571fa14d, 0x2159c1143610a187, 0x109f50cce8a6525d621dc, 0x54b6872aaaa48011e3, 0x210360c0415049a660,
0x10ace65b15610a1dc, 0x10ace7b15610a187, 0xb439902ad2960a187, 0x21cce8aad1e0a1e3, 0x430e8aad1e0a1e3, 0xb437b02ad1e0a4b9, 0x20cdd554c753b8ff1a67f, 0x437b02ad1e0a4b9,
0x2b0e664c750e897f36cc, 0x86102ad1e0a187, 0xbc19902b71e0a1e3, 0x5e0ccae833b2a1804b9, 0x8f9902ad1e0a1e3, 0x19902ad1e0a1e3, 0x11a102a771e0a4b9, 0x11a102ad1e0a4b9,
0x2e32410da0a67f, 0x2102ad1e0a187, 0x20a6eb252989b2bfed1e3, 0x17b02b71e0a1e3, 0x17b59c11e0a77b, 0x2929410aa29a77d, 0x2f60411e0a1e3, 0x2929413460a67f,
0x2169411e0a67f, 0x420412ca0a77b, 0x1081047befa151, 0x3a0154784fd938bc, 0x1019995504c7ab9bd779373e, 0x20c03e408c0b8dd, 0x210208f75a151, 0x20c3420411e0a279,
0x2023420411e0a4b9, 0x23c20411e0a73e, 0x420411e0a14d, 0x8d95553543203187, 0x40c6cc8105eaf6b1dc, 0x40c6ccace0b5c6a279, 0x818d99020b5c6a279, 0x1031b320410c6a1dc,
0x4082d5542907b6d2d279, 0x8f010a952092d3aa4b9, 0x46ad930979509212409aa53a, 0x2063420410c4aa279, 0x23420410c349a187, 0x2063420410c6a1dc, 0xbd40a81d595071e3, 0x23c20410c159a279,
0xb4308104daaf6b53a, 0x7c108f6109ea6a505, 0x203c20410c649a85d, 0x7c0eadb6c0dc5912, 0x203275274d48ee1952ab92a, 0x203c20410c59a254, 0x3a2876c3db4ea585d, 0x1b02bbb65b52abb4ea585d,
0x2021a5423782f57d595792a, 0x19061631a4a6933, 0x2121c20410c6a4b9, 0x203c20410c6a4b9, 0x4a90ba140e2aa92a, 0x83fb275249be4fd4aa92a, 0x20361420410a64a92a, 0x32007550599b,
0x80e7594ab9b2, 0x11c09854b9905a4f, 0x10a1929415043c500, 0x2023c20410a5a92a, 0x41854d37bceb21642, 0x109c84e9559121a4f, 0x203c20410aa3a135, 0x839a508aea7f900642,
0x1031a133c107a1dc, 0xa89990325551a1a59, 0x10351332bef37bd361642, 0x159f90b9f85e9b49ca68, 0x20636657de0bdc2761642, 0x1913ea021382a00, 0x7d46a5cc9cfa1a68, 0x203c20410a5a0e7,
0x203c204107a0e7, 0x24eaaa92555907135, 0xbc80a59071dc, 0x4258408012d7, 0x840955565bfe1135, 0x21020abc59a154, 0x21020c966a135, 0x74ad0ab96765254,
0x42041066a135, 0x252c2041306a279, 0x4e4866cb6955359824b9, 0x270bafb54bd544aa505, 0x23c2041306a279, 0x10078ad012405aa4b9, 0x2d99b1eb22ceebac6e129c505, 0x2042524234b95554d69d5c53a,
0x1242041306a187, 0x8e075011cea54b9, 0x42041306a187, 0x2e5c80033e1e9fcd279, 0x206dec3cac8a0aa81d4d279, 0x1f3400053d360, 0x234204107a279, 0x420410c6a505,
0x8bf0a1020aadc3a1500, 0x109a4e675551a153a, 0x6c0185674aaa821dd3263, 0x4204107a0e7, 0x40411449a263, 0x4041145a500, 0x4041901aa53a, 0x404105aa642,
0x10000001e0b2992801660, 0x1058545a874ab700, 0x4ba992801789, 0x2914041704a85d, 0x6dfba900ed92a, 0x234041704a24a, 0x4041704a686, 0x82ca3cb690cab85d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x404107aa4f, 0x808201a59, 0x2019adf, 0x83d54150a6d059cb05, 0x12e9eca2acf31e8, 0x1024baad5d5d31ecf322ff, 0x96555a153d1ecf322ff, 0x9755a153d1ecf322ff,
0x12eb86cbe04f32dd, 0x153c012ac832ff, 0x12e9ecbe04f32dd, 0x835d502116ed435c6, 0x190721eaf957dcf55c55e0, 0xaca0d0ce83608, 0x9d47ee9501f06d4132680, 0x12ea8eca3d4b3346,
0x5f62f82e4ed5c6, 0x12e9eca3cf31e8, 0x12d812932dd, 0x927d5315c1e40c346, 0x46eab6dd47825e0, 0x74f73a3cf3346, 0x9f54d6f6a3dc935e0, 0x13ea9843e60b6c5680,
0x13ea9843eb20c776bc, 0x5f5754d6fe52ec5212, 0xeb86ca3cf3212, 0x29175564253b53cf32279, 0x148baaa97f3b5529cf3279, 0xaa4554afc15b0, 0x203281652aa80c915e0, 0x940003500352d42d,
0x320840aec800ea06d2d447, 0x430e9eca3cf331c, 0x10e9eca3cf331c, 0xe9eca3cf31e8, 0x96a752a8254ba76d29c212, 0x3e92ae9c3e3d5d4331c, 0xb9278d322d346, 0x1d3d947a80212,
0x20000d786aad938feceb375dd7a31c, 0x5e1aab64e348ab26e1f4aa346, 0x2000975c2d447, 0x100006bc3556c9c6909564dd41aa31c, 0x40555b2a37e853320bf9c346, 0x9ffd9560571, 0x151aa039525fc, 0x1d3d947821e8,
0x2195655e757a4d82212, 0xb5e0e902429aa31c, 0x47533cab8da3dc7212, 0x178c6dd156c5b3346, 0x4773cab8da3dc7212, 0xbbc0006aa4bc, 0x2f074cbc10c129aa5e7, 0x1d04a3dc7212,
0x765455d95246aef5d08ed72cf, 0x17ebc8cba4d822cf, 0x40eadb6c0dc5552, 0xebc8cba4d82295, 0xef8cba4d82279, 0x1df194782279, 0x81f5451565c4c295, 0x94019528092d2cf,
0x11ba0947822e0, 0x3a0947821e8, 0x40dff458d6d43d42d, 0x216acaa00552, 0xa81bf83e9543d58b, 0x8db4d940a935e0, 0x103494a59543d4b9, 0x5468b2503ea5ed55b,
0x4053b2503ea5ed42d, 0x1494a59543d42d, 0x29294b2a804b9, 0x478529267d456505, 0x4042ae37f0de7d4b355b, 0x1012a4a59542e58b, 0xc8f35c4c5e0, 0x1077b370359283163a,
0x134a59542e58b, 0x83bb847e9543d63a, 0x2b194b2a8055b, 0x202694b2a80660, 0x2694b2a804b9, 0x47c84b27abcf8255b, 0x2280352d660, 0x819a533fd43d55b,
0x10334a07d43d55b, 0x10334aa2d43d680, 0x10334a3d43d55b, 0x56edce13f16c4e680, 0x23d6eda131b6d1e26a, 0x41ded295f8d691615, 0x2066947a8026a, 0x401eaf6a8f5755b,
0x740808bfe18ec4e615, 0x134c63d42e615, 0x11a0add53f7ab47d1680, 0x10564a3d42e6bc, 0x4c5adbab9cfc7a80744, 0x1074a3d42e680, 0x134a3d42e123, 0x10b4a3d45641f,
0x9afe3d4f158b, 0xcdb9554ff755ed74d5e1615, 0x135fc7a8041f, 0x26947a8026a, 0x2000015d4efb213f3c5d4b9, 0x295752643aa68358b, 0xaa57643aa0ad8258b, 0x200002d4b3b2ba1b5d40d2d6,
0x80000b52cecae983bf7fd2e2, 0x15495574278258b, 0x15355742782363, 0x1535574782197, 0x219dbf7975d40d2d6, 0x2a6a8450d822d8, 0x407b45304776bd22e2, 0x407967642608eec722e2,
0x2ad0a847822e2, 0x1001d54a841422d363, 0x2a6a8478226c, 0x174862403d212d8, 0x40004044bd8e131b724d2d8, 0x26a847822d8, 0x10134a3c5d2e2, 0x134a3c5d4b9,
0x4d00d6ec7044e4ba, 0x81eb1947824bb, 0x81e6947824ba, 0x202d0947824bd, 0x2d09478240c, 0x26947824bd, 0x466829de52ab05c758b, 0x8cd015b823dc758b,
0x4d015b823dc758b, 0xaef8e634775f1, 0x131f617047a80615, 0x2000058f58e07d45661d, 0x2e2cf00d64abaf32680, 0x109a02b7047826bc, 0x4d31eb704782615, 0x52507df749161d,
0x1534e1032d680, 0x8cd5b0fb6f297836d55730, 0x101d7970493a80229, 0x4d01df704782229, 0x11d86024a4b282719, 0x2d2f80dbd2d0b54744, 0x9a02b704782615, 0xa8c1e72e634b92ce9c2e7,
0xa8da0672f2d59ecf31cc, 0x15550036f228cf76d9303b, 0x206adcde3c7703b, 0x40d5b823c772a3, 0x276ea95a18ee64a023d, 0x1684fd5520a7614d2e7, 0x206add5a3e4623d, 0x40d5b823e461cc,
0x81ab7047821cc, 0x401caa53ea6821f4, 0x11cb9bc2d8a023d, 0x11cb9bc78a023d, 0x2780ea98d520af3d300, 0x23970478a023d, 0x11cbab47822a3, 0x278b25d54a7c022e7,
0x207ea985d23dc172e7, 0x23970478203b, 0x1f787a864c059b9d9c2e7, 0x40003cd087950c98504973300, 0x208b7df70478a0318, 0x4785ddf70478a0318, 0x800000ddf70478a023d, 0xefb9bc78223d,
0x4b2f2b8d2d291, 0x84154190801300, 0x3a118b252964f5705318, 0x7c1adcde3c72d318, 0x13c17526e14ae94930aaa320, 0x80adcde3c77318, 0x13c2535840801320, 0x1015b9bc782133,
0xa435dd4ec2109df4aa318, 0x1fb08c342192c6b52aecd320, 0x840fd241e0806185, 0x402ea81e1007a5186, 0x207e920f6a80d4a11185, 0x560004c8407d7305, 0x11aa4096a980a927475dd142c, 0x25918349501d24e8ed1183,
0x3b32a0bb0e86bbd8e1ba5292, 0x7de0ef6ee7272aa9d947c183, 0x24b8413bbaecc8b608201d, 0x94a0571c056dc185, 0x15b9bc78201d, 0x8d601aa87045d183, 0x1006b7047812185, 0x170618f5fc2a9f72c55b1292,
0x54f010a85523c9b113f, 0x1006b70478213f, 0xa437575476551ce30aaa185, 0x4cd070bbab9de0831185, 0x22ac15f7c76051ddc292, 0x80add323c5d293, 0x10003ecf012a9db4782305, 0x2b7047831185,
0x202b704782292, 0x2b7047821e5, 0x5ee7f435042dc293, 0x852048ddaaa0a1305, 0x13340eee77ec78213e, 0x4cd032eca478213e, 0x4d0797b590e0822e7, 0x99a060ca478213e,
0x2d0d79bb0e032e7, 0x24a983addd9f60822e7, 0x13340c10478213e, 0x19783fba8d50469aa2e7, 0x960f2f6060822e7, 0x13c0c10478213e, 0x400034082bcdad9de082305, 0x3aa682aab8dced294293318]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkPacket oracle packet58 state58.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state59 : {s : Snap // s = advance oracle packet58 state58.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet59 : List Nat := [
0x2a068fd5a3dc72a3, 0x56ed52e83318, 0xa81a3f047822a3, 0x6c075d9916082320, 0x13f9ea083334, 0x150341047821cc, 0x3e182acebbda6022a3, 0x27e082acea82a90c6c345,
0x26782aacca9bde082345, 0x8012e9bc78201d, 0x41ddc8a3c25d178, 0x8401b75d04782178, 0x8401bbd04782178, 0x55de65e41a6c17d, 0x108025d04782178, 0x10025d0478201d,
0x1d2641555c6e7694a4ed178, 0x2004104782178, 0x4780e955a3c5d1cc, 0x80e955a3c5d1cc, 0x101055a3c5d1cc, 0xaf81295007245, 0x1055a3c5d2a3, 0x4b074a8f045d2e2,
0x9dcb8239284d2e7, 0x2060823c5d121, 0x81e0823c5d13e, 0x1d2823c5d13f, 0x20823c5d121, 0x80153b951e083117f, 0x2000160c24e7c1686754daa2d7, 0x40410478217f,
0x1531b807dc2d7, 0x4104782178, 0x40478217f, 0x148af0c595118c, 0x8080118c, 0x11406c305, 0x10f0d4e53cde4d7ca9331c, 0xa9c0cfcd7ca95131c,
0x324aec82590733c, 0xac155421281345, 0x153819f98ca95131c, 0x40005a3d0aaeb346, 0x153819f94a951167, 0x153819f94ad1167, 0x2a70330cad1167, 0x76fca6e31d4a7282,
0x299559bf92eee9574330c, 0x20aacdfffa7c6bb21e31c, 0x8000060aacdfb53efabb21e31c, 0x3aaab22aefa95f543e324, 0x153819e9ca731c, 0x54edf4842bb29330c, 0x400000d4e5a42babb293324, 0x150368542d081e346,
0x155196c530ca7362, 0x1551bc530ca7362, 0x2aa30330ca7273, 0xa9dbe9094ab230c, 0x4365a96554af5d2362, 0x26a852159514a7ce36c, 0x8be1259928140a, 0x2a70330ca7167,
0x10ecca973672359b3ab017, 0x877dc930c4ab273, 0x124243b320d599370ab30c, 0x80d50801653d4212a6, 0x2abaa03ce9e739554212a6, 0x10a9b854b9bb7d77935b30c, 0x6c32a85aad9509820321, 0x2a703318532130c,
0x1d143a10f5a359b3ab321, 0x2a70331852530c, 0x40000382a73b46d7d77bf1017, 0x2a70330d2e2324, 0x85dcaf61529de1329, 0x2a70330d2530c, 0x54e0661186036c, 0x96e1d14002a35b40a,
0x874549641aa33ab40c, 0x5e685df555fbfef37e602a6, 0x1f1ab32d52ce861d242c, 0x54e06618602a6, 0x54e066181273, 0x36b3e7b0c152d2a6, 0x17bc2a149847a35ab36c, 0xa4fee930c52d2a6,
0x53f3ee1930caa536c, 0x10c8fe470abea81431, 0x219a7e4a328d5e12431, 0x524a5754239c3e43a, 0x233eeaaca87ef4c6ba91bb446, 0x431eaaca87ef4c6ba91bb446, 0xace549e9c57458, 0x10fd755741acaa54b8,
0x209a4e5fb09451e4ba, 0x13c2bf92fabea94aa54bb, 0x2d1864957d855774134be, 0x159ca930c574bb, 0x8009741e86554be, 0x8f483255d78cf4ed74bf, 0x116a0eaccdda856a1b3fddd1e4bf, 0x43a98461997529fd5c2a7fba5505,
0x2aee174ad4a813a150b58b, 0x15717a5396d41c957a150b5b9, 0x21afdbf67efe55d74bf, 0x27865a150b75743e505, 0xb46106ccaaca81505, 0x435fb7ecfca55d74bf, 0x80e190a84b625c2, 0x86bf6a4fca55d74bf,
0x2e00e433aaf929c55c4, 0x117a2ec855757c33b275dd935dc, 0x1d15e6dde757c33b235595d935dc, 0x1bd4ea9a7c2f9d9f55d5d75c4, 0xa8034955f25005dc, 0x100e950abe7647d550b5de, 0x37a9d534f85f3b3ea15d75c4, 0x10d7ed498655d731c,
0x10d7ed49869d730c, 0x5cb1239a30c, 0x20c107b458, 0x20afdce93d38148f, 0x104d25bd4ecaca815c4, 0x8269b57bd4854255d935e7, 0x215d51775d6175e8, 0x4134da8753b36e55d75ea,
0x218f555dc1acaa55f0, 0x8269b57bd4854255d75e7, 0xafda930ca17167, 0xafda930c575e8, 0x2b3079a5ea, 0x10576b3a085fcfa05f1, 0x82b0330ce642c, 0x2b0330ce65f1,
0x4314149bc98d20d5f3, 0x4359cd30c4d5f9, 0x86b0330c4d5f3, 0x218f42a34237eb5f9, 0x20c8cb19d4fcd46613, 0x82673b592832b6e6b7321613, 0x104e42592b6e67933d613, 0x43e53784a975d615,
0x855955d24254dded25a, 0x24ee954244d620, 0x209c84b485429b3d25a, 0x2b0330c4d25a, 0x209fddac97d5f54af5d25e8, 0x82b68e61815f3, 0x82b033d38143a, 0x82b39a618148f,
0x209fdfbdea755425fd22ad, 0x82b3ca63081362, 0x105606630812ad, 0x1056066181167, 0x2049cfcc65577b362, 0x159a73f2812d2, 0x8b0b2312ae7effad5342c, 0x21b033f50812ad,
0x2072155d5d52ccc81e2e6, 0x21b033f28112f, 0x2b033f28112f, 0x2b3ca6181158, 0x1900f528ca022ad, 0x21d745591d947b25002ad, 0x56066181184, 0x523ca552a4750bb273,
0xa674772b28e, 0x4092a80e503ca52ac, 0x890a69b2a7ee4ed53602ad, 0x81a69b2a7ee4ed53602ad, 0x81a69b2a7ee7553602ad, 0x215517f6f546b2d0, 0x9541e4a2d2, 0x17b80612e1,
0x452957ecaa9b50bb273, 0x9a6ca9f1ea8602ad, 0x4d3654f8f544d2e6, 0x4fbe54bb31c, 0x41d64549556aaaa100325, 0x4d3654f8f5495346, 0x2002ac847d742c, 0x43451e9552eaabe76af4e325,
0x8f557552eaabe76af730e325, 0x201d2555aaa94e1d4b431, 0x9a6ca9f1ea812ad, 0x1054fa042e6, 0x9dfbad03325, 0x1002107c08c27346, 0x15d9471ea812ad, 0x4183a55d904af5ab41a,
0x83d5d9470cc56431, 0xaecadb19f81431, 0x15d94719f81431, 0x2bb28e3081431, 0x47ca554155696ca2437, 0x8f5d9473ca81437, 0x47aecabd3e8143a, 0x47aecabd6b8148f,
0x8f5d957a18143a, 0x8f5d9477a812ad, 0xb407995295e241a, 0x2174aba344ab437, 0x11ebb28e1812ad, 0x22deefaaa48141a, 0x5c609a6d43bb21b81141a, 0x15d9476b812ad,
0x43aa7420b483ab41a, 0x800008499486932a8, 0x86bb28e1812a8, 0x22ecae78544d2ac, 0x2bb28e1812ad, 0x8bf9fff0d43e431, 0x848ee7d7ecaba765433, 0x12ad762cbff21d43a,
0x415d8b7a81167, 0x108c341281433, 0x764edf70043a, 0xaec5bd44d25a, 0x15d8b7a81167, 0xaecdf0c3e25a, 0xa9da810af842d0, 0xaecdfb4812ed]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkPacket oracle packet59 state59.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state60 : {s : Snap // s = advance oracle packet59 state59.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet60 : List Nat := [
0x400007a532aa2a9effb8148f, 0x15d9be18125a, 0x2bb1618125a, 0xa84ee593d1944d2ed, 0x158bb6b81017, 0x8638ee4a6ed48f, 0x25f792acdabb4d34ba, 0x9fc0e744bf,
0x41555e6e4a5add505, 0x2784aa96674694570, 0x2b053bb8158b, 0x2b056b81017, 0x40d28160543c0ab58b, 0x4734a68da1025b9, 0x2b050cb4322, 0x4e7f6abceb3420,
0x560a18125a, 0x2102e300420, 0x9fc6104a7547, 0x84518c7d75b9, 0x4fe183ee75c4, 0x57e38fbee75e7, 0x800000fdd30bdbfefe75e8, 0xbda02b5c165f1,
0xd9dfa48055f3, 0x1584507ee75e7, 0x158507ee75e7, 0x1146104a935f9, 0x1580fee75e7, 0x11461042a7613, 0x1142304a74641, 0x800000003cbb3ab1ca92a5317e,
0x4000006b01ca7647, 0x57676c23772eaadf9fb424, 0x1585c94a717e, 0x2d59c2aa4a7424, 0x4250faa815d75b9, 0xa92b6bce2658, 0x1585aa4a7424, 0x8692524ab8025e8,
0x1585b4a75e8, 0x2b01ca7613, 0x7435854fe816bc, 0x21acef4fe816bc, 0xacef4fe816bc, 0x159de3e816bc, 0x2b0a3e816bd, 0x101caa4e1156b215349,
0x3be141841162, 0x7c2d5db0a0c3e2349, 0x46a97742a055d2eab6c7, 0x2000014b60575239ffc32156d7, 0x5566cf7061ff36d7, 0x2f6ccdf8d684216e9, 0x2b087dc1841349, 0x2b0bdc1841349,
0xb8de6654aa155593c2351edab6d7, 0x1b25249c90846e9, 0x4d049641aa4ab6eb, 0x8fd2159955508ef6faa33ab6ef, 0x2b3dc1841349, 0x6f746e15959036d7, 0x6f4b2bb32a10aacc8faa06ef, 0x56141841349,
0x5614181349, 0xac2e5ffc26ef, 0x1b9d0206047d4b6f0, 0xac90fffc26f0, 0xac2fffc26f0, 0x42ac63e7fc26f1, 0xac63e7fc26f1, 0x158c1ffc270f,
0x8355993b0ea9faae12b719, 0x15827fc2730, 0x2318e10522b732, 0x10ab01fc2733, 0x2b01fc2734, 0x9cefd2952081736, 0x11a431432b84744, 0x4e24c5b90adc6e5736,
0x8cba933c48174b, 0x1182933c48174b, 0x47e933c48175b, 0x7c0939f5a40777, 0x1247d058177e, 0x82933c481736, 0xf86b2c68174b, 0x23f0fda9bccafcbead8e6e2b75b,
0xbe4f6a7fa59d591b8c0777, 0x3f76b5904ba5bb784789, 0x107d5daecaabda278c, 0x20cedf99e63f38175b, 0x7cab2c9281777, 0x419dbf33cc628175b, 0x49dbf33cc62812e8, 0x93a933cc62812e8,
0x94fab2d4c6281733, 0x3a933cc6281733, 0x4e3e82de275b, 0x7d69f70743789, 0x8b600f48e2b791, 0x97a933a461381791, 0x4bd499e31cd3789, 0x97a933c6381789,
0x3a933c6381789, 0x93a933c4812e8, 0xa4aa0a9bc9da57541d56eab791, 0xce80f504d797, 0x104177d3768d5f5d798, 0x3a933c4812e8, 0x10643743733, 0x42d5de94a950e81789,
0x94358da6e81791, 0x2933d4281791, 0x116933c481736, 0x2933c4812e8, 0x112b34581798, 0x5260381798, 0x560381777, 0xcfd86e29424d79a,
0x67ec3717dc4d79b, 0x1254161d479c, 0x12540c8615d7a7, 0x21cfd86e2944d79a, 0x23b7d37ff67279b, 0x1d6a82c317b2, 0xacfb3f769783e5d7b4, 0x9f557ec324e7dd7b7,
0x13ecfd86e244d79a, 0x9b66ea5f790fcaa917b7, 0x13ecfd86f21f8117b7, 0x253542681e7b9, 0x13ecfd86f204957bc, 0x4d5509d9baceadfc9db740b7bf, 0x27d9fb0de40817b7, 0x27d9fb0dc48179a,
0x13e9ec3728a7ce5f3, 0x6debba047b7, 0x4fa7b0ddc1815f3, 0x4fa7b0dc4815f3, 0x877a93acddb52579a, 0x27d92542b36a1817bc, 0xaeceb543a94817bf, 0x9f6f6c99bb68179a,
0x13e9ec99bb6817c0, 0x13eedd93363817c2, 0x10af4d7e3346d7c9, 0x85ab367fefa3f017c9, 0x847d0a80277cc, 0x4f01559d0ca5c0e350, 0x217d3d853363817cf, 0x27d3d85336381350,
0x27d3d9336381350, 0x4fa7b246381350, 0x3e50549ad94b627bc, 0x4fa7b24e1817b9, 0x4fa7b244811f5, 0x867b154a281350, 0x867b154481028, 0x867b244815f3,
0x87b7daab6656c71704, 0x270f6f575592855e27b9, 0x27b0dc6a1817b9, 0x27b0dc63817c0, 0x27b0dd20817c2, 0x27b0dc4817cf, 0x43babdd22817d3, 0xa8c65550011e7d8,
0x21dd556eab7817dd, 0x5a7b5144817de, 0x27d84a8fca92de7e0, 0x12dc9a151a8692de7ee, 0xcfda8a243e7de, 0x19fb5144817ee, 0x27b5144817dd, 0x21ecdaea31c3e7ee,
0x27b244817dd, 0x404aba344d7ee, 0x4104cfaa244d7ee, 0x8abaaaa11bbe927cd809, 0x1275554c2f6ee05d813, 0x5764a366465d86c, 0x20cee985c2244d813, 0x20d42d6a64bed4890,
0x4e0aeae866fdaffed489c, 0x412e985c32044d89d, 0x2a7fa14be8e7ad48af, 0x412e985c2244d813, 0xf99c307d89d, 0x82099c2244d7ee, 0x432e98dfe6c6fe677d4813, 0x2098d422944d813,
0x10d57742abaa9044d8f2, 0x211aaeaa57dd56d3e6775d912, 0x21aaeaa57dd56d3e6775d912, 0x13542baaaa155b90f2ed6c7, 0x2098d42244d6c7, 0x65267b730ef5ab018, 0x2b0d5e59e8ef5d751, 0x65267b712f5ab018,
0x11f49d38e6d5d7c2, 0xac35d5593b3ee8fa35ab6bd, 0x104ce112f5ab018, 0xa9dae86422414ab6bd, 0x12941ed4751, 0x2099c2244ab018, 0x55657ce1142be5d6bd, 0xae8ce114a6ed734,
0x2099c2244d6bd, 0x755554321a81759b46c7, 0x103f5654230ca972ba1734, 0x1084ce19b50c1b47ee, 0x10aa45b0ea5813, 0x21099c2350cb47ee, 0x21099c231cb47ee, 0x1d1693831,
0x421338463817ee, 0x413384638189d, 0x41338448189d, 0x105211291ee443, 0x41650aab4b692e647, 0x105211297e443, 0x321c055481647, 0x5a12d552818af]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkPacket oracle packet60 state60.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state61 : {s : Snap // s = advance oracle packet60 state60.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet61 : List Nat := [
0x43848d434dded8f2, 0x10e0a4225258f2, 0x20a4225256bd, 0x96f50674133d8f2, 0xa5e5cbdffda433d912, 0x414844818f2, 0x10491dcbf81924, 0x297dda864f7681927,
0x6540aaaab4d081946, 0x10e08aa35795081570, 0x55e1d86350df495952, 0x10e0923579281570, 0x8000000072a8d52c8796b, 0x150800fca972, 0x2092357928196b, 0x2d2a8411bac944d97e,
0x290c2d001996, 0x2550ca57dd66744d791, 0x20923b9281791, 0x14acfcdaa855526de8be, 0x74f535aa15548197e, 0x8950b52a96819a7, 0xceab641550aaa44d9ba, 0x12ab641550aaa4d39ba,
0x1d2803c9d2, 0x20c823b6819ba, 0x74ad0a8d4d9d8, 0x1952854aaa15530b8197e, 0x810ab42156807a55, 0x10ab9c2ab2aa94fa47772aba55, 0x57ec35555556a56d3ef77a5a, 0x42cacc9aa118ee2a90,
0xc8435555556a56d3ef74ba55, 0x1084a55fb68c0a55, 0x104a55fb68c097e, 0x6c70aa5417f81a55, 0x2a12a814e2a5a, 0x86aab2a952e87fc7a2ad4, 0x6c3d9524ad681adc, 0x4f55553f966ed6fc6e5ae1,
0x1042ab2aa9bd0a4e779aaea, 0xf9abaaa35c33eeb3a2af4, 0x195d49ded3372a6bb0e, 0x116094a3b68c0af4, 0x2094a3b68c097e, 0x810ac85d186a5ad4, 0x1704ab2adbb5d0779aae1, 0x17042ab2aaa63bb93948760aae1,
0x9a094a3b681ae1, 0x2094a3b68197e, 0xa9e12d681adc, 0x3678248effde2ae1, 0x278248effde2aea, 0x109fa48005548, 0x4fd31c2ab2a6985d574b26e15af4, 0x224f7c159534c21b7fb77f3342,
0x2767be9555951dcc36f6e977b53af4, 0x113e7aaaa9e116ae2b0e, 0x4ecf475555551dcc36f7afb0d551, 0x74f0491db5e2551, 0x9eaabe1aaaa8bd5085de256d, 0x1906a33855427bd836b72d597, 0x8355f0d5555541ea842ef7756d, 0x4f0491db5e225d,
0x9e0923b681342, 0x4fd020923b6821551, 0x4fd5356555643486477b54c2, 0x119fab7e55d5038455d57b, 0x4fd020923b6814c2, 0x1252149542002ab551, 0x2712355555434842efb0d5f5, 0xe810491db5e25f5,
0x1d020923b6815f5, 0x42ca859500d2d6cf, 0x1020923b68156d, 0x47635b2aa854f0856a14eb5f5, 0x41a8ce1555d3ddd4bdf72d597, 0x26b9c30491db457597, 0x11d9f2a026045f5, 0x8f6a87742ba4fa4d6d1,
0xa9dc1c8402491aea, 0x26b430491db457597, 0x10000051e12d5481736, 0x2065f6657556555543a854e52acab6d1, 0x4d1e0923b681597, 0x11e0923b6816d1, 0x400000078d4c8aa3c27eceab8d0, 0x13a5752abaa1004eabaf4,
0x1120923b681b0e, 0x173c8b28f0a8c4abb16, 0x25729cbfbd5757c2db9c52db16, 0x2559cbfbd5757c2db9c52db16, 0x21af0491db457b16, 0x13a436f2550805fed551, 0x25724e5c0aaaac8575055db1a, 0x40b0491db457b16,
0xa7d672f63aec8559c33da78, 0x95672f63aaaaaa8f09c33da78, 0xc8b49321014db3e, 0x9c0a0923b6814c2, 0x11aa056555499b712e2597, 0x20923b6814c2, 0x20824dcb82f5d6d1, 0xb8c104675509ba7c25f7,
0xe8209237044d5f7, 0x641d64e3909b894da78, 0xfc976ab36f0ca7c2b0e, 0x1060c82370414db16, 0x945086092370414da78, 0x94286092370414d56d, 0x1087f7b200a78, 0x4a3ad86ad3fedb82f5d259,
0x5cd7592370520ab74b, 0x6ec70e9b837303abb49, 0xb9a0c82370520abb49, 0x170611d56654993973032abb4b, 0x4a59a09237044d259, 0xdd86a16b4128174b, 0x26824af8caf5db4b, 0x9e1950543b325aabc14db4d,
0x1753d826db5a, 0x47e82092350c4db4d, 0x4a59a09231c4d259, 0x23b1c954325df5b281b4d, 0x5546a937cc9641281b5c, 0x2157f4d61555992acdaaba44db5e, 0x4d91acc942aab320daaba44db63, 0xa80f34e3db6a,
0x2503822acdada44db5e, 0x540f649164d0db63, 0xaa9d25d992ca8ee7490db63, 0x4a0704559b50c4db5e, 0x101eaab2b71aabc4db6e, 0x940e092350c4db5e, 0x2aabfbd73035aa78, 0x172641742081b74,
0x11986a6b41281b7c, 0x4a07b39231944db7e, 0x4a07b39231c4db7e, 0x94128609231c4d25d, 0x9410e09231c4d25d, 0x2174e395d905b81, 0x5cf099399781b82, 0xe9e0ba9481b8a,
0x850ab2aaaa2eae8975db8c, 0x940e09231c4d259, 0x103824cdbd9c4d25d, 0x27824cdbe944d342, 0x2070499b7044d25d, 0x81045555b1944d342, 0x1182be31954325df5b28156d, 0xc832ecb6412815f7,
0x843c89906a026d1, 0x8c155c8411546a181570, 0x20704559b1c4d56d, 0x2070499b1c4d259, 0x1d90011c25d, 0x2aaa74ecbc4d570, 0x2ad99bb518ca3d5d6d1, 0x6cf2d518efb0ab6d1,
0xc8308795791, 0x2e0ca594cbcaba490ab952, 0x2e0caa192acfaba490ab952, 0xd9e5aa31c90ab342, 0x2abb3e72a46b6d1, 0xd9e5aa31c4ab791, 0x36796adca7c4d952, 0x5b6796aaab674a31da78,
0xd9e5aa31c4da78, 0x1065aa31c4db12, 0x20c8231c4d7b9, 0x209231c49c1ef, 0x4316b2aaa4c9cc841ceab846, 0x210d64a2aace8fca4bb49, 0x5721f90854d0bc847d2db4b, 0x55a4afa7d20d259,
0x148ab210e1ba846, 0x20c355595355554baef21772d2d1, 0xa859501f5daea, 0x10495f1c4d259, 0x470810b574b622d1, 0x20c3dd06f72977d775abb49, 0x10491af44d2d1, 0x21ca4554cc85e12b4b,
0x276fc8542a4bbda41775db5c, 0x41872b2a0dee43e3775ab266, 0x104918ef5d266, 0x209231c4d1ef, 0x41246e0812f0, 0x20d2550545aaa847d72f8, 0x412463812f8, 0xaae9dd5574dedd756d,
0x832d557d578156d, 0x1064157d5781122, 0x104957d5781122, 0xa7c235993578156d, 0xaccac726181570, 0xaacfcdacc9abc5c570, 0x2a18d664a9284c355602, 0x2092a3578156d,
0x4170d46181570, 0x410dd461816e1, 0x3b2d550cb45c7c1, 0x55764aa5304b9ab49, 0x1000001f76a194a8de4a76b6927, 0x12b5764aa5284c5bb4b, 0x412546181345, 0x521ff529be846b158,
0x20c8277681570, 0x2092776816e1, 0xd865d4a6027c1, 0x209270c5cadd, 0x4124e181b49, 0x36aab33eea550844abb4d, 0xd9e5aa0a44abb5e, 0x2749542d52aad8c63db63,
0xe9d2550b6542081b6e, 0xd9e5aa244ab15e, 0x8332555e8c4ab56d, 0x13f6543376a555b19820a57, 0x10664aa38c4ab56d, 0x76490ab4e1da57, 0x832d56d8c4ab570, 0x74f2a1024db4d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkPacket oracle packet61 state61.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state62 : {s : Snap // s = advance oracle packet61 state61.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet62 : List Nat := [
0xcaaacbedaaaaca829d2db4d, 0x1955597db5555950452d179, 0x1065aa38c4ab179, 0x19d508ca1ba56d, 0x216aab3a9d5d084c2e0d570, 0x1955596acea9f844ab570, 0x32aab2d52a9f844abb4d, 0x1065aae0d20ab551,
0x1065aae0c4ab551, 0x1065aa244ab15e, 0x1065aa246b179, 0x5573655070aaa551, 0x20cb54481570, 0xaab449ca57, 0x41999d555d5e87590eeabb12, 0x64e301d591f4500b4d,
0x54d01d555d5e8b52eeabb4d, 0x2680eaaaac9d74df550eea9ab5e, 0x1066ce2414db63, 0x41b6a5d34b42faa4abb6e, 0x4102c0bb74, 0x210c822414db5e, 0x20c822414db5e, 0x402eae80ba15ac6,
0xe9641706ee6d995, 0x15550b8caababae95db63, 0x20c82e0dc1d995, 0x20c82e0c4d995, 0x20c822640db6e, 0x1555997195543ae95db63, 0xcaae9d5e755d69b5bb7e, 0x20c82244db5e,
0x41904481570, 0x124f9556a8785e5b63, 0x2034125abbbb362140, 0x82d43c23950aeab29f, 0x821bb5bb362b63, 0x8010a9653c2a5b7e, 0x8c60d501a12bb82, 0x104376b4b62281,
0x10000077f0c9542794a11acdbaeabb8c, 0x104376b5e25f1, 0x2086ed6817cf, 0x206092d68129f, 0x2092d68129f, 0x740aa8d1bbbca7030, 0x209224a7030, 0x99e14d55c,
0x41244816fb, 0x94c0b54, 0x543e119817d7b8c, 0x6560bd2db8f, 0x2af959bdf40ba1, 0x52a1f959bc27a2ba2, 0x52a13d84d2f2eba2bb7, 0x46af959bc7a2b8c,
0x8d5f2b378c0602, 0x169fa7b74737e1ba2, 0x1d157560b7c337e11978, 0x20809bc7e1978, 0x3baaf7d577939f975d779f2, 0x4101378c0a5a, 0x10c94a149642bb15, 0xa4a76d9640abb5c,
0x4394abc7a2ba2, 0x52af055efbe1bb7, 0x2af055efbe1bbc, 0x410378c0b5c, 0x47857ad2abbbc, 0x19b96ee896afcabdb, 0x1b92dd7cf3ba11b9abdb, 0x5ee437486fcabde,
0xbdcabe77543e52fbbbec, 0x10caa5e75655efcaa2b79f, 0x55ef41eabe42b79f, 0x6ef41eabe42b7a2, 0x6543f3baa1f9d6bac7a3, 0x2a159097f55d6740bac7f0, 0x2a7fa10f55d327ac7a3, 0x2a7fa10f55f27ac7a3,
0x377a0f55f27e7a3, 0x4070aaa843950ea1c7f0, 0x80ebaaaa1f2e8f52a1c9a5, 0xc9de9fb5f7cb3a29c2ff, 0xc80e192872049a5, 0x6c00bd08ed7bc2, 0x7f6c73545cbca, 0x9fca87e76556cb3a62cbdb,
0x1b080ea5003bec, 0x807b555375534c39dd76bed, 0x377a60756cb3e62ff, 0x46ed79bda5bed, 0x6e54ffe77547d5d3cbf9, 0x6ef4c0eabe4579f, 0x42accaf8f4ecee545c79f, 0x2d2ffae855654750c609,
0x3772aab2d9aad645122, 0x14ca46d79f, 0x20542954f59172a2b357, 0x25035664f90ea5aee, 0x3772aab2d9bd6456e1, 0x15557bcdfa7e7fd, 0x1957bcdfa7ebbf, 0x565554c2b9a8faa09c2b1,
0x32af4b9bf425995, 0x27f9ac8d45ca61, 0x107a474ebd21bfb, 0x401f64f9b2ab24ee9e752dc07, 0x800f4a6eca6555542e99a752dc1e, 0x100815559578f4deb2d7171, 0x201a139a56ecabc7a773bad93c1e, 0x200f010b32af5a9d9492dc23,
0x21742caaa81f0ca129cc33, 0x1f2bfca4aaa805d52dc3d, 0x81599578f4deb2d7171, 0x102b32af1e9bd645171, 0x74702eece832b1, 0x32af79bf425995, 0x1002173184e1d9b9, 0x40f49754e1babb5,
0x2383adde7566c07, 0x20eaf798f54e1d9b9, 0x11b2ae9939bd645c1e, 0x332af939bd645171, 0x32b279398f5645a0d, 0x32b27939bd6456e1, 0x32af939bd6456e1, 0x32af79bd645330,
0x13a9409bd61dc1e, 0x15915542b275e9aacc5dc23, 0x136a8e556556c344c964, 0x435aa85e6d674d5b6f19c782, 0x8d5552674d5677e1d782, 0x6d65573be6b2bd5d71dc33, 0x84ec3f5555cef9aaa8ea3cc3d, 0xc87bf2ba30da9aac7cc3d,
0x209f3202b49, 0x92ff2ba30f9aac7cc3d, 0x92ff2af0f9aac7cc4a, 0x3f2b63e9bc7cc4a, 0xaa9292c2cc51, 0x6540bb9aac7c9e1, 0x6540ca99e545c9f1, 0x6540ca9bd45cadd,
0x130e5ef4e1a9aac6dbb2, 0x130d542aaa3dca9aacc5dbb6, 0x10ec2aa355fd5551c4cc0b, 0x4c1750aaa9c372a6b33aafa3c94d, 0x124b2af1ca9a86c7c94d, 0x1914b22941c504c0b, 0x8a5935775e83d9ddd282c5b, 0x2b2aa9ab82ef2557dd2d9e954709c773,
0x4d57307b2b652d9bcd44c773, 0xaea9b32ba3df96957c5b, 0x4db307b2af2d9bcd44c773, 0x4db307b2af79bcd44c773, 0x80392806bba0e87555c6f, 0x4db0bb2af79bcd44c773, 0x74d1e1cba0a80802, 0xe9a014ba0a80802,
0xd9a0f3820a809a3, 0x9a014ba0a80320, 0xb85cd2a8f05c666dc, 0xde96928014293773, 0x5574c655082efb2b2aae28433b509bed97a, 0xd9e39cba082773, 0x2570d76556c2f306c97a, 0x1486e918106c9a3,
0x546e1aecaa87506ca66, 0x546e1aecaa8b06c2e2, 0x57555449a8f3a1c937, 0x46e1aecaa8b06c2e2, 0x9e463cf804c937, 0x320aecaa87506c97a, 0x464aecaa8b06c2e2, 0x2176eacaca8d306c937,
0x2176eaeaaa98d06c937, 0x102d6556425a963ec97a, 0x11ac97565555425a963ec97a, 0x2792eaeaaa989506c97a, 0x2792eaeaaa98d06c5ab, 0x2792eaeca98d06c5ab, 0x42eeeb42c87937, 0x22ac80b97a,
0x211c0a6839a3, 0x41590da952d83a66, 0x420acbd7c752d80b7c9, 0x217bcbd5e752d83bb7, 0x17bcbd5e752d83c0f, 0x46f7d254752d839a0, 0x2f7d254752d839a0, 0x23cbe8565c35685469ac5b,
0x1d6bcba8565de526809ac6f, 0x42f72de752d80b9a0, 0x9e6f954a945cbb7, 0x2f72de752d839a0, 0x5ee58552d839a0, 0x192d4e34805c0f, 0x8a3a8552d837c9, 0x23a87754ed52ad0a81c5b,
0x1086cd31c1281c5b, 0x2615a9276596aaea81c5b, 0x8a58552d83a66, 0x129cc60cc83c0f, 0x33b214b8553c835ab, 0xc8b495a4c80bc5b, 0x20000003acec92e579a9e47c74e, 0x4152cbb5783634,
0x15597bb2ea9e47c74e, 0x20000000054a5d53c8374e, 0x82a5855780b7ee, 0x4154aac94b2a28386c, 0x82a585578374e, 0x543d37cda8e745aa7ee, 0x2af9f1aac835e3, 0x8a58155783167,
0x208636545aa59f, 0x1340e4c80b5e3, 0x8a5855783167, 0x2b2a6579ab93a1c5e3, 0x4abe579a9e425ac5e3, 0x37fa2cb214fa74b, 0x53e579a9e425ac5e3, 0xa7c19a9e425ac4bc]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkPacket oracle packet62 state62.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state63 : {s : Snap // s = advance oracle packet62 state62.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet63 : List Nat := [
0xbb7c19a9e45ac353, 0x1000034b0aafdff9ba674ca648b, 0xa7c9d5059c48b, 0x7c9d5059c48b, 0x15f855059c4bc, 0xf8551609c5e3, 0x25ae9255b0d4e19aa6bc, 0x12d432ff255b0d4e19aa6bc,
0xf855059c48b, 0xdda85506c4bc, 0xdf85506c4bc, 0x74cbb506c167, 0xe985506c167, 0xf855383c353, 0xf8550d0c418, 0xf85506c353,
0x1016baf630ca8757bb14b, 0x169caff2eab4bc, 0xaaf8550ea534bc, 0x2abf254abd2a55ab, 0x2abf26abd2a55ab, 0x557e4d50ea55ab, 0x12522c152634, 0xaaf8550ea514b,
0x9c2abcee2b4bc, 0x15f26cd5a97d75ab, 0xaaf83351655ab, 0xaaf85516514b, 0xcf85516514b, 0xaae9be7c65f9d92a4bc, 0xafda3751265ab, 0x40000165cbdfdad8b3d5ef,
0xce98550594167, 0x10017210a1ea50cab11b, 0x11cf855059411b, 0xcf855059411b, 0x47b0d52aa7ca015a, 0x42f42e973a015a, 0x19f0aa0a011b, 0x8f239f0aa031164,
0x8eb9f0aa031018, 0x8594d287254164, 0x19f0aa042018, 0x19f0aa02018, 0x290e14ab167, 0x81ebb2a195c9e94d322, 0xf85506e6322, 0x3a097417820414,
0x3eff950614d142, 0x7de750614d142, 0x10ba6f0ba8b75d14c, 0x96f61ca839753ab366, 0x74de750633d11b, 0x255d3a8a775ab14c, 0x7de75064d11b, 0xf855064d11b,
0x37e0e5bf7ca142, 0x209d5d55552efcd932a2b366, 0x1f066a0c136b, 0x1f0aa0c111b, 0x1007ab2554baa95aea5322, 0x7c0aa8b7e322, 0x7c2a8b7e322, 0x7c19a9fa5366,
0x7c2a9fa9136b, 0x7c2a9fa5366, 0xf85516514b, 0x1f0aa02018, 0x85512611b, 0x29514e0ab14b, 0x7c7505ab322, 0x85505ab322,
0x232c8b281353, 0x9cd281366, 0x2650d5c04ca36b, 0x249554a5bc3ca414, 0x10000016fe193d1943b9a418, 0x1d0a8027441d, 0x217cf8ca5eb9a418, 0x1f7b50cab4a65db9a48b,
0x17b50cab4a65db9a48b, 0x4a549543c0e4bc, 0x42f9f1943b9a418, 0x8eed2ebe3995bb6e9a48b, 0x11baa6dd7c732b66b9a48b, 0x85507b322, 0x2301d43aaa48b, 0x10aa02018,
0x6cb2b202a5d7a457, 0x1055059c313, 0x105506c50f, 0x8ced0c56b59f, 0x8ca6d0d469a5ab, 0x92d52d8325dc, 0x57ed52d8314b, 0x2631807365e3,
0x3bbeea1a96c6193b2a8, 0x365298237005ef, 0x3bbeea1a96c393b2a8, 0x92d52d8314b, 0x45dd55d4acfb856ca0a2a8, 0x92d57832a8, 0x2baabaa1addc7a31c, 0x10aaeabbcf8e5dc7a31c,
0x11f64aaa15d93d943ca59f, 0x6fd42aed52c81b59f, 0x27485aa025dc, 0x1485aa0231c, 0x92d505d14b, 0x131cfbcf8fdc3b9a313, 0x125aa0214b, 0x55fa69469a2a8,
0x4c72ab2b1947a313, 0x3a595d5a7c7a31c, 0x15a8ea02313, 0x1596a02433, 0x20aa0259f, 0x42e3df1944a9a5dc, 0x42e3df19469a1c5, 0x3fab2108de5eca5ee,
0x7c3210de5bbb9a5f4, 0x7c3210de5eb9a606, 0x2b504bb1c5, 0x2b5704b60d, 0x2b507b322, 0x56a0244c, 0x55d490e050bc14ba5dc, 0x54160c94719aa634,
0x55d41d2055550919c634, 0x2e953d4b60b5f6640, 0x1570b483b4aaa8bf2c64b, 0x13b4755b021c64b, 0x9da3aade83c634, 0x13b4755b01c634, 0xe8e5d914128166e, 0x2a0fc6a93a0847a68f,
0x5a3aad9e2c2b7, 0xb4755b01c5b8, 0x5cf54a96ee5642abaa55f66bc, 0x419ea5555992ce9fa85521aa6bc, 0x2514ad2d6dd7e2c6c7, 0x832b4a75b01c5f7, 0x45382530de86754e119c6bc, 0x37e2964a6bdd552816c7,
0x5a352aabb462c6ec, 0x4195a5adc8e2c6bc, 0x6c195a5ad9e2c6ef, 0x101da352aabb922c6ec, 0x4195a5ad9e2c2b7, 0x832aaec9c8d67554a55f6607, 0x832b4b5b01c2b7, 0x1b92ce55305856649365f7,
0x83b4b557021c5f7, 0x4d6eecac61c607, 0x83b4b5b021c5f7, 0x2ebed6c94c7d5503640, 0x83b4b5b01c2b7, 0xb4b5b01c2b7, 0x97fdece0f56925f7, 0xd85a5254215f9c634,
0xb4b506c5f7, 0xac940d5a634, 0x21cb506c640, 0x3af5b28364b, 0x4b506c640, 0x109506c6bc, 0x15065c6ec, 0x9a524aa92836ef,
0x1506c16a, 0x156a8009a6ef, 0x2e70aba6b6fe09469a704, 0x115d3a750e7716, 0x4e177a757027716, 0x7741903716, 0x2ba6f2ee486559a734, 0x76764a682ad174b,
0x42aeccbbcf8d421acda9a74e, 0xacc81a53a77c, 0x42aeccbbcf8d425f59a74e, 0x267df95064d14c, 0x1029dfcab9ce4d79a, 0x9c4965eaa0a079a, 0x9c4b5eaa0a0704, 0x21dfa7570779a,
0x95b29506aa027a3, 0x9404af557077a3, 0x815eaa0a0704, 0xb9deaa0a014c, 0x13950d0e74e, 0x4db5950bbcaa55432a759a734, 0x206db95d90eeb5ab2ca79a, 0x5af55052e273,
0x5c9df00c2e350ecffca9a60d, 0x3bedbd951c2aa5acadfcd60d, 0x2dfb755b054e060d, 0x24ac11d74e, 0x2dfb755055660d, 0x2d4baa9a95679a, 0x405473ac87929c0d22d, 0x5a975505565ef,
0x5af5505565ef, 0x8ed535a8ee54de37560d, 0x11dab2556aaa8375734, 0x11f565564aa2a84373a79a, 0xb43eaa0a014c, 0xb5eaa0a014c, 0x5eaa0a014c, 0xb8d7c0e7273,
0x2753f55f79f1a84359a342, 0x2bb32a9155c6ab45ef, 0x11aaa5042060d, 0x11aaa142060d, 0x11aaa0a0704, 0x654a5b555286779a, 0x64aa1aa9eaa93313, 0x43550fe0313,
0x4ce60aab466d7a1, 0x86aa50207a3, 0x86aa0a0313, 0x835553bc2033f, 0x4a6accb4d0815ef, 0x2aab33ee14a846159a7a1, 0x2a352bffaa9ce5cc3a9a7b7, 0x11aaacfffaa8d4fc6159a734]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkPacket oracle packet63 state63.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state64 : {s : Snap // s = advance oracle packet63 state63.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet64 : List Nat := [
0x8f0eaa14207c0, 0x1d0087552ec207c2, 0x2eb1e541aaa967c0d22d, 0x4970e843d0a15b7c9, 0x87550a15622d, 0x10eaa142022d, 0x2aa142033f, 0xaa9dcfbcda8d425f59a343,
0x54073ca8b50fa160d, 0x11b2a0d554b2bd4d124, 0x4d01aa964e33d124, 0x170ca847552861e209, 0x203552c9c60124, 0x4b2d534a6b22c, 0xaaab65a356321, 0x13aefffaa8d4e5c2351a9a734,
0x2aa0c60124, 0x19508eaafed76be734, 0x542d2ca9554bed474b, 0xc947557f6bafdcd5b8, 0x20239e5747950e6611b, 0x2aa5020343, 0x2aa0a0124, 0x2e19540b14c,
0x2359525d93820313, 0x235779bbf70ab86932ff, 0x150cfbce98cbe559a33f, 0x6d42e5eb4a5a343, 0x400000f34a6ec94e4a434, 0x20ea04a033f, 0x7d6dc6ae50ab86932ff, 0x15b1fadb8d5d667555fcc1562ff,
0x16fadb8d5e74c65d57d59a2ff, 0x22aa4554806a02268, 0x16ffa415b14e02ff, 0x16ffa4153ce02ff, 0x964ba2dc6048f, 0x1ff482a0a0179, 0x27ea9d37d0ba69a2ff, 0x400000f485a59dd929820434,
0x493facf2a0a0576, 0x2000002cbeb95b9516c34ba, 0x1ff032a0a02ff, 0x1ff12a0a0179, 0xfad2a6a02342, 0x7d6f50575434, 0xfadea0a0179, 0x5a50c9bb555675555a7592434,
0xf819505592321, 0x127c2c91434, 0xf81950556321, 0x1f032a0a02ff, 0x1f12a0a02ff, 0x2535bd9c079a48f, 0x20ea0a04ba, 0x171c079a505,
0x55ad350b5342, 0x82d350b5342, 0x104eaaa0248f, 0x82f50b5342, 0x105ea02342, 0x567e53795929415339a48f, 0x2d35096179, 0x44aaab4599248f,
0x3a795096576, 0x279509658a, 0x2f50965b8, 0x5ea02342, 0x17eb85432ae9594929a5ef, 0x4ea6f32ae959415529a60d, 0x4ea6f32ae95945529a60d, 0xd8750b564b,
0x2168a720266e, 0x10150b560d, 0x116ea0264b, 0x10aee553b953594739a6c7, 0x129aa022ac, 0x13bbccffe986af79a30c, 0x277f9b5f5930d469a30c, 0x4ea7f36ae0c85534a58a,
0x11e6a02179, 0x2f3bb87c1840fa2d0, 0x202a02230c, 0x202a02321, 0x1734755282e431, 0x4073c7950e711b, 0x1061aaabc576124, 0x1d14b0b9a431,
0x15aecdafe942b2e35339a48f, 0x1061cabc576124, 0x20c39578a1124, 0x20cb578a1179, 0x20cb5033e209, 0x9ceb324ceaa86952a33f, 0x170aaaccddeceaa86952a33f, 0x29079d29c55448f,
0xb8555666ee5dced542bafba2b7, 0x203815554b2bd4d11b, 0xa4a5d0a3fd33f, 0x20cb5037611b, 0x4203a6f25154b29932a2b7, 0x820e855c3d21576, 0x520c3952d2128d, 0x94e75990052a4,
0x41872a061124, 0x4196a06111b, 0x25ad87b5124, 0x20c8373179, 0xad81f73209, 0xa4196a0222d, 0x4196a0211b, 0x4b50196148,
0x96a022124, 0x800001d425cbfd9b944ab148, 0x295599fff19415529a148, 0x542d6a9554be95422d, 0x134b5707068, 0x96aa0011b, 0x96a02068, 0x2a02068,
0xbba95c107b11b, 0xad72aabb20f772a124, 0xa9c0f894b124, 0x5ed4b2a49455a148, 0xac0f894b124, 0x1581f00b124, 0x43d266754a9549c7aad1148, 0x10f499d953f5bf7947aad1148,
0x3aa597bc874c132, 0xac6ff0e0132, 0xac6ff03148, 0x1581f03148, 0xc95c178a11f0, 0x56665615ba85d4c209, 0xaecaad8150cc219c22d, 0x11de576556c0a85d39c268,
0x3210d8410454c209, 0x1374a3d87dd67560268, 0x4d74ec852e8328d, 0x8efab2b322eafbe8328d, 0x290d8410454c209, 0x4ff509aa107c268, 0x177bf3bca474e9b6128d, 0x149e6e42b56e946c268,
0x9e6e42b56e946c28d, 0x2b3daecaad8150c619c2ad, 0x11fec290032b7, 0x8010e86d1c3a12c6, 0x21dad2a856a3b6822f8, 0x10b0d8410454c2ad, 0x2a264ff509541f4c30c, 0x10d0d8410454c30c,
0x10d8410454c209, 0x540bb85dd0ba05268, 0x3a05c2580012ad, 0x8f086c2ad05c3c30c, 0x1786a6a754b0e8757348, 0x2f67ccacaca56b2f5bf29c348, 0x23e642b75e9473c348, 0x11e10d841046c30c,
0x108010ee83d0e1348, 0x1d348e04ab2aa05d66c3b52d360, 0x74c781d959555075d66c3b52d433, 0x1500b90017437, 0x3e303bac8555541e94729c183, 0x236642aa356e9473c183, 0x576556c0a85f29c22d, 0x3a6125ccacaaa83aeb37e5f29c295,
0x74c24b9959555495d66c3f29c295, 0x5429c750acaab436b33b6952d360, 0x3e00e642aa375e9473c295, 0x1b70ea14ab2aa5eab4fa1360, 0x21c6cc855460e9473c183, 0x210d841046c183, 0x4007741e87d322d, 0xdc86460e9473c22d,
0x5540c893759555553ab47f2ad60c9, 0xf81e6eaaaaaaaa7047ee61f360c9, 0x10d841046c0c9, 0x6547ac9c5c183, 0xc8560e9c53c1fb, 0x10d84106c0c9, 0x32aaaaabf708e7e619c1fb, 0x32aaaaa7874dd39c209,
0xa8955d28390c22d, 0x8d55902ab205295, 0x561b3ba8b4c30c, 0x84b5d953d2adfbab4c3a0360, 0x81f4a3f4ba082433, 0x15514b2240d4504277, 0x3611e765f5766fdd4ee3b3b32f3, 0x320674ec15595951eaaeee95c66360,
0xf8099086a91361360, 0x23f56105fc0dfc2f3, 0x8b132aaaa5df94613b4d433, 0x32b632de96b2a1ecdfd9943250c548, 0xeac20bf814c16f, 0xac20bf814c16f, 0xf83e02b2ab2b2a2cbba9ac61542f3, 0xec94043215057767465550c433,
0xc87b0e016956548, 0x7d6194b8f4c2f3, 0x12d46a82b3e94c433, 0x8403ee9e956fcf69d4c2ff, 0x6540bbdab32aaa6a9bbba9bd21548, 0x7f42a8d5950555b, 0x56194b8f4c23f, 0xac20b8f4c16f,
0xac3670634c22d, 0x158410634c22d, 0x8f37555939d6574a6f66c23f, 0x15841054c16f, 0x8561948f66c22d, 0x9e03ba3cbbbb82ae95723f, 0x80ac85590f26242, 0x1075d7cee82a33f29c24e,
0x655565f2eb2e3f5d73f3c268, 0x32aa5c8decd3a73c268, 0x856194d8e6c22d, 0x11fb41d00c268, 0xac329026c277, 0x25dfcac8a6c2b3, 0x15841026c277, 0xac361701dc156]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkPacket oracle packet64 state64.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state65 : {s : Snap // s = advance oracle packet64 state64.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet65 : List Nat := [
0xaafb6c2fadb2dec175, 0x400ccace83d0e1177, 0xac361706c156, 0xac36706c156, 0x6556c194e8b3c183, 0x9e03ba3cebb82ae9571fb, 0x2baaaaa29dadaacd4a19c22d, 0x32aa91ca75f253c1fb,
0x40724a006dd28222d, 0x1f00f2ababf2f6655f7f3c191, 0x5258555474aca4a19c23f, 0x1584115c1c171, 0x158412c1c171, 0x150a832264aa001191, 0x1584106c0c9, 0x32be5ff06c156,
0x657d29059c16f, 0x657d2906c171, 0x17edef8fc4ac183, 0x77ce6906c183, 0x6c50950a6d28c29c1fb, 0x2e0c1674a535d04fba1123f, 0x13c1754af3aa37059c23f, 0x77d29059c16f,
0x1020ba104da0c2123f, 0x77d2906c16f, 0x2b629e1283171, 0x54f091c66d28c3c183, 0x13d7e855994d185, 0x418177cad06c156, 0x14bed6c38d33d183, 0x77c7595025185,
0x2041492b6be6d750321246, 0x8177cad06c156, 0x77cad06c156, 0x2b1943c246, 0x532b14751a5277, 0x4d067414bea4e09c27b, 0xa4952c83bebe184ed2d27e, 0xef8106c156,
0xa9fca941ec832d16f, 0x10a345ac264, 0x158106c16f, 0x2b020211b, 0x46ff00b27b, 0x46f07b27e, 0x8107b298, 0x36be79ed453c2a0,
0xaaf8150372a0, 0xaf8150372a0, 0x85ca493c2a7, 0xf810772a0, 0x137f0202185, 0x17f0202183, 0x3633e7ee43c185, 0x1f02022ac,
0x6c679ee429c185, 0x230202185, 0x810c572ae, 0x7450772b3, 0x8107722e, 0x102022a0, 0x400d55bee6d71e02b3, 0xabc832d71e02bf,
0x84acb852d70472c5, 0x55553ee6d71e0255, 0xaf832d71e0255, 0x10eaa4a6d1c2d2b3, 0x105530852d1d5541186, 0x11832d71e0186, 0x100000016f73841d0, 0x200000060a94568123f,
0x4ef654aab71e0255, 0x2ebb297bac52e2bf, 0x1308eab71e02c5, 0x118eab71e02c5, 0x2ee0e99072cb, 0xeb8aeb701e015, 0x81b8aeb793820184, 0x106ef5de65424873ab2d4,
0x2304571e0186, 0x41b5b8f3d2c5, 0xeeaa80272d4, 0x2bb297bac52e2f3, 0x5d76b71e02f3, 0x836b71e02c5, 0x104571e0186, 0x4b0b8ced1c22d19f,
0xb8c1b81f3d19f, 0x5c96b81f3d2b3, 0xb82b81f3d19f, 0xb82b8f3d017, 0x82b8f3d017, 0x190571e0184, 0xf8ef7712019f, 0x4a993cd83bb1c5,
0x8ef7712019f, 0x8ef71e0132, 0x10571e0017, 0x20a0a0017, 0x3233c846cbaad23b1132, 0x8477ab44e132, 0x23877bd451e184, 0x108ef502e132,
0x8ef502e132, 0x1482aac5e11d, 0x82aac5e11d, 0x105502e11d, 0x943b9cb30e132, 0x82b46e12f, 0x1598cd081132, 0x10000f5739d84a684a7184,
0xbbc8704e015, 0xbf8704e184, 0xf8704e184, 0x10504e11d, 0x3e0a18112f, 0x1057a81184, 0x11de181186, 0x20a181186,
0x2f6e0a02183, 0x36e0a02015, 0x2e4b8da4a74d44c19f, 0x107c2a1654dd5ff4ec51c5, 0x2e0a0219f, 0x40ce0a021c5, 0xa7652aaa9908011f1, 0x4e0a021a6,
0x20a021a6, 0x2b1834c1c5, 0x1687b02b12f, 0x3360c10454c1c5, 0x36032c512f, 0x83ffabc8e61c5, 0x1f2fdb3baaa1ee7d292156, 0x1d07ea84bd1d40d25a,
0xafc1bab2aab6dc83d2156, 0x5fa1527eca5aaec268, 0x202d2c525a, 0x1682b2c1c27e, 0x20d2c1c27e, 0x2a09b045158, 0x20db045158, 0xecff9a7d6c972b124,
0x99d55ab90c2b1d0, 0x20d2c512f, 0x8a1b746158, 0x541202158, 0x742bf86c61d0, 0x107086c2c255, 0x42bf86c625a, 0xabdc19469a282,
0x4a12102282, 0x41a102282, 0x2aa1d6d6b4d28d, 0x1383bc86d28d, 0x1383f86d124, 0x2707f0328d, 0x270704e28e, 0xbce0e022a6,
0x4e0e022a7, 0x218b06c246, 0x450f2f04e28e, 0x218bd04132, 0x431602228e, 0x435820214b, 0x431602132, 0x41a02132,
0xc98b2d783214b, 0x200e9a61f0, 0x1550bd120212, 0x2f32ba1aa47d53f2d246, 0xa9cffd04166, 0x9cffd04166, 0x138dd0414b, 0x9a15904166,
0x1000154a8ed7175, 0x55d42d6525f7177, 0x55d42d64df7158, 0x8060e9a6183, 0x4df0ba85aca4a6177, 0x7c497dc2a39cf556772e19c209, 0x7c49827528c6b2eafb26fae19c209, 0x5d46fab99a6015,
0x8d5904015, 0x1166cb327158, 0x1017b2b23eec166, 0x12cb753250aa863597b298c2116f, 0xa943e9ba016f, 0x15287d12016f, 0x8dd04015, 0x8a36e765e014b,
0x5e012b5eab8a2c177, 0x236e7643e014b, 0x236e7642714b, 0x236e752714b, 0x11ec02b2283166, 0x200f6ab6f64aa3c209, 0x5ad16ea1480790c212, 0x16ab6f64aa3c209,
0x16ab6f6523c164, 0x2d56d9523c164, 0x416d9523c164, 0x41aac1d6b66b4abfd12f, 0x17aac2b666f9c03e, 0x2354928103f, 0x2f55856cf0c03e, 0x236eed23c12f,
0x46d9523c164, 0x46d952714b, 0x8d780b164, 0x46c9c5e175, 0x5ef938303e, 0x2386957596c6d0c9, 0x450cc3baad61d03a, 0x36d75bc6d03a,
0x46bd2703a, 0x8d0e703a, 0x11a0203a, 0x1684038, 0x107b03e, 0x1d001d602045, 0x1001d602045, 0x56020c9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked65 : checkPacket oracle packet65 state65.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state66 : {s : Snap // s = advance oracle packet65 state65.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet66 : List Nat := [
0x7c028fd503d124, 0x2496cd702d12f, 0x7c028fd05d124, 0xf8050b702d12f, 0x8e2aa8d3d017, 0x546df897148, 0xf80528705d148, 0xf8050b05d018,
0x104e11d, 0x1f001e02018, 0x10061a02123, 0x800f707124, 0x1001e02018, 0x2002160211b, 0x200160211b, 0x21a02045,
0x2f1c7123, 0x1504ba7b8001124, 0x103eb947015, 0x2071947015, 0x2071c7015, 0x201db9c7017, 0x81c051c7017, 0x109c7017,
0x40d1c7041, 0x11c7015, 0x202015, 0x555646148cbaa72017, 0x119d9c19d83018, 0x1342a9283018, 0x46a85d3427ce038, 0x20e90a03a,
0x2b292a64ed4c4aa03e, 0x8d4dade73b77d3b55a041, 0x11a9b5bce7695952d045, 0x46a4579cedc4aa038, 0x74131a5fc55703e, 0x2f034844c038, 0x53a6a5d6d4152ba041, 0x55742e32df9540c9c045,
0xbf5f452a839c056, 0x401c390c05a, 0x201e9df14b4ed05b, 0x5a55d93eed464e9aa010, 0x15ae872a839c010, 0x4ad786f6b2a606dd55ae91a045, 0x17e872a839c010, 0x17e872a84c010,
0x2f032a84c010, 0x493eed642a6dc045, 0x9a595521eec056, 0x5dca634c9d8305b, 0x92a5ddac8543c045, 0x7435c9d36959557205f, 0x29b53c9d3721d5b0a068, 0x17d89484c045,
0x29d346f276aa1d7a05b, 0xac808d55a068, 0x42ea67533aab6e671a069, 0x5a9d4bce77213bd1a06a, 0x400000002d2a0964ed4b2d0cd0c9, 0x9ae5a55afb9d42a55111b, 0x40000000f6a752fbd3b92dde9c0c9, 0x2f03484c010,
0x401484c038, 0x17382a43d3e045, 0x1682a43d3e045, 0x74c73aab4d81a056, 0x2d05487a1045, 0xb820b564067b05a, 0x2e08a9d2a53e5a9a068, 0x148d6296fca93b0ca9a06a,
0x5de486fd25d4ab0c9, 0x7d56296fca93b4ab06a, 0x4150617a43d4d069, 0x94f7a43d4d069, 0x10fe0655429db38452ba11b, 0x1037a43d4d069, 0x1559b799eed44a9a06a, 0x15d55d16c2beeea9a11b,
0x1d0794785e4eb11b, 0x400007c996406e65540fdf8a611d, 0x75426fb9aa003122, 0x200003e4fdc26e65540fa5b3a011d, 0x100527dd4d11d, 0x64070cf9329bb976e9a122, 0x400001fba82ed542b61baaa4ab0cd123, 0x200a43d0cd123,
0x3648095458e5d52a9a12f, 0x200a43d4d0c9, 0x10000001ea16fd25d3b9a123, 0x401487a1045, 0x2eb70e948c0123, 0x193d5ea94ab2e36b132, 0x32994c868c0145, 0x22c2635367f69a148,
0xc9a9531b3337ae352a9a14b, 0x8000000f530162b156, 0x20000000c2635367f69a158, 0x200000006635367f69a158, 0x40149e1158, 0x40d6a3d79a164, 0x2135ae1ea9bf60ab166, 0x11c70ae9040166,
0x437f3ad70576537a175ab16a, 0x102004a47d4b16f, 0x6dae0fb2904016a, 0x810eec855655545a4e1774b175, 0x11dc116904016a, 0x8f56af51bce6d5321d2ab177, 0x400000b0e81d5736537a772a9a17d, 0x11c7169040166,
0x800000034f0434a6cee2b16a, 0x47169040177, 0x8029040056, 0x5540c046b123, 0x2e08272f9d03e7b05a, 0x80000057041b7cea53eea2b05a, 0x118ea7b0d690005a, 0x104162b177,
0x118ebb1a90005a, 0x4f615495a2b17d, 0x231d60e90005a, 0x36fa15645a6c32a0a9a166, 0x1b7d0ab22d369b5a9a166, 0x21d0aa3b5369b79a166, 0x1f03d5376a977b183, 0x13ede5f753dd4cf76bb2a29a184,
0x27afc3753dd4cf76a5b79a184, 0x131cab2aa97ca5aea0ab185, 0x2000001a5acafa4b29bfbb79a186, 0x80000161492a3965369b79a183, 0x428d56c10a5566ea3a184, 0x8eb51da900166, 0x8eb2da900183, 0x1d283ad2df95522b186,
0x36fa969c860fc7a18c, 0x11d60e90005a, 0x9413b78c01123, 0x2505554ae74954aa3a183, 0xaa8dd20523a186, 0x2054a4aeaa8f0c86a518c, 0x872a8abaaaa2d21abfeab19f, 0x1700010c8671a6,
0x8000009f56941d369b79a19f, 0xfc8e5503486a51c5, 0x20d4a4aeaa87916a51d0, 0x8000008352997aaaed6a43b79a1d0, 0x1064a06bf811da, 0x8000016b7aed2a818643b79a1c5, 0x560e90005a, 0x16802900056,
0x419b1c25229a16c, 0x2000000e0d45a6ed5229a16c, 0x80290016c, 0x14b82fd22b19f, 0x14b82fd2519f, 0x297058e51c5, 0xbc010402a6b1d0, 0x41c9665321076aee82137,
0x2d164b20c841c105521da, 0x8b25906420e08d9521da, 0x2b4803ab96b137, 0x569007562b137, 0x569007565137, 0x135e0831da, 0x29007d2519f, 0x277524b295070841dd,
0x2a4966fd565455708e50b1e7, 0x9251a839f562b1e7, 0x206eca805911f0, 0x52008e5137, 0xa40100193, 0x19063c53fc19f, 0x135e590011c5, 0x201e43ca87931fb,
0x193c0c53fc203, 0x42aa485212803209, 0x3200453fc19f, 0x43f450f2a1aec9c203, 0x640808a2c212, 0x64008a2c212, 0x22c784a2c21b, 0x22c78a2c220,
0x40001c2aa35746ae3b49c22b, 0xfa80e3d73fc22d, 0x11bc24633fc19f, 0x237848c62c19f, 0x3f72b25b950372bba111e6, 0x46038c62c19f, 0xdeb4b6d9fa866feee56f269c1e6, 0x4048c62c19f,
0xe8b52807261e6, 0x10007013f55518f654639dacacd22d, 0x100070eea6b6f1eca86a33f9322d, 0x5c0010007554ca855ec2a06baa73f5a22e, 0x2003800393eeaeaef1eca86a33f720f, 0x42048a2c20f, 0x4e018a2c22d, 0x14ca65329900322e,
0x1006a51c3fdaec9c22e, 0x415eaaaa526ffedc22e, 0x4048a2c19f, 0x153a8d51e61f9, 0x17301230cd1fb, 0x250f8a184a620f, 0x2002df547cab212, 0x741e396a47735ecd220,
0x3a1072d4f5ddb52aecab22e, 0x21657a82184a622f, 0x17d080ecaacca6555547d9f723e, 0x216578a184a622f, 0x1b006e74e40b57246, 0x32605cac8055724b, 0x52a0e1495ddb52aecab24e, 0x13c000605407ab24f,
0x202ec82c0a93a59d5cab00b, 0x803928006aaaba1aaceb16e, 0x2578a184a600b, 0x1147590716e, 0x251e8384a6172, 0x1d978384a6173, 0x2578384a600b, 0x765ec3aae9e6172]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked66 : checkPacket oracle packet66 state66.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state67 : {s : Snap // s = advance oracle packet66 state66.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet67 : List Nat := [
0x12f9f838a6172, 0x250f838a6172, 0x257838a600b, 0x4a537c2db4d172, 0x4a3018a6173, 0x46aa0baaeb5460b4a9220f, 0x2496c3f4fe620f, 0x96c3f4fe620f,
0xd8352acc873d21b, 0x25014fe620f, 0x4a028a600b, 0x2d3408a620f, 0x1687f8a622f, 0x2d068a620f, 0xdeae8baa2c6122f, 0x3602f08a624b,
0x37aaaa63ecac8d4ab24f, 0xebae6ffcdd5b250, 0x2079d9d1ebe54ab252, 0x2626c2aa57baac9b4a1625a, 0x6554aa950b4f2906262, 0x15555bb3deaa84b737b27a774fb268, 0xdeaab8e559063b154, 0x552770aaaacca43b3fea533ab24f,
0xe9f7aaaaa129faac9b961622d, 0xdbbaaa92559063b22d, 0xdeaaa92559063b22d, 0xdcaaa9a559063b24f, 0x1951b9dc333254aec8fe6025a, 0x402cdb934e6b268, 0x360278a6154, 0x43d46a9faa622d,
0x8aaab205aaaaace8a3d6eab24f, 0x20264a1b400792b269, 0x4f6d018a624f, 0x36d018a6173, 0x36078a6173, 0x45029426269, 0x228153a627b, 0x45028a61f9,
0x124a76592ca4fa1aecab269, 0x10b3db2627b, 0x429254db752ca9227e, 0x2039a3684e6b282, 0x21678a6154, 0x4048a619f, 0x5454aae8ba0ab27e, 0x564e8565455994ab283,
0x404bdf933ab288, 0x21205e14ab283, 0x1000000056175754eb932bb28b, 0x21204f6b28b, 0x11e80550ac6a528c, 0x20000069502632c8755d7d33ab28d, 0x2061c3d351ab28d, 0x2061c3d33ab28d,
0x1b18e1cf33ab28e, 0x1b121cf33ab268, 0x17b5c3332590aacc8fe6025a, 0x2f6b86664b376b271bf9efb25a, 0x1780616861d228e, 0x178a1cf33ab25a, 0x2061cf33ab25a, 0xb4b18775bfaceab28d,
0x363d739f3a0da84aa3d24a, 0xdbdce5acec8f329f52d28d, 0x2d2d21c1f4ab28d, 0x5a061c1f4ab24a, 0x8ed0eb7f4ab28d, 0xb8b503a53291, 0x42729f52b8ea54d293, 0x5ded503a2b298,
0x21547083ab2a0, 0xdade1cea54ab2a6, 0x1030eb7f4ab28d, 0xb65e1c1f4ab2a7, 0x115e1c1f4ab2a7, 0x2061c1f4ab24a, 0x2061d274ab20d, 0x2061cf4ab20d,
0xd83c2b2caeab24a, 0x1b07856590ab24a, 0x1b03d6590ab24a, 0x20256590ab24a, 0x151761d951b9565c3d94ab25a, 0x4175017f54d92bbb6a552ab28d, 0x450164e1fa0a9a2a6, 0x2025654ab24a,
0x15a800f333e19550ab24e, 0x217b32549f23d25a, 0xca6f4f750a5412d2d28d, 0x2024f4ab22f, 0x16bd20324e, 0x460382bb28d, 0x2061ec56b2a7, 0x203ca5a84f2b2a8,
0x4000481bdaf8e421aee822ac, 0x80007b9b6a5d9d50d56646bb2ac, 0x75cede737d9d2ca8fe69a2ae, 0x2061cf6b2a7, 0x400000038e02b596b2ae, 0x2024f6b2a7, 0x404e8612ae, 0x4049e1194,
0x430c283d2b3, 0x1735017622b9, 0x85aa1b7550cf622ba, 0x17092ee7862d2bd, 0x20aba2862d2bf, 0x2d242862d2bd, 0x4b20bb09902d2bf, 0x2916757749ddfcb8643aa02c4,
0x277242283d2c4, 0x2d242283d2c4, 0x2d24283d2bd, 0x412b248540aceecab2c4, 0x20f5c2832d2c5, 0x252dc283d2c5, 0x4b202a98ec0fa532c6, 0x412a6fb60759753d2c6,
0x4a031e6541eac132cb, 0x2d68bb0e8a13c3aa02d6, 0xab554a2d7b2d09e1775b32d8, 0x4a042813d2d9, 0x92025024e83d124, 0x8125024e83d2e2, 0x4032b3ad0a8d772d2e5, 0x23ca04283d2e2,
0x4a04283d00b, 0x22b80976645f90cbaebbced124, 0x1015908aa9012c5, 0x115c5ad666419b4cbaebbddd2d9, 0xb8b5accc832a3baebbddd2d9, 0x4071e6541eac132cb, 0x1185c0755267cbea09dba2e2, 0x4e020a30d66d2d8,
0x2020a30d66d2d8, 0x132c0002a4ab2d9, 0x82120a30d609dd2e2, 0x8120a30d609dd2e2, 0x20a30d609dd2e2, 0x20a30d60ed2e2, 0x4053ce30d66d2e2, 0x8254ddc21a817775d2e7,
0x20a30d66d2e2, 0x4f9d5d2e7, 0x41428c2d00b, 0x1000001c0527a90f815975d2ec, 0x23c14283d2e2, 0x13ba92505b738521d22ee, 0x414283d00b, 0x1160256a4d0b4,
0x202025673d2bd, 0x116025673d0b4, 0x2025673d0b4, 0x1351e80077a0ab2bd, 0x11e0256b1d2bd, 0x11e02566d2bd, 0x1703837bb691ebbddd2cb, 0x202566d0b4,
0x40483d298, 0x3607a442a0, 0x404a442a0, 0x33a905002d6, 0x21a4074ca2d8, 0x57250cb08752e2, 0x3250c1b087524c, 0x3250cb087524c,
0xa9f67429034e2e2, 0x64a1a10024c, 0x64a0d002ec, 0x2f05e822ee, 0xc801002e2, 0x5a9d48af4ca2f3, 0x2f6b22ee8a974ca2f4, 0x5e0b002f5,
0x404f812f6, 0x8209002f8, 0x42cf00154, 0x40000001b0c94228b52e2ac, 0x809002ac, 0x64bea07562b2fc, 0x117222fd, 0x433b2303ae1b5d2fe,
0x5ee4a303aeb5d2fe, 0x864a303aeb4e2ff, 0x10c946075d622fe, 0x10c94607415d2ff, 0x21928c0e8222fc, 0x1f00747b2fe, 0x291c0e8222fc, 0xbd4529a597802ff,
0xaec8aa15591622ff, 0x2e303e8231302, 0x2903e8231308, 0x194aae8556e476e1ba150b30b, 0x1993731caa182122cb, 0x325038201eced30b, 0x25bd9cdf8ef2a1f1dbdd30c, 0x20a903e8222cb,
0x2903e8222cc, 0x1341e5900130c, 0x838d6107be3f330e, 0x1071ac20f7c6230e, 0xb9746399494a38c0b311, 0x2254166cea10d7bcab312, 0x118d6107be3d4312, 0x40848d610dd7d4313,
0x2db50509a9c21a3d4318, 0x1d90db39a9d410a795431b, 0xda85084d4e1289d7d4318, 0xa85084d4e1289d7d4313, 0x2729a5b3b9c3c4e31b, 0x4e531f67681e31320, 0x9caee1426841e823131b, 0x4b770a13420f7c63131b,
0x467770509a9c251c63d4320, 0x92161735162462321, 0x649770509a9c251c63d4322, 0x13ddd62eab8caa15e84324, 0x1008d6107be3d4313, 0x320d0b85c2a12c1d431b, 0x6c7970509a9c22d41d431b, 0x20000be0a3b841e8231320]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked67 : checkPacket oracle packet67 state67.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state68 : {s : Snap // s = advance oracle packet67 state67.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet68 : List Nat := [
0x10ee0a1351a84a38a2321, 0x130e0b2aeb0aacbdef71322, 0x130e143326a70aacac87e3d4322, 0x8d6107be3d4312, 0x5c277329d3c9a2313, 0x11ac20f7c6230e, 0x6dcd5fa903f3312, 0x655c6d9dd0abdaeaacc9c3a2313,
0x403cb279346a4ab318, 0x8d607be3f32ba, 0x26cbbd8bbe3d4312, 0x8d653f7c6231b, 0x4277b36beaab2a2afefd320, 0x11ac0f7c62176, 0x23581e822176, 0x42e93a13c202ba,
0x7dde1a840479b7d59431b, 0x82caabba4ef2794eafcd320, 0x118374ba223d, 0x195577485de4e11daded322, 0x200ea5d53a75ea50d324, 0x32aa6ae90bbc9c23b53d322, 0x2306e822322, 0x100199531e9ae1579590ccab324,
0x1903e8315fa532a, 0x800854f460acb95d62324, 0x103f5d6227e, 0x925055d71b74f5ddd4324, 0x52a770555952cea9435f7dd432a, 0x6654f42186aaafae2324, 0x14ab4142ef268f42bba0a32a, 0x400e5a17b29d432b,
0x801cb42f652232a, 0x564e007acbdaed32b, 0x65a17b29f3330, 0x93ee08a1d5dae9ebba0a331, 0xc96376522324, 0x1d080d4332a, 0x332a6df2a86ae7d4332, 0x192c6e822332,
0x7664251fa2335, 0x13e851fa233e, 0x24ee93af040340, 0x56520acaeccabdaeaacbc3a2313, 0x4b056475f2f41f3342, 0x21eae8a17843a2345, 0x56475f2f41f30a348, 0x824b20d59b3ab350,
0x20a9e13741f32225, 0x81643b25e8e2b358, 0x3a5ce864b2595a235a, 0x7404d9d4941c5635d, 0x420043b32a0f57a5335e, 0x4636aeaacccac972a1bd7f335a, 0x47d1bb67f3225, 0x209537955790b55975ba348,
0xbcb5aa1487908c0b35a, 0x7d46d50a9bcaabcad7df7a22c4, 0x1303c3b32a0f57a50b360, 0x942831bb67f3361, 0x20831bb67f32c4, 0x831bb67f3124, 0x52090acec8240b225, 0x49718b6a12c94278402c4,
0x5c142b32aaa109c336fa2361, 0x106376ce2124, 0x1049641ab20ab348, 0x126c6e822361, 0x101e0c6e822342, 0x20c6e822124, 0x82e8417f41d4312, 0x5c143a15565d21dd4320,
0x4185b741f41d4320, 0x105d080f41d4342, 0x10b680f41d4320, 0x925968bba4eccf843aa0340, 0x43bcaa5aa106f384342, 0x216d01e822287, 0x21607e822292, 0x17b505995294069a313,
0x1090a9aac150d5a2313, 0x4172083e82201d, 0x417203e82201d, 0x87d940ac92ee2b320, 0x41607e82201d, 0x2e04e8222fb, 0x8426656764550fa22e5, 0x207e822124,
0x426564117bfa2b19c, 0x74ad0a8135794d2e5, 0x842674a0fbfa2b312, 0x2aa610feaa9c1f4ab313, 0xc80a15907330, 0x2a0854d5d5d071e3, 0x9416654a95d55978420340, 0x192bdda1215907345,
0x1f0b9d31bd7a72ab6e91b292, 0x82656417bfa2b35e, 0x8267417bfa2b292, 0x92066c1b2bea6b312, 0x8266c1b2bee5b23d, 0x82654061df3bd4b312, 0x9b9c81e6e4b332, 0x104c81c3be762b312,
0x104c80fbe762b312, 0x104c80fbfa2b312, 0x27ae1861373b49ebbe495b35e, 0x1048e40bbeb20ab361, 0x32d93b92dbad754e5362, 0x26e133f55564ef93e027, 0x12819595d373b487a1f9f5b363, 0x1d909bececeac8fe6b365,
0x94147239fbeb22b027, 0x8247239fbeb22b027, 0x1048e40bbeb22b027, 0x1048c1bbeb22b361, 0x2769684add903362, 0x1b1bb432b2dd903362, 0x10481fbeb22b361, 0x22d4d5016b6d2d363,
0x102159142a0536b, 0x27590aa12136c, 0x11495553f53796e96ab66ae2b36e, 0x1049417bfa2b292, 0x5f6c07be762b36e, 0x109b9860e57cd40371, 0x412f66e50a9f2be6ea537f, 0x10481fbfa2b292,
0x2000206462cab312, 0x1048e40bbe6e4b371, 0x1048e40bbe67b2e4, 0x1048e40bbee5b371, 0x104bec8177c0b027, 0x2091c8177c0b027, 0x209183657c0b027, 0x20e23d,
0x1048d07be679a2cf, 0x812ae085df39b69a1f9, 0x4a0000d212e4, 0xb980fd06d30e, 0x5a7e80aba7c9135e, 0xa41215283521371, 0x10481fbe679a2cf, 0xb405acc9ca637f,
0xbb80559903390, 0x135df2f6a359543f57b69a37f, 0x529586af6a69543b593b6b390, 0x81cb216aaf33ab394, 0x520df2f6a69543b557b69a37f, 0x664eb4877214ab390, 0x290eb97b534ab2bbfb69a3ac, 0x89dbf1d80013ae,
0x1480642a69543b557b69a262, 0x520903f6d409a262, 0x364fbfc0d37f, 0x1594142a5e8b2b6a6d3ac, 0x295f7955eb6aaf613bc, 0x4b3074cad5e603be, 0x251b2150b4abe5b97b6b250, 0xac15b0d5c61359265f09edab217,
0x2b14cb550aafacaa1daabdffb217, 0x809ea7f3b92fbea4ab239, 0x158a67a8b0bb6aa6b217, 0x810a9a152ca6318, 0x20903f6d409a119, 0xac73d42ab61eaac86ea14ab217, 0xac73d42be1eaac86ea14ab019, 0x3a6785f537b2501162,
0x5605503f7c09a019, 0x275f06af597bb7a162, 0x52090a9ea43c0b1bc, 0x5d6099d28243217, 0x2a0164038401eab217, 0x170000bd147a4d225, 0x19555ddf5768f33a047a14d150, 0xac568a03d524a159,
0x80942d284f080415d, 0x2599d0ec85439997aca8d6424a159, 0x423928d5da1aaaaaa89d9b7b69a150, 0x7c60825016bea6b159, 0x20903f7c09a019, 0x20903f7c0b019, 0x20013bf61aa9027, 0x4d4001ed7119,
0xb5c00484e957150, 0x2ef054d1bc, 0x211dfea6d1c9, 0x9c0a58a1db52aecab04b, 0x16a83c3ab761ab04d, 0x5253beaaac83b0cab11e, 0x8a059641aa4ab163, 0x129c7fdbfb0cab11e,
0x491a554259295656b6a14ab1ec, 0x16a81fab761ab04d, 0x40c95657ea14ab1ec, 0xa803fab761ab11e, 0xa81fab761ab04d, 0x9d239cb143b6a50cab11e, 0x2e0572858754a1a9a01d, 0x83c3ab761ab11e,
0x1579f4262d43f2329fcab1ec, 0xb809a4cd1f8, 0x9f461ffaaea2cab1ec, 0x40fd5bb5cab1ec, 0x4f1cea1cff2ab6a1359a225, 0x81fab761ab11e, 0x46059dfb4dab225, 0x460ddfb4dab20f,
0x4d090aad936b2b7957b4a9a162, 0x40fdfb4dab162, 0x11ce0a153d0f2bfbb0ca9a15a, 0x9417bf61ab15a, 0x81fbf61ab027, 0x5f5413be6ab11e, 0x5f41bbe2cab162, 0x1058dca6f83cab1ec,
0xb84166d6169c362cab20f, 0x4e0b326b0964e1bd4cab20f, 0x8c1bbe2cab162, 0x40b5316abf2397f0cab1ec, 0x8003e9b5990cab20f, 0x8072a62d54ebd90cab1ec, 0x81fbe2cab162, 0x5fc073be6ab1ec]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkPacket oracle packet68 state68.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state69 : {s : Snap // s = advance oracle packet68 state68.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet69 : List Nat := [
0x5fc17be6ab1ec, 0x2a610feaa9c1f4ab20f, 0xa941b76151f3b72613ab21b, 0x6ec17be6ab21b, 0x9417be6ab0c5, 0x80f3bea4ab15a, 0x117424d0846d5bd3dab19c, 0x80f3be6ab15a,
0x16b86490cc8f3d19c, 0x81fbe6ab027, 0x2b370c921995866011e, 0x8032fbe75b11e, 0x812fbe75b11e, 0x1025f7c0b11e, 0x1013f7c0b019, 0x103f7c0b11e,
0x103ba6bb14f, 0x13aa89551661e3, 0xa47185e747b1ec, 0xa4485e747b1d5, 0x8b2c33e1ec, 0x10085e747b21b, 0x2a080b225, 0x81487a73e22d,
0xb8c3e75629a22e, 0x1700675629a20f, 0x107cbde8bb2be5b359b69a22e, 0x170067479a20f, 0x17006747b119, 0x4006870aaccb5fd66435d51cccab22e, 0x40605aae839239, 0x2ab3baaa3aa9239,
0x32b0aab3ba76a9239, 0x101e747a922e, 0x29b29a94d239, 0x4be0b3b64eb24a, 0x97c16741eb24b, 0x10c16741eb24b, 0x11816741eb24f, 0x20b32a1550a87d23aaccab250,
0x83252e741eb01d, 0x9252e741eb01d, 0x1701e741eb20f, 0xac36741eb01d, 0x101e741eb01d, 0x9642e747b1d5, 0x256a8655542a507b61d2d20f, 0xb556fe00021b,
0x1280e747b20f, 0x923e76c2b220, 0x923e747b229, 0x215dc204320323e, 0x101e747b119, 0x131e5352120f, 0x1d5184876c2b229, 0x1d505876c2b229,
0x3e5ffd548d2b23e, 0x107876c2b019, 0x814caf4e1181, 0x6c03fba76b14f, 0x103f47b019, 0x20290e42c119, 0x104cadc1ac14f, 0x17027646181,
0x109640f6492229, 0x10b40f649223e, 0x1340f64921b8, 0x332ee02b2a795fec23e, 0x103f649223e, 0x20165574f0f2a5c24b, 0x565564f1765c324b, 0x471e575eb0c9c24b,
0xeaad8106ce46524f, 0x746f612fca947c250, 0x10ac1764624b, 0x1d5773707ed655eb34c160, 0x42ee6e25654f2b0c9c03b, 0x100016a1d350c32b2b95eed24f, 0x97a27646252, 0x12c1764624b,
0xeae99f5642b2b276fdc25a, 0x1282f64603b, 0x10ca51764624f, 0x10e5176461b8, 0x10b176461fe, 0x103f64624f, 0xbe45d7f0e5496034, 0x449ba9a9f0e8421ad,
0x17c8ba0d65496252, 0x9e645d90c940bcd9c119, 0x17ca83ae79ca8213a, 0x17c8ba1e5496034, 0x8e60af556541dd71ba119, 0x2f902e0654992131, 0x2f90214e549613a, 0x17c8193e5496153,
0x332aaa2b56546b695c0e7, 0x81e564a5b15694d15c, 0x11c00722c2d1197, 0x2f9021e5496034, 0x2f959143ca82119, 0x2f95343ca82119, 0xc8329aee7130, 0x89b316a01c131,
0x5f2043ca82034, 0x9bcaacc843ca842119, 0x1373b143ca842119, 0x1373b143ca82119, 0x193b143ca82119, 0x1933c3ca82119, 0x556df21e5744136, 0xaad8e1e5744136,
0x155b1c3ca82136, 0x19b1c3ca8213a, 0x94e0a3784c153, 0x26e0470ca8215c, 0x26e043ca820e7, 0x1969470ca82136, 0xb43aaaaab333a59087d3e9550d15c, 0x832043ca8215c,
0x32043ca82034, 0x400000003fff451c367695c0e7, 0x5af20470e820e7, 0xe983d6acb8c549c119, 0xacde6c76aca4549c119, 0x5af2043e820e7, 0x179d143e82119, 0x27caadaf65675d7aee712c,
0xfaf4bba5d776cd130, 0x2f2043e820e7, 0x32043e820e7, 0x26b50455c119, 0x261785a53ecc91d12c, 0x25143d98212c, 0x1d4ebe823744e130, 0xe9276590b9ef4f49c131,
0x15558e74bba5ddd4d136, 0x2243d98212c, 0x3ae2b4f3e949c136, 0x231c3e82136, 0x9b3ab3a59d591c5613a, 0x2243e8212c, 0x17b2c2e83113a, 0x7fce9020d5907157,
0x17b2c2e8213a, 0x19555553ed41dfb34c15c, 0xe8ca0a1f0eaaea56aefe0187, 0x6d7c0b5d51d6e54f7af3a0157, 0x2b4b542caca9472618a, 0x212d40e820e6, 0x21ccaaacbde56541d79b4d157, 0x212c2e8215c,
0x3a29d5438666cedc0a187, 0x1166dbbbad29d9bae95ce5318a, 0x19995030e8420e7, 0x5ddb2f7a75cdacd44c187, 0x2195030e820e7, 0x159017187, 0x219501e820e7, 0x8010a81abab2118a,
0x10e82fe82171, 0x21d01e8a018a, 0x21d01e8218a, 0x27b05aaaa01bba1192, 0x80a55552a55283dbd5957109, 0x1026e6877ed2a9345197, 0x13f54a17abd7109, 0x405a8119b6d7197,
0x13f541fabd704e, 0xbf469b0c5109, 0x2007541fabd7106, 0x3bb602ab231fd801126, 0x7541fabd704e, 0xea83f47704e, 0x1083f47704e, 0x158e90dc7106,
0x8592a1604fba1126, 0x4682eaa9afbfa42d5d3fd12d, 0x52107e82126, 0x4000fee501fe9bd6012d, 0x2107e8204e, 0x4ea0534533d106, 0x23c0e82126, 0x114a07e8212d,
0x13ac25955503d57ba1130, 0x8602de82130, 0x41aa8243b3bdd4d131, 0x8607e82197, 0x4a07e82129, 0x207e8212d, 0x400000039a341d83131, 0x1bb04754a6c54d192,
0x800990c867197, 0x87b1aa1ab9c2e7f3ba119c, 0x37b76a195504a9049119d, 0x213707668640b6ed3a111a1, 0x76ef643d37bba1192, 0xeddec80f7bba1192, 0xddec80f7bba1192, 0x22da8119c,
0x67ed44d19d, 0xf976413f7bba11ad, 0x81610270c8671b4, 0x87b20dce9bddd571c6, 0x3eb508d5d033a1931cd, 0x1f2ec80f7bba1109, 0xaa52b272bcf6b3ab211ad, 0x54ef4aab272bcf7bba1157,
0x97641bcf7bba11ad, 0x12ec804f7bba11ad, 0xdeceaec8a0ef451c6, 0x564528a032e333d1cd, 0x1dd9d5d9141deeeeed1cd, 0xaceee94501971ee9c1d9, 0x3bb3aa5141deeeeed131, 0xdcacea95b20ef45193,
0x13a952b32f7a2ed4aa51c6, 0x12eaa845077bba1131, 0xa810dfa4ba1192, 0x12ec85077bba1131, 0x564baa1da19bddd4d193, 0x13b2843b536b2efa60045, 0x41ba9aba72b537bba11139, 0x12eaa80f7bba1045]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked69 : checkPacket oracle packet69 state69.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state70 : {s : Snap // s = advance oracle packet69 state69.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet70 : List Nat := [
0x12ec80f7bba1045, 0x7d57c26d5c65109, 0xaa809ed5c1d139, 0x2e2aaa8df4aa5097381193, 0x26a8df765564b6db4ab21193, 0x4d51b82ab25b6fed2b2112e, 0x8376418ff77fa112e, 0x1734c7332ab2a500552d193,
0x27acba2cd9bbfd52d193, 0x82a7641ce8377fa11ad, 0x8557d61072fa11c6, 0x1717f547995551f6643772fa11c7, 0x7641b9f77fa1193, 0xec830b77fa112e, 0x4ea0535414d1ad, 0x25d7f52fbc8f6373fd1c6,
0x46dfb5cfb52acfdd1c7, 0x8db2c2daceacaced1cd, 0x470fbe56cd1d8, 0x74585bddd52d1c6, 0x740fbddd52d1c6, 0x5c70612faceacd1cd, 0xeb81369d52d1cd, 0xe81f69d52d193,
0x410ccaabf9757d6beae51c6, 0x2067540f677952d1c6, 0xcc98b5f09ec01cd, 0x932a65eda7c6371d9, 0x4e0c80f67f52d1c6, 0x1d03ec552d1c6, 0x4e5035bed41cd, 0x40000032bdc253bba111e4,
0xe81f7a94d045, 0x20abcce8d25bfd0cd1d8, 0x3a157c8ca9bf594d109, 0x2d55e8e957f594d109, 0x4f6d281d4d12e, 0x5aa38e957f594d109, 0x5aa38f57f594d109, 0x41010671d8,
0x5aa16b52aceed193, 0xb540557f594d109, 0xb54352a5594d109, 0x104352a5594d109, 0x1043529594d109, 0x1035267594d1cd, 0x103529594d1cd, 0x1780fa94d1e4,
0xbc3d2bb4d1f1, 0x80b61b4d1f4, 0x1380bb214d1f8, 0x434e9ddd0cd1fa, 0x55ef44caca473a0106, 0x9c1652373b4d106, 0x20dc3d21202, 0xf8eb7aa0bed293b0cd20f,
0x2b7a2bed293b0cd19f, 0x21ef45252373b4d20f, 0x6f45252373b4d19f, 0x6f4352373b4d19f, 0x9c352373b4d19f, 0x9cd1269b4d119, 0x10582a53b0cd1fa, 0x9da386bb49c20f,
0x8325bf2eeeeaeb210, 0x9da386bb4d20f, 0x13818675b4ab210, 0x138186bb4ab041, 0x138186bb4d041, 0x1380abb4d041, 0x3a274abb4d05b, 0x2020bb3abb4d106,
0x17006b664e957119, 0x404174abb4d05b, 0x4174abb4d05b, 0x8282bb4d05b, 0x4eb501d534a31d106, 0x8152830869d0cd106, 0x8180abb4d119, 0x8480a75b4d148,
0x80a75b4d132, 0x10de8e92851148, 0x1b7bc854dd52954ba1114b, 0x42cd092bb4d14b, 0x954687150, 0x12809a1150, 0xa8d50107150, 0x29240521150,
0x14a8ad07150, 0xa94d07150, 0x138501d4d150, 0xc808995157, 0xec9a505157, 0xc8990105157, 0x10c92905157, 0xaa8d505157,
0x1d0a03a1157, 0xe85d0a0719f, 0x1d280208719f, 0xa49480519f, 0x14929240519f, 0xa8955519f, 0x94dd9519f, 0xec81a50519f,
0x954068719f, 0x14940a68719f, 0x214a40119f, 0x2083a119f, 0x8d52d19f, 0x168a9571f8, 0xa940d071f8, 0x1494a6871f8,
0xa4094d1fa, 0x20214d1fa, 0x4d4d1fa, 0x2695211fa, 0x2ef00c011fa, 0x10c81290520f, 0x149219520f, 0x2148240120f,
0x42042040120f, 0x4ae0f90720f, 0x19780d505168, 0x21cc0b07168, 0xeb53a3da2168, 0x1006aec5ba168, 0x113ed0720f, 0xddd869c420f,
0x864a210, 0x25079491210, 0x6ce0200211, 0x407749483d4211, 0x2548387211, 0x148034d211, 0x7c5054d211, 0x202a15254203222,
0x1f70167de4184222, 0x24ee93a0f40222, 0x105add222, 0xfa80ad0722b, 0x108e905238, 0xa80ad505238, 0x810e8a13da2238, 0x4a6c82eb238,
0x42bc80a4172dd4238, 0xdbc038723b, 0x815d02a2d4023b, 0x26315541903c23b, 0x200d145ba23b, 0x85d50213c2023b, 0xe81508d4d23b, 0x404065096223b,
0x29f0a9bad505242, 0x6492a9ad1242, 0x24ee932a07242, 0x21016505250, 0x84b0a8652d07250, 0x114e087250, 0x5546eb91e3a252, 0x22aee8a103252,
0x4b9243293e5fefda2252, 0x2b0c921948735a0a252, 0x2ab36f4a523a252, 0x94059903252, 0x2a0166ce7252, 0x151a02a1524a03252, 0x4aa1dd2b401252, 0x20000003ddc065582252,
0x66de5505252, 0x170016bdaa0252, 0x1021d1420362252, 0x810801252, 0x40403e252, 0x149c69283253, 0x4103d253, 0xaaa942523a255,
0x85950b2a905257, 0x1b00a5209ece257, 0x9c54a84aefa71f6, 0x2b5015051f6, 0x361cb203134, 0x54085dd52d134, 0x529d080ed134, 0xbdebbb8e774fb6e75a1f6,
0x4a90c01257, 0x209f450aacad4216a257, 0x228707257, 0x520ac9a287257, 0x129cc58293257, 0xe9406c5d257, 0x4360401259, 0x27676aba07f4f62259,
0x2507a1259, 0xeea987a13967259, 0x921ba0da225a, 0x42ab27a754ac8f4aa25b, 0x210290025b, 0x114604a9325b, 0x4250fc815d725b, 0x6f746e15d90325b,
0x2318e0522b25b, 0x107d5daeccbda225b, 0xce80f06d25b, 0x14acfcdaa95526de25b, 0x42cacc9aa18ee225b, 0x810ac85786a525b, 0x11aa056555499b1ee225b, 0x9e14d25b,
0x8d5f2d78c025e, 0x3baaf7d57f39f975d77260, 0x5cd902bb4d260, 0x1b69bcaeaac9f3e9977d5c1e6, 0x1b7faea9bf29bd773b5c010, 0x42cd12bb49c010, 0x1b3fd54329caa5d4ab1a1, 0x216aaf712bb4d06a,
0x42d43712bb4d069, 0xdbfc2a4aea41dd0cd06a, 0x42cd12bb4d010, 0x4d12bb4d010, 0x80abb4d069, 0x2bb4d069, 0x1186ac54d045, 0x86ac54d045]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked70 : checkPacket oracle packet70 state70.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state71 : {s : Snap // s = advance oracle packet70 state70.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet71 : List Nat := [
0x101c54d06a, 0x206a454d106, 0x11e85282952d109, 0x200a7f4d119, 0x11b87b487a111d, 0x533e35357975d7baa0d14b, 0x16813a952d11d, 0x200ba952d041,
0x4014552d119, 0x401454d119, 0xbac54d05b, 0x19dd035eeeeed14b, 0x2712b77ee9c05f, 0x7dc77d09d711d, 0x2256ef49c05f, 0x56ef49c041,
0x21d62dfab05f, 0x820200148, 0x821d6ef4d14b, 0x21d6ef4d05f, 0x8256ef4d14b, 0x56eab4d0c9, 0x56ef4d05f, 0x8540d67f4d0c9,
0x1083ac54ab0c9, 0x103ac54ab0c9, 0x103ac54d12b, 0xac549c041, 0x83ac54d010, 0xac54d010, 0x9c6f2a894d045, 0x200c54ab045,
0x200c54d05b, 0x420df9454d05f, 0x84149454d122, 0x101e7eda0d12b, 0x41494549c041, 0x4149454d122, 0x5c127f2b2a055c66aceacab12f, 0x149454ab045,
0x8149454d0c9, 0x149454d06a, 0x454d010, 0x16e8c1495415c041, 0x7edd44956ed40bac069, 0x1241956ed415c038, 0x105956ed415c038, 0x20b2adda821038,
0xa8dd2043e041, 0x46f2aa43e069, 0x54502552a821119, 0x4b35a12a95416b122, 0x956ed416b045, 0x12adda821038, 0x12add8a1038, 0x9c0ecae9a1045,
0x2d3ec8645e106, 0x1d9528a103e, 0x946ed9f28a1045, 0x10465528a1018, 0x1065528a1018, 0x25528a1038, 0x9c6f4a43e03e, 0x2244c954aa53b3b7d794ffdc069,
0x54eb4ec8a1069, 0x54b61a6472ac119, 0x5543630eec8a60119, 0x8694ea6c4e122, 0x22a814ec8a112a, 0x46b8f64c3b1b12b, 0xa814ec8a1069, 0x814ec8a1069,
0x2b4ea645e119, 0x13feaa76543e12a, 0x2e94ec8a112a, 0x2f4ec8a112a, 0x274aea645e12b, 0x14ec8a1045, 0x21394eba3451bb12a, 0x94ea586c5e11d,
0x129cf0d8a111d, 0x2506928a1018, 0x9c63d4d82e11d, 0x20e928a105b, 0x102928a1069, 0x2928a1038, 0x10539c5e069, 0x8566739c0de06a,
0x856939c0de06a, 0x542b51327ee0c9, 0x10ad22ca82106a, 0x14b4fd000c9, 0xad26a82106a, 0x1066a82106a, 0xb833455c0fe, 0x4c19da6425bb106,
0x10668a106a, 0x8a4ea6455c106, 0x86ea6455c0fe, 0xb9e1ecaab32d5266c0bb106, 0x857cbd4c8a1106, 0x10a89d4c8a1106, 0x1289d4c8a1106, 0x10dd4c8a10fe,
0x46ea6456b106, 0x402d555460a4e6be119, 0x43776666474c12b, 0x4480ddaaaaab7766664b0ac119, 0x89d0a95956cae8664b0ac12b, 0x178dd4c8a1119, 0x8dd4c8a1106, 0x1d4c8a10fe,
0xcf8de043e119, 0x22c8a1045, 0x11a68a1119, 0x268a112b, 0x4008a112e, 0x13d8a104e, 0x10226577577454c8312f, 0x411a0986112f,
0x11a0986112f, 0x41e09861131, 0x20986106a, 0x4ad4bf8a4fe12f, 0x4000140000528f90a2b131, 0x208a104e, 0x8a106a, 0x40000029d03be06f,
0xe8ef4e06f, 0x21b303bbb12f, 0xa43d3c074e132, 0x1d0c5e12f, 0x22450cc4e137, 0x22450c5e137, 0x6eec94a43bb139, 0x236ec1a6ed43e018,
0x1d00a6c5e018, 0x3a010c5e018, 0x25090c5e139, 0x20d0c5e018, 0x139ef4aa92a9527069, 0x4fbefb761d4954a7137, 0x2b377a554a6ed4a7069, 0x57d7ec2523a139,
0x9454a6ed43e038, 0x21a6c5e05b, 0x10c9418e45e069, 0x6430c5e142, 0x430c5e05b, 0x10c5e018, 0x3290a84e18305b, 0x83baaa1954a7c211d,
0x85433e18311d, 0x2b36f4a52512f, 0x5665be18312f, 0xa5ed53e18311d, 0xcea9477e183142, 0xaaea95be185114b, 0x2038554a1ca57a5314f, 0xa85cfe18311d,
0xa85f5218312f, 0x12abd98c2e118305f, 0x150b8a18305b, 0x10b8a18305b, 0x2994c868105f, 0x4fd68e19c011d, 0x81959928e18312f, 0xcb6f56c1297c327142,
0x22deff8ca183142, 0xecfb8e18311d, 0x1b06aaaaaaa3953fb36212f, 0x360d7554b0a867d42a5142, 0x360d555555472a7cb6212f, 0x41aaacaa8b0d2712f, 0x2efa2aaeaa8b0d27142, 0x20ce04ea8efcd52214b,
0x2ef65aec8f5a9fd37b5d14b, 0x809642534f092900157, 0x2ee157647ad0d27142, 0x5767cd0d2712f, 0x22d3259d516196aefed142, 0x5674918f2afa214b, 0x815559551619c0157, 0x138a18305a,
0xa43aae10d37f21d4b11d, 0x8542af64a65c2212f, 0x8b0ba569bff5d5d068, 0xba8d4f8111d, 0x8b29a569bff5d5d068, 0x8a19c0068, 0x408a18312f, 0x153739002f62157,
0x12c2b36353fef62157, 0x8a18312f, 0x8d0d293157, 0x8d017efd15f, 0x11a183157, 0x1b3e941fa0a161, 0x101619c0164, 0x201219c0166,
0x219c0068, 0x6ceb7f00762166, 0x1b01a18316a, 0x46e94a525170, 0x200e18316a, 0x101618301a, 0x139d651802ae2164, 0x2183010,
0xe9cd2a8283018, 0x200000a7364ec254d3068, 0xe9cd28483018, 0x746638ec24ed413068, 0x1d03298383068, 0x1d0328483018, 0x80003c0ffa2ca81068, 0x10f280c83068,
0x10f28483018, 0x11b82a8101a, 0xdaabca3c83038, 0x10b270caab32d524e5d40fe, 0x104ebb842830fe, 0x2091b842830fe, 0x10f48283137, 0xaaac8691c83157]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkPacket oracle packet71 state71.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state72 : {s : Snap // s = advance oracle packet71 state71.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet72 : List Nat := [
0xcab9d25559d3be6675432164, 0x46baaa8f62c83045, 0x46baaa8f6683045, 0x362bd56564ef90982068, 0x654295537a384ed451164, 0x81aaa8f6683045, 0x228383068, 0x25800e119,
0x800000138de043e03e, 0x10847b6ac1f49112e, 0x107550268303e, 0x1056a8383045, 0x10f0268303e, 0x1b550678312b, 0x10f0683008, 0x9b83e783018,
0x9b9e783018, 0xd94a687045, 0xb9e783018, 0xd9e7830e4, 0x9e783018, 0x80d552366c6066, 0x41eb7746c8301a, 0xaaa426c8301a,
0xaaa46c8301a, 0x86f50c803e066, 0x5b2b3695864b6067, 0x15502c8301a, 0x15538383067, 0x1550683067, 0x1501d83069, 0x15482830fe,
0x150683067, 0xd9c7c8303e, 0x219c7c8305b, 0x9c7c83006, 0x102c83006, 0x10683006, 0xd83008, 0x83006,
0x8640fa53008, 0x2694cbecea5010, 0xaa8098dc652920ab018, 0x269bf974d82010, 0x269bf97d82010, 0x269bfd5d8201a, 0x269bf1ecd4038, 0x4d37e3d82010,
0x131bdfffd8701a, 0x269bff489301a, 0x4c3014befab03e, 0x4d37e38701a, 0x2386604e, 0x5291ecf51058, 0x5291ecf3010, 0xa523893010,
0xa52387010, 0x1b181fa2b058, 0x52a36d2381591bcab05a, 0x2bd18e65251fe6ab05b, 0x19b4db537ee9405a, 0x23994dd875376b274066, 0x23994dd87537f274066, 0x6c03d82067,
0x19b4db537ef405a, 0x3769b0b7f274038, 0x1121a8c69011d5c0b066, 0x104630ceaa84b29f577bcd068, 0x1b4db537ef405a, 0x2501cd1068, 0x400016551b269b6921571cab069, 0x369b6a6cd405a,
0x114787069, 0x536d487405a, 0x80020000d096421d4e8106a, 0x2aa718677fd4a030d0, 0x4a9b6a5e3d018, 0x9536d482701a, 0x9536d487018, 0x11e806b22b01a,
0x5366b4d9400e4, 0x4baab63994abd8ffd2eab0fe, 0xaa9d737bbea502ee0ab01a, 0x536d4d94001a, 0x536d4bc001a, 0x1915ee6753bb2705b, 0x11ae436d4a4306a, 0x32af1ac96ceaa3430d0,
0x964955552c86cbbf9fb30e4, 0xab81f2a50b0fe, 0x46aaaa590876437f2930d0, 0x46aaaa59087537f2930d0, 0x11ad36d4a4306a, 0x86c0e7bbf30d0, 0xad36d48705b, 0x536d487018,
0xa47487018, 0x1b0438701a, 0x85d534209400eb05a, 0x8b0aa921551ca039a05a, 0x3235f9955094ae01b05b, 0x49492551ca06506a, 0x270d4fec7870d0, 0x2a7f63c1b5d0e4,
0x2a7f63cb5d0d0, 0x21204aff63cb5d0e4, 0x204aff63cb5d0e4, 0x171800126cd106, 0x2aaaa174c76e15504fe511a, 0x10b51aa5cea966ca9a122, 0x74dd31dba9fdac2e7d122, 0x8c25031a4a5042ea5d12b,
0x19b33940c69280112e, 0x20aff63cb5d0e4, 0x2ff63cb5d0d0, 0x20c6757b0dacb5d0e4, 0x8e1a096c20411a, 0x4a0b2094e404122, 0x2a14720412b, 0x336757b0dacb5d12b,
0x277eb84c64dacb5d12e, 0x5e30954aa1707ab12f, 0x2046a5284d20a2137, 0x3f6f04b5d0e4, 0x3f63cb5d0d0, 0x200000e48644810e4, 0x40001c1308c26e57b99528ba2b12b, 0x401975e150212e,
0xea5257750d95c49dd12b, 0x523cb5d0d0, 0xa47962010, 0xa4787010, 0x43586f413e018, 0x6c32ef413e038, 0xd8617413e038, 0xd861743e038,
0xbe4a34b4e0d0, 0x861743e018, 0x10c281e038, 0x237dd24d070d0, 0x23c17409a5697fd12b, 0x22c009e1bbf94acba12e, 0x7400384fd9312f, 0x21803add934d86d462d12e,
0x75bb2a707ab132, 0x3ad5995aed43d12b, 0x2fb5995afc3d12e, 0x3ad5995afc13d12f, 0x136c3efe02975ab03e, 0x250c28706e, 0x3610c28705b, 0xafcab5d82122,
0xe8582d12b, 0x1586b58711a, 0x2b0c2e81122, 0x12bc72ad5992ca526d049, 0x2578e55ab3259482d049, 0xaaf5542ba1a5b3d12e, 0x2502b0c287049, 0x102b0c287049,
0x2b0c287049, 0x10c287010, 0x1038701a, 0x10d042c1c05b, 0xaa87c9419c05b, 0x10406c05b, 0x46f237b8f7a0bc, 0x8de46f057a0d0,
0xb7c6f057a11a, 0x1682f057a11a, 0x1d5295f56e5e5ea670b12b, 0x26966675557675f543aa9f9dea9a12c, 0x80001e03333aaabb3a7bd4cc9ad9d9f9a12c, 0x74af057a12e, 0x3f670ff873d0a12b, 0x3670ff873d0a061,
0x56b630ff89f112b, 0x410ff8736a061, 0x417f8736a061, 0x417f877a061, 0x82f057a061, 0x9c955d57b74dbc8663b0bc, 0x1955d509b52779d59a0bc, 0x10257554213de96b0d0,
0x3aa1b736a45b359a0bc, 0x1955b7b77a45b549a04a, 0x104037a04a, 0x20806104a, 0x2080204a, 0x455a84907ab05b, 0xb8d051cab061, 0x10000001b8d051eb070,
0x5de40a9d70bc, 0xb8d051eb070, 0x43ca83c0be018, 0xa89051eb018, 0x4682becab05b, 0x4682beeb05b, 0x8d051eb018, 0x7ca673f59b0c84dde05b,
0x8d057b018, 0x1798792413061, 0x1681fa2b070, 0x806f0fb0d0, 0xa8c043ba2b058, 0x8c042f7b11a, 0x1347e7fd16c411d, 0x8c03657b11d,
0xeaf81743122, 0x2f486ca359026df0b008, 0x4651af7b008, 0x8c02f7b008, 0x225c5728b7e503e, 0x806f7b008, 0x10017b008, 0x803be2b03e,
0x100741b03e, 0x10047b03e, 0x975cb6d59063b061, 0x975ded50363b061, 0x12eb8b50363b061, 0x25b7a92d1414d0d0, 0xeb8f0363b061, 0xfb897163b0d0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkPacket oracle packet72 state72.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state73 : {s : Snap // s = advance oracle packet72 state72.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet73 : List Nat := [
0xb8f0363b061, 0xec8f163b0d0, 0x12e4b2c84eab11a, 0x8f0363b061, 0x2390503ab0d0, 0x2b19c03b11a, 0xc8f026ab049, 0xc8f9240b058,
0x191e040b038, 0x8f72c0b049, 0x11d2040b058, 0x11e040b038, 0xa834a743049, 0x3a5286ed53a56b061, 0x1d707240b061, 0xbe8e06b03a,
0xfb8b3b063b018, 0x129fe1076, 0xc92f2d681077, 0x17142c0b018, 0xb8393a2b061, 0xb81fa2b010, 0xfa49281061, 0x1703c0b010,
0xfa4240b018, 0xeebd99ca12aa41d303a, 0x5e5f00410b03a, 0x367286fd3b3a1049, 0x83f0040b03a, 0x1f0040b018, 0x103c0b018, 0x1d001b038,
0xb8c07fb03a, 0x8d20bb4abbb049, 0xb8d20b5b049, 0x9495294237811058, 0xb803ecab058, 0x171a402b03a, 0xeb803eeb049, 0x66e5f4a0fb4dbb058,
0x172c02b010, 0x9a1913695b03a, 0x96d01bb049, 0x9607bb012, 0x12c02b008, 0x1007b008, 0x17380a591010, 0x1f1c1c71012,
0x15d02c5038, 0x11c0b203a, 0x11c243018, 0x11c07012, 0x406002018, 0x212002038, 0x2002008, 0x21d6c8041a012,
0x229fbbaec107c018, 0x8a7eee282043018, 0xfcaaedaa040b01a, 0x2003aa034, 0x8a7fa282043018, 0x2287576f1a4a01a, 0x8a7fa28043018, 0x2bfa2804301a,
0x3fa28043018, 0x21d14027c01a, 0x43a28041a038, 0x1787f61aa903a, 0x43a2804301a, 0x3a2804303a, 0x17f863d78a0c303e, 0xf863d78a0c303e,
0x20aa5db655006d049, 0x863d78a0c303e, 0x403f5d2d20c303e, 0x21e3d78a0c303e, 0x23d78a0c3049, 0x47a0c20c304a, 0x47a060c3049, 0x8fb9d0a02a9504b,
0x11f73a14054104b, 0x373a1404c204d, 0x54e007058, 0x1000002400145ab05b, 0x373a1404304b, 0x148f60e302a4d04d, 0x46abfa181c8fc35975ab061, 0x23b8577c302d2d79a068,
0xbdb73a01541061, 0x14a9c7a0154106e, 0x9f4a03f40ba0a070, 0x89096e84003d2070, 0x373a0154104d, 0x47a014d40061, 0x80f73a0054306e, 0x962ed423075fdb20dd076,
0x80f73a014306e, 0x1b9d03dc3076, 0x373a014304b, 0x47a014304b, 0x940dbd00ba2b04b, 0x96f184ef4147bd779a04b, 0x6f414b7773dd04b, 0x25295e3aaca828eaeeee204d,
0x4a482aaca828eaeeee1204d, 0x4a0bed777990ba061, 0xe85021023da1206e, 0x2482aaca828eaeeee1204d, 0x20057414757773dd04d, 0x1f0d605754b2564ed06e, 0x11a05574149375970dab077, 0x20057414b77770dd01b,
0x20057414b7773dd01b, 0x4a0bed7771add04d, 0x81f3a0a5bbbceeba070, 0x42ea84112e9992077, 0x102baa616ed77d9732077, 0x8f02a105f6bbbbccdd077, 0x81ea105f6bbbbccdd079, 0x8af327a30aa9615853d5d07d,
0x22f414b7773dd079, 0x102aba6a4b75970dab07d, 0xfe8b3a07bbbdded07e, 0x231ed2eac8132ad308e, 0x41f414b7773dd092, 0x7414b7773dd01b, 0x1550cea37856564ee53b3204d, 0x8a009516a6b077,
0x7414b776dd03a, 0x2014c85e1d5d14b6e604d, 0xe8296eea1d07d, 0x227414b77f4d070, 0x20674097777753d093, 0x9e03dd02741097, 0x5e1d86b3aa33c937592eab04c, 0x178606743f926ee3ba070,
0x10076bd52a0070, 0x168001fa12b07d, 0x10fc0007d550a0, 0x10181038aa77750ab0a1, 0x10210635a20a2, 0x92e002d20ed0a7, 0x556fdcea648d5675ad33cf800b2, 0xa8974ce8d674264edd40b6,
0x1020810083e77750ab0b2, 0xab5be11d224333ed5d0b6, 0x1f25fc23a44843e7772d0b7, 0x1957392041bdd7eb215d0bc, 0x8100b92a972d0a1, 0x9612936e57ea972d0b2, 0x12c2416e57ea972d0b2, 0x40182dc92a972d0b2,
0x810392a972d0b2, 0x101021034d52a00c5, 0x1075e55050cc, 0x41593800b75ab0d0, 0x2500fa5a7c5db72b0dc, 0x2017aa3a7c5db72b0de, 0x810a9a152c6070e3, 0x80810392a95d027,
0x2794cf0aac372552a00dc, 0x5a500b92a95d05a, 0x290078c377e2cab0bc, 0xf86fa54075edea91cd0bc, 0x8100b92a95d05a, 0x810392a95d027, 0x10c8030072930a1, 0x75d238148702b211cd0b2,
0x148101ea91cd0a1, 0x8108497210dd0b2, 0x4b48101ea95d0a1, 0x818101ea90dd0dc, 0x1ff3bfb81009b8ed5ab0de, 0x54558101b8ed1cab0de, 0x818101ea95d0a1, 0x810f02a95d0dc,
0x8101ea95d027, 0x8000000cf1aeb4190d070, 0x1020191d41d0c5, 0x8d3c14d0dc, 0x967508241950de, 0x102091d41d061, 0x10203d41d061, 0x10f02ab4d0e1,
0x101eab4d0e1, 0x4a364fe6ba3d0e5, 0x946c9fcd41d0c5, 0x9a71aa50e20e5, 0x946bfcd41d0c5, 0x1000003a837b8e4ccab0e6, 0x1528d71cd41d0e6, 0x128d71cd41d0f8,
0x1728d34d41d0fe, 0x128d34d41d0c5, 0x2707144d0f8, 0x26b84c79af5d0fe, 0x20134d41d0f8, 0x13021e5928050fe, 0xb8cf50c9dcf7dc67ff1cd106, 0xb8cf50c9dcec2e33ffefd0b8,
0x15502d719d41d0b8, 0x17343c2d0010bc, 0x4286eeb430e4d11a, 0x9c8076c83d411c, 0x150ad719d41d11a, 0x83ef2ae5aadbcc9c154ee211d, 0xa87e17672800ab11f, 0x293d6cb69caa77b0ab11f,
0xac9f69591653a9597b0ab118, 0x150ad72541d118, 0x8024bbeae2cd11f, 0x237519555d74676b2a5affa8be6f32120, 0x1db3c3bdc376aa95d122, 0x20aa0170a541d11f, 0x20aa0172541d11f, 0x4687c369406dd4122,
0x5e64cf552eca75c670bbd9fab129, 0x81505d719d41d129, 0x8d975067eabb73eb299ff97b340b6, 0x1505d719d41d0b6, 0x5e5d4f55d929c7040b0b9, 0x103764bd03910c7, 0x14ade64cf55d9d9285c670eefd0b8, 0x2a01719d41d0b6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkPacket oracle packet73 state73.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state74 : {s : Snap // s = advance oracle packet73 state73.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet74 : List Nat := [
0x225d7cf552de340b0b8, 0x4e331ae8100dd2ed0c7, 0x846605abe86affbeae0ed05a, 0x2a0172541d03e, 0x9a7017141f305a, 0x20172541d0b6, 0x1f71e86a93bd6473bd9fab0c7, 0x8979b3d5277a9e1775ab0e6,
0xa86a9d2a2fd03e, 0x86a9d2a2fd03e, 0x2142ecc9e3d0c7, 0x228a69d2a2fd066, 0x8a69d2a2fd066, 0x1009d2a2fd01c, 0x21dc7a1aa4a68edd403e, 0x429e390e3d066,
0x804f5d4fd03e, 0x1009ea2fd01c, 0x14abc0103e, 0x10595551973e551abdceb01d, 0x230615a9e56471abda9dd027, 0x2394e39ebe2d027, 0x94e39ebe2d027, 0x9639ebe2d027,
0x8c79ebe2d03e, 0x20b2aaa37167caa357b2b01d, 0x1009ebe2d01d, 0x235327692a526ab027, 0x4a318a5376475dd5d03b, 0x1074153d41d027, 0xcd833394deb3e9f3775ab027, 0x134153d41d03b,
0x13453d41d03b, 0x2013d41d01c, 0xe855d95eeabdb2a501d, 0x1f0c1ea1503b, 0xee92baaabdd50af2a501d, 0x203d41d01d, 0x200007bb4030fe03e, 0xb89070fe061,
0x89070fbb066, 0x1532db4d07076, 0x265b0901e076, 0x40000f0c030fe07b, 0x1070fbb076, 0x432d69a97e041, 0x412a3c9f950ce9a06f, 0x865be354601c,
0x9ef2aa65aadbcc9c154ee20a0, 0x134001ea1910b6, 0x10cb42d4b106f, 0x5df7fcda5040a0, 0xba925968f9040b6, 0x10cb42d4601c, 0x21901d4601c, 0x22800e06f,
0xbcd860b0fbb056, 0xa5ad01d950a0, 0x2901d4601c, 0x1f9006e0b8, 0x2a716240b0b9, 0x12eb56754b210d950a9fb0c5, 0x203d46066, 0x9da1e2fe011,
0x138162fe011, 0x857075dfe03e, 0x103fe041, 0x10a1a2fe03e, 0x400c0e011, 0x25d6ebba87614157b503e, 0x865765021bb3a03e, 0x401daaaaa9ba1082ae2056,
0x81215512042a5061, 0x54084cf595551a042ae2064, 0x2ee630c21caea80957b0d0a0, 0x41a4483fbb3a0e1, 0x27aaa2c080c9997bb50b2, 0xbaa8bb0d555747281fbb50a1, 0xa4483fbb3a03e, 0x1048554495a157b490a1,
0xa4483fbb503e, 0x406cb955012b600a1, 0xb94a9936557e421035b72b0b2, 0x21452a8e153c2a10ab0b2, 0x452a8e1503ea12b0b2, 0x565543b8dbb50e1, 0x9540bfbb50b2, 0xa40bfbb50b2,
0x84dd61ffa20e6, 0x13f6d6ec2956eab0e8, 0xe8aa152be85ed590aeab0f8, 0x152870a37b720e8, 0x2aaaaaa3864bd377b50f8, 0x152870a37b50e8, 0x14870a37b501d, 0x250ade8af9592eab0e8,
0x148e28237b340f8, 0x148e28237b9106e, 0x148e28237b506e, 0x65747063d77f320a7, 0x42e57474972ad30f8, 0x64dcce57bd65541fa98deb3a0a0fe, 0x1937495ef595592c66bef5977f1a112, 0x85a4749a37b5305b,
0x10b48e0a37b5305b, 0x148e0a37b5305b, 0x21f952a09b19bbdccba112, 0x148e0a37b501d, 0xa4901df5d05b, 0x20124ac2aa906e, 0x148169b501d, 0x14817695070,
0x2902c35070, 0xa409b7594ba0dc, 0x8586429cfa543620e7, 0x42c32b17d2a1bf3118, 0x10000042d202adbabfed118, 0x2169012e4211a, 0x216902e42118, 0x32a6b2bc795d0a1e4211c,
0x148f1664203e, 0x2006900e6420c3, 0x2900e64203e, 0x29012e420c3, 0xac00a5f29610c, 0x228e0522b118, 0x101902f219610c, 0x2902e420c3,
0xa478eff620b2, 0x12801a07cab0dc, 0x1528f1dd220c8, 0x148f1dd220b2, 0x4a373f50c2c91a0c8, 0x1b0e55554729faab600a1, 0x29015d2207e, 0x80d46aa8e50eb229a0a1,
0x2ae3956f4bf5e9efacba001, 0x101081d590274108e, 0x40956c397ba2001, 0x1001cea50fa0a9a01b, 0x812a8097ba2001, 0x100812a817ba201b, 0x272854f203425d977f5104c, 0x812a817ba2001,
0x1025502d22001, 0x2f6839555535ae577b57f301b, 0x10ad07b2a38d772feba01b, 0x14b46375657a072ad0b056, 0x8041ee816efa202a, 0x1003d9502d22005, 0x4ab2f03d92eab02a, 0x25502dc62064,
0x25502d22001, 0x2902d22001, 0x5a902c6005, 0x2902c6005, 0x8000000009483548101c, 0x229c903eba4ab01d, 0x7c5083e0f5c602a, 0x7c509e0f5c603a,
0x229d207aba4d04d, 0x478d60351e4ab056, 0x228f1ef66b01d, 0x10414c9858102a, 0x8f1ef66b02a, 0x131a0b66b04d, 0x11e0b66b04d, 0x831e3643b03e,
0xf8a3c143b01d, 0x1063c143b01d, 0x3eb1e5d4d02a, 0x204e48f5b752eab02a, 0x23c143b01d, 0x2007a5b02a, 0x400c3b005, 0x400c601d,
0x419c029, 0x8a2c07ca02a, 0x42c004, 0x23b012c0e03a, 0x1b012c0e03a, 0x219006e03e, 0xb8bd95041, 0x20140e03a,
0x20034e03e, 0xde8574102ade041, 0x226542ca83d0004d, 0x2d05b4a1dfa53056, 0x233d4a0ca83d0005e, 0xbc1066641950a5d777c1305e, 0x640e041, 0x40e011,
0x2b322cbf62013, 0x32a0f4bea5013, 0x32a3cbea5013, 0x10ab8a06a5030, 0x55c14bea5030, 0x3a3cbea5013, 0x1000000b52c00030, 0x42cbea5013,
0xe8c2d03a, 0x42cbe704d, 0x5c1fe7056, 0x7407e705e, 0x4687ea5056, 0x41fea5013, 0x41fe7013, 0xa868c26035,
0x9dc24b2085275dd59404d, 0x100a83918c604d, 0xa83918c604d, 0x545dc8c6005, 0x155872d1f2d7597b3400a, 0x526eaaeb54a03056, 0xa8b18c6005, 0xa81d8c604b,
0xa8548c604d, 0xa868c6005, 0x2150105026, 0x2d3c00035, 0x12ca82ad22001, 0x89d778401f42004b, 0xb546cad2204b, 0x10d80e15bb046204d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkPacket oracle packet74 state74.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state75 : {s : Snap // s = advance oracle packet74 state74.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet75 : List Nat := [
0x114b6a82ad2a0056, 0x92d00f42005e, 0x16a82ad2a0056, 0x16a82ad22001, 0xa82ad22001, 0x2182d4600f, 0xba8d5509a504b, 0xa82ac6001,
0x491e976d3009, 0x13a83c6009, 0x175597a15d0f2bd7f3056, 0xa83c6001, 0x83c6001, 0x836522005, 0x101522005, 0x200522009,
0x522005, 0x46001, 0x106861004, 0x138da014d005, 0x271b4021005, 0x11b4021005, 0x293c021009, 0x13c021009,
0x2701e100a, 0x15d840f4d00f, 0x15d80f4d005, 0x2bb01e1005, 0x542d008100f, 0x114161011, 0x101e1004, 0x20c121005,
0x205821009, 0x7c582100a, 0x4582100a, 0x85821011, 0x821002, 0x13e009, 0x47a100a, 0x200a100a,
0x1f5700c, 0x93e1005, 0x3e1004, 0x21002, 0xc000, 0x266004, 0x7c33ceaead841528e7005, 0x21dcaceaead841528e7009,
0x6c5b92aaea8e331e5a00a, 0x22dcecaaea8e3348e700a, 0x450cb61d5012700c, 0x677577da33528e7009, 0x96a6840ca90200a, 0x19b31caca8e548e700c, 0x839e755656e49528e7005, 0x77577e4a33528e7005,
0x16dcea8e5528e7009, 0x3f2519add8e7005, 0x9fbef09add8e7009, 0x6d250700a, 0x3f239add8e7005, 0x4063aaac8d3538a7009, 0x7e4735b027005, 0x7e495b027005,
0x26ef85906700c, 0x10a95ab182700e, 0x227e49516700c, 0x7fe42d9067011, 0x7e495167005, 0x877067009, 0x336f790700c, 0x7e491e7005,
0x151deb20300c, 0x7d2b9991c4011, 0x2750832a107012, 0x150208255083a107013, 0x7427bc8f67011, 0xe8495379027013, 0x9c3779027013, 0x9c979027011,
0x2aa1b9f2b8eceb2013, 0x542eb7f7067013, 0x9c197127013, 0x2e0025017, 0x1585c3d7182700e, 0xe867d71827018, 0x2a1caa8149e11e7019, 0x4b27ed3aaab093f2701a,
0x9c9712700e, 0xfa4262da755e11e7011, 0x1241d56eb66ce7013, 0x9d21d067011, 0x9c9d067011, 0x9c91e7005, 0x427af9a700e, 0xa94a149a91011,
0x6dcf5167011, 0x200005815ed64dea02d1013, 0x84f516700e, 0x864b63b3c82d1011, 0x47ae9e7013, 0x11c82b2018, 0x13cd2acac9453509693019, 0xa8b5582b2018,
0xa8b55827018, 0x66ec14a4ad1019, 0xa8b5167013, 0x8f5167013, 0xbed80a7018, 0x2000001efe476867019, 0x9ac31e7018, 0x12c84990101a,
0x10000016a193ff9748701a, 0x98d1e7014, 0x921724e36011, 0x8f24e93011, 0x2108f659280ad1019, 0x849709e7012, 0x84971e700e, 0x8791e7012,
0x1f1d825027019, 0x8f1e7005, 0x9e81e7009, 0x3a1741eaa6572700e, 0x82f96700e, 0x10512700e, 0x130167009, 0x1bb0067011,
0x850a5c1e7012, 0x19901a7012, 0x1901a7012, 0x101a7005, 0x400001c3708081009, 0x17034a7009, 0x103f20ca7011, 0x1d1424a7011,
0x1d0a24a7009, 0x1d034a7009, 0x1062ca7010, 0x1034a7009, 0x3e60482010, 0x2715a07011, 0x1142927012, 0x1141a7011,
0x208027012, 0x10a512700e, 0x10a1a700e, 0x461a49c554013, 0x101e0027014, 0x20027009, 0x27004, 0xe003,
0x4000005, 0xeaac14092009, 0x55a2a82d0c10600e, 0x827f590ab275f5ac300e, 0xaac14092009, 0x5d41ed5075100e, 0x65aa0f6aeac51011, 0xaac15a08000e,
0xaac15a0000e, 0xaac1406009, 0x20af0d100e, 0x560af07011, 0x40d5a1fb032012, 0x279c0b1013, 0x82df57700014, 0x2e07543a1fb03017,
0xac1406011, 0x254a406017, 0x41755a14c87018, 0x26a5a00017, 0x415a0000b, 0x4140600b, 0x32385f0000e, 0x409bc83545cc8b32013,
0x44ca825641cc8b32013, 0x10e04ac8308b1a018, 0x105c005e8b3019, 0x803d641cc8b1a01a, 0x9fe175691010, 0x20b59030001d, 0x106aae470300009, 0x3a100f418001f,
0x57238b900011, 0x3238b900011, 0x202e470300009, 0x6470300009, 0x133c6c8700e, 0x3238d0300e, 0x420000e, 0x5468700e,
0x1501010700e, 0x168ad0700e, 0x14a8ad007010, 0xaa80d5005010, 0x1d901005010, 0x9a505010, 0x168a03010, 0x25034a003010,
0x2534a03010, 0x4a50011010, 0x168ad01001010, 0x15281a5003010, 0x1529a5003010, 0x16808ad01010, 0x15011aa05010, 0x1d0ba0001010,
0x1d00a07010, 0x420404207010, 0x4204204007010, 0x24a8d1010, 0x4a5011010, 0x4a5000011010, 0x12e800051010, 0x7400010,
0x644010, 0x1480805010, 0x8200010, 0x29240405010, 0x2a4800243010, 0x152010, 0x2a03540043010, 0x4a0010]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked75 : checkPacket oracle packet75 state75.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state76 : {s : Snap // s = advance oracle packet75 state75.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet76 : List Nat := [
0x2a00342010, 0xa800082010, 0x2682010, 0x24a401010, 0x10800104010, 0x4504010, 0x2174047010, 0x21694d001010,
0x216814d001010, 0x26942d01010, 0xca8053010, 0x1292a503010, 0x24a42903010, 0x19017010, 0x24a010, 0x1900126010,
0x452010, 0x5a00280010, 0x2500344010, 0x26800000a010, 0x520010, 0x24a80d1010, 0x12e8051010, 0x2a48243010,
0x134a687010, 0x1d1403a5010, 0xac8051010, 0x15041a5010, 0x3a1741010, 0x2a4a43010, 0xca800053010, 0x2100012010,
0x4200020010, 0x268000a010, 0x1274003493011, 0x42040401012, 0x208000a012, 0x1d00014012, 0x7402e800053012, 0xc893012,
0x23d01c3012, 0x36b01c3012, 0x22fa43012, 0x3a174780012, 0x13a8000dd7012, 0x2318077012, 0x135691a43012, 0x1bf0cd001012,
0x32a071012, 0x410002c3012, 0x8e00d5d80a012, 0x200d5d80a012, 0x32165003012, 0x36702c3012, 0x100000215031012, 0x24a85560002012,
0x3b600003012, 0xa9802012, 0x1ff071012, 0xa800141012, 0xa980002012, 0x451800009012, 0xe9800031012, 0x74000d91012,
0x2b1a451012, 0x4a2c947a012, 0x1000215031012, 0x5c3000011012, 0x204042780012, 0x810a9a52ca06012, 0x12dc0002b360012, 0x40e05a012,
0x56400000012, 0x8a01e107a5012, 0x2704001a5012, 0x10ba174180012, 0x10215914a005012, 0x812a15024a5012, 0x1000116b360012, 0x100010ac51012,
0x100e50f204012, 0x92032a07012, 0x17c800051012, 0x2680002012, 0x124387012, 0x46ae74b4012, 0x2bb6f4a523a012, 0xeac9203ba003012,
0x148098ea1501a5012, 0x100d143fa91012, 0x103ce81012, 0x2e002d7820012, 0x102c36d63a012, 0x2d0e03012, 0x80d82012, 0x10c0427820012,
0x80d55900ab25012, 0x422c01012, 0x100e3f565012, 0x124374180012, 0x1166012, 0x24f8031012, 0xa9dd20523a012, 0x1025342a05012,
0x11d9fa02604012, 0x85ab2cad0e81012, 0x42ca85d00d7012, 0x11872d781012, 0xd93e03012, 0x108e043012, 0xbcb5aa48790c3012, 0x4102c3012,
0x102004a47d7012, 0x13c4012, 0x40db5d99780012, 0x45034e1fa3a012, 0x40e07012, 0x424481012, 0x4246381012, 0x741e51e1071012,
0xaf8ec2523a012, 0x8b4c96747865af3012, 0x151a31f43012, 0x6c3805a012, 0xbca687012, 0x168001fa15012, 0x1f25fc23a44843e7d7012, 0x82b2700165012,
0x2e33d52773df719fc11012, 0x19b066729bd67d3f25012, 0x228e0525012, 0x946e630c2c91a012, 0x4e50a9e40684bbe551012, 0x42b41eca8e35dc31a012, 0xe8c7012, 0xd8d5509a5012,
0x54d0081012, 0x47c87012, 0x2e28387013, 0x233d56654970573a53018, 0x467acaca92e087a53019, 0x1d2d7f43550a8f211e501a, 0x2bfa1aaaaca8f2107a501a, 0x9ea5838b0a01d,
0x11c27a1aaaa83486d3a501f, 0x9ea594186c0a00d, 0x8008a67aaaa83f5d845a01f, 0x4172f1c1eca8e35dc31a021, 0x200259bd0d555654771aee7a01b, 0x27aaaa8326c3a0fa01b, 0x22ad8701f, 0x9ea5941845a00d,
0x9ea594185a00d, 0x9eb2b2a4badd4b7a9101a, 0x9eb3aa33badd4b62fa01a, 0x9ea583a41a018, 0x9ea58385a00d, 0xc8000a4bdd1018, 0x55ce5d1872a024701a, 0x4e336554e1cbaac2eb5a018,
0x2a59c085a01b, 0x13900003d701d, 0x2ae5e8c3950f0d9c4021, 0x1572f64dd0e90d8d1021, 0x17572f6495507b210a7410a022, 0x361e4d595064d815a01a, 0x27b2ac9b98eaaaa0249301d, 0x1010aa583815a01a,
0x80d5d3940f6001d, 0x13de835304021, 0x104c83b201e5640c13022, 0x100aa58385a016, 0x8094351e4d8a501a, 0x40a1aca8326d3a501d, 0x2a58385a00d, 0x433000019016,
0x21830c07819016, 0x2050c0b5019016, 0x8000a8b91018, 0x2000001c1087650ea9a1cb9101a, 0x2a5838700d, 0xa4125838d1016, 0x8077876187018, 0x4125838d1016,
0x25838b2013, 0x25838700d, 0x8708b2010, 0x838b2010, 0x41d3a5013, 0x116087016, 0x98749d87018, 0x838a5010,
0x838700d, 0x8b204010, 0x9a0400a, 0x4f0181010, 0x230181012, 0x10181010, 0x8707012, 0x43002013,
0x100200a, 0x64080c300b, 0x1531fa24300d, 0x203630a43010, 0x12ce59681012, 0x2a63c14300d, 0x54c00c300d, 0x24ac06010,
0x13195f61903012, 0x2738615304013, 0x1f0d6243010, 0x17f2897381012, 0x2a0d4100013, 0xe97e394100013, 0x3e180c300b, 0x3e29c0000d,
0x2a0803010, 0x3e014300b, 0x6c0900009, 0x2161c400f, 0x3e00500b, 0x21218700d, 0x2d340000f, 0x4240000d]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked76 : checkPacket oracle packet76 state76.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state77 : {s : Snap // s = advance oracle packet76 state76.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet77 : List Nat := [
0x4004009, 0x10300b, 0x40600d, 0x11da8700f, 0x2e306010, 0x1246343012, 0x1482d7a5013, 0x9a0700c,
0x1b0e04300f, 0x1028b1a243010, 0x112a24300e, 0x112a0700e, 0x2a0700e, 0x20700c, 0x20000e, 0x8200f,
0x9010, 0x8001011, 0x1000000002012, 0x400000000002013, 0x26007, 0x20002014, 0x40000016, 0x14012,
0x10004013, 0x2043006, 0x43006, 0x80007, 0x12002, 0x20006, 0x203003, 0x402006,
0x106003, 0x1000700b, 0x100000000000500b, 0x100000000000700b, 0x4007001, 0x804001, 0x2003004, 0x807000,
0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet77.map decode) state77.val = true := by decide +kernel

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
    (OMA.R45Chronology.load_valid oracle a (baseF ++ cube4) 0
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

private theorem good70 : Good state70.val :=
  nextGood state69.val packet69 state70 good69 checked69

private theorem good71 : Good state71.val :=
  nextGood state70.val packet70 state71 good70 checked70

private theorem good72 : Good state72.val :=
  nextGood state71.val packet71 state72 good71 checked71

private theorem good73 : Good state73.val :=
  nextGood state72.val packet72 state73 good72 checked72

private theorem good74 : Good state74.val :=
  nextGood state73.val packet73 state74 good73 checked73

private theorem good75 : Good state75.val :=
  nextGood state74.val packet74 state75 good74 checked74

private theorem good76 : Good state76.val :=
  nextGood state75.val packet75 state76 good75 checked75

private theorem good77 : Good state77.val :=
  nextGood state76.val packet76 state77 good76 checked76

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H4 := by
  intro a hF hU
  apply finalPacket oracle a state77.val packet77
  · apply good77.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := RamseyCubeCopy.cube_closed
