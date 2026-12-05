import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24964
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f,0xaa00aa00aa00aa00,0x3333333333333333,0xf000f000f000f000,0x3333000033330000,0xff00ff00ff00ff,0xff000000ff000000,0xfcfcfcfcfcfcfcfc,0xffff0000ffff,0xf0f00000f0f00000,0x5555555555555555],[0xcccc0000cccc0000,0xfaf0faf0faf0faf0,0xf0000000f0000000,0xcfcfcfcfcfcfcfcf,0xf0f00000f0f0000,0xf000f000f000f00,0xc0c0c0c0c0c0c0c0,0xfff0fff0fff0fff,0x8888888888888888,0x55ff55ff55ff55ff,0xfc00fc00fc00fc00,0x303030303030303,0xffffff00ffffff,0xf3f3f0f0f3f3f0f0,0xa0a0a0a0a0a0a0a0,0x8a8a8a8a8a8a8a8a],[0xfcccfcccfcccfccc,0xfff0f0f0fff0f0f0,0xf0fffff0f0fffff,0x3030303030303030,0xfcfcccccfcfccccc,0xfcfc0000fcfc0000,0xcc00cc00cc00cc00,0xc0c0c0c0c0c0c0c,0xaf0faf0faf0faf0f,0x50f050f050f050f,0xff0f0f0fff0f0f0f,0xbb33aa00bb33aa00,0xfffffff0fffffff,0xcf00cf00cf00cf00,0x3300330033003300,0xffccccccffcccccc],[0xfcfcf0f0fcfcf0f0,0xfc000000fc000000,0xaaaa0000aaaa0000,0xa0a0a0a0a0a0a0a,0xeecceecceecceecc,0xcfcf0000cfcf0000,0xcfcfcccccfcfcccc,0x3ff03ff03ff03ff,0x3030000030300000,0xc000c000c000c000,0xfa00fa00fa00fa00,0xfff00000fff0000,0xfcf0fcf0fcf0fcf0,0xcfcf0f0fcfcf0f0f,0xf0f0f000f0f0f0,0x3333ffff3333ffff],[0xfcccccccfccccccc,0xf0000000f000000,0xfff0fff0fff0fff0,0xf8f8f8f8f8f8f8f8,0xbbbbaaaabbbbaaaa,0xcfcccfcccfcccfcc,0x303000003030000,0xfc00cc00fc00cc00,0xfaf00000faf00000,0xfaf0aa00faf0aa00,0xfefcfefcfefcfefc,0xcc000000cc000000,0xc0c00000c0c00000,0xba30ba30ba30ba30,0x3300000033000000,0xeeeeeeeeeeeeeeee],[0xccffccffccffccff,0x8c0c8c0c8c0c8c0c,0xfc00f000fc00f000,0xecececececececec,0x8888ffff8888ffff,0xcf0fcf0fcf0fcf0f,0xfcf0f0f0fcf0f0f0,0xf00ff000f00ff00,0x303333303033333,0xf0fffffff0ffffff,0x8f8f8f8f8f8f8f8f,0xbb00aa00bb00aa00,0x303ffff0303ffff,0xfccc0000fccc0000,0x333033303330333,0xfcccf000fcccf000],[0x3000300030003000,0xa0a00000a0a00000,0xaa000000aa000000,0xa000a000a000a000,0xfafafafafafafafa,0x7777555577775555,0xc0cffff0c0cffff,0x2222000022220000,0xcfffcfffcfffcfff,0xcfcfffffcfcfffff,0xf0c0c0c0f0c0c0c0,0xccffffffccffffff,0xa8a8a8a8a8a8a8a8,0xffccffccffccffcc,0xc3c3c3c3c3c3c3c3,0xaf0f0000af0f0000],[0xaf0faa00af0faa00,0xf300f000f300f000,0x8a8a0a0a8a8a0a0a,0x3f3f0f0f3f3f0f0f,0x3030f0f03030f0f,0xffaaffaaffaaffaa,0x300030003000300,0xf0f0f000f0f0f,0xcececececececece,0xf0fff0fff0fff0ff,0x30f030f030f030f,0x44cc55ff44cc55ff,0xba30aa00ba30aa00,0xffa0a0a0ffa0a0a0,0x3ff0fff03ff0fff,0xcc0c0c0ccc0c0c0c],[0xc0c0f0f0c0c0f0f,0xf3f0f0f0f3f0f0f0,0xf800f800f800f800,0xf8f80000f8f80000,0x707070707070707,0xf888f888f888f888,0xf8f88888f8f88888,0x8a008a008a008a00,0xcf000f00cf000f00,0xc000c000c000c00,0xc0c00000c0c0000,0xaaffaaffaaffaaff,0xf0c0f0c0f0c0f0c0,0xff0fff0fff0fff0f,0xf3f3f3f3f3f3f3f3,0x3f3f3f3f3f3f3f3f],[0x50f0000050f0000,0x45cf45cf45cf45cf,0xccfcfcfcccfcfcfc,0xefcfefcfefcfefcf,0xfa000000fa000000,0xc0000000c0000000,0xccc0ccc0ccc0ccc,0xfffcfcfcfffcfcfc,0xfcf00000fcf00000,0xfcf0cc00fcf0cc00,0xf333f000f333f000,0x33333300333333,0x8a888a888a888a88,0x88aa88aa88aa88aa,0xee00ee00ee00ee00,0x1111111111111111],[0xafafafafafafafaf,0x88ff88ff88ff88ff,0xbb33bb33bb33bb33,0xa800a800a800a800,0x8800880088008800,0xaeaeaeaeaeaeaeae,0xab03aa00ab03aa00,0x44ff55ff44ff55ff,0x2303230323032303,0x3ffffff03ffffff,0x3ff000003ff0000,0x3ff33ff03ff33ff,0x30f0f0f030f0f0f,0xcf0f0f0fcf0f0f0f,0xff0c0c0cff0c0c0c,0xf2f2f0f0f2f2f0f0],[0x8b8b8b8b8b8b8b8b,0xff888888ff888888,0x8f008f008f008f00,0x8f8f00008f8f0000,0x8f888f888f888f88,0x8f8f88888f8f8888,0x50fffff050fffff,0xab03ab03ab03ab03,0x50f55ff050f55ff,0xaf0fffffaf0fffff,0xfe00fe00fe00fe00,0x5ff05ff05ff05ff,0xfa00aa00fa00aa00,0xffc0c0c0ffc0c0c0,0xcf03cf03cf03cf03,0xccc0c0c0ccc0c0c0],[0x8a0a8a0a8a0a8a0a,0xcf0f0000cf0f0000,0xcf0fcc00cf0fcc00,0xcfcc0f00cfcc0f00,0xf3f30000f3f30000,0xc0ccccc0c0ccccc,0xfaf0f0f0faf0f0f0,0xf0c0c0c0f0c0c0c,0xcf000000cf000000,0xaa0a0a0aaa0a0a0a,0x7575757575757575,0xcecccecccecccecc,0xcf00cc00cf00cc00,0xa000a000a000a00,0xa0a00000a0a0000,0xeaeaeaeaeaeaeaea],[0x3322332233223322,0x3330333033303330,0xbbaabbaabbaabbaa,0xe0e0e0e0e0e0e0e0,0xfefefefefefefefe,0x505050505050505,0xf0a0f0a0f0a0f0a0,0xfaaafaaafaaafaaa,0xc8c8c8c8c8c8c8c8,0xa8a0a8a0a8a0a8a0,0x30f030f030f030f0,0xf3f0f3f0f3f0f3f,0xf0c0f0c0f0c0f0c,0xcc0ccc0ccc0ccc0c,0x33ff33ff33ff33ff,0xccc0ccc0ccc0ccc0],[0xff33ff33ff33ff33,0xaaf0faf0aaf0faf0,0x8c0cffff8c0cffff,0xc3c3ffffc3c3ffff,0xc3c30000c3c30000,0xc3c3c0c0c3c3c0c0,0xc3f3c3f3c3f3c3f3,0xc3c3f3f3c3c3f3f3,0xc333c333c333c333,0xc3c33333c3c33333,0xff0f0f00ff0f0f0,0x3303030333030303,0x7700550077005500,0xf8000000f8000000,0x7ff07ff07ff07ff,0x707ffff0707ffff],[0x700070007000700,0x707000007070000,0xf8880000f8880000,0x777077707770777,0xf8888888f8888888,0x8fff8fff8fff8fff,0xf8008800f8008800,0x707777707077777,0x8f8fffff8f8fffff,0xf0808080f0808080,0x88ffffff88ffffff,0xa0ffffffa0ffffff,0xb3b3a0a0b3b3a0a0,0xfefc0000fefc0000,0x103010301030103,0xfeccfeccfeccfecc],[0xfefceeccfefceecc,0xfefcccccfefccccc,0xcdcfcdcfcdcfcdcf,0xfefcaa00fefcaa00,0xc0ffffffc0ffffff,0x30fffff030fffff,0x30f0000030f0000,0x30f33ff030f33ff,0xcf0fffffcf0fffff,0x8aaa8aaa8aaa8aaa,0x8a8aaaaa8a8aaaaa,0xcf00ff00cf00ff00,0xf3f3f3f0f3f3f3f,0xffcfcfcfffcfcfcf,0xf0f3f3f3f0f3f3f3,0xff303030ff303030],[0xff0a0a0aff0a0a0a,0xcfcccccccfcccccc,0x88aaaaaa88aaaaaa,0xc0f0f0f0c0f0f0f0,0xf000ff00f000ff00,0xf0ff0000f0ff0000,0x30ff30ff30ff30ff,0x3030ffff3030ffff,0xcfcc0000cfcc0000,0x3033303330333033,0x3030333330303333,0xa8a80000a8a80000,0xeccceccceccceccc,0xa888a888a888a888,0xa0000000a0000000,0xaaa0aaa0aaa0aaa],[0xececccccececcccc,0xa8a88888a8a88888,0xa0aaaaa0a0aaaaa,0xeecccccceecccccc,0xaa888888aa888888,0xaaa0a0a0aaa0a0a0,0xffffffff00000000]]

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,5,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 296 [0x45f44,0x40770,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 9114861777597660798
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0],[1],[0,1]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,5,8,9,12,13,14,15,10,11,3]]
def s1_d_3 : List (List Nat) := decSt W_tab 296 [0x45f59,0x40765,0x6b886]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 296 [0x4a88ce1,0x50e26a5,0x4a88cce,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 5 [0x23800]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 4 = s1_d_4.length := by decide +kernel
def s1_d_5 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelNA s1_T 5 s1_d_5 := levelStepA_fast (nl := 4) (nx := s1_x_4) (decHints s1_P 12 [0x8282988868480]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 6 := lowSearchA s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_2 : List (List Nat) := decSt W_tab 296 [0x448]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 296 [0x45f45,0x41d5d,0x40770,0x40890,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 5 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 5) (nx := s2_x_3) (decHints s2_P 5 [0x88880]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 10055284024492657547
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,128]
def s3_QM : List Nat := [4,16,32,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10086528223656184826
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(6148914691236517205,5,[2,1,3]),(18374966859414961920,4,[0,1,2])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,0)]),(1,[]),(0,[(2,1,0)]),(2,[]),(0,[(2,0,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(1,[(2,2,0)]),(1,[(0,1,2)]),(1,[(2,1,0)])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,256,512,2048,32768]
def s4_QM : List Nat := [1,4,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 11 63 10 6 64 18300341342965825 1152921504606846975 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,4,2,3,7,6,11,5,15,16,17,22,24,12,18,19],[21,23,29,8,13,25,28,30,31,32,34,14,20,26,27,35],[9,10,33,36,37,38,39,40,42,43,46,47,48,50,51,52],[53,54,55,56,57,58,59,61,62,63,64,68,74,75,1,41],[44,45,49,60,65,66,67,69,70,71,72,73,76,77,78,79],[80,81,82,83]]
def s4_d_3 : List (List Nat) := decSt W_tab 296 [0x67970d00]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 296 [0xb66bc4b7,0x31b7d59,0x67b5cb65,0x397c6ad00,0x34baa46,0x4d7644b,0x3c500c3b,0x4af3c37,0x4af93ed,0x31b7d5a,0x31b896f,0x32ce146,0x4b89b4b,0x64452fb,0x31bd478,0x50f8acb,0x31c6ae7,0x31e599e,0x4aa13a3,0x7c55afb,0x383c40e,0x7d3c903b,0x31bd506,0x5101a25,0x5102efb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 2 [0x66]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 25 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 296 [0x398dcbfa5,0x4dc63e965,0x39895e465,0x397c6ad68,0x40ecd9ece,0x5d85caed3,0x3a7bd9de5,0x42f42b1dd,0x42f4a8ee5,0x3ee560565,0x42f428a90,0x42f43e0ce,0x397c6ad9e,0xb48a19dcd3,0xd2eca09ae5,0x398e0c265,0xd2eb0cdc90,0xd2eb0e32ce,0x77c39a09e5,0x3bcdec565,0x3a73a9970,0x3a73bf0ce,0x397c6ace4,0x1740ec5cd3,0x397cd835d,0x31ba3e8,0x397f5778e,0x34b9d8e,0x4d75793,0xc4a0281ae5,0x3987dd3e5,0xc49e945b70,0xc49e95b2ce,0x4e1071765,0x3c6252165,0x77c5206ae5,0x397cd5af0,0x397cd5c10,0x397c6ace0,0x3a10d08ce,0x56a9c18d3,0x77c38cab70,0x77c38cac90,0x77c38e02ce,0x31b8948,0x397c6b986,0x31cdf86,0x397c6b98b,0x4a8998b,0x31b7cb7,0x397c80686,0x31e2c86,0x397c8068b,0x4a9e68b,0x397c7612d,0x397dc0fa5,0x397c6acde,0x562e2ce3b,0x39a244c0e,0x3b20e06ce,0x39953be46,0xfdd077b2ce,0x397c6acce,0x39953be3b,0x6359e3b,0x397c748e5,0x3982d9ce5,0x31bd46d,0x44fb8cb65,0x5639748d3,0x5d9e868d3,0x50f7e13,0xda12d62cd3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 25) (nx := s4_x_4) (decHints s4_P 104 [0x551cb3db0388b70818bb0008b386880,0x28b1980bdb420983902893db7889b5eb,0xb99105a906bdb40e985bfb15b61b8991,0xa04b79051aa524b4914db290a3448205,0x1b1b5a17a12ab92a10]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 73 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 296 [0x3982c46a5,0x42f428965,0xd2eb0cdb65,0x3a73a9965,0x31ba3dd,0xc49e945b65,0x397cd5ae5,0x77c38cab65,0x31b7b70,0x31b7c90,0x397c6acce,0x31cd2ce,0x397c6acd3,0x4a88cd3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 73) (nx := s4_x_5) (decHints s4_P 233 [0x888921884bab0db1e288cb0218860022,0x8a90008b2fb01186a218d91010112228,0x8ca00ba3b17a00018a7b7b00881a00a1,0x1d04b7981d21110d000d18fa00121ea1,0x870d120d10101a912888830d14b3b7a9,0xd2e08888a0d7223b3b4bba70a73e2118,0xc1d28884ba0d6b203b40dfb9a9b8b0b1,0x2d3f1d45b3b0b2bbb3b1a3db418d1d0,0x42d28ab01d3c0d4232d3bda3e946b488,0x2d19b3bd0d160d1ea151b972d1852d10,0x21d5e0d4b212a5ebb96bb9b2d1892d18,0x5b2b]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 14 = s4_d_6.length := by decide +kernel
def s4_d_7 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelNA s4_T 7 s4_d_7 := levelStepA_fast (nl := 14) (nx := s4_x_6) (decHints s4_P 21 [0x88884a0fb2888db0cb09b28b262]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 8 := lowSearchA s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 1953184666628070171
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,16]
def s5_QM : List Nat := [4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := decSt W_tab 296 [0x45f45,0x55ee7,0x40770,0x40890,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 13672292666396491197
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[1]],[0,2,3,4,5,7],[1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,4,8,16,32,128]
def s7_QM : List Nat := [2,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,3,4,0,7,5,10,1,8,9,14,15,6]]
def s7_d_3 : List (List Nat) := decSt W_tab 296 [0x5aeda5,0x4fdad,0x117bdd,0x40765,0x56b86,0x6b886]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 6 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 296 [0x4a88ce1,0x50e26a5,0x4a8a19d,0x141c7965,0x4a88cd8,0x40770,0x4a88cce,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 6) (nx := s7_x_3) (decHints s7_P 10 [0x8812680043]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 8 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 8) (nx := s7_x_4) (decHints s7_P 12 [0x84987b888085b83]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 10084557868753980403
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SlicePropA s8_R s8_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(6148914691236517205,5,[2,1,3]),(14757395258967641292,4,[0,2,3]),(12297829382473034410,6,[1,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0)]),(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(2,1,0)]),(2,[(2,0,0)]),(0,[(2,0,0)]),(0,[(2,2,0)]),(3,[]),(2,[(2,2,0)]),(2,[(1,0,1),(0,3,2)]),(2,[(0,0,2),(1,3,1)]),(2,[(1,0,2),(0,1,3)]),(2,[(2,1,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(0,1,2)]),(2,[(1,1,2)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[0,1,4,5,6,7,8,9,11,15],[2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,2,16,32,64,128,256,512,2048,32768]
def s8_QM : List Nat := [4,8,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 24 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,9,2,4,14,6,10,7,24,25,26,3,5,29,30,33],[8,36,44,27,28,31,32,37,39,41,45,63,0,34,35,38],[40,46,47,48,49,51,52,56,42,43,50,54,55,58,61,16],[64,53,12,57,59,60,62,15,17,19,65,68,22,69,70,72],[73,75,76,78,79,82,83,84,85,88,93,94,11,13,18,20],[66,67,21,71,74,23,77,80,81,86,87,89,90,91,92,95],[96,97]]
def s8_d_4 : List (List Nat) := decSt W_tab 296 [0x679469a1,0x328f22e,0x141c91b3,0x36905f9,0x3d6a551,0x338e986,0x4c4a38b,0x31b93d0,0x338e758,0x6505b3b,0x31b7c02,0x4a9425b,0xdeefd9f,0x29c0a567,0x36905e7,0x4af3e60,0x4a88f30,0xdeeeb1e,0x31b7c03,0x31c3340,0x320d906,0x4ac930b,0xdb868d1e,0x6384abb,0x67b5cb65,0x36905e5,0x29c0a604,0x5e6f6f65,0x29c1fcce,0x4a88d00,0x3690685,0x36906ba,0x3690710,0x31cd343,0x5e50b0d3,0x31cd3a3,0x38a7225,0x31cd3a4,0x31cd3a5,0x7c55afb,0x440454e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 41 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 296 [0x397c6c1b1,0x328d8d1,0x397c6d431,0x397cd5af9,0x77c38cab79,0x31b93b0,0x397c6c3ee,0x31ce9ee,0x397c6c3f3,0x4a8a3f3,0x397c6c19f,0x3a73a9967,0x397c6d41f,0x397cd5ae7,0x4af3ae7,0x397c6af20,0x31b7ee0,0x397c6af1e,0x31cd51e,0x4a88f23,0x397c6ea15,0x3a73aaf5d,0x3a10d1d9d,0x397c6ad58,0x397e01390,0x3996bcd8e,0x562fadd93,0x3a73ac1dd,0x77c39a09e5,0x3bcdec565,0x29c0a565,0x3a73bf0ce,0x1740ec5cd3,0x397c6d4bd,0x3f16ef81d,0x3f16d7965,0x36905e5,0x56a9c401d,0x397c6ada7,0x397f57790,0x39981318e,0x563104193,0x3987dd3e5,0x3d3f9e5,0xc49e95b2ce,0x77c5206ae5,0x397cd5c10,0x397c6ace0,0x3a10d08ce,0x56a9c18d3,0x397c7aa05,0x77c38cac90,0x77c38e02ce,0x4702f0d65,0x39953c086,0x562e2d08b,0x4702f0e90,0x19229d88c90,0x397c80686,0x31e2c86,0x397c8068b,0x4a9e68b,0x397c6acf0,0x397c6acde,0x562e2ce3b,0x39953be58,0x3b20e06ce,0x39953be46,0xfdd077b2ce,0x39953be3b,0x6359e3b,0x44fb8cb65,0x5d9e868d3,0xda12d62cd3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 41) (nx := s8_x_4) (decHints s8_P 173 [0x8595349c930098039b92290194a0094a,0x924a1b1b692b3296a8982b597375b198,0xa18a9830a10d498880a3999398397a2f,0x28ba094a0990b2a63891311ba97373b1,0xd89fb1ea7198ea042dda020d0baabf9,0xa49c0d303988faa0dbb7a40db90230d3,0x98b2880a397e0d160d0ab01050d872bf,0x1070d70d2a53a840a98b49696db4c974,0x893a6b14eb01daa480d79a78d93a5b]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 74 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 296 [0x31b7b79,0x31b7b67,0x397c6c19d,0x3a73a9965,0x397c6d41d,0xc49e945b65,0x397cd5ae5,0x77c38cab65,0x397c6acd0,0x31b7c90,0x397c6acce,0x31cd2ce,0x397c6acd3,0x4a88cd3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 74) (nx := s8_x_5) (decHints s8_P 261 [0xf91885a2e28888590228b908190092e2,0x8aa62d82a018b8b093210d18880a2218,0xd011d0890d084b2a06a380219011d88,0xd72d60d10da88cb6b8b2932b0d2fa04,0x2b90131d0a2d092d082d10380210888e,0x32121c988861dbb16bdb9a04b8db41d3,0x590510e2d0330211891dcb151d0c2dea,0xd58a55503d0f2d05508b1d503a07b0a0,0x6b1a4469123d013d32888d1d55303b61,0x80d400d44fb488833d444bd1d42bfb4b,0x110d16e973d101331288b3bb1d44342b,0xd66679693d183d16817bf1d8181d121d,0x4b1b4bc1d66314b20]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 14 = s8_d_6.length := by decide +kernel
def s8_d_7 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelNA s8_T 7 s8_d_7 := levelStepA_fast (nl := 14) (nx := s8_x_6) (decHints s8_P 20 [0x88888e93388888293191e3093]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 8 := lowSearchA s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 7957419012188434030
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64]
def s9_QM : List Nat := [1,16,128]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,4,1,2]]
def s9_d_3 : List (List Nat) := decSt W_tab 296 [0x55ee7,0x40890,0x55ece]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 296 [0x40765]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 5 [0x83810]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 13690025860516331004
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (6148914691236517205,6,[1,2,3]) := mkSliceA (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceDA := [(6148914691236517205,6,[1,2,3]),(18374966859414961920,6,[0,1,2])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,0,1)]),(1,[(0,1,2),(1,1,2)]),(1,[]),(0,[]),(1,[(2,2,0)]),(0,[(2,1,0)]),(0,[(2,1,0),(2,0,0)]),(1,[(2,2,0),(2,1,0)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(1,0,1)]),(1,[(1,1,2)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[1]],[2,3,4,5,6,7,8,10,11,12,13,15],[0,1,9,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,8192,32768]
def s10_QM : List Nat := [1,2,512,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 12 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[5,3,4,2,10,12,13,0,15,6,8,11,14,16,1,17],[9,24,18,19,7,27,28,32,21,22,20,23]]
def s10_d_4 : List (List Nat) := decSt W_tab 296 [0x328db98,0x33639a4,0x31b7c06,0x4e0b225,0x31d8cf6,0x4720cace]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 6 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 296 [0x3a73c059d,0x328efdd,0x397c6ad58,0x3996bcd8e,0x3a73bf0ce,0x397c6ace4,0x397c6acf0,0x397dc0fa5,0x39953c086,0x39953be58,0x3b20e06ce,0x31e2c86]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 6) (nx := s10_x_4) (decHints s10_P 23 [0x8800e19ab828ab83885698578777]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 12 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 296 [0x397c6c19d,0x3a73a9965,0x397c6acce,0x31cd2ce]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 12) (nx := s10_x_5) (decHints s10_P 63 [0x96ab54441488909bb4b296ab5380e3b1,0x82f982288b1e0328bb0139859e9430e3,0x221bdb0018223e8228eb0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 4 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 4) (nx := s10_x_6) (decHints s10_P 14 [0x338498db181e3855e1]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 8 := lowSearchA s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 1925881177268951738
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SlicePropA s11_R s11_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,5,[0,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(2,[]),(1,[]),(2,[(2,0,0)]),(1,[(2,0,0)]),(0,[(2,0,0)]),(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s11_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[4,9,5,10,0,12,2,6,11,13,16,7,8,1,14,15],[3]]
def s11_d_4 : List (List Nat) := decSt W_tab 296 [0x50e27cf,0x50ed9dd,0x31bd350,0x31b7d28,0x4ea0f0f,0x4a88ce2,0x4a88f28]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 7 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 296 [0x31bd345,0x4a88ccf,0x397c6acd8,0x31b7b70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 28 [0x700b7872b5806898bb636bb848549b43,0x390b]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 4 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 4) (nx := s11_x_5) (decHints s11_P 21 [0x221100851112e024b211300]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 7 := lowSearchA s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 12460524401540771052
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,4096,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 4538571777592016636
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,6,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s13_QM : List Nat := [1,2,256,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := decSt W_tab 296 [0x31b7b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5fe0]) s13_cfg (LevelNA_nil s13_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 7 := lowSearchA s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 10084679901659790064
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (3674993371882992384,5,[0,2,4]) := mkSliceA (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (2459565876494606882,6,[2,3,4]) := mkSliceA (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SlicePropA s14_R s14_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SlicePropA s14_R s14_T (1229782938247303441,5,[2,4,3]) := mkSliceA (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SlicePropA s14_R s14_T (6148820867675914240,5,[2,1,3]) := mkSliceA (w := 16) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SlicePropA s14_R s14_T (6124988953138320640,5,[2,1,4]) := mkSliceA (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SlicePropA s14_R s14_T (12297829382473034410,8,[1,2,3,4]) := mkSliceA (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SlicePropA s14_R s14_T (18374686483949813760,4,[0,1,2]) := mkSliceA (w := 24) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SlicePropA s14_R s14_T (12297641735351828480,6,[1,2,3]) := mkSliceA (w := 17) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SlicePropA s14_R s14_T (14757170082422194176,4,[0,2,3]) := mkSliceA (w := 18) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SlicePropA s14_R s14_T (6148914691236517205,7,[2,1,4,3]) := mkSliceA (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SlicePropA s14_R s14_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SlicePropA s14_R s14_T (3689348814741910323,7,[0,2,4,3]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(3674993371882992384,5,[0,2,4]),(2459565876494606882,6,[2,3,4]),(18374966859414961920,8,[0,1,2,4]),(18446462603027742720,8,[0,1,2,3]),(1229782938247303441,5,[2,4,3]),(6148820867675914240,5,[2,1,3]),(6124988953138320640,5,[2,1,4]),(12297829382473034410,8,[1,2,3,4]),(18374686483949813760,4,[0,1,2]),(12297641735351828480,6,[1,2,3]),(14757170082422194176,4,[0,2,3]),(6148914691236517205,7,[2,1,4,3]),(14757395258967641292,5,[0,2,3,4]),(3689348814741910323,7,[0,2,4,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,0)]),(1,[(1,1,0),(0,0,1)]),(1,[(0,1,2)]),(2,[]),(3,[(0,0,3),(0,2,3)]),(2,[(2,2,0)]),(3,[(0,0,3),(0,2,3),(2,1,0)]),(4,[(0,2,1)]),(1,[(2,1,0)]),(5,[]),(6,[]),(2,[(2,0,0),(2,2,0)]),(3,[(0,0,3),(2,1,0)]),(3,[(0,0,3),(2,1,0),(1,5,4)]),(2,[(2,1,0),(0,4,3),(1,5,0)]),(7,[(2,0,0),(0,4,3),(1,5,2)]),(3,[(0,0,3),(2,2,0)]),(8,[]),(2,[(2,1,0),(2,2,0)]),(0,[(2,1,0)]),(9,[]),(10,[]),(3,[(2,1,0),(2,2,0)]),(4,[(2,1,0)]),(11,[(0,0,3),(0,4,2)]),(11,[]),(11,[(0,0,3),(2,0,0)]),(11,[(0,0,3),(2,4,0)]),(11,[(0,0,3),(2,2,0)]),(4,[]),(7,[]),(11,[(1,1,0),(2,0,0)]),(7,[(2,1,0)]),(12,[]),(3,[(0,0,1),(1,1,2)]),(1,[(2,2,0)]),(11,[(1,1,0),(2,2,0)]),(13,[]),(3,[]),(3,[(2,2,0)]),(11,[(0,3,2),(2,4,0)]),(13,[(2,2,0)]),(9,[(2,1,0)]),(11,[(2,0,0)]),(13,[(2,1,0)]),(11,[(2,0,0),(2,3,0)]),(7,[(2,1,0),(2,2,0)]),(11,[(2,0,0),(2,2,0)]),(13,[(2,1,0),(2,2,0)]),(3,[(0,0,1),(2,2,0)]),(9,[(2,2,0)]),(3,[(0,0,1),(2,3,0)]),(13,[(2,3,0),(2,2,0)]),(3,[(2,1,0),(2,3,0)]),(2,[(2,2,0),(2,3,0)]),(11,[(1,1,0),(0,0,3)]),(11,[(1,1,0),(0,4,3)]),(11,[(1,1,0),(0,4,2)]),(11,[(1,1,0),(0,3,2)]),(11,[(1,1,0),(2,4,0)]),(11,[(0,1,2),(0,0,3)]),(3,[(0,0,3),(1,4,2),(0,2,3)]),(2,[(0,1,3),(2,2,0)]),(2,[(0,2,3)]),(11,[(0,0,3),(2,1,0)]),(2,[(2,3,0)]),(11,[(0,0,3),(1,1,4)]),(7,[(1,2,1),(0,1,2),(2,5,0)]),(2,[(2,2,0),(0,4,0)]),(7,[(1,2,1),(0,1,2),(2,4,0)]),(6,[(2,0,0)]),(11,[(0,0,2),(1,1,4)]),(2,[(2,1,0),(2,3,0)]),(1,[(0,0,1)]),(3,[(2,1,0)]),(4,[(2,0,0)]),(4,[(0,0,2)]),(7,[(2,1,0),(1,4,2)]),(3,[(0,0,3),(0,1,2),(0,2,3)]),(3,[(0,0,3),(1,1,2),(0,5,3)]),(2,[(1,1,2),(0,4,3)]),(7,[(2,2,0)]),(2,[(1,1,2),(0,4,3),(2,5,0)]),(2,[(0,1,3),(2,2,0),(1,5,4)]),(3,[(0,0,3),(0,2,3),(2,4,0)]),(2,[(2,1,0),(0,4,3)]),(3,[(0,0,3),(0,2,3),(2,5,0)]),(3,[(0,0,3),(0,2,3),(2,2,0)]),(2,[(0,1,3),(2,0,0)]),(2,[(0,1,3),(2,0,0),(2,2,0)]),(3,[(0,0,3),(2,4,0),(2,2,0)]),(2,[(0,1,3),(2,4,0),(2,2,0)]),(3,[(0,0,3),(2,1,0),(2,2,0)]),(7,[(0,1,2),(2,1,0)]),(9,[(0,1,2)]),(2,[(2,2,0),(1,4,1)]),(2,[(2,2,0),(0,4,3)]),(2,[(2,2,0),(1,4,3)]),(7,[(0,1,2)]),(2,[(0,2,3),(2,0,0)]),(2,[(0,2,3),(2,1,0)]),(2,[(0,2,3),(2,2,0)]),(2,[(0,1,2),(2,2,0)]),(2,[(2,2,0),(1,4,0)]),(2,[(1,1,2),(2,2,0)]),(2,[(2,2,0),(1,2,3)]),(2,[(0,2,3),(2,1,0),(0,5,3)]),(3,[(0,0,3),(0,1,3),(1,5,2)]),(3,[(0,0,3),(2,4,0),(2,1,0)]),(11,[(0,3,2),(2,1,0)]),(11,[(0,3,2),(2,0,0)]),(2,[(2,0,0),(2,3,0)]),(3,[(0,0,3),(2,1,0),(2,3,0)]),(3,[(0,0,3),(2,2,0),(1,5,3)]),(2,[(0,2,3),(2,4,0)]),(3,[(0,0,3),(2,2,0),(2,3,0)]),(0,[(2,2,0)]),(7,[(1,2,1)]),(2,[(2,3,0),(0,2,3)]),(2,[(2,0,0),(2,1,0),(0,5,3)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,1,0),(2,2,0)]),(2,[(2,0,0),(2,1,0),(2,3,0)]),(2,[(2,0,0),(2,2,0),(2,3,0)]),(2,[(2,1,0),(0,4,2),(1,5,0)]),(2,[(2,1,0),(0,4,3),(2,2,0)]),(2,[(2,1,0),(2,2,0),(2,3,0)]),(3,[(2,1,0),(1,4,2)]),(1,[(0,0,2)]),(11,[(1,1,0),(2,3,0)]),(3,[(1,1,2),(0,4,3),(2,5,0)]),(3,[(2,2,0),(2,3,0)]),(4,[(2,2,0)]),(3,[(2,2,0),(1,4,1),(0,0,5)]),(1,[(2,0,0),(2,1,0)]),(9,[(2,1,0),(2,2,0)]),(13,[(2,1,0),(2,3,0)]),(3,[(2,1,0),(2,2,0),(2,3,0)]),(3,[(0,2,3)]),(3,[(0,2,3),(2,1,0)]),(9,[(2,0,0)]),(1,[(0,0,2),(1,2,0)]),(3,[(2,2,0),(0,4,1)]),(13,[(0,1,2)]),(3,[(2,3,0)]),(2,[(2,1,0),(0,4,3),(2,3,0)]),(3,[(2,2,0),(1,4,3),(0,0,5)]),(3,[(2,2,0),(1,4,3),(0,1,5)]),(9,[(2,0,0),(2,1,0)]),(9,[(2,0,0),(2,2,0)]),(11,[(2,3,0),(2,2,0)]),(1,[(2,0,0),(2,2,0)]),(2,[(2,2,0),(1,4,1),(0,0,5)]),(11,[(0,0,3)]),(2,[(0,0,1),(1,4,2),(2,5,0)]),(2,[(0,0,1),(1,4,2),(2,3,0)]),(9,[(1,0,1)]),(3,[(0,2,3),(2,4,0)]),(3,[(0,2,3),(2,2,0)]),(2,[(0,0,1),(2,2,0),(1,5,4)]),(3,[(2,2,0),(0,4,3)]),(2,[(0,0,1),(2,2,0)]),(2,[(0,0,1),(2,3,0)]),(2,[(0,0,1),(2,3,0),(1,5,4)]),(3,[(0,0,2),(2,2,0)]),(2,[(0,0,2),(0,1,3)]),(3,[(0,0,2),(2,3,0)]),(3,[(0,0,2),(2,1,0)]),(2,[(0,0,2),(2,1,0)]),(7,[(2,1,0),(1,1,2)]),(2,[(0,0,2),(2,2,0)]),(2,[(0,0,2),(2,3,0)]),(2,[(1,0,1),(1,4,2)]),(2,[(1,0,1),(2,2,0)]),(2,[(1,0,1),(2,3,0)]),(11,[(1,1,0)]),(7,[(1,2,1),(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(7,[(1,2,1),(1,0,4)]),(2,[(1,0,2),(0,1,3)]),(7,[(1,2,1),(0,0,3)]),(2,[(1,0,2),(0,2,3)]),(7,[(1,2,1),(0,1,3)]),(9,[(1,2,1)]),(2,[(1,0,2),(0,4,3)]),(2,[(1,0,2),(2,1,0)]),(7,[(1,2,1),(2,0,0)]),(2,[(1,0,2),(2,2,0)]),(7,[(1,2,1),(2,4,0)]),(2,[(1,0,2),(2,4,0)]),(2,[(1,0,2),(2,3,0)]),(7,[(0,1,2),(2,4,0)]),(2,[(0,2,3),(1,0,4)]),(3,[(0,0,3),(0,1,2)]),(2,[(0,1,2),(2,3,0)]),(3,[(0,0,3),(1,1,2)]),(2,[(1,1,2)]),(2,[(1,1,2),(2,0,0)]),(2,[(1,1,2),(2,4,0)]),(2,[(1,1,2),(2,3,0)]),(2,[(0,2,3),(1,1,4)]),(3,[(0,0,3),(0,1,3)]),(3,[(0,0,3),(2,3,0)]),(2,[(2,2,0),(0,4,1)]),(2,[(0,0,3),(2,1,0)]),(2,[(0,0,3),(2,2,0)]),(3,[(0,1,2),(1,1,2)]),(2,[(1,1,3),(0,4,2)]),(3,[(0,1,2),(0,2,3)]),(3,[(0,1,2),(2,2,0)]),(3,[(0,1,2),(2,3,0)]),(3,[(2,2,0),(1,4,1)]),(3,[(0,1,2)]),(1,[(2,1,0),(2,2,0)]),(3,[(1,1,2),(0,1,3)]),(3,[(1,1,2),(0,4,3)]),(3,[(1,1,2),(2,2,0)]),(3,[(1,1,2),(2,3,0)]),(3,[(0,1,3)]),(2,[(1,1,2),(1,2,3)]),(3,[(1,1,2),(1,2,3)]),(3,[(0,1,3),(1,4,2)]),(3,[(0,1,3),(1,4,2),(2,5,0)]),(3,[(0,1,3),(2,2,0),(1,5,4)]),(3,[(0,1,3),(2,2,0)]),(2,[(0,1,3),(1,4,2),(2,5,0)]),(3,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(2,0,0)]),(3,[(1,1,3),(2,0,0)]),(2,[(1,1,3),(2,2,0)]),(3,[(1,1,3),(2,2,0)]),(2,[(2,3,0),(1,4,2)]),(7,[(0,2,3),(1,1,4)]),(2,[(1,2,3),(2,0,0)]),(3,[(1,2,3),(2,1,0)]),(2,[(1,2,3),(2,1,0)]),(3,[(1,2,3),(2,2,0)]),(3,[(2,2,0),(1,4,3)]),(3,[(2,3,0),(0,1,3)]),(2,[(2,3,0),(1,4,1)]),(3,[(2,3,0),(0,2,3)]),(3,[(2,3,0),(1,4,2)]),(1,[(1,2,0)]),(3,[(0,1,2),(2,4,0)]),(7,[(2,1,0),(0,4,2)]),(2,[(2,2,0),(0,4,0),(1,5,1)]),(7,[(2,1,0),(0,4,2),(1,5,0)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(0,1,3)]),(2,[(2,1,0)]),(3,[(0,0,3)]),(2,[(2,0,0)]),(3,[(1,1,2)]),(3,[(0,2,3),(0,1,4)]),(2,[(1,1,3)]),(3,[(1,1,3)]),(2,[(1,2,3)]),(3,[(1,2,3)])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[4,5,7,9,11,12,13,14,16,17,20,21,22,23,24,25,27,31],[0,1,3,8,10,18,19,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,512,2048,4096,8192,16384,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s14_QM : List Nat := [1,2,8,256,1024,262144,524288,67108864,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 261 2047 18 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,39,46,22,2,12,31,23,7,35,27,41,5,11,45],[34,32,19,40,44,10,18,76,24,20,140,37,6,75,145,65],[43,77,14,52,64,133,198,56,13,146,155,67,97,4,162,100],[255,55,98,142,26,48,96,78,138,83,49,74,28,29,87,197],[9,50,214,106,130,213,158,217,58,63,253,47,25,200,218,220],[30,82,66,252,81,16,62,113,129,219,36,122,159,33,136,202],[8,88,94,112,116,201,275,137,141,150,160,223,254,261,262,273],[279,89,95,193,251,277,42,103,127,3,289,134,267,268,269,270],[274,276,283,302,90,365,105,108,246,264,272,280,288,290,295,299],[300,327,334,86,361,374,102,199,278,282,15,292,296,298,304,54],[61,344,345,92,362,367,368,370,376,101,399,434,144,151,244,265],[271,281,284,285,287,293,332,333,336,342,343,347,350,355,364,99],[395,398,104,414,416,421,531,549,177,263,266,286,303,307,308,309],[323,328,330,331,338,341,346,354,356,366,369,377,378,381,391,394],[397,404,405,408,415,417,419,423,424,427,460,465,469,532,538,143],[548,556,568,570,573,580,592,152,153,208,250,291,294,21,297,301],[57,315,79,316,324,335,337,339,348,351,353,357,360,363,373,382],[384,385,392,393,396,400,401,403,406,407,409,418,420,426,428,429],[433,439,440,443,446,457,461,464,467,468,470,121,483,501,521,536],[543,554,557,561,562,565,571,574,576,590,591,594,601,602,605,195],[608,205,912,51,70,306,310,312,313,314,317,318,320,325,326,329],[340,349,352,358,359,371,375,379,380,383,390,402,410,411,422,425],[110,435,436,463,115,473,474,475,476,481,482,484,489,490,494,495],[504,514,515,518,523,135,139,534,535,551,552,559,560,563,566,572],[577,578,579,581,583,586,587,596,166,185,189,694,698,703,211,216],[1006,1024,1131,53,305,311,319,322,372,386,388,107,412,111,430,432],[437,438,441,447,451,452,453,458,466,472,477,478,479,119,486,125],[488,492,499,128,505,506,509,510,516,519,522,530,539,541,542,545],[546,547,550,553,555,558,564,567,569,575,582,584,593,595,597,599],[604,154,168,172,607,615,617,618,637,641,654,693,695,699,706,717],[725,726,727,810,851,860,884,946,951,953,984,1007,1092,1094,1124,1129],[1132,1137,1162,1170,1217,1225,38,85,91,387,389,413,431,444,445,449],[454,455,459,480,123,485,487,491]]
def s14_d_3 : List (List Nat) := decSt W_tab 296 [0x4a8ba0d,0x2e652d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelNA s14_T 3 s14_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 2 = s14_d_3.length := by decide +kernel
def s14_d_4 : List (List Nat) := decSt W_tab 296 [0x1bec8092,0x1bec82e2,0x198213a,0x4d4e5ee2,0x1290c007,0x562e5c5f5,0x1cfc7745f,0x4bcb2da,0x4bc998c,0x2e793767,0x562e57f7d,0x4bcc7a8,0x2e793ae0,0x4bcc7aa,0x2e793ae2,0x4ac957d,0x1d683556,0x192187d,0x12af8616,0x4c5fc2d,0x129243e6,0x4a8b9fd,0x129114fa,0x1290edc4,0x12914a28,0x12c79446,0x4de0a5d,0x1290edd9,0x12914a2a,0x12c79696,0x4de0cad,0x12914b52,0x427c48e2,0x4281a556,0xadf7b8d,0x4ac958f,0x321d63e,0x3c1834af5,0x4bcff2a,0x33fa13e,0x12917d0a,0x1307c296,0x51e38ad,0x3424357]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 5 [0x64d854d854d]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 44 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := decSt W_tab 296 [0x3a73da38e,0x397c85fa4,0x1740ee0f93,0x3c62522dd,0x72e688c3b,0xe137855c92,0x216f17925,0x1f3510cf2,0x1e5678300,0x305def22d6,0x1e578e420,0x1d78f5a32,0x1e57b9090,0x1e56782f5,0x1e6f33cf2,0x1e56e3212,0x1e568dc98,0x1d77f52aa,0x2039ff628e,0x1e5678304,0x1cfc4c32a,0x203244d30e,0x101c3d57de,0x238f37525,0x3af054792,0x403fa3292,0x158e8bdc92,0x158e8d32dd,0x57a12b562,0x40585ec92,0x157792c6d2,0x157a78c956,0x56471396d,0x1ccadf6ae,0x216f17927,0x1f3510f42,0x1e5678550,0x305def2526,0x1e578e670,0x1d78f5c82,0x1e56e3109,0x1e57b92e0,0x1e5678545,0x1e6f33f42,0x1e56e3462,0x1e56b8918,0x1d781ff2a,0x203a020f0e,0x1e5678554,0x1cfc76faa,0x2032477f8e,0x1d77e2292,0x101c40045e,0x238f37527,0x3af0549e2,0x403fa34e2,0x158e8bdee2,0x158e8d352d,0x15775d4fa9,0x1ccbef356,0x1ccaae5ba,0x1ccab071f,0x1f362705e,0x1ce490090,0x2504e2327,0x216dd6b7a,0x216dd6ee0,0x216dec51e,0x1ce379fc2,0x1f3512516,0x1ce37b548,0x3046bf551e,0x1f34fb8e2,0x1f3551306,0x1ce3ba338,0x3046c3430e,0x1f351366f,0x1cfc75ae8,0x30484efabe,0x1ce379fc3,0x562e5b48e,0x3cddfc6e2,0x1fe60a127,0x1586d13ce2,0x20c18b3e7,0x15775d4f5f,0x2167050143d,0x1ddace357,0x1ccaa8c07,0x249e1bf1e,0x1ce379f97,0x249f3205e,0x1ce4900d7,0x1ce491668,0x1d78f7256,0x1ce3be3d8,0x1d7823fc6,0x1d78f83af,0x224cefb09,0x56ab028e2,0x57a115f54,0x1ce4bc2d8,0x1ce37b53d,0x1e6f35516,0x57a115f22,0x216704ffd2d,0x57a15630a,0x4bc9ce2,0x1ce3ba32d,0x1e6f74306,0x1cfc78807,0x562e5a804,0x1cfc787ce,0x57a115f2d,0x1e6f3666f,0x21fbd67ac5,0x573e92662,0x573e27754,0x1ce3e645a,0x1ce5509d8,0x1d79b65c6,0x56ab985ce,0x1ce37b54c,0x562fef64e,0x101c59417e,0x1ce3e4b2e,0x1ce3e4b0c,0x1f7fae8e7,0x1ce3ea078,0x1ce3e7928,0x1f7faec60,0x1ce3e792a,0x1f7faec62,0x1ce3ba568,0x1d7820156,0x1ce3ba33c,0x5678a13ce,0x1d7af7260,0x1020e45efe,0x1d7825496,0x1d7af72aa,0x101c6d5066,0x40585eee2,0x238df677a,0x238df6ae0,0x238e0c11e,0x1ce379fc4,0x573f684e2,0x397d579da,0x1ccaa8bdd,0x397d5608c,0x3c191fe67,0x1ccab1750,0x397d58ea8,0x3c19201e0,0x397d58eaa,0x3c19201e2,0x397cab573,0x3aa576d56,0x1dc2129c5,0x25010a735,0x1dd046c27,0x55dd63c2e2,0x1577715ce2,0x3cd790e2e2,0x3cd792392d,0x1290d8da,0x1dc3e93c6,0x1ce5509dd,0x20c0b557a,0x15775d6525,0x20c0cc516,0x1579067185,0x1cfe0c18d,0x1ce37b54f,0x1dc1fcfae,0x15775d79ea,0x1290bf8c,0x15a1189367,0x1578ed0f56,0x562e57f6d,0x1dc2024f8,0x1577615574,0x157792ca4a,0x1290eda8,0x15a11896e0,0x157d919396,0x5678a03ad,0x157792c922,0x1290edaa,0x1577615589,0x15a11896e2,0x1577615556,0x12961f56,0x157761556d,0x4ac956d,0x20c0b58e0,0x1577615315,0x20c10b306,0x157d918f05,0x1d46bdf0d,0x1ce3ba33f,0x15775dc887,0x1577a02427,0x4cdfb03f2d,0x15775dc9af,0x1577a17a67,0x562e58c25,0x1cfc75aef,0x15791a806d,0x1dc258296,0x1579796c1e,0x2d818971e,0x20c220fa7,0x15c6335d1e,0x4ced99c92d,0x1dcc6f01e,0x4ce13ffac5,0x20cb2761e,0x15797ac25e,0x15c7bf171e,0x7311673e5,0x1ccc95216,0x3bb59bcfe,0x1ccaa8bf2,0x1ccac85d6,0x1ccac3736,0x397c7013e,0x1ccac0fe6,0x279cbeb67,0x1ccaae0fa,0x1ccab2f98,0x1cd0ed4c6,0x398299ece,0x1ccaab9c4,0x1ccab1628,0x1cce16046,0x279cbeee0,0x1ccaab9d9,0x1ccab162a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelNA s14_T 5 s14_d_5_0 := levelStepA_fast (nl := 44) (nx := s14_x_4) (decHints s14_P 155 [0x50d64d864d64d0b150154d154d00e54d,0x881b78d82ad82ad5981e81ad5850d64d,0x5d80b598895d86b55d4a64d1888888d8,0x955d881d0b8880b8855d150b8880b885,0x98d81d6965d0e81d00d866884d884d06,0xb8d81d26dd2da8d27d8a5daa889b75d8,0x88825d27d85dd2d46d110c8bb74daa88,0xd47d1eb84de90556dfbd4dd8d0e3d46d,0xcb0b59866d1a1a4dd00d8ddb36da903d,0x80b8880b0b84d]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decSt W_tab 296 [0x1cce16296,0x1ccab1752,0x279cbeee2,0x1ccb0a32e,0x39e5ddd7e,0x399566b17,0x1ccab8e65,0x1ccab8f8d,0x1cec6a993,0x39855b996,0x1ccab90b5,0x1ccab91dd,0x1ccab9305,0x3e06c7c92,0x3cde276d6,0x43efe648db,0x1ccd97686,0x3ce23f34e,0x4277db81975,0x214a6be57df,0x1ccd1530c,0x1ddd250fb,0x3a76160fe,0x1ce5d266b,0x1cce82b46,0x1e40138fb,0x1cce88b3e,0x1e4702fbb,0x1ccab942d,0x1ccd2c746,0x397dac74a,0x3c1975765,0x4277db7d2fd,0x3c1975890,0x397db0492,0x3c1975892,0x397c808fd,0x3b083a8d6,0x1ce3eb0aa,0x1ccab9555,0x1ccd82046,0x397d5d1ba,0x3c1920c4a,0x397d6bdb3,0x3aa637596,0x573f2859b,0x3c1834aeb,0x35b5f924d3,0x3c191ffc1,0x3c191ffac,0x3c191ffb7,0x3c184a4a3,0x3aa54bf01,0x35b5fa7e8b,0x4a3421392,0x3c191fff0,0x3c1924992,0x397d5c62a,0x3981d98f3,0x3aaaa50d6,0x5743960db,0x3c191ffd7,0x3c184a6f3,0x3aa54c151,0x35b5fa80db,0x45c26a792,0x397c80928,0x564755903,0x3aa553b6a,0x1ad729f77b,0x1ccabe3b3,0x3a5af50ba,0x3a5c04796,0x397d6bdad,0x1ccab30c8,0x1291252a,0x3a60722d6,0x3981d98ed,0x4cde232c92,0x15775ea8e6,0x4cde25ded6,0x157a7cc786,0x39ae6278d,0x397c8090f,0x1ccae4426,0x1cd6b108e,0x1cccea35e,0x1ccab98d2,0x1cd2eed16,0x1cebaa71b,0x1e258157b,0x1ca556e246,0x1ccd15796,0x3e69e16d6,0x1fb1108fb,0x3c4a018fe,0x1ccab490a,0x1cd218e96,0x23445977b,0x397dc112f,0x1fb0e83cb,0x3c49d93ce,0x3b20f5e97,0x72dff5ea3,0x757bb9246]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelNA s14_T 5 s14_d_5_1 := levelStepA_fast (nl := 44) (nx := s14_x_4) (decHints s14_P 47 [0xd76d0b88d57d57d1b80b16d6dd00b56d,0xd887dd476d11d2d76d86d86d176d88e3,0xd87dd12b47d166d0a0a4dd0909d8d8b5,0x67d67d42]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := (LevelNA_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 345 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := decSt W_tab 296 [0x21610739365,0x2156b0e2cce,0x214a5312db7,0x50c43b2bcd6,0x2156c99e6ce,0x214a5312db8,0x2fcffd74cd3,0x24dd5dd01a5,0x28a9da05e3b,0x49bab0ade3e,0x214a5312db9,0x214a5312dba,0x216704de113,0x4277db86116,0x8c8cf32cd406,0x214db4d082e,0x214a5329a85,0x254fd50da33,0x24dd5937b21,0x214b4a51ae3,0x214b4a82a7e,0x228518a653b,0x4395ef4e53e,0x214b4a51b39,0x214a5334a04,0x214a5329a6f,0x21671f3deab,0x4277f5e5eae,0x1ae312f1cb06,0x3a73a9add,0x216182e3565,0x2156fb15ace,0x214a5312dbc,0x511a05fecd6,0x21531daf4a1,0x214d392662e,0x214a5329a87,0x45d1af00a36,0x2161b45a965,0x2150506e2a1,0x214a5312dbe,0x4278571191d,0x2161e5d1d65,0x215713d14ce,0x214a5312dc0,0x3025c847cd3,0x214d9c14e2e,0x214a5329a81,0x25333c1ca33,0x214a5312dc1,0x214a67a0d25,0x34f360072ce,0x214a5312dc3,0x214a5312d7b,0x214a5312d7c,0x216704db083,0x4277db83086,0x214a5312d7d,0x214a5312d7e,0x4277db8298e,0x214a6bf063e,0x214a6bf0766,0x2183bdb11bb,0x429494591be,0x214a6bf088e,0x214a6bf09b6,0x84d4c228c46,0x39954198e,0x562e32993,0x215227c6ace,0x2a736915e3b,0x4b843fbde3e,0x6c951666406,0x22f77ceaabb,0x4278eb8e922,0x2f244efdc90,0x2f244f132ce,0x4379233c122,0x214a5312dc4,0x214a67e1112,0x214a86cbf56,0x21671fbcf5b,0x21a2d2c0efb,0x42b3a968efe,0x63c480114c6,0x84d5568e846,0x215147d7cce,0x214f290e4ce,0x215855586ce,0x480dba8ee3e,0x228658d70e5,0x2416b584b65,0x22873830325,0x1f363c325,0x214db5e5125,0x226944fc725,0x214b4a670f2,0x214bc6112e4,0x43972f142d6,0x297363350e5,0x2313e28e9ed,0x1e56e3fed,0x214bc72740e,0x214a5428e32,0x2313e363965,0x23150b592e5,0x2313e28dc10,0x2313e222ce0,0x231476888ce,0x216780698f2,0x25385c1918d6,0x24c24bab0e5,0x231477c9565,0x1e57b8f65,0x231aa5db6e5,0x1e56e3210,0x231476888e0,0x1e56782e0,0x231476888f2,0x1d77df8f2,0x2039fe08d6,0x214d9d29725,0x23150c2f165,0x214bc6fc790,0x214bc6112eb,0x214b7bde4f2,0x2151164b290,0x215116608ce,0x214a5312d7f,0x2269c0bbf65,0x2269bf65c90,0x2269bf7b2ce,0x22684c7ccf2,0x2313e222ce5,0x214bc5fbc92,0x214bc626c86,0x214a53286aa,0x4424b8e068e,0x214bc7675a5,0x214bc6112dd,0x4424d19be3e,0x214a5312d59,0x4277db7f7de,0x26a70042ccf,0x24155b6cf5e,0x216704d4f90,0x37d1cd1e4f66,0x214b4a69a6d,0x214a531fbc5,0x2168465c170,0x2213dc0215e,0x214a542b7ad,0x214bb06d00e,0x216877d3560,0x216704d4f85,0x233093e4f5e,0x29555745ae5,0x2167807f162,0x21671dbb718,0x2212b361706,0x643460b170e,0x216704d4f94,0x63a563fd98e,0x12a0a6bec4be,0x2955581b965,0x21512f06c90,0x21512f1c2ce,0x214a5312d81,0x291c24f8ccf,0x4278eb8cd62,0x214a531fe15,0x214b7be0e6d,0x15775ea562,0x22687e34706,0x21671dbb71d,0x25ded1abccf,0x18d203e0cf6d,0x25deea7cf5e,0x18d3cefe44c5,0x2183b6ac4cd,0x216704d4f97,0x214a566a6d2,0x214a84ca956,0x214a562a410,0x214dff02286,0x42b157d1efe,0x214a562a45a,0x214a531a885,0x4277de7ee16,0x214a531a9ad,0x214bf78b06d,0x214a6ee5e1d,0x214dff07816,0x214a74d49ce,0x4298078c03e,0x214a74ea00e,0x2971f036ae7,0x2983b691567,0x216292f3367,0x226f412c567,0x215147d7f1e,0x214a5313017,0x4a82c673f26,0x3daa129bae7,0x21687bd5de7,0x216bc0a9330,0x2217564f31e,0x6439039f326,0x2162dd26167,0x226d212231e,0x216bc0a9335,0x214a572c067,0x214a5f1afa7,0x214f290e71e,0x2158555891e,0x480dbab9abe,0x228658d70e7,0x2416b584b67,0x22865d04967,0x22873830327,0x1f363c327,0x214db5e5127,0x226944fc727,0x214b4a67342,0x214bc611534,0x43972f14526,0x297363350e7,0x297758c1567,0x2313e28e9ef,0x1e56e3fef,0x23194b1946f,0x214bc72765e,0x214a5429082,0x2313e363967,0x23150b592e7,0x2938be54ae7,0x2313e28de60,0x2313e222f30,0x23147688b1e,0x21678069b42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelNA s14_T 6 s14_d_6_0 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 445 [0x23d864d992b754d888759eb698888c0d,0xd16d6b451d3b39b988854d3a8eb4823d,0x3b3b49b06239db398b9593bdb68bb8c0,0x821d78d5b898c98888797954d88a696b,0x41adbabab6f8ba78d4bc97943bc9b1f8,0xd0a71e4d7b02ad2ad11897978d0bba6,0x2d45d615d3e02d6068fa19799b89199,0xf87d55d53d45dc30c45db30c8855d15d,0xd888d15de2d81ee2d0e2d68dd75d69ec,0x2b15d19fb60a2dcb612d7ac0d26d5812,0x74dc0d0e12d1ec0d12dcb66830d0beb6,0xd88d4da2d674d0ea2d95d15dcb612d88,0xd82bd4dfb688d0e51d36d68540cfb615,0x2d0b1b07deb61b26d0eeb68740ceb615,0xdb8dc0da8d940c81b84d82d60e82d0e1,0x17b95d7a9e3d19db74d0c8dc0d9b0b74,0x5da5dc9fa46d393a84d31d07d51a83ad,0x74d125d3ca27588d15924865d990b994,0xd9984d3a5d4d125d5a95d16598985d99,0x56d0999a8d894b1756dc0d7ac917d436,0xb50d6b1f91c8d50d81d3dd25925d1b8d,0x6d5959d8d1537d837d50d81d425d1b18,0x71a4dd72937d50a3dd7eb17998919194,0x4a459ab444131991d8b39a4b2598a692,0x2d002d02d168dd1e6ab7979396b8e999,0xc30c66db30c8847df0d02d66d6f0d0e0,0x81e3b8dd8dd57d69ecf87d47d53d66d6,0xacb64a12dc0d86d05e2d12d876debe2d,0xeb67ddfb6a2d67]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decSt W_tab 296 [0x25385c191b26,0x24c24bab0e7,0x231477c9567,0x1e57b8f67,0x231aa5db6e7,0x1e56e3460,0x23147688b30,0x1e5678530,0x23147688b42,0x1d77dfb42,0x2039fe0b26,0x214d9d29727,0x23150c2f167,0x23194c19067,0x214bc6fc9e0,0x214bc61153b,0x214b7bde742,0x2321fd0e967,0x293e26df567,0x23194b188e0,0x23194b2df1e,0x2313e222fd4,0x27a860bbf42,0x259c6a1e3f26,0x2162f5e1b67,0x2946d8d5967,0x2151164b4e0,0x21511660b1e,0x214a5312fcf,0x2269c0bbf67,0x2269bf65ee0,0x2269bf7b51e,0x22684c7cf42,0x2313e222f35,0x214bc5fbee2,0x214bc651906,0x214a535332a,0x4424b90b30e,0x214bc5fbb89,0x214bc613c6e,0x214bc7675a7,0x214bc61152d,0x4424d1c6abe,0x214a5315692,0x214a6861567,0x214a5312fa9,0x4277dbaa45e,0x2284e5da0df,0x228736f0b5f,0x214db4a595f,0x226943bcf5f,0x214b4bfd9de,0x214a54a95f4,0x4395bdac5e6,0x24c0d8ae0df,0x216877bf19f,0x21670655ff0,0x22129bfbfde,0x6434494bfe6,0x214d9be9f5f,0x226866cefde,0x21670655ff5,0x42964a858be,0x2974414d567,0x2284e5d99ef,0x228736f046f,0x1f34fc46f,0x214b4b7d45e,0x214a5429074,0x2284e5dc957,0x2284e6ae967,0x254fd561ae7,0x2284e5d8afa,0x2284e5d8e60,0x2284e56df30,0x228579d3b1e,0x21678069b34,0x1ae319049b26,0x24154387067,0x22896fcab67,0x25522678567,0x228736ef57a,0x228736ef8e0,0x22873704f1e,0x2284e56df50,0x2415429bf34,0x1b0df527bf26,0x35f72abd567,0x2419ccf8b67,0x216dd6b67,0x1f34fb57a,0x1f34fb8e0,0x2415429bf1e,0x1f3510f1e,0x2415429bf50,0x1ce379f50,0x3046bf3f26,0x21632758f67,0x25545f53b67,0x214db4a437a,0x214db4a46e0,0x214db4b9d1e,0x214a5312f75,0x226943c0ca7,0x24de508bde7,0x226cd6d9b67,0x226943bb97a,0x226943bbce0,0x226943d131e,0x22684c7cf34,0x2284e56df35,0x214b4a68916,0x214a531452c,0x4395bc1751e,0x214b4a51cfc,0x214b4a51ce2,0x214b4aa7706,0x214a535331c,0x4395bc5630e,0x214b4a52be7,0x214b4a69a6f,0x214b4bbd71e,0x214a6c0eacc,0x4395d511abe,0x214a531fbc7,0x214a5469334,0x214a5312f5f,0x4277dba942e,0x268a67bcae7,0x269221de567,0x249e06567,0x214ec4c9b1e,0x214a5312f8d,0x2bca7bfbae7,0x24c0d8ad9ef,0x216705d5a70,0x22129b7ba5e,0x214a57eb627,0x214a5469eaf,0x21500650d1e,0x214bf89ea5e,0x268a67bd9ef,0x269221df46f,0x249e0746f,0x214ec5dfc5e,0x214a54290cd,0x27a861279ef,0x2bca7bfc9ef,0x1ce3e5a02,0x1ce3e4e98,0x2167817fc70,0x1ce490070,0x2167817fc5e,0x1d78f5c5e,0x214a542a656,0x1ccbd5c56,0x214a53573c6,0x1ccb029c6,0x214a542b7af,0x214a57ec52f,0x214bb06d25e,0x21500766e5e,0x24c64137567,0x27a861fc967,0x31b625e0ae7,0x27a86126e60,0x27a860bbf30,0x27a8f521b1e,0x21678069bd4,0x79f382279b26,0x24c0d8b0957,0x216877c1a17,0x21670942ab0,0x22129ee8a9e,0x64344c38aa6,0x24c0d982967,0x2b914a19ae7,0x24c0d8acafa,0x24c0d8ace60,0x24c0d841f30,0x24c16ca7b1e,0x21678069b77,0x443825569b26,0x2853f6ccae7,0x216781aa57a,0x216781aa8e0,0x21678069b45,0x216877bdf30,0x22140d63f1e,0x362e0c5e967,0x216877c8477,0x2853f7a2967,0x1ce4ba97a,0x216877bdf20,0x1ce4bace0,0x216877bdf45,0x1ce379f45,0x216877bdf1e,0x1e6f33f1e,0x29555745ae7,0x25333c70ae7,0x2168153a2fa,0x2168153a660,0x216814cf730,0x21678069b3b,0x22beabb5b1e,0x1ce3e6458,0x2167806b128,0x1ce37b528,0x2167806b116,0x1d77e1116,0x56a9c311e,0x21678069b79,0x21678069b3c,0x21678069b22,0x216704ffd18,0x22129aa5d06,0x643447f5d0e,0x216780a9f61,0x216780a9f24,0x216780a9f0a,0x1ce3e4e62,0x216780a9f18,0x1ce3ba318,0x216780a9f06,0x1d781ff06,0x56aa01f0e,0x216788d9ee7,0x21678069b54,0x643447f6f8e,0x21670501017,0x2170c6c5b30,0x21670500fbc,0x1ce379f54,0x562e58f8e,0x2167806c26f,0x216781bfba7,0x21678069b2d,0x643447f5abe,0x22129d7d05e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelNA s14_T 6 s14_d_6_1 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 629 [0x88b5dc0d0e12d1ec0d12dcb66440c82d,0x5d88d1fa2d6b5da2da2dc6f15dcb612d,0xd82bd1ffb676d51d51d7ad68540cfb61,0xb1b5adeb62b86d0eeb6840c41df1f67d,0xd12f940c0b1b6ad82d682d82d0e12d1,0xb41d59add59a2d444c0d0bb5d9ddc0dc,0x9c932f8b50db5d22fc0d59c950dbdd40,0x873a85ad058bdd18bc6fa9a967de6f8e,0x6f59f1f141cc932f39add8942fadd7dd,0x8ad0f0dc2d01f0d8e9050c4a7b02fa9e,0x2d05a595992d0eb7a007a04b08adc2d8,0xd02dc2d88862fc2d52f7a0ec2d9966dc,0xdf0d096d01f0d888aadf0d062f6f0d11,0x99982b2baad03b8ad8919edd0b5988a6,0xd457dc2dc2d1b1b2bbad0cdd6dd82f5,0x599ad596deb62f7c2d9910b1b2be8d03,0x99ada7daa96d97d6962f29d0029d450c,0x9d0a6d0b7b8e8d6aad39da9a988ead8e,0xa9ead5992f87d59fdd19853dedd1870,0x5949d50c2d849d0f0d92d03b099f0d0,0xf0c2d8a2f0f0dc2d00189a579fcf7139,0x161d0b6d8fadf0d0b6de2dd9e2d5a0a2,0xfad076d93d0ca8083d80bdf0d083df0d,0x9d894dca0b59d094d50cab2f093dca0b,0xa3da3d5d50c3ed08cb9a57b7d59a0df5,0x7a4acb6665a9afcfca57b2f018eb9a81,0x82de0d51d59a4d59c2f51d99a2d5a644,0x9c6d93d9b83d4edb6d4a7a04a40d4a4a,0xc7d7a0eb6dc0dc0d11d4a4ac0d5b94da,0xa83d83db5d1e7d83d81bd83dd5db6d88,0xd4ada0d07fa9d2f99c6d9b83d85bc7d7,0x79de2f94dd6da993d2b1b1b5ed7a1e93,0x18d4a69b94d1b4b69d7a0e94d8908da9,0x3f06c7da2dd9f2ff4d594bd59e6d3bd,0x68ed00d03f196fad51d13f600d11d688,0xb6db6d9ed00d5bd1967b59dd0d600deb,0x2df5ad5d08817f70d80b7ed30d682dba,0xf2f4a7be7d83d4ed83dc6f18aedd7d88,0x8bd1a03f5b0d1f7bdced01a8083d8db,0x3a83d83d28d1a5bd5b0f7d589d01a99d,0x94a9d51d93da9c6d060bdb7ed30d06ad,0x6fa9fa40e93da0dbb13f4a4bd93d7ad5,0x7ba9d6d5b63b07ddaddfabb8ed30d19d,0x19dedadd]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := decSt W_tab 296 [0x1d77e226f,0x22129aa5ad8,0x2214261f91e,0x22129aa5ac5,0x101c3fdabe,0x2955581b967,0x29674f17967,0x21512f06ee0,0x21512f1c51e,0x214a5312fd1,0x214d9beddcf,0x216877c300f,0x25333d46967,0x291c25e4067,0x2539e682767,0x238df6767,0x214d9be897a,0x214d9be8ce0,0x214d9bfe31e,0x214a5312f71,0x2168161017a,0x216816104e0,0x216814cf745,0x216877bdf3b,0x22bfa309f1e,0x214a53ff9d8,0x214a5314533,0x214b7bdfd16,0x214a5312f51,0x4278eb77722,0x214a5353339,0x4278ebb7b0a,0x397d563e2,0x214a5353323,0x214b7c1eb06,0x4278eb7772d,0x214a531fe17,0x214a5b98927,0x4277dba9c4d,0x214b7be0e6f,0x43cf06f3ac5,0x227069f7d67,0x1dc901c67,0x216877c2ee7,0x22686b3cb1e,0x21670ac3b35,0x266dcfa1967,0x22685517f67,0x266eace3f7a,0x266eace42e0,0x266eacf991e,0x226e49d8167,0x24dd7273967,0x22684dbd97a,0x22684dbdce0,0x22684c7cf45,0x2269d836f1e,0x216877bdf35,0x24de4fb5f7a,0x24de4fb62e0,0x24de4fcb91e,0x1dc1fe8d8,0x22684c7e516,0x1dc213f16,0x22684c7e52d,0x1ce37b52d,0x22684c7cf3c,0x22684c7cf67,0x15775d4f22,0x22686578d06,0x216704ffd1d,0x22684cbd324,0x22684cbd34f,0x157761530a,0x1290c2e2,0x22684cbd306,0x1dc252d06,0x22684cbd31d,0x1ce3ba31d,0x22684c7f66f,0x22684dd2fa7,0x22684c7cf5a,0x25ded1abf1e,0x20c0b5567,0x18d203e37ac5,0x15775d4f2d,0x216704ffacd,0x2268685005e,0x22686578ad8,0x2269f0f291e,0x22686578af2,0x25dfb04491e,0x20c0caf1e,0x1578ed0ac5,0x22686578acd,0x1cfc75acd,0x2268552d5a7,0x2270b42ab67,0x217110f8935,0x1ce379f57,0x2b1ee5eaf35,0x1ccaaa4da,0x214a54e99c6,0x1ccc94fc6,0x397e419ce,0x214a5468fba,0x214a5314525,0x4277dd3e17e,0x214bf789f16,0x214a6da5185,0x3996fd17e,0x214a5318154,0x1ccaa8bae,0x214a6c10d66,0x4277dba9d6e,0x214a53159ea,0x1ccaa8b8c,0x214ceec7367,0x214a6c0ef56,0x214a5469320,0x214bf7c8d06,0x4294bee0efe,0x214a5941ee4,0x1ccaae0f8,0x214a5353574,0x214ab6591a6,0x427825f21ae,0x214a566aa4a,0x1ccaab9a8,0x214ceec76e0,0x214ab657396,0x214a566a922,0x1ccaab9aa,0x214a5353589,0x214ceec76e2,0x214a5353556,0x1ccafeb56,0x214a562a660,0x214a5353315,0x427825efefe,0x214ab656f0c,0x214dff2cf06,0x214ab656f05,0x39dfaeefe,0x214a5358896,0x214a562a6aa,0x214a531a887,0x4277de7f066,0x214a5469340,0x214a5469028,0x214a5740427,0x42796721926,0x214a531a9af,0x214a5755a67,0x214bf78b06f,0x214a6ee606d,0x214dff32496,0x1ccb03e96,0x214a74d4c1e,0x429807b6cbe,0x214bf7c8ad8,0x4294beb89ce,0x214bf791e46,0x214f4073d1e,0x445e03a8abe,0x214a74ea25e,0x214f592f71e,0x21a4c1696fb,0x214db65018e,0x214a54a93e5,0x254fd68d393,0x214b4bbd4ce,0x2286d42bc3b,0x4397aad3c3e,0x214b4a5951d,0x214a5c039a4,0x1ccab071d,0x214a54a93cf,0x2168dac35ab,0x4279b16b5ae,0x1ae32eaa2206,0x21531db095d,0x214d3aa5f8e,0x214a54a93e7,0x45d1b080396,0x2150506f75d,0x214d9d9478e,0x214a54a93e1,0x25333d9c393,0x364a8b532ce,0x214a53254cd,0x214bf78a606,0x86d59472446,0x214db7a658e,0x214a55ff7e5,0x214b4a57835,0x214b514114e,0x4399368dc3e,0x214b4a5f19d,0x214a62b2da4,0x214a55ff7cf,0x427b3d255ae,0x214ca5bfe0e,0x214a5428e40,0x214b4f3fb4e,0x22863fc603b,0x2168465d9ab,0x4395bd01192,0x4278eb7750f,0x2152747b325,0x214edd6fb70,0x214edd6fc90,0x214edd852ce,0x214a5312d72,0x214ca4aa986,0x214a53139b8,0x4526194498e,0x214ca494692,0x214ca4bf686,0x214a53286b8,0x4526195968e,0x2415429bcde,0x24155b6ce46,0x214a6be3e68,0x45263214e3e,0x216704d8877,0x214a5312d73,0x4277db8080e,0x214db4ba786,0x214a53139dd,0x254fd4f798b,0x3cddfc492,0x214db4cf486,0x254fd50c68b,0x4660ab9ecdd,0x214db60fece,0x4660c46fe45,0x214a6be3e8d,0x254fedc7e3b,0x216704db2d3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelNA s14_T 6 s14_d_6_2 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 716 [0x94db1d33fe5d99d641dfbb2f59eedc2f,0x9ed30d19c9a9fa33f94d94d08d37f41d,0xac2dc2d9912f7a859891fed4ac0dfacb,0x594bdcb59bbd59889bdc2d8889bd92d4,0x183dfd5d147f1843f69d6c7d2fda9d6d,0xd47be7df5dbbd9ddfeddbd1c9dd7dcbd,0xd89e2f392b1d6d99f7d83fd0f5d87b2f,0xc84fd081dd60c52f006b1492dd60c08,0x4a492de90fbd69a947a4ad9d63f92dd6,0x91cd83f81de95fdaa73f69a9a9a0d0cd,0x77fb7d69d867f83f86fd0683fc7d57fd,0xd93f11d6b7d4b6fd196b7db7db3dd0d8,0xf81d87f44a3fba3b7fd5b60e8be4d6f2,0xfd081d4d5dfbd097d017b0599fd4aa97,0xdf61d50dbfdaaab1c270ca7fa3dafd8a,0xb7f7b0aad7d8061d0bfd07b086df81d5,0x7d0cd1aaaa22f81d61d61d8887df81d8,0xdfa3df7de7f88888e7f1cd81d4aa73fe,0x19df0a3defd6fd5b0a3d58dfa3db7f8a,0xda90270c270c8c1c270c0c1c031dec1c,0xeab19abf4d8ffd6e2fb3fa9031defd7f,0x9a9a979ddfd67f59591ea97a0ea9a7d0,0x5fdd6d32f5959a0d4e9808f08d3cd19e,0xadd820f570c10f4cdc3d10fe9f7f4df4,0xfc3f2be3f1928fe98f3fb3de3fe9818f,0xadf77fab191979dc3fc3f48fc3faddc3,0xd8fde9e904f6b20f1919a0d8bdfc3f8b,0x38dab190e570c24f19fa896ed1924f2c,0xda9cb59a958fa9670ce4d7a7a06faefd,0xf2fdf2f7177870ca95bec1c93f2ea90e,0xa40fcdf5bdab83f30f40f1691cd83f30,0x6977edab42d83f42d34fcdf5cb76fd59,0xd8fd00d68f9edf2d4df6ddfc70c34f3a,0x3f17f79978f34f5b698c921d78fb7db7,0xf1df7778787f78edf88fe70cedf7ddfa,0x54f47f27f27dd2d44f76997f27dd2d53,0xc898f7ab1c2df1fdf9a7afd544f9fd1,0xd2d74f27d5df8de1cbfd2bfdfaa64fe7,0xa27dd2d80f1c76df27dd2db9d23f1d2d,0xa8f7df727db7f1f1ccfd12f1ccbd6bda,0x2d84f1c27d2c1c27dd2dc9daedcb1d2d,0xdcb0d7f17f1cdbdbedc7fa8f6f1c27dd,0xfb18dfa3d05da3d50fa3d05de7febd89,0xa84f1a28d31df7f099d087da3d05d40f,0xd42f07b8f34fe93a5b8fa3da3d2cd1a1,0x8f2b169ffd1733fa93ab3f2b1eed0de,0xc8f5dd9a817d1c5555dd9a55dd20f798,0x8bdf3b521df3f5fad8f9afac8f18f3b5,0x9780b8e8f88e8f325cf1cf6f853dbf1c,0x94f152f03d26b53d88ad5987d71953d5,0x882f998cad0b9988a6d94f2b89ad296d,0x4f09f09a4fc1d2994ff919d1229296b5,0xca89b4f49502c998a]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := decSt W_tab 296 [0x24dd593cd25,0x24dd5c4f125,0x24dd5945345,0x24dd5f66865,0x24dd59379f0,0x24dd5937b10,0x24dd58772e4,0x214b4a67140,0x320bd777b70,0x320bd78d2ce,0x437a1a63a92,0x25deb9b09e5,0x43792324d0f,0x267df00dbe7bd,0x214b4a67107,0x214b4a52bf0,0x214b4bbe186,0x2284ff2a2fb,0x4395d5d22fe,0x214a5469d9c,0x214a53139f7,0x214a53139c7,0x216705c1c6b,0x4277dc69c6e,0x1ae3115a08c6,0x214b4a7eae6,0x2284e5856eb,0x214b4a7f79e,0x214b4a7ccd6,0x2284e5838db,0x2285173aafb,0x4395ede2afe,0x21671dd246b,0x1ae312db10c6,0x214b4a539c6,0x214b4a549f5,0x2284e6c40d3,0x214b542dc0e,0x214b4a69006,0x214b4bbf406,0x1ccb80a46,0x214b4de974e,0x214b4e9494e,0x214bf79de4c,0x228689f8e3b,0x439760a0e3e,0x214b4fead4e,0x214b4ea9f8e,0x214a6be3ea7,0x214a6be3e77,0x2183b6987eb,0x42948d407ee,0x1ae4dc677446,0x1ccaaabdc,0x214a5695364,0x216890907ab,0x216704d9963,0x63a565bddc6,0x2158d1028ce,0x214a5312dce,0x48f28216e3e,0x214a5312dcf,0x4277db85586,0x2158e9be2ce,0x214a5312dd0,0x214d9eeab8e,0x214a55ff7e1,0x214a68e1ae5,0x214a59ecce1,0x214a62f2f25,0x427fc780ad6,0x214a6308565,0x215257f542e,0x215cc70f2ce,0x4bbd719fe3e,0x215cdfcacce,0x21520db4cce,0x214a5312d47,0x214ec61fcce,0x268a8022e3b,0x216704dce93,0x21534f3bece,0x214d3a25a0e,0x214a5e2fae5,0x216c9f41ad3,0x214a542ad46,0x214a569612d,0x2168918f813,0x215006589fe,0x215745488ce,0x27fe445fe3b,0x214bf8a0746,0x1ccbd6346,0x214e7bacc0e,0x234e6e5d03b,0x215cf8866ce,0x2150cd43c0e,0x21520ecae0e,0x214a5428e87,0x214ec9a234e,0x268bc1aa03b,0x21684664093,0x2153505200e,0x214a5429ad8,0x214ae88f6c6,0x214a532c758,0x214ae792346,0x2167817fa1e,0x2168465d516,0x2213dc02046,0x214a5429ad6,0x216847474fb,0x214bae56506,0x1e3ebd4fb,0x214a532c756,0x2167227e8fb,0x214a898d906,0x1d19f48fb,0x214a5430d3e,0x214a5e309ed,0x216ca057c13,0x22f77ad73ab,0x2150076eb3e,0x1ccbdc33e,0x2157465ea0e,0x27ff85e703b,0x215cf99c80e,0x21531db31d5,0x214d3d92a4e,0x214a5795ea7,0x45d1b36ce56,0x21505071fd5,0x21531daf370,0x21531dc4ace,0x214d3910586,0x214a53139df,0x45d1aeea98e,0x214d3925286,0x214d3a65cce,0x214a6be3e8f,0x45d1c7bae3e,0x42785852692,0x21678069920,0x216877bdcde,0x42794e65d04,0x21505078a35,0x2150506e170,0x215050838ce,0x214a5454748,0x214a53139ad,0x214bdecd986,0x42794e65cd2,0x267df00dbd0ad,0x42794e7b68a,0x397daba92,0x214a53286ad,0x214bdee2686,0x216877bdd20,0x214a6be6b87,0x216704d7ba0,0x4277db7fb84,0x214a6be6b4e,0x42794e65cdd,0x233093e4e46,0x44416a8ce45,0x4278ebe2412,0x4278eb77504,0x214a537e8ca,0x214a5413b58,0x214ae879746,0x4278581274e,0x2167806a596,0x214a5b832f0,0x216705c17d6,0x214a53139bc,0x4277dc697ce,0x22129b66306,0x4323720e2fe,0x214a6bea76e,0x21590264565,0x214cef478e5,0x214a84e642e,0x21590264690,0x214cef47a10,0x214a5382612,0x21590264692,0x214cef47a12,0x214a53288e8,0x214ae78e4d6,0x2167807f296,0x21671dd1fd6,0x214a53286bc,0x4277f479fce,0x2212b376b06,0x43238a1eafe,0x216783ebe25,0x643447cc0be,0x214a5b8349f,0x214a5325aa8,0x216b1387ae0,0x216704d8cb6,0x63a5656917e,0x214ae77a806,0x2216a92dace,0x12a0a6bd80fe,0x4278eb9369a,0x214da21790e,0x214a592c561,0x2533421f513,0x215050735cd,0x46441399192,0x2150fd8f770,0x2150fd8f890,0x2150fda4ece,0x214a5312d74,0x214d9bfed86,0x214a53139d9,0x25333c0698b,0x214d9c13a86,0x25333c1b68b,0x214d9d544ce,0x214a6be3e89,0x253354d6e3b,0x216704dae33,0x4278ecb8292,0x397d56e4a,0x214a5413b63,0x214b7cdf346,0x216815d034b,0x4278eb78195,0x214a5b98930,0x214a53139d8,0x4277dc6a48d,0x216705c2483,0x43cf07b4305,0x22be310c2fb,0x214a6be792e,0x216704d8933,0x457d0ce24d2,0x457be502065]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelNA s14_T 6 s14_d_6_3 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 264 [0xc839d19f819fead592a7d94f97d2129d,0xb75cb7853d59380c778a4f6390b99802,0xd49c4f1981bb4f6b53d8860f0b7502c0,0x2c87d091b60f87d787d2b729190e853,0xd195b1b335596b692759399911d480cc,0xb793535d7d02c7063949da49d02c849,0xc8a2f9a4979e02c9ad4fe02c5579a5da,0x5d0b63d863dca6b50df8b980bd49f02,0x3d4f012c5579a535d7f02c71b63dca03,0xc6d996b994ed8939f491112c9a012c9a,0x5fd7df4f21bd512c512c2d5d5cd2e9d,0xcf5d84be9d2af5de7df5d25d1f5d70f2,0x808d1949d6d5988d2f99f7d6cd2bd912,0xbd22955cd27f2890b9999e9d4bd9904d,0xd38ced26cd87bd0970fbed205f3bf4f6,0xc12c5b4b41d39f41d51d51d776b99628,0x94e9db0d180f169ff5dbbd8959f88abd,0x7cd7cd11d890b999988022c88022cf]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := decSt W_tab 296 [0x3c191fe65,0x4277db7d2f3,0x43cf06c92d6,0x64dfdd712db,0x4278eb8d109,0x214a84e35ee,0x21671dd45f3,0x4278eb8d0f4,0x4278eb8d0ff,0x457d0cf7e8a,0x457be502190,0x3c191ff90,0x4277f478fb3,0x43cf1fc4f96,0x64dff66cf9b,0x4278eb8d138,0x397d5ab92,0x5823aa39192,0x457be502192,0x3c191ff92,0x4278eb8d11f,0x4278eb8d0f3,0x397c808f3,0x4278eb8d0d6,0x3aa54c0d6,0x573e3d0db,0x4278eb8ce95,0x214a53286d8,0x4277f47ac8d,0x21671dd2c83,0x43cf1fc4b05,0x22be491cafb,0x4278efa4c25,0x4278efba265,0x64dfdd71f93,0x214a5b98b0e,0x214a5325bdb,0x427cb00caeb,0x214a6921da5,0x2170df812d3,0x4277db7dfe0,0x427cc8c84eb,0x63a56654513,0x214b7be0406,0x43d3db58ace,0x43d3f4144ce,0x1f06f73c7fd3,0x215d43fa165,0x43792340fc2,0x215271e4165,0x214b31ab775,0x215270a34e5,0x266dbba94ce,0x215050734a5,0x214b3fdfc25,0x633629a6e092,0x214a5badf70,0x214a5bae090,0x214a5312dd5,0x21545f4bcce,0x266db5a5f86,0x214a5313a1c,0x266db5bac86,0x214a5312d90,0x214a6be3ef8,0x3f3a56a32ce,0x214a6be3ecc,0x21643768d65,0x24dd5d8fee5,0x24dd59b7f70,0x24dd59b8090,0x24dd58772f5,0x43792465a92,0x46476dd3e092,0x24dd587730a,0x24de4fcb6de,0x46476dd536dd,0x24dd5862948,0x24dd5877f86,0x214a53139f8,0x24dd58772ec,0x24dd588cca4,0x24dd588cc86,0x214a53286f8,0x24dd59cd5a5,0x214a6be3ea8,0x3a5aeed4a,0x214b32ac546,0x214a5413b5d,0x214a53139c2,0x25deb8dab70,0x22684c7d996,0x43792325995,0x214a6ccf332,0x25deb8f0f86,0x22686639306,0x43793ce1305,0x214a6ccf30d,0x214a5bc35b0,0x214a53139bf,0x2152bac0b70,0x21569811b65,0x214a6be929e,0x437bbed9365,0x43793bf62d6,0x4277db7d2ed,0x3f73886fc90,0x4379233a8f4,0x21569811c90,0x214a84e4f5e,0x437bbed9490,0x437954f1f96,0x4277f478fad,0x4379233a938,0x3a5af2a92,0x4379233a909,0x437bbed9492,0x4379233a8d6,0x3a5b192d6,0x4379233a8ed,0x397c808ed,0x214a53286c2,0x25deb8dac90,0x22684c92696,0x4379233a695,0x214a84dfb32,0x25deb905c86,0x22687e49b06,0x437954f1b05,0x214a84dfb0d,0x214a53286bf,0x2152bac0c90,0x214a6388ae5,0x22684fff225,0x43792752425,0x25ded1abcde,0x58e0d8aa2cdd,0x18d203e0df9e,0x216704d60cd,0x43792767a65,0x4277db7dfa5,0x214a6be3e6f,0x2152bad62ce,0x3f9021762ce,0x349d95342ce,0x25deba465a5,0x214b31ad606,0x215d74308ce,0x226c7400ace,0x437e1085ace,0x25deb8f030a,0x216481b12ce,0x25dfb0446de,0x58e0e693b6dd,0x214b31b9a96,0x214b3c07dce,0x25deea7ce46,0x58e0da373e45,0x25deb8fe696,0x25dec34c9ce,0x18d3cefcffde,0x2183b69810d,0x437e29414ce,0x42948d3ffe5,0x215478076ce,0x214a5326515,0x214a5326625,0x1ccab30bd,0x2b1efcba5e5,0x4c4a4e0a365,0x1ccaafcba,0x214a5413dc9,0x214ceec814a,0x214a5413ddf,0x214a5413d96,0x1ccbbf396,0x1ce47ad9b,0x214a5413b56,0x214a5413b55,0x21682de08fb,0x427904888fe,0x214b94ef906,0x214b94ef905,0x1e25568fb,0x3abe478fe,0x575738ec6,0x214a5695230,0x214a5740430,0x2168907a38b,0x4279672238e,0x214a5896830,0x4277dc6957e,0x214a5755a70,0x216705c1453,0x63a673f7246,0x214e7a97786,0x214f4074786,0x234d2dc12fb,0x445e04692fe,0x2150cc2e786,0x42959d4fefe,0x214f5930186,0x2184c6a7dd3,0x73efff246,0x2183b9189fb,0x42948fc09fe,0x63a56668fc6,0x429490abebe,0x21550c57b65,0x214ceedcace,0x246b0d6ecd3,0x214a6bebd66,0x214bf79e2d6,0x2183b6ec77b,0x214a5569f46,0x214a5695350,0x2168908f08b,0x214bf9df946,0x1ccd15546,0x214e7aac486,0x214f4089486,0x234d45d1afb,0x445e1c79afe,0x2150cc43486,0x214f5944e86,0x84d31db3246,0x214ceec74ac,0x214a850ca26,0x21671dfda2b,0x214a8736a0c,0x21a09c3c7fb,0x42b172e47fe,0x63c2498cdc6,0x214ceec74b7,0x214a850d6de,0x214a84dfb67,0x214a8821ecc,0x42b173cfcbe,0x21550c57c90,0x214ceef2486]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelNA s14_T 6 s14_d_6_4 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 461 [0x99f8cd48d99f03d7cd5cd0e7cd47f7cd,0xd15f2a9f2b0df96b5f9d1bb0d08cd033,0x5fcb03df4fcbd15f03df9d7cdf9a9f7c,0x405fd9f1a0f19cd1c9f190f0325f2882,0x3d70fdbdbbf9d85bf9d03d6a8835fb0d,0xff9f090a1209c0f065f0b0d8855f80f0,0x45f090a0af09acd0a022c49f93fd2b35,0xf0b0ff5df5dbcd0a79f49f96cdebd53,0x9775999bcd38f9f20bacd89f10df9d9d,0xe0f19492b8b98884fdaac0d198959f63,0xccd0430fe9d50d1b130f175f5fd080cd,0x399900dc900dc958964641998ccd30f8,0xf95bfd050df9a7f3afd195cd9fd891af,0x5f01fab1b1db17b010c1c2b7f3f4fcfd,0xa5f0070f8c7f0050dd2d885f50d4d2d0,0x8df05d37d505d385f8b5f05d6cde7f8,0x390c95f0990d3af129df0905d8bccd49,0xda5f2990d7bf0fa90390c8c1c390cd8d,0xb1a0a9aadfb5f942cf7f0dcd090097df,0x59ffdb96ec1c3af12efdc5f2cd1a2af2,0x3f4979b3d4cdd5f89800f1949493cd0b,0x1928fe904f19f3f49b3d3b3d3e3f493d,0x495dd590c9a48f840c490c9ac3f4938f,0x8e5f2ba9d5f291af0a929e4d79814f19,0x9fb0d7180fe5f7b0d8d42c76975f69f1,0x11f58d30f14d21f3c91ccd55d42c14d7,0xdecd5b1b6b521fcdf58d21f0ba189fd9,0xcd1bdb3ad9c70c58decd0a5b3a514d14,0xbc900d78ff3d89c9d0d50b8b411d199e,0x901dd0d84af08cd354f6bc9d0decdda6,0x8831f9a85af5cb79a4af60f60f35d752,0xf1c1a1a215f8cb63d3d990d50a2a9f9a,0x30a2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := decSt W_tab 296 [0x214a5328701,0x246b0d8468b,0x214a5330368,0x214a84dfb37,0x214a8de6046,0x214a850a78c,0x21a09a1057b,0x215b09c8892,0x214ceec74f0,0x214a85118c6,0x21671e028cb,0x214ceecbe92,0x1ccaaf12a,0x214a58818d6,0x1cd02ced6,0x1ce8e88db,0x214ceec74c1,0x214a850e26e,0x21671dff273,0x214ceec74d7,0x21550c57c92,0x458ea230a92,0x214ceef26d6,0x214a5328951,0x246b0d848db,0x21569811c92,0x214a850fbde,0x214a533036a,0x214a53288e6,0x21671dfb77b,0x214a850a7b7,0x214a8de6296,0x214a850a7a4,0x214a850a786,0x1d157177b,0x4277f479d7e,0x21671dd1c53,0x63c2470b246,0x21a099bc5eb,0x42b170645ee,0x21a099be1ab,0x42b170661ae,0x42b17063efe,0x21a099bbdd3,0x8fc313246,0x214a5569d18,0x214a546b028,0x214a5695370,0x214a5740570,0x2168909158b,0x4279673958e,0x214a5896970,0x214a5755bb0,0x4277db7ce97,0x214a5314c16,0x214a5314c15,0x216707166fb,0x4277ddbe6fe,0x214a5695240,0x214a546906b,0x2168907b60b,0x214a56952a8,0x427bea2fad6,0x216bd964ad3,0x656eda26406,0x214a63c8ede,0x214a58969d2,0x214a531dc9e,0x214a5755c13,0x214a63de3e5,0x216bf2204d3,0x2e9583eae3b,0x4fa65a92e3e,0x84d2f013dc6,0x214bf9df718,0x1ccd15318,0x214e7aac258,0x214f4089258,0x234d45a95cb,0x445e1c515ce,0x2150cc43258,0x214f5944c58,0x84d2ef132c6,0x39953be97,0x214a6e25706,0x214a6e25705,0x214e7a98a06,0x214f4075a06,0x214bf796bbe,0x214a6e279a6,0x234d2f176fb,0x445e05bf6fe,0x1cfe8c6fb,0x39977d6fe,0x214e7aa0246,0x214a6bf79de,0x47458bf7e3e,0x214a6bf7b06,0x27197cd7e3b,0x295c3a50f446,0x215dbe78e46,0x2150cc432ba,0x214a7897446,0x2150cc38a8e,0x21652ed28ce,0x214a6bf7d56,0x49f3e28fe3e,0x214f5944cbb,0x215dd71f0ce,0x214a6bf7e7e,0x273615c8e3b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelNA s14_T 6 s14_d_6_5 := levelStepA_fast (nl := 345) (nx := s14_x_5) (decHints s14_P 168 [0x2919cd1c9f63d0e2b1a529090f90db9f,0x86af401fb0dd2dd9f49fb0dd2ddb1a0f,0x14d7af5c9185f5652c14d45f09b0dd2d,0xc0f6b56af9d58d7afd9ba1b0fd958dd9,0xdcd090af095065f08e9f09303d07f1c0,0x363d7afab05d05d2af0e0a05d5bcd90d,0xd753decdda90d2b1ab8fe4fe4f21fda0,0x39c4f42d29f35d791d852c742d852c35,0xf0b41f9a841f5759a550b32dfcd0693b,0x91d0dd8a391dd8f91db52c48d8af9a51,0xaf32d679e02c41f9af53d898957958af,0x1fdbdb897bf5f21d697921d51fd4f8b5,0xdb89496]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2)) ++ (s14_d_6_3 ++ (s14_d_6_4 ++ s14_d_6_5)))
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := (LevelNA_append (LevelNA_append s14_l_6_0 (LevelNA_append s14_l_6_1 s14_l_6_2)) (LevelNA_append s14_l_6_3 (LevelNA_append s14_l_6_4 s14_l_6_5)))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1311 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := decSt W_tab 296 [0x268532ca87ae5,0x268532cb08065,0x26853f27d7565,0x2156b0cd565,0x26853f4092f65,0x2156c988f65,0x267ef79cf2f65,0x268532ca1ccce,0x21509ab66ce,0x268532ca1cd4d,0x214a5312d4d,0x28a9c134cd3,0x49ba97dccd6,0x267f0deec0c21,0x267f0def411a1,0x267f103fd76a1,0x267f114fe74a1,0x214db4a44a1,0x267ef24ca3aa1,0x267f0dee6ca2e,0x214b4a7de2e,0x267f0dee6ca44,0x214a5329a44,0x2284e584a33,0x4395bc2ca36,0x268c9238a9ae5,0x2156fb00365,0x268149e194c21,0x214d38fa2a1,0x267df180a5ce1,0x267df00dbe440,0x267e9ba36442e,0x4cdb24ac4c436,0x268caed21b065,0x215713bbd65,0x2681bc45d91a1,0x214d9be8aa1,0x267df00dbe44b,0x267f47390a42e,0x26a0580fb2433,0x34f35ff1b65,0x2a9fee30face1,0x267ef16e3742e,0x267df00dbe445,0x267df00dc307e,0x214a5312d23,0x267df00dbe43e,0x267df00dbe43d,0x269f1d97bd53b,0x4cda95c9fd53e,0x214a6bea07e,0x267e0cc115546,0x267e0cc115545,0x2183b82d53b,0x42948ed553e,0x63a5657db06,0x397c6ad1d,0x267df09000ba5,0x267df124667a5,0x267ef15c13fa5,0x267df7c8496ce,0x215226706ce,0x216ebf616d3,0x427f96096d6,0x26809e4b83ce7,0x2681d8dddece7,0x267f0e0728b1e,0x267df00dbeb34,0x27e9a946f6b23,0x4e25217936b26,0x267df08a67a27,0x267df14f45d1e,0x214bad6cd1e,0x2168465dd23,0x268149e129ce7,0x267df180a5ce7,0x267df08968d20,0x267df00dbeb30,0x267e9ba364b1e,0x4cdb24ac4cb26,0x2681bc44edce7,0x267df11dce920,0x267df00dbeb3b,0x267f47390ab1e,0x26a0580fb2b23,0x2f244efdb65,0x2c6ed9ee2ace7,0x2a9fee30face7,0x267ef1557c120,0x267ef16e37b1e,0x267df00dbeb35,0x214a532a122,0x267df028a4d06,0x214a86cbd06,0x21671fbcd0b,0x4277f664d0e,0x267df199616e7,0x267df00dbeb2e,0x267df00dbeb2d,0x269f1d983dabb,0x4cda95ca7dabe,0x267fd635bfb1e,0x267e0cc195ac6,0x267e0cc195ac5,0x2183b8adabb,0x42948f55abe,0x63a565fe086,0x215147c2565,0x267df121cf5e5,0x267df4c9910ce,0x214f27b80ce,0x427c97510d6,0x267f0f613eb65,0x214b4b92725,0x2685fc6b9cb65,0x214bc5fca6d,0x2313e28dae5,0x1e56e30e5,0x267f9cebf6065,0x214bc6fc665,0x267fa3ae43165,0x2151164b165,0x2269bf65b65,0x214bc5fbc90,0x267f9ceb0acce,0x214bc6112ce,0x267f9ceb0acf2,0x214a5312cf2,0x4424b8cacd6,0x27e9a9c2898cf,0x27ec5784bbccf,0x2415429bccf,0x2681d8dddeccf,0x27c9b650e5ccf,0x267f0e0726f5e,0x267df00dbcf74,0x4e25217934f66,0x2167817fa0f,0x267df14f4415e,0x214bad6b15e,0x2a7efa87a98cf,0x269fadecf3ccf,0x216877bdccf,0x26a0588b458cf,0x2167807f160,0x269fac7a0af70,0x216704d4f70,0x269fac7a0af5e,0x22129a7af5e,0x643447caf66,0x2685de60ae065,0x21512f06b65,0x2681bc44edccf,0x26a0598299ccf,0x267df11dccd60,0x267df00dbcf7b,0x267f473908f5e,0x2c6ff7e794ccf,0x27c899e335ccf,0x2aa10c2a64ccf,0x22684c92560,0x27c898704cf5e,0x2268654df5e,0x27c898704cf75,0x216704d4f75,0x214a5328562,0x267df026a3706,0x214a84ca706,0x4277f46370e,0x267df010bee0e,0x214a531566d,0x267df199616cf,0x267df00dbcf6d,0x4cda95c87c4be,0x214a6ee5e0e,0x267fd635bdf5e,0x267e0cbf944c5,0x42948d544be,0x215147c2567,0x216784819e7,0x267df121cf5e7,0x22685094de7,0x267df4c99131e,0x214f27b831e,0x427c9751326,0x267f0f613eb67,0x214b4b92727,0x2685fc6b9cb67,0x214bc5fca6f,0x2313e28dae7,0x1e56e30e7,0x267f9cebf6067,0x214bc6fc667,0x23194b18567,0x267fa3ae43167,0x2151164b167,0x2269bf65b67,0x214bc5fbee0,0x267f9ceb0af1e,0x214bc61151e,0x267f9ceb0af42,0x214a5312f42,0x4424b8caf26,0x214b4a52f5f,0x2167806ad9f,0x267df11db899f,0x22684c7e19f,0x267df00f3dfde,0x214a6d64fde,0x4277dcfdfe6,0x2685fbeff2967,0x214b4a5286f,0x2284e5d8ae7,0x267f0def41067,0x228736ef567,0x1f34fb567,0x267f114fe7367,0x214db4a4367,0x226943bb967,0x214b4a5197a,0x214b4a51ce0,0x267f0dee55f1e,0x214b4a6731e,0x267f0dee55f34,0x214a5312f34,0x4395bc15f26,0x214ec4b4167,0x2167806a6af,0x267df00ebda5e,0x214a6ce4a5e,0x214ec4b506f,0x1ce3e59ef,0x1ccaa9a82,0x1ccaa8f18,0x214a542905e,0x1ccbd465e,0x27a86126ae7,0x2167806d617,0x24c0d8acae7,0x216781aa567]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelNA s14_T 7 s14_d_7_0 := levelStepA_fast (nl := 1311) (nx := s14_x_6) (decHints s14_P 3120 [0xb6393b060220d663bdb663920db9620d,0x69292693beb6916d6864d066b954d66d,0x4d655d69698878d6a4b5954d6939b969,0x8d1964d33899b89796394b23939b9a95,0x988d398b1b993b3939865d7987939497,0x65966874d7987939c90c38793bb926d5,0x6940e69b9690b2b65d066ba945d1e01e,0x128dd1282b75d8a696ba916dd90c848a,0xc0999e1d23d23d6a23d23d6a1202d12,0x27884dc30c1223d8895dbb6a23d209b3,0x8817d353295d553d5893332353d98d53,0x8d35320987d51e33ad2399293b8d2927,0xb23d0b3b17d8b0207dd9d911d8b2e08c,0x20d83ba5d3a2b8db843a8a5bbb0956d5,0xd6837d06b93dd59666393b0099663b39,0x847d5a066d20901b995a1e0440c5a04d,0x1d43d2397dd3986dc0d992a76d3957d0,0xb957d6b44dd694b47d41d8924d37deb5,0x9b9694b594ad6939b969691b99693b39,0xb99e1d23d23d6a6abb6a698867d6a69b,0xb239e1f3923d885adbb6a23d209940c1,0x3bdb667ad11d10dd1f65ad894967d2b0,0xf1f06b9b9659659b969a9d6f8699b099,0x9b3d8949f1f7984dbba9a93955d695b6,0x3b39397998d59b897981be4da93902f3,0xc336d87953bb99dd5912f398b1b99993,0x9e6f3960d193932f398bdd79879391a0,0x22f6942f17dd0dda65d32d06bdd60b29,0x93890e791a0c387979a5dc975d4b8a69,0x52f7988ad80e7982b49f6f19141c3898,0xad32d3a0c3a0c194938962f7960d1979,0x832d68901d0ed0ddada32d32d01d32d8,0x821dcdd21db1fb1f9ad21d8b4996d01d,0xfcdb6fa996d4bc921d4893bc9c95b21d,0x25d0ebae3dfcd4a0c4a0ca9b6fb6f72f,0x8a8a4694e41e691e469496d0bbafcd46,0xa0c6b42f8a8a44eb695a0cb5d8a8a56d,0x3895992293b2b7169b914117120d72f5,0xad557939499a199a559b89799b893aad,0xad35dd966ba935d011dd9d91e659668b,0x9ab692b090b843a3a6940e69b9690bb,0xe2d80178a03131091396a02d01398e8d,0x6fa6d55819a4906fca9a5319a15571,0xfa6dd9d935d1d9d9a9aaf8b07a0c7a0c,0x99959a2d8017c0d992a7a3b3901390aa,0x91396a6b430d46941d891989eb51d193,0x10d11d6895b892bcb3999b91f917ddd0,0x9d6b95959b9a99969692923bdb6611d,0x9edd7957ff9009d7cad096b390695b68,0x1f9097707182f7e4da9a9fdd39b3d491,0xdad3819a155719a0c8dad1741bddd171,0xd0d9aa0caa0c0829d558919a0a9a1a9a,0xc099a0c0b29dd935d61d9d990d35d19,0x929897dab1b4142d3a3a31d42d8a099a,0x9b8979aadc9694d0d611d43958f393b3,0xd32d11d32d11dd0dbafbaf19c979ba0c,0x6f06f491b29dd0dd0d689a6dda32dba,0xb97dc9c948921d5b21de8d21d421d4c9,0xd46babaf8dfcdda0cda0ca9aafaafa90,0xfb095999992b1e79959759778a7dbafc,0xd9a5192b7293b2b716909ea0c2939d77,0x499a1989559b89197919797992f9a839,0x42d3a3a6943e69b96949dfa0c9a57939,0xf17391ed239780b0c49d09ab692b8409,0xb0c2ed2b0c3923977727773970ad77a2,0xb0c4ed73970adc2f3b0c83ed7788fad3,0x116b0c69c7d5b0cc6d7277713e758f4,0x590e20d620d20d695b0c85ed7769b99b,0x8888d7d20d12d82b8b1ed15d20d5920d,0xf15d20d20d620d20d620d20d620d20d6,0xd612de2f12d86ed12dc7d15d4ed15d07,0x94698d5d6969395bd12d888808d15d20,0x698b0cd6d7b0c13f69697ed1e69eb69b,0x16f16fe2f6969eb697b0c888ed6969b9,0xc881df4b5946939b96969292693beb69,0x3fd5d69690bd694b594b596986969ab0,0xd2777698886bd69b969a916f6969d6d2,0x91df011cb0c6b08dbb0cd7d7712e789,0x892bd197963958f99dbb0c8ced7396bd,0x8919791979ded26f26f397928dba0c39,0x7939aed4927f198989ba0ceb39d8799b,0xeb0c59eb0cf2f7963958feed26f79ced,0xb5b3ed2e3bb933f59fb0c3b398b29299,0xe69fedfb0c798bd79395b4b03ffb0c4,0x94416f5bd0c0cd2f098ac2f6945e69b9,0x912ed70d68dd1ed10c0c0b1b99d696ba,0x2d5a009995a990ba2f02d29fb02d02d2,0xabd5afb02d9bd595afb02d5a9902dfb0,0x30c10bd9bd13b39b30c09093959d6a88,0x92fd39abd89ab53d39d793bbd49bd46c,0x5a11fd469dbab69c2f8a87db2f3593b3,0xbe2d4a5a4abbe2d5a1e2d5a08c6de2d1,0x3df9a53f59a5ed9a01747f74a843f5ab,0x7f5ae9ca559a1eb5eb1e549eb53ca59a,0x994ae0dc0d70d66ede0d70d70d6440c0,0xc0de0d4bc0de0dc0d4a7bd5dc0d99e0d,0xa70d61bddbd44a88b9de0dc0d2e4ae0d,0x2d7ba2d5a1a2d7bd7da2d15a13fd08b7,0xd3bdb4d5970d6688ebd7ba2d59b9d7ba,0x7d51d63f59199999b4d51d1b51db4d51,0xb4d51d5943fb4d51db4d51db4d51d8be,0xd0e41da4d41d2bd895970d66fbd19ebd,0x4d41da4d4b41da4d41d89a4d895919a4,0xb4e0d41e4a0cd194fda4d41d593b53fa,0xd82d59e0d82de0d482de0d82d8bd2f6,0x999594b596969b946973f696980bd9de,0x69b94b59999916fdbd39b96969292696,0x3b39940c096b397ed6a692c0c885fd69,0x9d17f98ed5fd767fe0dc0d13f73f47fd,0xd892b491cd7977f499ed593b394df39b,0xb050d446a9a9e0d4a462a23f444609c9,0xd8b1b18b50d57f7bbb1f916bd8fd8b2,0x89aed8a3f466aa838d50d57f59aab9d5,0x49e9895b89897fc9b3db3de9c9dc9b3d,0x6b9e94b38dc9b3d591ee98bebe9c9b3d,0xbd5930da7f9999baa9bba9a9e4dcb594,0x93fbaba590ebaa9ba8be4d8be4da9ba7,0xfd11171117f9097789d717ab1c730d3b,0xd9a0175df7aa61dbfd1748fdaa61dab3,0xa550a9abfd55351a59a6df9a4fd59ace,0x8a7baa3aaaaa093acfd1a59a89138d59,0x31dcfdab1b41d9d0eab42d99d42d3a3a,0x2922b7f79addbb99597959793add1979,0x5df397977fe5d2bbbdb90c1c593b398b,0x93b392c1c393b3928d6b39297dfe5d79,0xcdc921deed21d30d4697df6987fded5,0x992f33e7f9b89197919d7fe5dc7f7979,0x790edc7f9dfe5d6df0e793df498df198,0xd2ee9499fdd7f1989798c1c9b897992f,0x921d4890ec921d49d21dabc921d9df21,0x8efd772cd4adf5999998dfd2e7facfdc,0xddfdf0dffd70d0ef0d20d806b3fea0c,0x6963cd44cd718808ff0df0d20d3cd4af,0x93cd446969a942cd81d690b81d81d8b1,0x4befd9a9a6d3f718f69820f81d81d696,0x3920fe99a19899a9a7979fa0cf3f9a5b,0xfa94b3f0ecb1e6946904ffa0c9a9a79,0x738f173928f13980b0c04f42dcb69391,0x778814f3b0c848f39139777177390ad7,0xc44f712e758f8edf70ad68f3b0c834f,0xd695b0c898f776949b011fdf6954f5b,0xf1c12d83b44fdfd028ff0d0e20d60e2,0xd20d620d20d620d20d688881f1c20d4a,0x12d87f1c12d54ff0dedff0d6f1cf0d20,0xf6939ff1c12d8888d8ff0d20d612dc8f,0xf7b0c102c6969002c0e69eb694469864,0x20d20d620d697b0c88a4f69694698b84,0x8888802c20d482b94f0e20d1b88f148f,0x1c3b46969d02c16969eb698bbc8f6939,0x986969ab0c88f02c694b5944e02c690f,0x44b4f696984f39f64f69692cd040f2e6,0x1f1c77705f177769888e9d69446969a9,0xc870f739e9daaf02c0113b7bd8fbb0c,0x6f26f39798c12c3989a8f7963986cdbb,0xcde9012c19898960f98fefd5797969f2,0x9022ccbe8f63949f80f26f7970f79395,0x7b34f1e79489f5959fb0c3b397979f17,0x6999ffb0c79912c7939eb5bf8ffb0c5b,0xa944bbff1c0c0c50fb3f3a68f2e6940e,0x825f178888cd11710c0c2b3b6cd696b,0xc9cd08cd0c9f4b03b0f0d1f0df0d690f,0x81d81d671f9cd45f44188a0f00f0d050,0x8b0f0081d71f9cd0015f04400a9071f1,0x53b59a9a79a9d55540d4b25f0140d71f,0xab42dcb690e71f455fa9d559a1b0f5eb,0x1e9f70ad4c0c55f3aab42d13b90f3aa9,0x71d08acd1771d471d0f9f08d0f117771,0x8888ccd4a84bfb8cd0bcddfd628f18dd,0xea65feaf9d0e9f02d1bdf02d46be0f18,0x2c02d1b38f02df0d0888882afc2d8dcd,0xa5fea59eac2df9f0ea0ea0c2d02d99c4,0x16afc2d8888ecd021f02dc2d8d42cc2d,0xd171d1a9f71d652c3924fb30c71d8dcd,0x1d5911f92d7af71d75f1471d71d92d71,0x5f071d12cd640fc30c71d92d888852c7,0xda911fe52cdcd71d61fe0f71d71d8af1,0x7bccd1e7173977771d8888caf4471d71,0xf7662cf6d8462c71caf69852c621ff6d,0x1faa41f0ecd07bf0f777862c0daf11da,0xe62c1d62cfb01f25f018b62c08eaf718,0x51f1931fb1debacdb1defdab53db1d15,0x9d5f01c62c072cb1d4b3b462c1162ce9,0xddf87d4372c595952d52d1540d8172c3,0x472c52d3b3b562c1262c6b0af52db9f5,0x95fd3d90f3ab3f6968fecf71d71d471d,0x5e173971d3d2b3b3b662c1a96afd3d7b,0x872c1771d471d59772c0672c71d0572c,0xb72c0572c0a72c0f0d1f0d0f0d671d08,0xf72c1e72c14a8c72c00f0d4a4b0d0f0,0xb59a59a79ca1bf5082c50bfacd5872c5,0x1d0282c1117771e9ca559a1e9eb5ca53,0xd071d08582c1771d471d0482c0382c7,0x4a282c0882c04a4a844fe2d1782ce2df,0xc5d3e713e74a4a8888a82c0982ce2d2e,0xe16969c5dc5d8f82c77172e69c5d982c,0xb008192c77180cb0aacb0a82c01e7bb5,0x582c598f9a4e900caca492c1392c7aac,0x2c5592c9ae9ca0bf82c0ee9ca2bfca6b,0x5092c9a11ee9ca5e9e99a5e9e90eca69,0x792c120d20d0e70d620de9e9caca292c,0x888a92c20d4a992c0e20d4fb782cffd0,0xf0d0a2c0bcdf92c04b0f0d1f0d70d68,0xcc9ff92c0ffd66f1c792c440c881a2c0,0xd70d6888886a2c4a5a2cea594a2cb72,0x88da2c3e4a2b0a2cca2c04a7f1c892cc,0x4a88]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decSt W_tab 296 [0x1ce4ba967,0x2168153a2e7,0x1ce3e4afa,0x21678069b20,0x1ce3e4e60,0x21678069b30,0x1ce379f30,0x21678069b1e,0x1d77dfb1e,0x56a9c1b26,0x2685de60ae067,0x21512f06b67,0x267df11dbc80f,0x2681bc45d9067,0x214d9be8967,0x21681610167,0x214a53fe07a,0x267df11db7720,0x214a53fe3e0,0x267df11db773b,0x214a5312f3b,0x267df11db771e,0x214b7bde71e,0x22684c81ee7,0x266eace3f67,0x22684dbd967,0x24de4fb5f67,0x1dc1fcf7a,0x22684c7cf20,0x1dc1fd2e0,0x22684c7cf1e,0x1dc21291e,0x22684c7cf35,0x1ce379f35,0x1ccaaa4d8,0x214a5314516,0x1ccabfb16,0x397c6c51e,0x214a5312f3c,0x214a5312f22,0x267df00de7d06,0x214a6c0ed06,0x4277dba7d0e,0x214a5353324,0x214a535330a,0x1ccaa8ee2,0x214a5353306,0x1ccafe906,0x397cab30e,0x267df010bf05e,0x214a531566f,0x267df00de7ad8,0x267df1996191e,0x214a5468fa7,0x267df00de7ac5,0x214a5312f2d,0x4277dba7abe,0x214a6ee605e,0x214a6c0ead8,0x214bf78891e,0x214a6c0eac5,0x399566abe,0x26809e4b83cfb,0x267f0e072a23e,0x267df00dc0254,0x27e9a946f8243,0x268149e129cfb,0x267df0896a440,0x267df00dc0250,0x267e9ba36623e,0x267df02a50a06,0x214a8877a06,0x21672168a0b,0x267df199616fb,0x267df00dc024e,0x269f1d99e97bb,0x267fd635c123e,0x267e0cc3417c6,0x2183ba597bb,0x267f0deec20dd,0x267f0def4265d,0x267f103fd8b5d,0x267f114fe895d,0x214db4a595d,0x267ef24ca4f5d,0x267f0defec38e,0x214b4bfd78e,0x267f0defec3a4,0x214a54a93a4,0x2284e704393,0x4395bdac396,0x268149e1960dd,0x214d38fb75d,0x267df180a719d,0x267df00f3dda0,0x267e9ba4e3d8e,0x4cdb24adcbd96,0x2681bc45da65d,0x214d9be9f5d,0x267df00f3ddab,0x267f473a89d8e,0x26a0581131d93,0x364a8b3db65,0x2a9fee30fc19d,0x267ef16fb6d8e,0x267df00f3dda5,0x267df199616ce,0x214a5468fa5,0x267df00f3dd9e,0x267df00f3dd9d,0x269f1f5342c3b,0x4cda978582c3e,0x214bf7886ce,0x267e0e7c9ac46,0x267e0e7c9ac45,0x218573b2c3b,0x42964a5ac3e,0x63a72103206,0x26809e4b83d35,0x2681d8ddded35,0x267f0e072e54e,0x267df00dc4564,0x27e9a946fc553,0x4e2521793c556,0x267f0def438dd,0x267f114fe9bdd,0x214db4a6bdd,0x267f0df14278e,0x214b4d53b8e,0x267f0df1427a4,0x214a55ff7a4,0x4395bf02796,0x267f0deec19ed,0x267f103fd846d,0x214ca49546d,0x267f0def6be0e,0x214b4b7d20e,0x214a5428e24,0x2284e683e13,0x267f0deec4955,0x267f0def96965,0x2681d8de49ae5,0x267f0deec0af0,0x267f0deec0c10,0x267f0dee55ce0,0x267f0e82bb8ce,0x267df089518e4,0x4e2521f4c98d6,0x267f0def464cd,0x26809e4c6f065,0x267f0def41070,0x267f0def41190,0x267f0dee55ceb,0x267f0f17214ce,0x267df11db74e4,0x27e9aa56ef4d3,0x267f1278b2b65,0x2681db2f60565,0x267f103fd7570,0x267f103fd7690,0x267f103feccce,0x267f0dee55d00,0x26809e4b83ce4,0x4e27cfb6fbcd6,0x26809e4b83d6c,0x2680a2d5e0b65,0x214edd6fb65,0x214ca494570,0x214ca494690,0x26809e4b83cce,0x214ca4a9cce,0x26809e4b83d00,0x214a5312d00,0x45261943cd6,0x267f114fe7370,0x267f114ffcace,0x27ed921716cd3,0x2681d8dddede4,0x2681dd683bb65,0x214db4a4370,0x214db4a4490,0x2681d8dddecce,0x214db4b9ace,0x214a5312d25,0x254fd4f6cd3,0x267ef24ca8ca5,0x2a9fef2839965,0x2a9fef1053de5,0x24dd59379e5,0x267ef5dfc1b65,0x320bd777b65,0x267ef24ca3970,0x267ef24ca3a90,0x267ef24cb90ce,0x267ef15564ce4,0x267f0dee55ce5,0x267f0dee56986,0x214b4a67d86,0x267f0dee5699c,0x214a531399c,0x2284e56e98b,0x4395bc1698e,0x214b4a51aac,0x214b4a51ab7,0x214b4a51a92,0x267f0dee6b686,0x214b4a7ca86,0x214a532869c,0x2284e58368b,0x4395bc2b68e,0x267f0defac0ce,0x214b4a52be5,0x267f0dee55cde,0x267f0dee55cdd,0x267df00dbce4c,0x27e9a946f4e3b,0x4e25217934e3e,0x267f0e0726e64,0x267f0f92cb6ce,0x214b4bbd4ce,0x267f0e0726e46,0x267f0e0726e45,0x267f0dee55cce,0x267f0e0726e4c,0x214a6be3e4c,0x2284fe3ee3b,0x4395d4e6e3e,0x27e9a946f67ab,0x214a54690e4,0x214a5312d3f,0x214a5312d0f,0x216704d67ab,0x4277db7e7ae,0x1ae3114b5406,0x26846a9c71065,0x2684791960165,0x2158d0ed165,0x26846a9b85cce,0x214fed950ce,0x26846a9b85d43]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelNA s14_T 7 s14_d_7_1 := levelStepA_fast (nl := 1311) (nx := s14_x_6) (decHints s14_P 2823 [0x83b2c0e4a8b64fc0d992b2cc0d3cdc0d,0x44a4a8888883bfc0d4a4a7a1e4adb9cd,0xc0e4a7a590e7a4a4adb2c04a74fcb2c6,0xd620d620d20d611d20d620d4a8888eb2,0xcb6d6bda2cb6d982cf0dccdf0d6a2cf0,0xc2c068c2cb6d88883c2cf0d596b6deb2,0x6b0f0f07a2c0f0d1f0d00bc2c0ac2c09,0x81d2c00d2c0fc2c0a2d88cc2cf0d36f,0x83d7bea2c83da2d7b1f1ca2d1a92ca2d,0x70d6abf83d888eb3c2ca2d3b083d56f,0xb1a2cbf1cb92c51d4a9d2c5959198d2c,0x99b4d51dad2c19db4c2c93d0b2cb82c5,0x2f1c51d08f51d93d8dd2c5919198bd2c,0x1993d0c2c93debc72c1afa0f93d51d8b,0x2c00e2c6fd2c93d19196b5b5c2c51d59,0xd82c01fd9fa8f41d894a2e2c5959191e,0x198884e2c41d3e2c19db6c2c94d6b46f,0x94d41d89c92c41d00f41d94d8e2c5919,0x2c41d591994d8b1b2c94dfb0bf5b2a2c,0x2c82d10f82d7e4a9e2c94d19197b4b7c,0x2c82d5930d95f35f6b3a2c8b50f6b4e9,0x4cd10e694469ae2c694b2b3b1b7b4b8c,0xe2c6969eb4b599999be2ccb2c3b46969,0x39002c940c480bfe2c8fe2c692c0c88c,0x4f2c73d3f2cdb2c1471d73d45f71d4cd,0x2cae2c2b471d73d8885f2c71d171d59,0x946969eb3b4a88889f2c1e4a80f2c4a1,0x2c40e69eb2c63bf18d9f2c69695f2c76,0x303c36faa6f2c1203c1103c6918d88ef,0x4bfe6daf2caaa4fce2c7503caa403c1,0x9cf2c803c7a4aae6d86bef2c40eaa56f,0x9fe9b03c5959c3dc3d4e9a03c1903c3,0x3c7a4e9c3de95bff2c40ee91c2c0ee9,0x5e9de2c794d03cf4d4e9c03ce96b46f8,0xde95b003c49b195bff4ddf2ce9e97f2c,0xc013c00a908af8e03c006b181d46e9f4,0x13c0ea90a9a94a9bc0c8113c0081dbc0,0xe4a39f460ea988513c44cb59a9a983,0x4a8888a13c4aa9913c4a4a1b013c813c,0x13c44cb590ea9913c0ea9061fa9a94bb,0x81dcaf81d86969869698698690ea988f,0x223c2b5980e69f13c3bfa13c1e69513c,0x17b04923ccb00823c0723c0869698888,0xfaa8bbf81daa36faacb00613c081f0bb,0xe9d57f0f23caae23ccb0d23c0c23c057,0x3c57f3b00eaa023c4bfb13c0ebb1aaaa,0xe98833ca988533c0433c6aaaa888cb22,0x13c46fe9e9162cb0fe9895cdb3d4a33c,0x888c33cb3de99bbb323c1ee9123c5bfd,0x4b113c0ee9ebe9e920fb3de9243ce988,0xc044e9e98343c5b4b423cb3d59191ee9,0x3c0ea9213ca9a9e4d5959a9643ca9543,0x3ca9743ca999baa9a9fbbb523ca9a9e1,0xcc0ca9e4df4fe4d7d1ce4d5930da9884,0x9cc0ca9cc0ccc0ca9cc0ccc0c362cc0f,0xe7a43c4e730da97b6b6b3b623ce4d59a,0x9733d223cab83fef2c33d3c2c33d7712,0xde43c73979d43c83f33d33d8b43c173,0x6c2cf82c462c9a890e7969f43c6600d0,0x3c00db43c89323cb7d003c00d7c2c00d,0x9b891e79b7d253c0e00d153c9a797905,0x9397900d423c00db7d092c9a00d00d79,0x662c1b4de69cbfb7d00d00dc43c9a897,0xf2d1b1bd43c1b469eb69f2d8c2c0ef2d,0xdaf1774103c3b01daf553c7453c39f2d,0x3c7853c39753c0653c1740d723cac2c1,0xcbb11801862c17713b0a53c103c1aa95,0xdbf1152dcb0b53c174923ccb0203cbc2,0x191a5791ad53c55f62c7bfeaf55653c0,0x3adb4e53c1a9a1bbfa3d51a59a55b53c,0x3ab62cab42d3aa931d3a753c3a69aaaa,0x3c00063c7f53c731de53c42d1ec2c31d,0x3c0263c71dbfc23c0d2c7163c111aa30,0x1801163c1700663c303c563c7463c736,0x63c7cb0763c71aae23ccb0403c1d2c71,0xa503ccb02d2c61daaaa705f7061d8888,0xaa61d08c63ca43c74cb0f23caa61daaa,0xc63c5263caaf63c001a1ae63c71fafaa,0xb43c89033ca3d703c1a9bf1a8bf70f9a,0xc51a59aa3d373c0e1a273c9a58073c1a,0x1ac43c9a89811a1a133c1afb9a54b763,0xd3a31d3a363cab9b5eaa3aaaebfa3d1a,0x2b073cd43c1b43a1aa31dabf31d6cd42,0x49f794e2c1979573cc12ce5d7931d31d,0xcd62c4773c5959e5d3b3979d3f11673c,0x79e63c3979433cc03c5e2ce5d0e2c392,0x940d973c6e2c50973c9b19b1d873ce5d,0xc62c559fd3f39a73c3918f7e2c5e62c7,0xd1cbe43c533c1e2c4b73c5940d15f72c,0x39933cd03c8e2ce9a0d19e9c73c40d40,0xc2e2ce969f5959a0da0d4e9e73c1d73c,0x94e9a0de9f63cf43c4a33ce9a0de9803,0x5f80f21d30da9fafac73c3a873c692ee,0x979fa073c053c89fa9e2cfa3e2c072c5,0x919e5d89f3f283c58083ce5de5df73c7,0x79483ce5d273c0e79c33c592ce9383c1,0xa15d33c55591f5583ce9eb55193b559a,0x3f79783c79e3f40d54bf73c683c91f59,0x653cab153c40de33ce9883c1940d1bff,0x83c1919a0da0db83c5a83c79983c40d,0x9a0d373c253ce9e9243ce9a0d0ee9a0d,0xebe9fafa04f21d0efa1b0b483c21d8ee,0x39c979302d0439fafaebf9bcbf21d4e9,0xd89c9eb0b3b439a2d1b0d74390ba6034,0x559a1a9a0a359a14d9a514d9a7b0d741,0xd9fb35d90d0d9d9ec0c00ac83c59a891,0x2d6ba63b4393b43990dc83cd935d610e,0x3d32dfc0cfc0c198c9798c979d0df3d3,0xddac83c832d689dad0dd0df3d32d32df,0x8d83cdbc1d1dd22e6aa9f6a22f9d228c,0x3352d83c3325f32329a1f229215f1dd8,0x335233b9f3693c23593c3493c288193c,0x8a1dd1dd0b4b193c0d92f83c1e08793c,0xc05aa93c22e0c9f84b293c4b3a28a90f,0x9592d0ce93c2a7a1d0c29cdd93c08b93,0x3c30d30d8a35fb93c19193d9f19a0f22,0xdd88f93cdbc1d6a26a6a45f6a1dd6ad9,0xc1a3c10d10d0f93c4949366f0b229b91,0x3c050db95959b9a91d0c00203b3904d0,0x3a9a9c0f3a3c249192a3c3b0fa9a902a,0x95940d2ab09292940d3b396b393a1f79,0xc8a09193c040d20940d0940d32295fb0,0x52949d1d1940d340d89794a3c7933293,0xd0e01d40da9d19a9d3d1d40dd1d40d33,0x66f66f495a3c01d0b63d033bda01d832,0x91d0dda1d34b91d55fc921d0991d090b,0xbafcd4c0ca94c0c4d0c4d0ca95a3c91d,0x23d02d801395a3c77d77d8a1d0993c0b,0xe6a92d6a220923d8b033999531109139,0xa3c328a3c76f92d86a3cdbc1d5976f22,0x3ca3c28aa3cb1d33526a3c193b1d3239,0xa76f76fea3c52d33523352d3da3c5923,0x17265f2d0fd3d2baa3c4b3a2a98ad3d8,0x9f1d08fa3c05a0b9f1d020002f9f05a,0xbf33524962dcafa3c3acd553231b3c32,0xb3c30952330af3fb0900920e091762df,0x28bcd13d8fbf0d92a913d0d98b2e0093,0x385f0381af029f0f2910902a06a75f2a,0x34948d29f94b3cbb41b9002aa5f8a95f,0xf1d06ab5ff1d22dcd10d035b3c03d49,0x2d942c5929b1d33af0c5f2929f6d8009,0x39f1d0d42c02d5a0098ae5f3d5f29595,0xd92d26b3c22af1df1d29211f92d9bd3b,0xd160e5a15a5a3999f1d92d8880cf09f1,0x7eb3c020db3cf6d8bb3c5a0f6d40cff6,0x921c3c08fb3c5a00098b3c020ecd05a1,0xfb1dabd89793c3c193b1d3194af2c3c5,0x1d3b2bbb3c0b1d498bfa3cb1db1d1931,0x97c3c296c3c25929593b395af295c3cb,0x2b2bcb3c052d52d0b3c52df5f52d0fdb,0x72d6afd3d1fd46909f1db9f1d8c3c52d,0x2d3e1d1d3d1b2b2bdb3c0d3d8a2a0909,0x1d3999e1d096af1d6a7af70923d13d06,0x9b60cfe1d14e1de1dc1de1d1e1d1c1de,0x7cc3c09ab09209ab0909e1d889c3cc1d,0x909ec3c09dc3cc1d0908b3c092f941f1,0x5d1d3c4930d3c62d34949d83cfc3c820,0x91cf62d62d6a3c62d4962d4951f89799,0x590923bab096b3b3962d83b2b9c3ceb1,0xd3c09ac3c1e097a3ce83cb52cd4dab09,0x83c11d607d92d5992d92d094d3c450c2,0xf13d83b1bbc3c0913d07a0e13d013d0f,0xdd0cdd0c84d085d3c61f2922a95d3c8a,0xdd0c889d3ced0c22cf2dd0ced0c7d3c2,0x959fb2ba93b6ba96d3c0e52ced0ccd3c,0x4dd3c0cf9d3c109eba9ed3c29dd3cb95,0xcf3162c0e3cf9298b3cad3c81ffd3cbb,0x3e3c295bbd3c3262c1e3ca92949ed3c1,0x559b898155e3c1810b2e3ca9362ceba9,0x399914e3c86e3c5531c99c3c00dbb3c5,0x6d8be3c552913e54ae3c69e3c1558e3c,0x6e3c8b01babc3c0ed9611dd9f6d6f6df,0xcb091f2ddb3c1e3a6943ae1d4e1d0b3b,0x1093cf2986f1ab09daf29291183b7e3c,0x13e2911090290f3c8009029029029029,0x3c129fd3c29cc3c092908b4b3c1862c1,0xeaf5580b86f35232386f22092f3c291f,0x9290292291783f3c35320adc3c1afb3c,0x3cf003cf8b1e0095f3c35292faf2eab0,0x9cb6e0980b3f3c8b0290dec3cd9d91b,0x937f3c36f3c094f3ccb092091c3cb62c,0x24e3c09098f3c99229229c62c0ad2b78,0x3293fc3c82292c3c592ab099f3c29a1f,0x38ab53d8979af3c293c8a09193c09f3c,0x90d3c8ef3c8933e62c8cf3c53d33bf3c,0x91d3c493404c3c3c19388896f7b5e3c2,0x396f349604c19504c396f89793a1f322,0x104c0b1d19b1db1d8704c3529333f62c,0x704cbb6e3c03da3d3cfbf832d17d091f,0x72cc921da5d8a48d204c8a62d4962d0b,0x2909f3c8804cbb7e3c093fa5c3caa3c0,0x98e3cab09b04c329272ca04c2987d293,0x99e3c00952d3b2900e1b3b2b09ab96f2,0x959292903d0e1b99996b2b0952d504c2,0xae3c291e3c5b3c09da3c693c372c3ad5,0x1d40dc04c11d60e52d59095b604c29,0x4c8bbe3c0293b3c793c01dc8da9d04c,0x3c09472c46da9098a0e84690909b95b7,0x3d13da913d4b804c09ce3c0929ea3c89,0x7bde3c090993c0bbafcd25dd3da9d3dd,0x2b96a6a29292d3b3934d34d2b93b904c,0x1234d92d8f04cdbc1d59f1d34d34d26a,0x249f04c19b1d3319b1d897934db1d232,0x2114cb1d335]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decSt W_tab 296 [0x214a5312d43,0x48f26945cd6,0x268ece2bfe065,0x2158e9a8b65,0x2681bc45db8dd,0x214d9beb1dd,0x267df010941ab,0x267f473be018e,0x267df7f9c0ace,0x214a59ecc25,0x267df0109419d,0x4cda99113cc3e,0x215257e7ace,0x267e100854c45,0x4297d614c3e,0x26831370a4ae5,0x26831b2ac6565,0x21520d9f565,0x2683137039cce,0x214ec4c98ce,0x214a5312d3d,0x268a6751cd3,0x26885384e3ae5,0x21534f26765,0x268149e1959ed,0x214d38fb06d,0x267df00ebd820,0x267e9ba46380e,0x267df5a829ace,0x214a57eb625,0x267df19a7780e,0x214a5469ead,0x267df00ebd81e,0x269f1ebedd03b,0x21500650ace,0x214bf89e80e,0x267e0de835046,0x2184df4d03b,0x26831370a59ed,0x26831b2ac746d,0x21520da046d,0x268313714fe0e,0x214ec5dfa0e,0x214a5428e7d,0x268a6867e13,0x267df08a67a6c,0x26885384e49ed,0x21534f2766d,0x214a537e9f8,0x214a537dc48,0x267df08a67a20,0x214a5428e20,0x267df08a67a0e,0x214ae88ea0e,0x214a5429ac6,0x1ccbd50c6,0x1ce490acb,0x214a532c746,0x1ccad7d46,0x1ce39374b,0x267df14f44064,0x267df5a93fc0e,0x214a57ec52d,0x267df14f44046,0x214a5428e1e,0x2168465c03b,0x214bad6b064,0x21500766c0e,0x214bad6b046,0x1e3dd203b,0x267df0a0cc3e5,0x268149e129d2c,0x267df180a5d2c,0x267df0896dce8,0x267df00dc3af8,0x267e9ba369ae6,0x4cdb24ac51aee,0x268149e198955,0x214d38fdfd5,0x267df180a9a15,0x267df0122a860,0x267e9ba7d084e,0x4cdb24b0b8856,0x268149e26a965,0x26881a5301ae5,0x268149e194af0,0x268149e194c10,0x268149e129ce0,0x26814a758f8ce,0x267df08951927,0x50ba72b9e98d6,0x268149e129de6,0x268149e215065,0x21531daf365,0x214d38fa170,0x214d38fa290,0x268149e129cce,0x214d390f8ce,0x214a5312d27,0x45d1aee9cd6,0x2684dcffb4ae5,0x267df08a92570,0x267df08a92690,0x267df089518f5,0x267df180a5ce0,0x267e9d164bcce,0x267df180a5de7,0x267df180b0475,0x2684dd008a965,0x2150506e165,0x214a5453970,0x267df180a5cd0,0x214a5453a90,0x267df180a5cf5,0x214a5312cf5,0x267df180a5cce,0x214bdecccce,0x2681bc4558ae5,0x267df11e222f0,0x267df11e22410,0x267df11db74e0,0x267df089518eb,0x267f47b49d8ce,0x214a537e8c8,0x267df08952598,0x214a5313998,0x267df08952586,0x214ae779586,0x4278571258e,0x267df08951929,0x214a5312d29,0x267df089518ec,0x267df089518d2,0x267df00dbd098,0x267e9ba363086,0x4cdb24ac4b08e,0x267df089672e1,0x214a53286e1,0x267df089672a4,0x267df0896728a,0x214a537dc12,0x267df08967298,0x214a5328698,0x267df08967286,0x214ae78e286,0x4278572728e,0x267df091c1ee5,0x269fac7a0c316,0x216780698de,0x267df08951904,0x4cdb24ac4c30e,0x267df00dbe420,0x267df00dbe397,0x267df9cfad8e0,0x214a5b832e5,0x216704d6316,0x267df00dbe33c,0x214a5312d04,0x4277db7e30e,0x267df08aa7ba5,0x269fac7a0ae46,0x267df089518dd,0x4cdb24ac4ae3e,0x267e9ba362e64,0x267e9ba362e58,0x267e9d2f076ce,0x22129a7ae46,0x267e9ba362e45,0x43237122e3e,0x267df135878e5,0x2681bc44edd2a,0x267df180a5d2a,0x267df11dd3698,0x267df00dc38b3,0x267f47390f896,0x26a0580fb789b,0x2681bc45de4cd,0x214d9beddcd,0x267df180ab00d,0x267df013c0f2b,0x267f473f0cf0e,0x26a05815b4f13,0x2681bc462e965,0x2685a52ecc065,0x2681bc45d9070,0x2681bc45d9190,0x2681bc44edceb,0x2681bd6db94ce,0x267df11db7521,0x2b033e76af4d3,0x2681bc44eddea,0x2681c2ef6a765,0x2150fd8f765,0x214d9be8970,0x214d9be8a90,0x2681bc44edcce,0x214d9bfe0ce,0x214a5312d21,0x25333c05cd3,0x2684dd0035065,0x267df11ef8170,0x267df11ef8290,0x267df11db74f5,0x267df180a5ceb,0x267f48abf1cce,0x214a53fee48,0x267df11db81a3,0x214a53139a3,0x267df11db8186,0x214b7bdf186,0x216814d018b,0x267df11db7501,0x214a5312d01,0x267df11db74ec,0x267df11db74f7,0x4278eb774d2,0x267df00dbd0a3,0x267f473909086,0x26a0580fb108b,0x267df11dcceb9,0x214a53286b9,0x267df11dccea4,0x267df11dcceaf,0x4278eb8ce8a,0x397d56192,0x267df11dccea3,0x214a53286a3,0x267df11dcce86,0x214b7bf3e86,0x216814e4e8b,0x267df1263d125,0x267df11db7520,0x4cdbd041f2fcd,0x4278eb774dd,0x26a0580fb2fc3,0x267df00dbf0db,0x267df00dbf07e,0x267df9e8692eb,0x214a5b98925,0x267df00dbf010]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelNA s14_T 7 s14_d_7_2 := levelStepA_fast (nl := 1311) (nx := s14_x_6) (decHints s14_P 2291 [0xe0c52d3352d5b9214c59292329593b39,0xad3d4693a34db934d34d314c52d33520,0xb39b9d3d0b114c4b3a2a9ebd3d0930d8,0x4cdbc1db96a59f1d34d2b96a295973d3,0x4cdbc1d6a5926a6a73d6a6a34d73d841,0x19793614c49414c30b2814c2cb73d861,0x38a3c3295935940d53b39914c3939a3c,0x2b14c40d32351e0c40db9a14c5940d23,0xc40d335aa3c114c5b8ab14c8a592c14c,0xe14c1940d331931940d8979d14c791e0,0xd2e0c2e0c49193024c3f14c40d335349,0x91d91d0dd72d190eabc921d91df14c91,0xb002772c05a3b3900202672c02572c4b,0xc2493209f1d08124c05a0b9f1d002023,0x19124c33349349872c8979362d023324,0x909209ab096b3b3962d424c33524962d,0x9524c30952093e0c093309972c33b295,0x8424c0d92a992d13d4e011d6003b0000,0x93b0023b000b90b9003b39000a72c13d,0xb092021e01700b72c09009624c05afb0,0x4c3624c38c72c09209209009724c05af,0x29fb09b9e72c3b2b093931b3c4979372,0x309924c3209509fcffb0959824c22e09,0xfb090b24c20909f72c170973324ca24c,0x4c01dc24c0924c009209209c24c32095,0x49082c8979d24c79d1dfcf33fbf01d42,0xc53d1df24c3350949d1d19e24c333493,0x3d1d334c3350949d1dca234c1bf58034,0xd334c01df24c01d0eca19ca534c3434c,0xc2282cda01d0b63d049dadaf3d01d832,0xa0b9f1d002020002482c05a170022382,0x82c55362d023834c23209f1d08634c05,0x920e091762d934c33524962dca634c35,0x9a34c30952093e0c3309682c3fb0900,0xd5a13d8934c0d92a913d13d00d98b3e0,0x9009b34c05afb0920021e01700882ce2,0xbc5d8c34c5a0c5dc5d4e0d5a15a5a710,0x8e34c5a0000904da82c05a1704d0204,0xfb943dca144c0ca09217b82c044c004d,0xc044c043dcaca0bc34c0cacac82cca43,0x24db34c32bfca53f59a0244c0cacad82,0xe54c9c5d344c817124dcaca0bd34c049,0xc90df544c1e5c94cf549c9c90dfd34c2,0x5dd9d9c9c95cf0df5549815c9c96e5c9,0x98b07b1d9baba5ed9babac5dc5dd9d9c,0xc550a333090a0744c17209baba0b4cfd,0x944c55330a844c5fb0a0ad50cf34c192,0x55493230a0a555292c50a3e30a0ad50c,0x2090d90d1ed961dce00a0aa44cd50c,0x973834cb44c39a5590d90d0b844cd98b,0xc3209509fcffb090c44c20e09492c170,0x44ccab960d0ca09217244ccaca09d44,0x4c0d935d1eca060dcaca2b344c060dca,0x53da2b4cf49dada934c8f3da6da9dad4,0x1dfcf33c9e44c5575c99a55549c9ca9a,0x254c3350949d1dca154c692c58f44c5d,0xb544ccaca60d0eca4960d354c359ad1d,0xaf3d3bdada254c8f3de44c6eca60dca2,0x7720ddadaa44c01d5cff3d0ca49cadad,0xa4de5d0b3999a2d5ac0d70d2a70d3900,0x4c08554c05a454c2000f92c82de0d41d,0x54c2a2c40d1a2c229854c2a2a20a2c75,0x5a0902a0454c5a2c2a04a2c754c3a2c5,0xcba2c654caa2c2554c88a2c2297a2c29,0xfb09b9a93c92d3b3966db907a0290754,0xd09a54c09954c59f1d0927aab0992d29,0x8b54c5a04954c15a161e5a39995a0992,0xc5a0ab0920200172902902929d54cf6d,0x7947d193f54c319b93c592ab09029e54,0xb1bb54c049a54c19b1d724cb1db1d89,0x52d6dd3b295929259291b3b39164cb1d,0xd09fb090952d064c29c54c00952dc93c,0x9d54c009f1d0930dd3dd93cd3d46957,0xdea2c264ce0d02a854cca2cd3d09164c,0xb2ca90b2c86cfb943dfa2c364ca9b904,0x986d2a664c4b2c664c3b2cc0de0d24d1,0x64cfb0959f1d21d0c0973de93c73d3b3,0xe0d764c1e0de0d397b0973d29864c297,0x9236f8cf229e0d18d887cf2ae0d3be0d,0xbfe6db9d17f64c04de64c229d64c04d2,0xc564c274ca904de6d85b7cf2a04de6d4,0xbd43d574cc3d474ca9374c2923b398b2,0x4b1b1ba64c2a43dc3d43d43d9b2cc3dc,0x74ca979d24df4d46f774c6cfa943dc3d,0xba6f2a24d24d864c35bff4dc9d897988,0xd56fa74c644e0d02a6adb2c24df4d3b4,0x1c2c364c59b9190c2cb74cb93b0f9004,0xd7cf5a5a71c74c15a19491924d6bf49,0xc13999084c6f74c33d8d74c0633d33db,0xdc34cb4db4d4384c00d284c600d184,0x600d00d084c6484c00d00dd74c19600d,0x196c9a6fd34cb54c5a4da4d9b896584c,0x3ae0de0d694e0d4e0d684c00d00de74c,0x99c2c70df2d0b3bf74c2a6f2df2dd54c,0x90784c05a2902903b2901b99996b392,0x92bc2c598884c2970d29ac2c593b070d,0x8a09e54c37bf3784ccc2c2922298cf02,0xa02902900929112b7fc2c05a098aec2c,0x2c22908b84c295a0d2c20205a090acf5,0x2d2c61d3fd1761d8e84c29d84ce64c1d,0xc74c2a61da74c061d09f64c04d264c5a,0xa394c01a172293d2cbcf004d61d8094c,0xad74c5b01a1a4d2c1aebd094c09494c1,0x194c3acf0694c01a1a8bfbcf0594c1a1,0xd794c1a1ae74c5b00a9cf9bf1a4fd59a,0x31d31dabf31dd9dab42d8a0904d0904,0x1919894c02298d2c631d0b594cf74c2a,0xc1919bcf084c596cf044c59199959196,0x51db4d51dad2c994ca9564c9d2cb9994,0x96b39c94ca9dcd2c8a94cbd2ca94c43d,0x40d029184cfb0940d290ab092940d3b3,0xc19fb284c1919144cd94c1e194b0940d,0x3f5960db9592923b39dd2c43dd94ce94,0xa0dfb384c2aa0db74ca0d43ded2ca0d6,0x60de94ca9fa098a46943d43db943da0d,0x1e2c6fafafb484c2a19fafafd2cfafbd,0xc994ca9774c2e2cab191989894c59229,0xcf94c36e2c24db1d41dfb41d26ffa3e2,0xc244c191989191941d0a4c193f54c7e2,0x4d974c8e2c37f1a4c19fb584c1919874,0x1d9e2cfa0cdc921da91a4ca9fa24d492,0x7a4396a3bbb47fafafb684c2a19164c9,0x1d6a26afe2c6a6bc943999b0d2a4c2b4,0x4c092296a4c7a7a20f2c1dd883a4cdbc,0xcbb4c1db973d3b2a2f2c2a6a1f2c0b3a,0x23d10d84a4c5b3c2493a4c0b229f97a4,0x2929594f2c73d7fd3b39296a3f2cab09,0x99e1ddb73d8888a4c09b9db73d22af1d,0x4cc1d291e1d68a4c14e1dc1dc1de1d39,0x1d2920909a4c2f96f2c173e29e1d88ca,0xd4931b4c349f93c82ab090b4c29fa4cc,0x4c294962d19aa4c62d614c7f2c89795a,0x6ad3b29592923b291b3b3962d81b1bca,0x3d090b2b4c29da4cab09714c0a3c8f2c,0x9092d010d13d1a3c11d67ad73d5973d7,0x2c5b4c18d3b297a6a4c13d81b0bea4c2,0xcf2c3b274c59c3dbf2cb74ccb59e6daf,0x3d7cfb0d716b4cabc1d1c1df4ddf2ca9,0xb4c13999ab4c4b0d887b4cf94b0db0d3,0xc9eb4cc97b4c4943ec9db4c6cb4c4c9b,0x6fc9c9ca4c5c99bab4fb4c4c9c9ab4c4,0xd9611d18d618dc90c4cc98b4c49400da,0x99996b39bb4ba0b3b9b4c7a41ebaea4c,0x3bbb4098ccf29c1dab0929103c590e1b,0x1b0d6a883c4c26a2b9f9c1d2902929b9,0x9c1db98cff5d6a4b3c6a7a4c26a2203c,0xfa4c37c4c3ccf0a6c4c292229886c4cf,0x112b7dcf1bb0d90d0b4c08c4c02c4c0a,0x9229b0d098ac4cc1d2929303c296a029,0xdbc1d88ec4c26a2c1ddc4c2029cc4c2f,0xdf9f9e64c403c16adc4c6acc4c6a2dcf,0xf5d88cbdcf2bbdcf5d4cb0d8881d4cc1,0xf64c5b4cb0d503c67fb0dddd1b0d2a4c,0xcf5d888ad4c6b4cb0db9f9f5da74cf5d,0xa1e4c00e4c090a17229ad4cfd4c09ed4,0xe4c0a7b4c49f90a0a603cbd4c0a1d4c0,0x4c3ac4c093e4c090a0acd4cfd4c090a2,0x4c0a8b4c49f91a9cf703c59add4c0a2d,0xd935ded4c90d3d4c0bc4ce6d0e6d0a4e,0xca1d2296990d0b2e4c9b4c7af990d90d,0xc803cb97b99b9496e4c4949274c595e4,0xc49c97e4ca97e4c4949fd4cab4cb9774,0xb0929a03c3b396b39ae4c66f88e4c8e4,0xd09ce4cd1d2929bb4c092959be4ca1da,0xde4cc3]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decSt W_tab 296 [0x214a5312d20,0x4277db7efcd,0x216704d6fc3,0x267df11f0d7a5,0x267df11db74de,0x4cdbd041f0e45,0x26a0580fb0e3b,0x267f473908e64,0x267f473908e58,0x267f48c4ad6ce,0x267f473908e46,0x43cf06c8e45,0x22be3020e3b,0x267ef16d753a5,0x267f0444f5d65,0x2c6ed9ee2ad2b,0x267df180a5d2b,0x2a9fee30fad2b,0x267ef15580fc0,0x267ef16e3c9be,0x267df00dc39d5,0x267ef972dfd65,0x214b389ac65,0x266db594ea5,0x267df180aaee5,0x2a9fee30ffee5,0x267ef174248ce,0x267df013ab8e5,0x2c6ed9ef6b965,0x267ef15dfff65,0x2c6edaccadf70,0x2c6edaccae090,0x2c6edaccc36ce,0x2c6ed9ee2aded,0x2c6ed9f6c5f65,0x214a5badf65,0x266db58fb70,0x266db58fc90,0x2c6ed9ee2acce,0x266db5a52ce,0x214a5312d64,0x267ef752c0165,0x2a9fee323b965,0x24dd59b7f65,0x267ef156a5970,0x267ef156a5a90,0x267ef15564cf5,0x267ef2e11ecce,0x267df180a5ce5,0x2a9fef0f7df70,0x2a9fef0f7e090,0x2a9fef0f936ce,0x2a9fee30fadee,0x2a9fee3108505,0x24dd5861b70,0x2a9fee30facd0,0x24dd5861c90,0x2a9fee30facce,0x24dd58772ce,0x214a5312d40,0x214b3196d48,0x267ef15565986,0x214b31ac386,0x267ef1556599d,0x214a531399d,0x267ef15564cec,0x267ef15564d17,0x214a5312d17,0x43792324cd2,0x267ef16e36086,0x267df00dbd09d,0x267ef1557a6a4,0x267ef1557a6cf,0x214a53286cf,0x4379233a68a,0x3a5aee092,0x267ef1557a686,0x214b31c1086,0x267ef1557a69d,0x214a532869d,0x267ef156bafa5,0x267df00dbce72,0x267ef15564d0a,0x214a5312d0a,0x2bc985bce2cce,0x25deb8dab65,0x27c898704ce46,0x22684c7ccde,0x4e0410a28ce45,0x43792324cdd,0x267df00dbce4d,0x267ef16e35e64,0x267ef16e35e58,0x267ef2f9da6ce,0x267ef16e35e72,0x214a6be3e72,0x2bc9869b7b6ce,0x25deb8f02ce,0x2268654de46,0x43793bf5e45,0x267ef16e35e4d,0x214a6be3e4d,0x267ef15e155a5,0x267ef9bd12b65,0x267dfa19e06e5,0x214a5bc35a5,0x214a5312d07,0x2687a7eed2ce5,0x2152bac0b65,0x1ccaa994a,0x214a5413b46,0x1ccbbf146,0x1ce47ab4b,0x397d6bb4e,0x267df19962386,0x214a5468fb0,0x267df00ea8306,0x214a5313996,0x267df00ea8305,0x214a5313995,0x216705c02fb,0x4277dc682fe,0x214bf789386,0x214a6ccf306,0x214a6ccf305,0x1cfd362fb,0x3996272fe,0x562f188c6,0x267df00dbf0e6,0x214a6be60e6,0x216704d70eb,0x4277db7f0ee,0x267df00dbfd9e,0x214a6be6d9e,0x4277db7fda6,0x2680f41656cd2,0x214ceec7365,0x267df00dbd2d6,0x214a6be42d6,0x216704d52db,0x214a5312ce4,0x267df19977086,0x214a54690d0,0x267df00dbd096,0x267df00dbd095,0x269f1d9651afb,0x4cda95c891afe,0x214bf79e086,0x267e0cbfa9b06,0x267e0cbfa9b05,0x2183b6c1afb,0x42948d69afe,0x63a564120c6,0x214a53288f4,0x267df026bada6,0x214a84e1da6,0x21671dd2dab,0x4277f47adae,0x214a53288ff,0x267df026bba5e,0x214a84e2a5e,0x4277f47ba66,0x2680f4166c68a,0x214ceec7490,0x267df026b8f96,0x214a84dff96,0x21671dd0f9b,0x214a5328938,0x1ccaad692,0x214a5328909,0x214ceec7492,0x214a532891f,0x214a53288d6,0x1ccad3ed6,0x1ce38f8db,0x267df026b8b0c,0x267df026b8b24,0x267df026b8b06,0x214a5328696,0x267df026b8b05,0x214a5328695,0x21671dd0afb,0x4277f478afe,0x214a84dfb0c,0x214a84dfb24,0x214a84dfb06,0x214a84dfb05,0x214a5328686,0x1d1546afb,0x39ae37afe,0x5647290c6,0x267dfb5b678ce,0x267df199616fc,0x267df00dbe0e4,0x267df00dbdfbc,0x269f1d962a3ab,0x4cda95c86a3ae,0x214b4a670ce,0x267df19976e58,0x214a54690f0,0x267df00dbe0d8,0x267df00dbdfb0,0x269f1d96295cb,0x4cda95c8695ce,0x267df199616de,0x267df199616dd,0x267df19963606,0x214a5314c06,0x267df41c6face,0x267df4e24cace,0x26a0e70c65e3b,0x4cdc5f3ea5e3e,0x267df199616e8,0x214a5468fc0,0x267df19ce3c25,0x214a5695225,0x214a5740425,0x216890796d3,0x427967216d6,0x267df66e06ace,0x267df00dbdf9e,0x4cda95c8680fe,0x267df00dbe17e,0x267df00dbe13a,0x267df66e06ade,0x214a5896825,0x267df00dbe0f2,0x4277db7e0be,0x267df4fb084ce,0x269f1d9627fd3,0x267df00dbe057,0x267df00dbe013,0x267df4fb084dd,0x214a5755a65,0x267df00dbdfca,0x216704d5f93,0x63a563e7446,0x2155b98e8ce,0x267fd635bde64,0x267e0cbf80124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelNA s14_T 7 s14_d_7_3 := levelStepA_fast (nl := 1311) (nx := s14_x_6) (decHints s14_P 2849 [0x60d364c60d60dc3d5960d593b2923b39,0x4c1e49ee4c60dc3d60d0e4ccb4c7a60d,0xc3dc3d59fe4c491e4cdb4c4949b03cde,0xeb4c7a491edaa0dfe4ca9dace4c011d6,0xca9495b896cfa95e4c822969dada2e4c,0x79d1f4c4931b4c0f4c34962d8c9da7e4,0x4c4949974cd03c495b8949492f4c874c,0x2da93f4ca9daf4d19f4d3f4c493e4cfb,0x769dada4e4c0c4c7a49dada3b4c01d83,0x5f4c44a44f4c439b959a944f4c69b904,0x1d34d02cf6f4ce03cdb39cbe9c98b50d,0x34d02cf6b3c0002f03c01b17b959a9f,0xca9a909f4c02b02a90034d087f4c02b0,0x4c113cbf4ca95d3c2cf2b6f4cf1d2013,0xa9b93b02a413c2a313c8f4c213c2299f,0x29290499f4c713c0613ccf4cbb450da9,0x8df4c09b97a592a4e0c292921d0c3b39,0x4dd3cdf4c50d50d399950d4e0c1d0c88,0xc1702929006e0c205c5e0c105c2b0161,0xc005c29405c09290305c2b0202029ef4,0x5c04919194987e0c89797e0c8505ced3,0x59b9805c0e1b3b398e0c705c7e0c0b10,0xf4c813c2ba9705c29205c02ba9a9b959,0x988a05ca9905ca92a7a913cb90f1ddba,0x5cc13ca0d60d60db05cb13c1ba05c0ea,0x23ce05c46a05ce13ca99e0cd13ca9c0,0xa97d3c2cfa94919123c88f05cf90b05c,0x9466416fbe0c16fdd3c19d3c3999ae0c,0xc292ad3c229515c16f415cbe0c8215ca,0x15ca90900f9ce0cde0c178ce0c229615,0xf05c60d37f915c60dce0c815cde0c3b2,0x5ca949191949ee0ced3c3897937fee0c,0x59b99e0ca92923b39ee0ca15c37f2b31,0x1b150da9a90b2b415c1ea9cd3ca9b959,0x40eb0d33d215c7cf50d50d71b15cb0d,0x5cc900d315ca6f888e15cb0d33d8c15c,0xd8bc15c1941ec9105c5c9c99b8988822,0xaf2d1eba6f2d4ba88725c1399964c900,0x15c723cb959a9bb4baba7bd15ca940eb,0x2900290a25c2901b99996b3929823c45,0xb03b059592c25cb9f950d090b25c050d,0x50db908cf00cf4c202fd3c0923c01b12,0x29229b0a305c3bbfd25c3b25c08d25c0,0xcc23c035cf90f25c2950d90db23ce25c,0x2902900135c29112b7d23c61d050d615,0x1d0035c02b00202335c50d090235c2b0,0x35c08435c2b0f90e64ce23c01b800026,0x4c50dcad61d061d261d61d88735c50d6,0xe05cf64cd05c0f23c61d8fd61d150d5f,0x35c61d0888a35cb15c50db9f961d061d,0x5c888245c2b1a715c9cf033ca35c888e,0x5b01a1a133c1a38d59ab35c0a435c323,0x745c17229233cc35c0092b1a645cc15c,0xd333c31d93fd35c90d535c031d0990d8,0x45c533c690d90d645cd15ca900e90d31,0x5c2923b39f05c633c37f915c8a45c299,0xc60da0d60de35ce15c9e0c60da0da9f0,0x3ca9a3f1949fe0c24d79d879733c8c45,0xb90ea92a1ea9292a920e3c3b6ba93983,0x9190ea979df35cf15cb95959cb59b9a9,0xdb960db9b960d5919660d874c0bc45c4,0xdf45c19045c025c5960d015c6cf60d60,0xdb949055ca0d974c933c8d45c194960,0x9a0d115c774ca33ca0d87f59a0d5959a,0xf45c8255c43da9a0d155c49145c125cb,0xc49555c3b3d79b3d455c79dafab33c0b,0x9f33c88955c605c855ce33c8655c3d33,0xa0d245c225c60d355c60da0dc55c3897,0x79d9b655c19498f55c043c80bb55c60d,0x65c38979365c79143c79d97ffe0c265c,0x9191979d1949fe0c49fe0cfe0c605c34,0x494960db3dfe0c255c79d345c325ca94,0x45c425c191960d60d6bd55c165c4960d,0xe55c265c19a0d1919a0d765c60d665c4,0x9a0d865c545c525c4949243ca0d9fd5b,0x19db49da965c38979674ca15c343c194,0xa645c625cab191eda443cfaafd0b665c,0x65ca97a2a2aa9643c072d229543c6dad,0xc0929291f0c3b396b39670c0f0c743ca,0x2b091f0c965c029725c02972d2929b65,0xa9a7fb9cb5959a9b9c65ceba9299bba9,0xc943c0ea99b745c825c4ea93e3c843c,0xae65c2ad65c3f0c2929e0c3b39870c2f,0xf888f65c119e0c9e0c60d9b845c925c7,0xb0db15cb0db0d6b4cb0d30fc74c5e130,0x675c7115b0db0d575c30f8375c214b0d,0x4d8b4ccdfe74c555375c55b0d775c33d,0x75c2e514db75ccdfa75c1e58875c3891,0xd75c14dc75ccdf358981514dc15c3e54,0xb1d958d9b4c2ed9575c2ed92e33d1ed9,0xc8e3a1eb0d2e3ae75c58d2b875c0d967,0x5e75cc70c2b975cf9db43a13ac70cf74,0x85c6f75c1554e3c55399959955e3c89,0xd385c13999584c00d00d8185c815bb4,0x675c196025c00d084c344c00d4e15c60,0x5c4c9585c13999fb4cc9c9485c00d00d,0xc9685cc9775c494125cc9ab4cc9c96e1,0xf6e3c63dd0dd0dba3b185cd9611d1e86,0x85c3a6941ec94db875c1989f3d0c4c4c,0x975c5b8978f684c7e3c0dd0ec9f2d0b2,0x5c5535c9985c00d885c559b8958955cb,0xd425c544c0e00dc9225cc85c59b898a8,0xd225ce85c59b89d85c00da75c1900d00,0xd6e00dc9f85cb75c49c9c9525c1ec900,0xdf3d5cf63d1ed0df3d3ba85c63dd0dd0,0xdd8ec9095cf3dc75c63d198600d8900,0xdd49c948b89c978f0dd2ec978f0bb85c,0xe3c7d0c1eba2ef2d8eba095c78fd75c0,0x386f89227b7be75c7d0c10dba4ba6bad,0x323653c49ccf19784c386f898954b232,0xf0a92c4c03cf11d11dd9600598195c35,0x90e844ab690909b90b195c0d940d203c,0x5dd784c20298295c09cb0920909753ca,0x31a31a49b25c191a897935dd504c0f3c,0x931d670c0e84690909b9495c1a35192,0xc4c68d292292968d31d495c09cb0920e,0x4c03d68db968d22968da53c3b3968d23,0x68dc25c82268d59595c5c4c03d4c4c98,0xcf9b092925f0c2903d795c48d695c03d,0x790a995c3895c604c7c4c31f3c3695cc,0xc0a33305d35b53c5319b25cfb0a89895,0x90d11d11dd962e0590aa95c350b2d25,0x10d28c4c90d0002f3c0d98b0795c2c4c,0x952d33b29592920e1b3b3990da95c0d9,0xb72930e293b95c3ab0952d3295209332,0x2ab09d95c32529ab090c95c229dbf172,0x3f3c01d01d195cd95c0052d292229292,0x95c96f33ab4f3c91d91d295c098a8a09,0xa5c3539b0a1a5c1a0a5cd53c58e95c59,0x704c1ebb195a5c33604c4a5c33504c82,0x3d0380b63d3bdaa95c832d2a5c01d01d,0x5cc921d3a5c91d91d804c0e0a496a5c6,0xa96a5c0dd093b8f91de53c14d91dfa49,0x7d58d77d77d395cbafcd1e31da90e90d,0x29290291e1f90e296a5c7d0c0906f3c7,0x88a5c12929035ccc4c1163c7a5c29109,0x8a5c0aac4c1aacf1e52aa5c233529209,0xa5c0090dbc4c1e8b0008ba5c5332263c,0x8a0931d093acb2e090bba5c8b0d95c29,0xc8002902918000298ca5ccb09092363c,0xdacf290ab090fa5c12900dc4c8000ea5,0xa21afa5c330a235c551b5c5dd0b5c35d,0x9231d8a098a670c09cb1e092b5c1a531,0x5c2968d2ec4c20e2968d31d2b5ccb090,0xdfc4cc84c663c1703dea5c2f903d297a,0x4b5c68d03d335c092268d03b5c0d4c03,0x4c38a5c4b5cac4c5092297b5c2903d88,0x63c333fa5c351a235c1e50a3888b5c2d,0x6b5cbc4c1e8b3e00abb5c530a2435c57,0x5c790dbb5c8b0eb23d4c8b0009a5c0d9,0xb098eb5c1697635c4d4c17db5c1807cb,0x4cb0dd2dd84c1e11c5c111d2d290c5ca,0x94c5cd2d82c5c114ab09735cb0d095d,0x835cdcf09a63c5c5c2929029112b7b0d,0xc171b5c5c291bdb5c0986c5c075c2929,0x22ac5c09c5c8d4c03d7d4cf84c03db63,0xc5c29112b703d88bc5c175c03d935c09,0x5c275c292961d9d4c0961d0298c5c29e,0x2c5cf9090a0a01d5c170d5cab0961dfc,0xadd4c0acd4c05d194c5c63c5dad3b2b,0xa05d6d5c5883d5c0a2d5c375c49a35c,0x5c0a550a5d63cbfd05dab3c5c5eb5c0e,0x61d00a0a7d5c05d475c5fb0a20a0ab3,0x9d4b1b4c5cd9fb5c61d61d061d061d8b,0x75cd910deb2090ded4c90dd9d990dd91,0x9694c1a1a9a55aa5c3390d90d3b2d5c5,0xc5b0045c1abcf1a1d5c09e35c01a1722,0xe35c090a172293e4c0a0a8d5c1a1a675,0xa9d5c0a775c49f9145c0afd4cf63c0a0,0x5c01dba5c90d9d5cd935d05f3c1e1a00,0x91e809ad5c875c193e4f4e4c63d29d2d,0x73c14d97d91dca5c31d8d5cab42d8a0,0xa8b5c1a0b5c55ad5c975c493b8f794c,0xa9a1a9a358bd5c53293173c7b1b5c533,0x5c59a30b5c8dd5c51b759a9a5d5c5550,0x5c1aa75c191a1a445c1a6d5c1a1a0a24,0xa0a545c373c0e2b1a245c59a38b5cfd,0x1a550a33090a01a1729b0a0e5cb75cfb,0xc63ddd5c01dbd5c6e1a2b1a58b0a2b0e,0x31a63dc83c01d7d5cbb5c0b63de4f0e5,0x91dcd5c6e0a1e5ce4fc75c63d191a01a,0xbfcfd91d2b5c91d0ddb8ffd5c14ded5c,0x90d1e5cb8fd75c14dfb0af90a30a14de,0xd090d58da7d77dda5c77d7d0c4e31d6e,0xaf3c8b2b775bad5ce75c3b10d90df990,0x9c932dd0dcb895b5b3989195b3939893,0x3524962d19b1d33b1d8979323a1f23bc,0x23973c73e5c73329332e5ca1f62db1d3,0xc490b28e5c60d1919286e5c325384e5c,0xe5c91d7e5c62dae5c01d6e5cdab1d9e5,0x6be5c2b772e5c79395cf3c3e5cce5c3b,0x9aff94ca24c4b7f3cbf3c50e7969ce5c,0x3c7940d3194e5c8de5cb95c79d4f0f4c,0x1f4c493ff3c490909495e5c0a4c193ef,0xa73c2966f204c5b7e5ca9d104c5b6e5c,0xf5c4a3c7290f5c699b6fe5c7ab092929,0x3c295940d3b392f5c3929fe5ca73c091,0x95cf75ca45c894cb9945c592b24c298f,0x90929fb09b9b73c3b393f5c40d40d0c,0xf5cd1d0909085cb45c5e4c59945c82ab,0xdc24c9f3c01d11d61f5c640d5940d094,0x9fb095f5c40d0d95c185ceba94f5c001,0x9285cab093f5ca1d0e09c73c469ab690,0x1960d193304c8b29198e5c5f5cd1d090,0xb1d06d60d26f6f5c1a4cfafae45c1949,0x940d2940d3b396b392987f5c7f5c60d,0xd37f0940d40d029385cfb095940d592,0x30d19fa994cfaa9fa098a4690e60db96,0x4c493404c0929499e5cfa60d8d5c485c,0x73c3b399f5c9f5c62dc9c93f4cdada2f,0x929585c055c6e4cfb0959af5c820929e,0xf5c011d60ea0d59a0dee0c09bf5cd1d2,0x9daa0d9d5c685c10d49da7e4cdaa9dab,0x5a3cf3dead5f5c0bbafcd1efaa91edaa,0x7f0c9b892e793895ad5c785c4919904c,0x89198979798cf5c557939499a199a5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := decSt W_tab 296 [0x267e0cbf7fffc,0x2183b69a3ab,0x42948d423ae,0x214bf79de58,0x267e0cbf80118,0x267e0cbf7fff0,0x2183b6995cb,0x42948d415ce,0x267fd635bde46,0x267fd635bde45,0x267fd635bfc46,0x214bf78a606,0x1ccac0206,0x267fda4470ace,0x214e7a96ace,0x267fdb0a4dace,0x214f4073ace,0x267fd635c00e6,0x234d2cd5e3b,0x445e037de3e,0x267e0cbf801be,0x267e0cbf8017a,0x26856c14cfe46,0x2150cc2dace,0x267e0cbf80132,0x267e0cbf7ffde,0x42948d400fe,0x267e0cbf80097,0x267e0cbf80053,0x2683bf1eb0e45,0x214f592f4ce,0x267e0cbf8000a,0x2183b697fd3,0x72dfef446]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelNA s14_T 7 s14_d_7_4 := levelStepA_fast (nl := 1311) (nx := s14_x_6) (decHints s14_P 341 [0xdd0dda32dcf5c32dc1fc1f19895b8979,0x1b49ef5cdd5cd0d6cb89e44c32d32dd0,0x5cc9698b8921d3bc9c95b21ddf5c3b0e,0x8306c35338106c583c8ff5c533ef5ced,0x832d0e91f19606c49493506c60d19193,0x6c0b63d001d30e01d306cdada01d01d,0x91d406c4b4bc921d48d806c91d48d497,0xa06c30b706c91d0dd8a2b391d683c91d,0x6c29d4fc06c9afb06c034c783c5ff5c5,0x9af906c4a3c006c5797988e06ce95cd0,0x799af755cd4f134c59af54e79d4fa06c,0x6c783c216cd4f116c9aff95c5797939,0x40d1940d8979316c7940d319106c40db,0x416c0a5c885c40d955c49855c234c40d,0x83c8979d1d349206cd1d3c06c516c40d,0xa5c985c09a55c19855c0ed1d49d1d498,0x1d306c40d1940de06ca1f53d1d8616c1,0xca85c40d3da716c334cd0d0bf06c32d0,0x16c21d91d406cd1d49d1d816c195c2a5,0x6c295c3a5cb85c093fa516c983cc90b0,0x8f0c319506c8a16ca16c60d06d60d881,0x949d16c1940d534c40d40d8979c16c79,0x19491960d60df16c40de16c4a5cc85c2,0xdfa190efaf16c4bc921d0e60d49565c,0x9d1d349606c026c026cc9fafd5cd85c6,0xce85c29765c49d1d19126cd1db83c897,0x326c01d832d0ea0d19a0dd1d8226c5a5,0xdef5c4efa7eda0e5cf85ca0dda490eda,0x95cf3dbbda49da19daf3d96dfb706cf3,0x1e5c6a5c0]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ (s14_d_7_3 ++ s14_d_7_4)))
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := (LevelNA_append (LevelNA_append s14_l_7_0 s14_l_7_1) (LevelNA_append s14_l_7_2 (LevelNA_append s14_l_7_3 s14_l_7_4)))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 994 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := decSt W_tab 296 [0x21509aa0f65,0x214b4a51aa1,0x267df089518e1,0x267df11db74e1,0x267ef15564ce1,0x267df00dbe42e,0x214a6be542e,0x216704d6433,0x4277db7e436,0x214a59c1fa5,0x267f0dee55ce7,0x214a5428e27,0x267df089518e7,0x267df11db74e7,0x267ef15564ce7,0x214a532a120,0x267df00dbeb1e,0x214a6be5b1e,0x216704d6b23,0x4277db7eb26,0x214a572ade5,0x214bc5fbb65,0x267f0dee55ccf,0x214a5428e0f,0x216780698cf,0x267df11db74cf,0x22684c7cccf,0x214a5328560,0x267df00dbcf5e,0x214a6be3f5e,0x4277db7cf66,0x214a572ade7,0x214bc5fbb67,0x214a531419f,0x214b4a51967,0x214a5313aaf,0x1ccaa9a6f,0x1ce3e4ae7,0x214a53fe067,0x1dc1fcf67,0x1ccaa8b7a,0x214a5312f20,0x1ccaa8ee0,0x214a5312f1e,0x1ccabe51e,0x397c6af26,0x267f0dee55cfb,0x267df089518fb,0x214a532b840,0x267df00dc023e,0x214a6be723e,0x216704d8243,0x214b4a52f5d,0x267df08952d9d,0x267df11db899d,0x267ef1556619d,0x267df00f3dd8e,0x214a6d64d8e,0x21670655d93,0x4277dcfdd96,0x267f0dee55d35,0x214b4a541dd,0x214b4a5286d,0x267f0deec0ae5,0x267f0def41065,0x267f103fd7565,0x214ca494565,0x267f114fe7365,0x214db4a4365,0x267ef24ca3965,0x214b4a51970,0x214b4a51a90,0x267f0dee55cce,0x214b4a670ce,0x267f0dee55ce4,0x214a5312ce4,0x2284e56dcd3,0x4395bc15cd6,0x214fed7f965,0x267df11db9c1d,0x267df0109418e,0x214a6ebb18e,0x4277de54196,0x214ec4b4165,0x267df089526ad,0x267df00ebd80e,0x214a6ce480e,0x216705d5813,0x214ec4b506d,0x214a537e9ed,0x1ccaa9a78,0x1ccaa8cc8,0x214a5428e0e,0x1ccbd440e,0x1ce48fe13,0x267df0895192c,0x267df08955615,0x268149e194ae5,0x214d38fa165,0x267df08a92565,0x214a5453965,0x267df11e222e5,0x214a537daf0,0x267df089518d0,0x214a537dc10,0x267df089518e0,0x214a5312ce0,0x267df089518ce]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelNA s14_T 8 s14_d_8_0 := levelStepA_fast (nl := 994) (nx := s14_x_7) (decHints s14_P 4217 [0x81ad6964d6654d4e2991e22e393b5e39,0x926d688855d2239db645db969878d596,0x5d23de3d085d1e10ad11992e17e274d6,0x8d23da8d088836d1122084d23d8d4d09,0xd3b39062a2a6659654d683ad6db639b,0x1e6456d085d846d0270d20d6670d997,0x9447a6964d6984dd69eb6939d8d683dd,0x656d44e3d847d6a246948b43b3b44b9b,0x45967dd5b6db63945d648857d6a46944,0xab56d440284d469648b43b3b444b9b94,0x93979d1f79c6f3939794684ad0464446,0x979791979855d1e7946ad65ad32233b3,0x9b1f76d3a0c37d3836d33899b3e89494,0xf3a0cf1f333899b89d6f0e7987ad3897,0x2e31e899b1e8949491e79190e79b1f02,0xdb1f12f3a0c33898979bb99893a0c4ad,0x1d6611d6606610d10d1e626dbe65969d,0xdb6f3b7ad001e6996b6f86d000a8d001,0x4e430d0e6974d0e697e422f6944b94bd,0x8a4469698b44a0cd8d8a8ab8d8a8a469,0x721997e14e393b3e39bdd4a0c3be1f8a,0x1c771139db642f69e6f632f7b7775977,0x1e173b39111097071221cdd698ad6814,0xe1b94440777112188896d117462f652f,0x4a6d7a0c8e8d1e1771e47a0cbad4e173,0x70d3b392a659596699593bdb63932f64,0x2f688edd1e643bbadddd120d6670d699,0x43b39b9b9447a69996b3b3b439e6f698,0x42f6488819d46944609d44dad169448b,0x9643b3b44b9b944595966ead5b6db639,0x4e12111468892f464446ab09d4439d16,0xc19daa0cedd11171e1f977707771a2f,0xd9a0c59daa0c82ed1177991aa0c92f9a,0x141c794c2f683ed13b3939bb9999890b,0x906f97dbaf5b3b96d59b0e8949791979,0xdbaf8c7d599899b0b99898985b2ed898,0x899b0e89490e79190e79f6f0e7906f69,0xffad51e0b9989baf49d06ff8d5baf50e,0x11d1e610d6668adbe65961bd06fd5dba,0x59dd91e6996aafa7daafa6dd972fd966,0xe430d0e69cdd0e698e4b94d7daaf3b3b,0xb4469698b4da0c82fda0c3aaaddb4693,0xe393b395939592e39d7dda0c3b3b0bdd,0xc692bd69f0c7b7772b1991e7d7776e14,0x595e3907f699f0c68f7d771139db69f0,0x908d767e7de2f2786ed73e393b395939,0x96999958f2dd698f2f64bd2dd3bd2dd6,0x2dd688888ed739db613f2ddb96985bd5,0xd11097e7d2b73973986ed7712212df69,0x59aedea823f2e17119913b397391710a,0x44408d77711218bdea889d1177bd4bed,0x828d1e1772e4099dc4d3e143e172e1b9,0x83bd20d20d69970d9970d620d644c4d0,0xd20d670d9970d20d670d70d20d620d6,0xf4a99d5a23f5aeed5a70d70d20d670d7,0x43f4a8888abd5a70d620d64a9bd4a833,0x9b9b9448f2f6969853f69eb69392bd69,0xfed7ab9d443df12e4698b43beb693b46,0x8b4413f69869647a88cbd4694449bd59,0xd50d2e48b46944469444694b9444996b,0x9d50d44696444fbfedebd1e43fd50d7b,0x171f97778ed77715fd6e12111448888d,0xd11779980d9db2daacbd0abdb2d1173e,0x3939794df7967f3939797fdaab2d081c,0xd1e79f7d7948fd5959191977f199995b,0xb2b89d5899b2e89799b89892b497989e,0xe7938d191cd897963fe9dbd192fd197,0x9d2f0e79e987f0e19a3f589899b8993f,0xd19e9ded5191989899b3e899b89490e7,0xb9497f9b19196fd5898979bb998919fb,0xbddb2e4694446942df0e6907f0e69be4,0xd2b3b7fddb4469698b430d43f0e30d8,0xc4777597879fd2e717717714e3930d3,0x8bfd777139db6ab1c9f0c69a7f6afd9f,0xf7679fd0c1c178cfd76e396df699f0c6,0x998df2dd698d7f6c7f2dd2c1c2dd697d,0x68888f7f739db6dfd2dd46989df59699,0xffd1141112b1112e71171391b3f692dd,0x1f00810f1e177000f071f08f03cd02e1,0xfd1171d79fd7d1c3978cfd770ad120f7,0x4feaf3f871de3f0d3f871d18f80ea1f,0xea0888814f1bdf7048fea471d828f3b0,0x1112b111edf11141e71117139168f71d,0x44f1e177422d0422d088f0418011118f,0x422d098fc4d01fdf1477df77122d4008,0xafd20d22d4c4d08864f1de1c7422d22d,0x6b3cd82f1c4a20d82c1c20d991f1c20d,0x8888887f1c20d4a6f1c4a84f1c4a2bdb,0xc22d4698d7f698ff1ceb69a7f69f8f4a,0x9f7a22d422d22d7a7a6b08f894f1102,0xc69422d22d422d47a6f1c7a597a50f7a,0x2d69dfd69ab1c6922d47a7a888888502,0x2c22d422d22d8c02cab00f22d469992,0x922d4888888012c6922d422df02c50fe,0x2c67f1c44d69de1c767bdf739393b3e3,0x16cd6944d68805f73bdb6012c44d6950,0x14f1112e72e1c12c12b8011149f11139,0x859f770112c0aab4f084f0bb1180111,0x8fb2daa7f7f71879f801022c1780fcb0,0x9daab2d08ab05f7998039fb2daa19f0c,0x794e98c9f59591e198b9f188a9f3979f,0x94b44f19198bb810fe9798adf7979bfd,0x919e9d19e9e9829f1919e8f19cf1c19e,0x9b0f0e1988d9f79a0f9b19194b3b70f7,0x9919195cd19e94b54f1919e9795df79e,0x2d422d22d4694c0f9b19194b3b912cbb,0xdf8f0e30deb5bb3f696df6922d22d42,0x9e1d7122130d30d3b6b4b3b6cd698b43,0x117b980d655f3e173b3918074bb43973,0xb39596e0d64e0d4db639e0d680d88e9f,0xd1e6b92a2af9f170d620d6670d9970d3,0x171e80777b0d7771f94e121112a688ac,0x9ccdec0c8e0f11779911ef9ec0cacd1e,0xbb94968f0f13b39397944fb393979f9f,0xbcd49e9f589899b1e89198c9c91e8c93,0x5899b89c90e2b493be0f892b4949fc0c,0xe899b0e89190e8c90e2b4949fc0c885f,0x5ffc0c75f5898979bb99892e49fc0c51,0xfd911d6611d1e6ba666babe65964949a,0x122210d10d1b1bccdd91e69962e10d65,0x1dd8c5f02af1ddb5f0dcd3e2111ffd2e,0xa1770d621f1dd11f0888d5f22180942c,0xdcd08ecd022a0593b00593b02023cd05,0x8f174696af085af005a2d0c00a1d31f0,0x2c6a2b9b9a1da1d7a6ab9b9a1d2a1d20,0x2c6adbc1d0ea1d031fa1da1db5f6a865,0x93b00b52ca9020200f01b1746a1d8885,0xf002b00a1d08b31f0002942c0b9b9005,0xa1d262c0162c322381f3caf17a1d0861,0x6f41fa9df5f38d5f349319310f558979,0x66fdafa9d662c2e3562c3558362c3356,0xd61f2e349333193335554cd533898793,0x66e03b1e0eaf66f862ca9d1e35523a9,0x204d0c51f00011f0010d0001e8b0011d,0x6ea1db90ea1dfaf4d0c3b362c1e0d9d9,0xf8a8a30d0e4b3a20f0e3a8a8a48a698a,0xc3b462c1e4b3a3a2a1d4c0c6af8a8a21,0x62c6b62c2e173e109707211221faf4c0,0x2c0ea3e2111ea2e1222888d62c11769c,0x888472c22180ea76f8272c3b0ea76f17,0xd0972c3e211118f4e1222872c76fea0,0x8c72c2218080dfb0980d09008a72c098,0x3fea23f70d61785d80d09f72c0e72c09,0x2c59ea0ea096b972ceadcd0292082c2d,0x2c2e3f48b17e3d882cea8888382c2a28,0x82c0980d01bf80d80d172cb5f6a29298,0x2c1795d80d88888b82cb9b980d80d7aa,0xeaa72c29ea292ea22af0f3fea6bd5ab6,0xa8888392c09f1d292cea0ab09192cea2,0x4feaaedea995a39992c5a52f5a0892ce,0x9eaf1db72c0ea00eaea3b0ea05a55f00,0xaea0eab9f1d8a92cf1da82cea0ea2ea5,0x62c17d4d2a2cf1dea08888d92c0c92c5,0xc09280dab09272c292092c5f0928f09c,0xc09094a2c093a2c80d09ab09292c0192,0xfbed7b09396a2ce1d62f0907d6a095a2,0xa80d09b980dfb09093af6a0980de1d38,0x92d282c209b980d80d0980d0909372c6,0x8a2ce1d0980d5909b92c7a2c80d0980d,0x74684d80d09da2c92dca2c09889a2c09,0xbf80d80dea292ea2c2942c048fea7bd1,0x3b2ca929b92c2b2c192c80dea88fa2c1,0xe180dea88884b2c090b9b980d80d59ea,0xf6d7b392ce1db82cf6d382cbe1391993,0xf6d8889b2c1121e1d4b2c4e1d3b3a2c6,0xc220c2c256f1e256f2212eb2ce1ddb2c,0x7b492c09c82c0482c11114f4e121c2,0xc2c04c2c2986bf112203bff9299a2c09,0xac2c09c2c2238c2c297c2c2176c2c095,0xb1d8b6b472c8d5f324f8979596d36d09,0x2358887b7b9b2c49aa2c19e92c62d2bf,0x9d62c598d362d2d2cb1d1d2c2338fc2c,0x2c62d0bf3b1d572c35e9f540f89d8957,0x523d2cb1d36f4962d5b4a2c19b1d8b59,0xc2c292917abf62d9bfb1d8fb3c2c346f,0x2cc42c2934f29e62c17d092902922298,0x539ab092b4d2c295bfab0929792c0967,0x9bd2c295952dad2c2923381f9d2c1b99,0x9d42c3309d0f5ddfced59ad29a5d3fb0,0x4bf09f82c52d782c29e72c0929772c32,0xd2c09cd2c52d8b5b4c2c29cb2c52ab09,0x72fd9a8d0ea0eaea3b0ea0ea00eaea0d,0x2c13df72c011f00d965f11dd96f62cd9,0x5b5c2c0db2cd92010d13d6b5a2c13d09,0x980d0980d090980d09ed2c13d2b0b8b,0xab69072c3aaad09b8d8a80d0980d09fb,0xcd3d882c09872c8a21f8a4b3a68f8bd4,0xc098b5b6c2c09eb2c3a20930d098b892,0x2591e2111ea1991391e122ed2cd3ddd2,0x34d80e2c3b0eaea34d34dfd2c0eaea4e,0xa174696e2c34dea08882e2c22180eab9,0xc6a2b9b972d72dfd2c6a87e2c6a26a27,0xbc1d72d72d597a72d72d7a7a172c89e2,0x93223ee2c3de2c2231772d7a8be2c6ad,0xc3349382e2c1e33b55897972dfe2c591,0x550f2c193352e0cce2c1919319198472,0x19338987932e0c2f2c19193331f2c333,0xc19191e355590e193330e1949333550e,0x3a8a8a48a698a6e72db90e72d3f2c2e0,0x972d2e30d872c8a8a6e2c0e8a0e30d3a,0x9913911122230d30d1b0f2c1e4b3a3a5,0x2c0980d80d004f2c5e28282e2111edf1,0x2c0987f2c2218080dfb0980d093b085f,0xc020288f05a175a070d680d09af2c09f,0xa2a000972c08df2c02023b04f2c08bf2,0x203c09103c223172a08ff2c005a00b92,0xe344f5553893bb94908403c09303c223,0x49ca003c4949ca38c72c1e319387f2c1,0x49ca8803c333703c3335549603c33549,0x9ca333193334949554f5533389879349,0x1d068e03b1e04949a03cca1e355b93e4,0xd00f72c000af2c00010d10d0e8b0001,0xf4e122210d10d2b603c1e0d9d9b900e1,0xd09008c03c0980d80d00b03c3e2111fd,0x9113c0013c098e03c2218080dfb0980,0x98fc4d99dc4d5abad15a7213c5a080d,0xa2a0c4d0b90e2a00b03c08313c202a2a,0xcae12a2ac4d08888613c0513c5a0c4d2,0x95e244d13cc5d8b13c11b911e4c5d513,0x3c08e13c118200ef90613c11164f111f,0x3b90e490ca888223c23157123cf9f902,0x913cca38e03c334949574f28d558e8d5,0x23c4949623ccae13c3b13c53e49caca8,0x9ca3494950f1cded534949ca8823c357,0xc4dc4d04949bbfcaf13c3c13c5b90e4,0xd10d113c010d10dd9a6d8b0c4d0c4d00,0x6b23c610d10d2b4b023c0d13cd9b9010,0xc1e869d23c213cc23c720d660e70d62a,0x8233c02a02f1c05a1770d6133c688e23,0x46d733c08533c005a00001c433c0082c,0xf2ceaecd8233c0a8feaeed70d65ac23c,0x8888a33c2a933c59ea0eaea5909833cd,0xeaea996b39043c5addd2925d0f33cea,0xea22959ea29ef2c00ea0294af009f9f,0x343c5a0ea3b29243c093b0eaea09143c,0xdd23c70d6843c09ea0743c2988443c0,0xc2a7a7a2e2a2b433c943c04f1c7a33fe,0xd09d99e0d39f43ce0d56d2a7a8888a43,0xf31f8153c2053c2a2a7a50f7afed7ae0,0x7a888888cbfe0d2e2a7a7a2e2a7a7a1b,0x53c0143c6a6f1c7a9bd70d64692a2a7a,0xa7a7a59597a2ab9b92a2a59b9592e2aa,0x6670ddb69970d670d2a7a8888b53c2a2,0x5a644d382c5a7ba33c15a670d70d670d,0x44de0db53c644d64e0d7ba43ce0d513c,0x663c006563ce0d44d68888063c5a5966,0x20284f05a175a00963c3b00863c2028,0x8a63c5a0009453c04d000482c07bb33c,0xe23c08073c000f63c208d63c05ac63c0,0xbb43c5aacd0c8fb2dabdb2d5aedd15a7,0x3c063c5a3b00b2d04ddbf0b2d0f904d8,0xc595919773c070d6673c04db2d088827,0xb533cd8f190fdb4df23c2a8973c19873,0x98b73c1919fb163c191943dd43c713c5,0x3c19083c0b5919198e73c2d73c99b4d3,0x9bf1c191fd19b4dcadb4d3ddb943d818,0xe1943d813cff2c1919582c5afb4d0af1,0x43d1e197b6b263cb4d590e1943dd53c1,0xc59973c19583c595919483c070d6383c,0xf5f543c3cf1c19bbda4dfdd89792a683,0x9fb363c24df53c0e1949853c913c682c,0x783c191]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := decSt W_tab 296 [0x214ae7788ce,0x427857118d6,0x267df11db752a,0x267df11dbc80d,0x2681bc45d9065,0x214d9be8965,0x267df11ef8165,0x214a53fe070,0x267df11db74d0,0x214a53fe190,0x267df11db74eb,0x214a5312ceb,0x267df11db74ce,0x214b7bde4ce,0x216814cf4d3,0x267ef15564d2b,0x267ef15569ee5,0x2c6edaccadf65,0x266db58fb65,0x267ef156a5965,0x2a9fef0f7df65,0x24dd5861b65,0x214b3195f70,0x267ef15564cd0,0x214b3196090,0x267ef15564cce,0x214b31ab6ce,0x267ef15564ce5,0x214a5312ce5,0x1ccaa9948,0x214a5313986,0x1ccabef86,0x1ce37a98b,0x397c6b98e,0x214a5312cec,0x214a5312cf7,0x214a5312cd2,0x267df00dbd086,0x214a6be4086,0x216704d508b,0x4277db7d08e,0x214a53286a4,0x214a53286af,0x214a532868a,0x1ccaa8c92,0x214a5328686,0x1ccad3c86,0x1ce38f68b,0x397c8068e,0x267df00dbce64,0x267df00dbce58,0x267df199616ce,0x214a5468fa5,0x267df00dbce46,0x214a5312cde,0x267df00dbce45,0x214a5312cdd,0x216704d4e3b,0x4277db7ce3e,0x214a6be3e64,0x214a6be3e58,0x214bf7886ce,0x214a6be3e46,0x214a6be3e45,0x214a5312cce,0x1cfc4ae3b,0x39953be3e,0x562e2d406]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelNA s14_T 8 s14_d_8_1 := levelStepA_fast (nl := 994) (nx := s14_x_7) (decHints s14_P 2666 [0xc83c5919b83c0b5919198983ca4d883c,0x19e8f192fd1989a4d79033ca4d37d24d,0x24da13c003c19197bd33c3633ca4dbcd,0x1e198b5b463ca4d590e194924d9be43c,0xe0d69133ce0dd8d3e2ab93e2ad83c24d,0xf33c8a733c30df8f30d43f30de0d82f4,0xb3b8b5b563ce0d592a2e30d882c6af7b,0x4f83c7691e47a69e83c6930d30d4b2b6,0xa7a6a102c174694888193c469446a1f4,0xdbc1da1da1d0793ca1da1d982c8593c6,0x93c6a94f469e1df83c47da1d88893c6a,0x980d80db973db93c80d80d9e2c652c85,0xd6a80d88888d93cb9b980d80d7ac93c0,0x80de1da4f3df996b393a3ce1ddad296d,0x229b980d2980d0929ae2c6a297af6a09,0xd3b2980d09592984a3c0980d73da53c,0x9ba3c73daa3c29887a3c296a3ce1d098,0xb793cca3c6a09f7ab9de0da1f46980d0,0xb48b4442a7a8888da3c2a2a1e7a2a2a2,0x3c1e418dc1db82cc1d7bd93c1c1d4e43,0xd8888fbfc1db93e418db53c618dcbfda,0xabb3c6aab3c26a288b3cbb469440cf18,0xbe93c2926a2b4f17b0d6ab9cb3cf96a7,0xdb3cc1d09f90453c1ef9e6d6ac82c6a7,0xcf96a3c3c6a2c3c26a80c3cdbc1df988,0x19fcbdb0d19d1b0d7193cf95c3cf94c3,0xdb93ef9e6ddbf0e6d553cea3cf9f9b0d,0xbc3c6a469f9f9ac3ce6d8886c3cfbfb0,0x802cc9293cec3c49dc3c7acc3cb9b949,0xc496c3c3b3c4949c3d0b3c49495b893c,0xcb9494982d3c21d3c99fb390d3c49fc3,0xfc9dc929dc957d496d3c4959c3d84d3,0x3de53c1e49c3dbe2cd82c852c4949c96,0x49497d3cc3d49498b7b4b3c2bb94e49c,0xb9ec3c49ad3c7a9d3cb9b9492cf6a469,0x9853c49492bf41f8a3c329fc997d893b,0xcd3c49bd3c498c3c5b3c0e49f4df53c1,0x6db9490e3c49f4dfd3cb949498dd3cc9,0x3c3993c4949c9c4fdbd89c979393cc97,0xe4919f4d953c1b3c1e49f4dce2c7b0a,0x93e7a49491e3cf4d49499b6b6b3c2bb9,0xc10d10dbaa7d11dba6493cba86d3e7a5,0xb0cfabb97a4e10d092c51f7b2a3c0a93,0x962e43e3c62e3c610d10d4b2b6b3b9b6,0x174646887e3c46444685e3c444e3c746,0xde3c000ce3ca90ea2c8ae3c00c02c01b,0x2ca93fda94e3c72d083cf002b0072d08,0x9a9a92f3ca9a91f3c0ea9ce3ca9046d0,0xd39d2901ea9883f3cb9b9cb5909059b,0x1c029009201c996b396f3c0101c101c5,0x9201c3b2c2987f3c0101c29201c0010,0x88af3c09f3c50d3b2959090cb3b0b9a9,0xc7aebde0d5e3c46201c09df3c29101c0,0xe2a7a96fa9ff3c2a2a2bde3cef3c0e02,0x2c46f02ca94fda96e3c2a7a8888104c0,0x9cb59b91ea996fa9ff3c0ea90a986f0b,0xedae0cb5d1ea988604cb9b9cb59a9cb5,0xfa9401cbba939904ca9301c301cae0c0,0x1c401c3b2ca92a04ca9301c0bfa2c8a,0xb59a9b9a9a9401c401ca9301c301ca94,0x14ca9301ca98888b04cae0cb9cb590ec,0xf3c150d4b2c50d3e43b48b2e4401ca90,0xe444d644d3b604ccbf104c1e4644d4b3,0x714c00614c464444d68888114c50d594,0x3bf0112c01b172b0b9914cf903b02028,0x2b00f90c04c453cf9f91e04b4f3c0202,0xf14cf900208d14c0c14c050df908a14c,0xfb2dd9db2d150d77e3c50d92f0024cf9,0xef9b2d0b2d4b704c553c204cf9f9039,0xc046f9f9b2d0888eb114c50d3b0b2d00,0xe24c49d24c59c24c198a24ca98888524,0x949bf3c336f61fe9d1963f898c949db9,0x91e491e195b804ce04c953c404c853c4,0x1988888134cc9034c4919cbdb214c191,0xd1989c9798e3cc94ad49834c4919734c,0x91e4919195b5f3c33cf4949195cd19fb,0xc046494919198934c6b5b314cc9591e1,0xa90cda99e3c5959a9b9b9a9c34ca9b34,0xa9934cdb414c2ea9504c0ea90f3c512c,0x9b910da988f34ca98d34c2a999ba6b0e,0x10da9f4f30d73fdbba1edba67d5930da,0xda930d10da910d10da930d8b2ce52ca9,0x4b514cba59a910d10da9a910da910d30,0x3d063c5e1244c4e110da910da99b9b7b,0xd544c33d8344c21991b0d114cb0dfbf3,0x98b44c600d888744c15390b99895cfb0,0xd00d8363cc9b13c59b589b2c558eab4c,0x44c00d344c58989c9214cc9c985b3c00,0xb54e89c9154c00d8f44c58989e44cc9d,0x54c00d4cf5890b9989c9314cc9c13c59,0x611d611d44d644d644d644d66354cc92,0xc3b596996ba0cfbad13cd9db2cd9611d,0xd563cf2d3aeb2cdbde4454cba3b6b544,0x99911391454cf2d3b6b5cf3ab948b4f2,0x49f11122fb091cf293b0763c29256f29,0x1f290614c09ab3c0863c2e256f222111,0x3b02991391854c09754c08554c22118,0x2220c2c22118011122b90814c000763c,0x4c09008954c22113b00009bb3c002220,0x814c298c54c1cf29b9f92999911391b5,0x2e261d2221c2c2221e1c12c1e12223b0,0x4c22113b290914cf909cb3cf90963cf9,0x4c22317223164c29bc2cf909064c08e5,0x54c3338554c3897909564c08364c2926,0x63c0a31a386bf1e359f555349e54c199,0xa8864c33355338bf38664c50aeb3c1ab,0x333493f54c3193a54c38987930aa64c1,0x6f1a55231aa14c0a3331a33355569f55,0x8b2e0064c000754c0006be03b08cf0aa,0x664cd9d92090dfb3c90d0005c2c0002e,0x909f909f909f909f909fb09d64c90d3b,0x30d8ab54c098a8a854c848a6909f909f,0xd098a8a6c2c098a4b3a80f1ecb098a8a,0x3e1d64c31d3b764c3a3a20931dc63c31,0x22c1112e64c5e2f9091c3c2900e63c29,0x4c1122364c290c14c092c3c0f63c1110,0xe200e14c000e63c01e1274c099cf08f6,0x474c11221e0093c3c0011801112374c6,0x200e14c298774c1c3c293e1674c09008,0x73c1e179f1112e2374c222e64c2221,0x74c08974c1122f9290f14cf9094c3cf9,0x9189f5fd1a2f61d888d74c1c74cf909b,0xc1b9f9f9024cf9f95c3cf961d173c11f,0x84c234c2c484cf9f9384c61d8184c244,0x4c338f64c35f90a8884c01a8684c1575,0xa8ebf5e0f599f1cd5582ed36b974c347,0xaacf1a344c58931a124c0a0a88c3c1a1,0xc3574c350af84c1ae84c5d84c38b84c0,0x58932094c1a224c575f58cd6fd36ba74,0x9b2d0b2d0b2db2d000bcf0a194c1a4cf,0x2090dac3cd9ccdd959d06bb74c09cf0d,0x74c4b3a6ef9394c90d5bacf544c3b3b0,0x20b31d673c3af9d7fd3a0bd8a674c8a2,0xe89494c79394c31d5bb84c5cf3ab9f9,0x99b897969794c68594c70e894979199b,0x989c9cd3cc1f883c123cec2c5799b897,0x494933193a94c3d2c389798894c584c8,0x83c3e325f55348de94c08c94c3b94c17,0x94c3b94c5594c8f94c35348ddd3c91f9,0xc2c3b9f5c7d8983a4c79092a4c40d3bc,0xda83c496a4c195a4c333303c7b7c2cf,0x9a4c29387a4c554c264c744cd1ded3c4,0x293309f0f590f77f53ed996b39aa4c39,0xa4c0959298ba4c23329403c092938c2c,0x4c29844c509524c092cf40d483c3b29d,0xb4c38979fa4c09ea4c40d4bcaf22936,0xd1b4c0e192bd94c06d694c49624c0e19,0xb83c19583c423c1d2c662c1906d5ed60,0x3982b4c19684c944c19b24c60dfd3c19,0x60d824c7b4c59191985b4c24b4c9906d,0x9c2c162c06d1af0e1906db2f06d5adb9,0x60d9d3c1919973c1960d523c503c1919,0xd1e19784c6cfa44c06d591919c24c19,0x4cc9794c19624c0e499b4c389798b4c6,0x3c492d2cdafc9fc969d0e49a0ddb2be9,0xc884cb44c49d24c490e3c49ad3ca0dc8,0xcb949498db4c2cb4c99fb39bb4c49ab4,0x49c99cd8fdc9c2fc96ad59a0d824cfb4,0x3c49a0d683c0e49a0dfe2cac2c262c49,0x49984c564cc44c2bb94949e24c0e49ec,0x11dd0d6894cae0b591949490c4ca0d49,0xd3b4edd0d7adbbda4bab5b7a4c0f94c,0xda623c603c8bcc2c3b362cd0d01fd0dd,0xccfdaacf664cd44ccb8919dada4bbd3c,0x4b1b5b8a4c8a0a4c4c969994cae8b949,0x3b462cc9a0f38dc9c93bc6dc9e1f9bfa,0xce44c8b8949fafa4b783cfa0f2c8b7bf,0x490e79190e792c4c0e79ccffab84c764,0x9899b89899b89c95c4cc1f83c4c50e89,0x895b390e89c9034cc9723c5c1f5899b8,0x1e3193338987937c4cc96c4cc1fd84c5,0x35f533348dac4c91fdcf38c4c3554949,0xc48dbc4c91f3355233348d134c3e3555,0x4c53d1dec4c40ddc4c38c4c353c4ccc4,0x803c340d3585f545fa3f89580d4c79fc,0xaf40d234c49d1d84d4c1940d82d4cd1d,0x4cd1d7d4c40d654c6d4c864c3f44c58c,0x4c4960d434c88bd4c3ad4c8906d7988d,0xf0e1906df1f60ded4c0e192bdcf06d4c,0x6d2e19734c1960d923c903c191906d95,0x4c89c9798fd4c60d1919e84c7cf054c0,0xeb2bac4cc95c4c19a0d434c882e4c31e,0x9a0d2f2c4949c9b0f87fc902f0e49a0d,0x5e4ca0df84ca64c154c1b2e49834c1e4,0x89b90e49590e198caf23995b39894949,0x491e190e491919a94c3d2c330e89194e,0xd6c4c6e1949491919094c3898919191e,0xabbfa03cd0da5fd0d12fdacbabbc4cd0,0xe496e4cda194ca6f254cd0d59198919d,0x2cc9c0f97fc99ddfa5babcc4cc97c4c6,0xd6e4cfabcf8cf354c2bb95b8949fa3f,0xd5910ded2cfafbad7dbabdd4e30d6e1,0x6e4cccf394cd64c454cabb91]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := (s14_d_8_0 ++ s14_d_8_1)
theorem s14_l_8 : LevelNA s14_T 8 s14_d_8 := (LevelNA_append s14_l_8_0 s14_l_8_1)
def s14_x_8 := toC16 s14_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_8 : 176 = s14_d_8.length := by decide +kernel
def s14_d_9 : List (List Nat) := decSt W_tab 296 [0x214a5312ce1,0x214a5312ce7,0x214a5312ccf,0x1ccaa8b67,0x214a5312cfb,0x214a531419d,0x214b4a51965,0x214a531541d,0x214a5313aad,0x1ccaa9a6d,0x214a537dae5,0x214a53fe065,0x214b3195f65,0x1ccaa8b70,0x214a5312cd0,0x1ccaa8c90,0x214a5312cce,0x1ccabe2ce,0x1ce379cd3,0x397c6acd6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelNA s14_T 9 s14_d_9 := levelStepA_fast (nl := 176) (nx := s14_x_8) (decHints s14_P 779 [0x21e3b394e99b9bb1e39590e3954d0e39,0x2ad22993b393b478d416d61ad2e264d2,0x3e99bb0e39590e3975d0e3965d455d68,0x93b4e3d485d674d426d16188d10e3b39,0x7d0e3998d0e3936d484d68895d1993b3,0x9a5d1993b393e3b390e3b3999bb0e391,0x3b393959c8d5943ad59b8d594a8d1595,0xd22d39d8d3937d393dd459598846d199,0x86d5922d76d5957d5922d847d595984d,0xb40e3b40e39d1f22d595988887dd3959,0xeb966ad0eb9615ad11e3b393e99590e3,0x122992392b9b9f1f6887ad1993b39391,0x9dd012f2e202f228222592221114dd11,0xd164d242fa1de6f0822f1e2180bdda1d,0xaf6f202f2215ad1aba5d99139141c188,0xd89ad59ea862f80d52feacdd80d8ad2e,0xcad80deddea8888e8d2bad1eaaadb980,0x9f6f228222fdd222110e2b1122992392,0x9598dad1e211595972d82f59592220e5,0x7d222b9b9147d1e122299239229d72d5,0x111eb90a7d0eb9c4d2228ad222592229,0x2b9b91bba8d126d12b9b90ed08ead1e2,0x9dc4d88a2f21ed11eb9c4d49dc4d292f,0xb8d5970d74d9970d390bd70d1adb9b95,0x7d59598b12f8b2f23ed70d6ad5957d59,0x5ed70d59592ac7d0e59b92a84ed2a3ba,0xd485d8b439d2f416df7d2a5959888888,0x2f1eb97adb8b9dd86ed207fb9b94bb3a,0x13f7a88888808d42eb97ac7d597ac6de,0x5986d59c8d598b4398ed4e3d478db9b9,0xfc6d27f1eb95959817f29edcbbddb9b9,0x9b959598888886bd40e590eb90e5982d,0x46bd408d44d5ed41ed144d1bad16e99b,0x22fed299239233f4eed44d8899d1998b,0x2e8d222111b5d1e122282abd25929bd2,0xbd080fd180aedf93bd069df9222b2d22,0xd1db46d195d2847f253f243f212fdf9b,0x2d8eb99d1992b2dbedf94bdb2dd5d17a,0xcd59198884fd2ebd995b398dbdf9c9db,0xf89e1f89db25d89898d4d892adb94980,0x94985bd19198e7d495bead195b8db822,0x87fd8981cd495fd196b5b28d89197bd4,0x9d1919d89d6f89db56d8945d4977f198,0xf4938d196b5bded0b998fd1989d495b3,0x9bedde6f11df1f11d84d11d55d6e5993,0x10d6b8b6b5beed11d995910d13f10d5b,0x30d3bcad42f4db3dd436d465d6eb9a3f,0xa3f30d6b8b6b5b33f499b930df7d]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
def s14_x_9 := toC16 s14_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_9 : 20 = s14_d_9.length := by decide +kernel
def s14_d_10 : List (List Nat) := decSt W_tab 296 [0x1ccaa8b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelNA s14_T 10 s14_d_10 := levelStepA_fast (nl := 20) (nx := s14_x_9) (decHints s14_P 32 [0x865d59882ad9978d9981ad9964d9954d,0x984d59888885d995974db926d5988db9,0x36db]) s14_cfg s14_l_9 s14_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 11 := lowSearchA s14_B s14_l_10 (by decide +kernel)

def s15_T : Nat := 17351512622234564334
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,3,11),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (6148914691236517205,11,[2,5,1,3,4]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(6148914691236517205,11,[2,5,1,3,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[1,12,14,16,22,28,35,42,47,62],[0,4,8,15,30,33,43,58])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4096,16384,65536,4194304,268435456,34359738368,4398046511104,140737488355328,4611686018427387904]
def s15_QM : List Nat := [1,16,256,32768,1073741824,8589934592,8796093022208,288230376151711744]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_11 : List (List Nat) := decSt W_tab 296 [0x261a842640b65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_11 : LevelNA s15_T 11 s15_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1cfe0]) s15_cfg (LevelNA_nil s15_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 12 := lowSearchA s15_B s15_l_11 (by decide +kernel)

def T_raw : Nat := 17351512622234564334
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s15_B (by change LowNA s15_R s15_T 12; exact s15_L) h hlt

end PEqualNP.Outside.L_lib_24964

theorem PEqualNP.Outside.L_lib_24964 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17351512622234564334 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_24964.lower 11 h
  omega
