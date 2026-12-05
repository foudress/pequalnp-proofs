import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25192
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0x3333333333333333,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xffffccccffffcccc,0x5555555555555555,0xfff0fff0fff0fff0,0xfffff0f0fffff0f0,0x8888888888888888,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc],[0xaaaaa0a0aaaaa0a0,0xffaaffaaffaaffaa,0x333300003333,0xf000f000f000f000,0x3300330033003300,0xffffff00ffffff00,0xff000000ff00,0xff00cc00ff00cc00,0xffccffccffccffcc,0xff000000ff000000,0xfff0f0f0fff0f0f0,0xccffccffccffccff,0xcccc0000cccc0000,0xccc0ccc0ccc0ccc0,0xffffcc00ffffcc00,0xc0c0c0c0c0c0c0c0],[0xffff00ffffff00ff,0xffffc0c0ffffc0c0,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xa8a8a8a8a8a8a8a8,0xf0f0c0c0f0f0c0c0,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0xff00f000ff00f000,0xffc0ffc0ffc0ffc0,0xfffff000fffff000,0xccccc0c0ccccc0c0,0xa0a0a0a0a0a0a0a0,0xaaa0aaa0aaa0aaa0,0xfff00000fff0,0xfff00000fff00000],[0xfff0ffc0fff0ffc0,0xf3f0f3f0f3f0f3f0,0xaa00aa00aa00aa00,0x3f3f00003f3f,0xcccccc00cccccc00,0x3333330033333300,0xfc00fc00fc00fc00,0xffa0ffa0ffa0ffa0,0xcc88cc88cc88cc88,0xffaa0000ffaa,0x3330333033303330,0xff0fff0fff0fff0f,0xf0f00000f0f,0xf000f000f000f0,0xaaaa8888aaaa8888,0x3333000033330000],[0x88aa88aa88aa88aa,0xaaaa0000aaaa,0xbbaabbaabbaabbaa,0xfff0ccc0fff0ccc0,0xfffffcfcfffffcfc,0xf0fff0fff0fff0ff,0xfcf0fcf0fcf0fcf0,0xf000f000f000f00,0xf0f00000f0f0,0xc0f0c0f0c0f0c0f0,0x2222222222222222,0xffff3333ffff3333,0xf3f3f3f3f3f3f3f3,0xcccc0000cccc,0xfff0ff00fff0ff00,0x3322332233223322],[0xffffffccffffffcc,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c,0x303030303030303,0x33ff33ff33ff33ff,0xfcccfcccfcccfccc,0x333f333f333f333f,0xffff8888ffff8888,0x3030303030303030,0xff00fc00ff00fc00,0xf8f8f8f8f8f8f8f8,0xf0a0f0a0f0a0f0a0,0xafafafafafafafaf,0xffccccccffcccccc,0xf0f0f000f0f0f,0x55555f5f55555f5f],[0xc0f0c0f0c0f0c0f,0x3333303033333030,0xaaffaaffaaffaaff,0xf0f00000f0f0000,0x33ff000033ff,0xffffa0a0ffffa0a0,0xcfcfcfcfcfcfcfcf,0xaaa0a0a0aaa0a0a0,0xc8c8c8c8c8c8c8c8,0xccccffccccccffcc,0xf000f000f000f,0xfcfcccccfcfccccc,0xff33ff33ff33ff33,0x333333ff333333ff,0xff330000ff33,0xffffeeeeffffeeee],[0xffffccc0ffffccc0,0xffff0f0fffff0f0f,0xbbbbbbbbbbbbbbbb,0xfafaf0f0fafaf0f0,0xf0f0fff0f0f0fff0,0xfcfcf0f0fcfcf0f0,0x7777777777777777,0xffff3300ffff3300,0xffaa0000ffaa0000,0xffffccffffffccff,0xffff000fffff000f,0xffff00ccffff00cc,0xcc00cc00cc00cc,0x5757575757575757,0xfafa0000fafa,0xffffcc88ffffcc88],[0xeeeecccceeeecccc,0xffcc0000ffcc,0xffff0c0cffff0c0c,0xa0a0a0a0a0a0a0a,0xffaacc88ffaacc88,0xfa00fa00fa00fa00,0xff33ff00ff33ff,0xfcfc0000fcfc,0xf0f0f000f0f0f000,0xff000000ff,0x3377337733773377,0xc0ffc0ffc0ffc0ff,0x5555505055555050,0xccccccffccccccff,0xfafac8c8fafac8c8,0xccff00ffccff00ff],[0xccccfcfcccccfcfc,0xffff00f0ffff00f0,0xdddddddddddddddd,0xffff5555ffff5555,0x33003300330033,0xeecceecceecceecc,0xfff0fff0fff0fff,0xbbbbaaaabbbbaaaa,0x7755775577557755,0xff88ff88ff88ff88,0xecececececececec,0xff00c000ff00c000,0xaaaaa8a8aaaaa8a8,0xf0c0f0c0f0c0f0c0,0xaa00aa00aa00aa,0xfffff0a0fffff0a0],[0xffaaf0a0ffaaf0a0,0x5f005f005f005f,0xa0ffa0ffa0ffa0ff,0x3f003f003f003f,0xa0f0a0f0a0f0a0f0,0x8800880088008800,0x88ff88ff88ff88ff,0xee00ee00ee00ee00,0x3232323232323232,0xffffaa00ffffaa00,0x5454545454545454,0xccfcccfcccfcccfc,0xfffffff0fffffff0,0xff003300ff003300,0xfff0ffe0fff0ffe0,0xf0f0e0e0f0f0e0e0],[0xccc0c0c0ccc0c0c0,0xfff0c0c0fff0c0c0,0xfffff000fffff,0xbbbb0000bbbb,0x3f0f3f0f3f0f3f0f,0x3f003f003f003f00,0xfaf0faf0faf0faf0,0xff00aa00ff00aa00,0xfcfc0000fcfc0000,0xcccccfcfcccccfcf,0xcfcfcccccfcfcccc,0xcc000000cc00,0xfff00000fff,0xf0000000f000,0x303333303033333,0xccc0cc00ccc0cc00],[0xff005500ff005500,0xffff3030ffff3030,0xf300f300f300f300,0xf3f30000f3f3,0x3f3f3f3f3f3f3f3f,0xff0f0000ff0f,0xffa00000ffa0,0x3320332033203320,0xff03ff00ff03ff,0x333f33ff333f33ff,0xf0ff00fff0ff00ff,0x4455445544554455,0xbbbb0000bbbb0000,0xabababababababab,0xfca8fca8fca8fca8,0xeeee0000eeee],[0xcc80cc80cc80cc80,0xffffc8c8ffffc8c8,0xaaff00ffaaff00ff,0xcccc8888cccc8888,0xffffc000ffffc000,0xfffffc00fffffc00,0xfcfcfc00fcfcfc00,0xffff0303ffff0303,0xfcf0cc00fcf0cc00,0xfffff0c0fffff0c0,0x330000003300,0xf0f0f3f3f0f0f3f3,0x88cc88cc88cc88cc,0xcccc00cccccc00cc,0xff00cc00ff00cc,0xf0f0fafaf0f0fafa],[0xfffcccccfffccccc,0xdd00dd00dd00dd00,0xf3f3f0f0f3f3f0f0,0xff330000ff330000,0xaaaa00aaaaaa00aa,0xcccceeeecccceeee,0xf5f5f5f5f5f5f5f5,0xcccc3333cccc3333,0x5550505055505050,0xaaaa88aaaaaa88aa,0xaaffa0ffaaffa0ff,0xccffc0f0ccffc0f0,0x3330330033303300,0xa0f0a0f0a0f0a0f,0xaaaaafafaaaaafaf,0xf800f800f800f800],[0x8888bbbb8888bbbb,0x7700770077007700,0xffe0ffe0ffe0ffe0,0xffffececffffecec,0xfaaaf000faaaf000,0xfff0ffa0fff0ffa0,0x3333222233332222,0x3fff00003fff,0xc0c0ffffc0c0ffff,0x3ff03ff03ff03ff,0xfcfffcfffcfffcff,0xf0f0c000f0f0c000,0xfffffcf0fffffcf0,0xffccf0c0ffccf0c0,0xf0f3f3f0f0f3f3f,0xf0f0f0c0f0f0f0c0],[0xfff0fcf0fff0fcf0,0x8c8c8c8c8c8c8c8c,0xcccc0c0ccccc0c0c,0xf0f0c0c0f0f0c0c,0xffff00aaffff00aa,0xcccfcccfcccfcccf,0xfc00cc00fc00cc00,0xf00ff000f00ff,0xff0fff00ff0fff,0xfffff0fffffff0ff,0x33333300333333,0xff0f0f0fff0f0f0f,0xffaaff00ffaaff,0xf0f0fcfcf0f0fcfc,0x3303330333033303,0xf2f2f2f2f2f2f2f2],[0xffff2222ffff2222,0xbb00bb00bb00bb00,0xff30ff30ff30ff30,0xff00ff33ff00ff33,0xaaaaffaaaaaaffaa,0xe0e0e0e0e0e0e0e0,0x55ff55ff55ff55ff,0xf0f0a0a0f0f0a0a0,0xc000c000c000c000,0xfffcfffcfffcfffc,0xff55ff55ff55ff55,0xff000000ff0000,0xcc880000cc88,0xf3f2f3f2f3f2f3f2,0x3f0000003f00,0xc3c3c3c3c3c3c3c3],[0x33cc33cc33cc33cc,0xccccf3f3ccccf3f3,0xf003f000f003f,0xf3f3f3f0f3f3f3f0,0x7777775577777755,0xbbbbbbaabbbbbbaa,0x888888aa888888aa,0x8888cc888888cc88,0xffffeeaaffffeeaa,0xf888f888f888f888,0xffffe0e0ffffe0e0,0xffa0cc80ffa0cc80,0xffa00000ffa00000,0x337700003377,0xfcf8fcf8fcf8fcf8,0xfa00f000fa00f000],[0xffc00000ffc0,0xfcfcc0c0fcfcc0c0,0xffc0c0c0ffc0c0c0,0xa8ffa8ffa8ffa8ff,0xfcfc00fcfcfc00fc,0xa8a0a8a0a8a0a8a0,0xfcf00000fcf0,0xa8a8a0a0a8a8a0a0,0xfc00f000fc00f000,0xfcccf000fcccf000,0xccfc00f0ccfc00f0,0xfafaf8f8fafaf8f8,0xffaaff88ffaaff88,0xccccc000ccccc000,0xfffffcccfffffccc,0x33333f3f33333f3f],[0xff0fcc0cff0fcc0c,0xffffcfcfffffcfcf,0x333033303330333,0x555f555f555f555f,0x333f0000333f,0xffaaffa0ffaaffa0,0xccccccc0ccccccc0,0xffccfcccffccfccc,0xfcfcfcf0fcfcfcf0,0xfff0f5f0fff0f5f0,0x2323232323232323,0x3333030333330303,0xccffccccccffcccc,0xff22ff22ff22ff22,0xb0b0b0b0b0b0b0b0,0xf030f030f030f030],[0xff00ffaaff00ffaa,0xff00fff0ff00fff0,0xafaf0000afaf,0xcfcf0000cfcf,0xcc0ccc0ccc0ccc0c,0xcceecceecceeccee,0xaaff0000aaff,0xccff0000ccff0000,0xccff0000ccff,0x88a888a888a888a8,0xffaaff00ffaaff00,0xffffa8a8ffffa8a8,0xaa88aa88aa88aa88,0xffccff00ffccff00,0xeeeeececeeeeecec,0xaaaaaa00aaaaaa00],[0xff33ff00ff33ff00,0xfff0ccf0fff0ccf0,0xf0f3c3c0f0f3c3c,0xf3f3f000f3f3f,0xff33cc00ff33cc,0x8888aaa88888aaa8,0xbbaab0a0bbaab0a0,0xff220000ff22,0xff300000ff30,0xf8a8f8a8f8a8f8a8,0x7770777077707770,0x88888f8f88888f8f,0x1f1f00001f1f,0xeee0e0e0eee0e0e0,0xffa0eca0ffa0eca0,0xa0a0b3b3a0a0b3b3],[0x373700003737,0xfafac800fafac800,0x505373705053737,0xfa000000fa00,0xfaf0c8c0faf0c8c0,0x55337700553377,0xccccffeeccccffee,0xf0f0fffaf0f0fffa,0xfafac0c0fafac0c0,0x3322330033223300,0xccccffffccccffff,0xf0f0fffff0f0ffff,0xc0c0f3f3c0c0f3f3,0xff00ffc0ff00ffc0,0xc0c0ffc0c0c0ffc0,0xfc000000fc00],[0xfffc0000fffc,0xa8fca8fca8fca8fc,0xa8aaa8aaa8aaa8aa,0xcc33cc33cc33cc33,0xcc00ff33cc00ff33,0x33f033f033f033f0,0x30f33ff030f33ff,0x33ff30f033ff30f0,0xcc00cf0fcc00cf0f,0xcf0fcc00cf0fcc00,0xcc00fcf0cc00fcf0,0xcccf000fcccf000f,0xf333f000f333f,0xf003f000f003f00,0xf0ffc0fff0ffc0ff,0xff00fc00ff00fc],[0xaaa0a8a0aaa0a8a0,0xafaf8c8cafaf8c8c,0xffffcceeffffccee,0xaaff88ccaaff88cc,0xffffccfcffffccfc,0xf0f0c0f0f0f0c0f0,0xf222f222f222f222,0xf333f000f333f000,0xf000faaaf000faaa,0x3333333033333330,0xccf0ccf0ccf0ccf0,0xfff000f0fff000f0,0xcccc000ccccc000c,0xffffcccfffffcccf,0xaaa00000aaa0,0xccc00000ccc0],[0xccccfffcccccfffc,0xbbbbb0b0bbbbb0b0,0xff33f030ff33f030,0xaaffa0f0aaffa0f0,0xaaaaa0aaaaaaa0aa,0xff0c0c0cff0c0c0c,0xf3f3f300f3f3f300,0x22ff22ff22ff22ff,0xffffb0b0ffffb0b0,0xfffff300fffff300,0xfffff030fffff030,0xfff0f3f0fff0f3f0,0x3f3f00003f3f0000,0xffff8c8cffff8c8c,0xff000c00ff000c00,0xffffcc0cffffcc0c],[0xcf00cc00cf00cc00,0x3030333330303333,0xffff88ccffff88cc,0xf8faf8faf8faf8fa,0x3300333333003333,0xffccff00ffccff,0xf000fa00f000fa00,0xf000fc00f000fc00,0xcc00fc00cc00fc00,0xff80ff80ff80ff80,0xffff8080ffff8080,0x707070707070707,0xeeeee0e0eeeee0e0,0x5f005f005f005f00,0xfcecfcecfcecfcec,0xcc88cc00cc88cc00],[0xfcfca8a8fcfca8a8,0xfcfcececfcfcecec,0xffc00000ffc00000,0xc0c00000c0c0,0xffa8ffa8ffa8ffa8,0xaaa8aaa8aaa8aaa8,0x30f030f030f030f,0xcc00c000cc00c000,0xffff0033ffff0033,0xff00ee00ff00ee00,0xf000c000f000c000,0xffaaeeaaffaaeeaa,0xaaaabbbbaaaabbbb,0xaaaaa000aaaaa000,0x3000300030003000,0xccc00000ccc00000],[0xaaaaaaa0aaaaaaa0,0xfcfcfcccfcfcfccc,0xf0f03030f0f03030,0xff00ffccff00ffcc,0x8080808080808080,0xa000a000a000a000,0x5f5f5f5f5f5f5f5f,0xffcc0000ffcc0000,0xffffffff00000000]]

def s0_T : Nat := 3399988123389603631
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,4,8,32]
def s0_QM : List Nat := [16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1953184666628070171
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8,16]
def s1_QM : List Nat := [4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := decSt W_tab 474 [0x72559,0xa4af3,0x6e0e1,0x6dd28,0xa4acf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 11502087481254191007
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,4,8,16,128]
def s2_QM : List Nat := [32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,4,1,2]]
def s2_d_2 : List (List Nat) := decSt W_tab 474 [0x3b6d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 474 [0x6e103,0x6dd28,0xa4acf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 5 [0x83810]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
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
def s3_d_3 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9852337469565601978
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,128,2048,32768]
def s4_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_3 : List (List Nat) := decSt W_tab 474 [0xcbc4eab]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 474 [0x9eb80a3f,0x196ae781,0x196ae3c8,0xcbc4e1e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 1 [1]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 8 [0x40820800]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12514849900987264429
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[0,2,3,5,7],[1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,4,8,32,128]
def s5_QM : List Nat := [2,16,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_2 : List (List Nat) := decSt W_tab 474 [0xa87f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 474 [0x6dd30,0x36ddf5,0x6e0e1,0x6dd28,0xa4acf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 168606083774349911
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceDA := [(3689348814741910323,5,[0,3,2])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,2,4,6,9],[3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,16,64,512]
def s6_QM : List Nat := [8,32,128,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x7e0]) s6_cfg (LevelNA_nil s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 9511466071484236799
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[0,1,2,3,4,5,6,7,8,9,15],[10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,4,8,16,32,64,128,256,512,32768]
def s7_QM : List Nat := [1024,2048,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 1 31 11 5 32 1162219258676257 36028797018963967 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x6e0]) s7_cfg (LevelNA_nil s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 283449626645693423
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[0,1,2,3,5,6,7,8,9],[4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,2,4,8,32,64,128,256,512]
def s8_QM : List Nat := [16,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x5e0]) s8_cfg (LevelNA_nil s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 6 := lowSearchA s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9476562641788044163
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,2,128]
def s9_QM : List Nat := [4,8,16,32,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,5,2]]
def s9_d_3 : List (List Nat) := decSt W_tab 474 [0x6e0e4,0x6e0e1,0xa4acf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 474 [0x6e0d7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 5 [0x43210]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12384806477441772511
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(3689348814741910323,5,[0,3,2])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,0,0)]),(0,[(2,0,0)]),(1,[(2,1,0)]),(0,[(2,2,0)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[0,1,2,3,4,6,7,8,9,11,13,15],[5,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,16,64,128,256,512,2048,8192,32768]
def s10_QM : List Nat := [32,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 6 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,8,6,7,2,4,3,5,9,10,11]]
def s10_d_4 : List (List Nat) := decSt W_tab 474 [0x196bf7a5,0x1a9f731f,0xcbc60a2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 474 [0x2f0ff09289,0xd3a7d61a97,0x2f0ff09261,0x196ae781,0x2f0ff0925e,0xcbc4e1e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 14 [0x86206288054813]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 6 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 6) (nx := s10_x_5) (decHints s10_P 18 [0x88b110082112e0831100]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 12155119391699085487
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,5,7,11,13,15],[4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32,128,2048,8192,32768]
def s11_QM : List Nat := [16,64,256,512,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_4 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 10086809702927928315
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,5,[2,1,3]),(18374966859414961920,4,[0,1,2])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0)]),(0,[]),(0,[(0,0,2)]),(0,[(2,1,0)]),(1,[]),(0,[(2,0,0)]),(0,[(2,2,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,3,4,5,6,7,8,9,11,15],[2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,16,32,64,128,256,512,2048,32768]
def s12_QM : List Nat := [4,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 7 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,4,7,2,10,12,15,16,8,9,11,13,3,14,5,18],[6,0,17]]
def s12_d_4 : List (List Nat) := decSt W_tab 474 [0x7efea54d,0x15d263bef,0x1a5774ab,0xcf69600,0xcbc4ead,0x7efe6bef,0x196ae7e9,0x196bb6dc,0x19677f69,0xcb57c18,0x17ce6ae2f,0x130e834e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 12 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 474 [0x2f0ff0cbbd,0x2f68cb3f97,0x2f0ff0ac43,0x2f102addef,0xcf699af,0x2f0ff0925c,0x196ae3c8,0x2f0ff0925f,0x196e516f,0xcbc4e1e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 12) (nx := s12_x_4) (decHints s12_P 34 [0x693b51860b049b498884323385b8992,0xb73b00b11b62b]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 10 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 10) (nx := s12_x_5) (decHints s12_P 17 [0x7188850018418824e0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9850367114663397555
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,4,5,7,11,15],[2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,16,32,128,2048,32768]
def s13_QM : List Nat := [4,8,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 10015876926448569087
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,2,3,4,5,6,7,9,11,15],[8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,32768]
def s14_QM : List Nat := [256,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 31 11 5 32 1162219258676257 36028797018963967 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_4 : List (List Nat) := decSt W_tab 474 [0x196ae777]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9840281277319590831
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (14355442858917939,4,[0,4,2]) := mkSliceA (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (93823560602965,5,[3,2,1]) := mkSliceA (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (1229782938247303441,5,[3,2,4]) := mkSliceA (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (723401728380766730,5,[1,4,3]) := mkSliceA (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (12249977906276641280,5,[1,2,4]) := mkSliceA (w := 9) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (6148914691236517205,6,[3,1,4,2]) := mkSliceA (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (225176545447116,4,[0,2,3]) := mkSliceA (w := 2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (1085102592571150095,6,[0,1,4,3]) := mkSliceA (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (3689348814741910323,6,[0,3,2,4]) := mkSliceA (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (1080880403494997760,5,[0,1,4]) := mkSliceA (w := 8) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (14757395258967641292,5,[0,4,2,3]) := mkSliceA (w := 2) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (281470681808895,7,[0,2,3,1]) := mkSliceA (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (18374966859414961920,6,[0,1,2,4]) := mkSliceA (w := 8) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (71777214294589695,5,[0,1,4,2]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(14355442858917939,4,[0,4,2]),(93823560602965,5,[3,2,1]),(1229782938247303441,5,[3,2,4]),(723401728380766730,5,[1,4,3]),(17361641481138401520,6,[0,1,3,4]),(12249977906276641280,5,[1,2,4]),(6148914691236517205,6,[3,1,4,2]),(17294086455919964160,4,[0,1,4]),(225176545447116,4,[0,2,3]),(1085102592571150095,6,[0,1,4,3]),(3689348814741910323,6,[0,3,2,4]),(1080880403494997760,5,[0,1,4]),(12297829382473034410,7,[1,2,3,4]),(14757395258967641292,5,[0,4,2,3]),(281470681808895,7,[0,2,3,1]),(18374966859414961920,6,[0,1,2,4]),(71777214294589695,5,[0,1,4,2])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,0)]),(2,[(1,1,0)]),(1,[(1,1,0)]),(3,[(2,1,0)]),(4,[(1,1,3),(2,4,0)]),(2,[]),(1,[(2,2,0)]),(3,[(0,1,2)]),(5,[]),(5,[(2,0,0)]),(6,[]),(1,[(2,0,0)]),(2,[(2,0,0)]),(7,[]),(8,[]),(1,[]),(9,[]),(10,[]),(6,[(2,3,0)]),(11,[]),(11,[(0,0,1)]),(1,[(2,1,0)]),(2,[(2,1,0)]),(12,[(1,0,3),(0,4,2)]),(13,[]),(12,[]),(5,[(2,2,0)]),(14,[]),(10,[(2,2,0)]),(10,[(2,3,0)]),(4,[]),(3,[]),(12,[(2,3,0)]),(11,[(2,2,0)]),(2,[(2,2,0)]),(15,[]),(11,[(2,1,0)]),(3,[(2,0,0)]),(3,[(2,2,0)]),(14,[(2,2,0)]),(2,[(0,0,2)]),(14,[(2,3,0),(2,1,0)]),(14,[(2,3,0),(2,2,0)]),(12,[(2,0,0),(2,3,0)]),(12,[(2,0,0)]),(4,[(1,1,3)]),(5,[(1,1,2)]),(14,[(0,3,1),(1,4,2)]),(11,[(2,0,0)]),(16,[]),(4,[(2,3,0)]),(4,[(2,0,0)]),(4,[(2,1,0)]),(5,[(2,1,0)]),(14,[(0,3,2)]),(14,[(0,3,2),(0,2,1)]),(14,[(1,1,2),(0,4,3)]),(14,[(1,1,2)]),(14,[(2,1,0)]),(14,[(0,3,2),(2,4,0)]),(11,[(0,0,2)]),(14,[(2,1,0),(2,2,0)]),(12,[(1,0,3)]),(14,[(2,1,0),(1,4,0)]),(14,[(2,3,0)]),(14,[(0,1,2)]),(14,[(0,3,1)]),(14,[(0,3,2),(2,1,0)]),(14,[(0,3,2),(2,2,0)]),(12,[(0,0,3)]),(14,[(2,2,0),(1,4,3)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,2,3,5,7,8,9,12,13,15,16,17,18,19,23,27,31],[4,6,10,11,14,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,4,8,32,128,256,512,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s15_QM : List Nat := [16,64,1024,2048,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 72 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,20,18,31,36,9,0,16,17,32,11,28,15,26,25,10],[27,14,38,50,12,34,59,4,30,37,40,22,7,29,13,23],[53,45,33,35,19,1,46,65,2,51,54,55,58,52,21,42],[47,49,43,39,63,3,66,62,44,67,57,61,41,48,24,234],[72,73,82,86,88,112,126,128,132,139,147,155,235,280,294,75],[78,87,93,95,96,97,104,106,110,113,123,125,129,146,151,173],[187,190,208,209,221,229,242,74,79,80,83,89,92,94,98,105],[107,108,111,114,115,118,119,124,127,130,131,135,138,140,150,152],[153,174,180,184,189,200,203,222,227,233,239,246,248,260,261,262],[272,274,279,282,284,286,290,296,298,299,300,429,740,81,84,85],[91,99,100,101,103,109,120,136,145,148,149,158,159,166,168,170],[171,172,178,179,181,182,185,188,197,199,201,202,207,210,212,219],[228,230,231,238,240,241,244,250,257,265,267,268,269,270,273,275],[277,278,285,293,295,297,301,306,312,313,319,324,331,332,333,335],[502,77,90,116,117,122,133,142,144,154,156,157,160,161,163,164],[167,175,177,183,186,191,192,198,211,215,216,217,218,224,236,237],[243,247,249,256,264,271,276,281,288,292,302,303,308,310,311,316],[318,323,330,334,336,360,361,391,431,433,464,465,493,494,495,68],[766,70,1004,1293,1690,1691,76,102,121,134,137,141,143,162,194,195],[196,206,220,223,225,226,232,251,60,254,258,259,263,266,283,287],[289,307,314,315,317,321,322,325,328,329,337,341,357,359,365,403],[424,426,428,432,451,453,454,466,467,497,498,499,504,509,510,601],[619,630,631,632,633,634,69,734,776,803,810,820,888,891,908,1303],[1692,165,169,176,193,204,205,213,214,255,304,320,326,327,352,353],[362,369,371,373,374,376,377,378,379,380,381,386,389,410,411,412],[414,415,416,423,425,430,437,443,446,452,462,463,474,476,486,487],[488,489,491,496,503,505,513,516,548,563,598,599,602,642,645,646],[647,655,656,657,658,690,725,733,736,763,764,765,771,777,786,793],[809,812,844,876,901,902,907,909,918,939,940,942,981,987,989,992],[1048,1049,1087,1105,1106,1107,1108,1109,1135,1147,1187,1191,1192,1193,1288,1309],[1310,1311,1391,1518,1581,1606,1607,1608,1609,1615,1619,1648,1659,1663,1678,1681],[252,253,305,309,64,338,339,340,342,343,347,349,350,351,354,355],[356,358,363,364,366,367,368,370]]
def s15_d_4 : List (List Nat) := decSt W_tab 474 [0x52a8a204,0x1fe64ba8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 2 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := decSt W_tab 474 [0x2f1019ce52,0x990a0d3372,0x3c73e37f3a,0x758bfb274e2,0x3b5c6102be,0x79860a6f9a,0x3b3695d475,0x3b10345eb4,0x8d16593322,0x3add95ef11,0x2f101651de,0x2f166f5914,0x1794d5351a,0x2f1016b309,0x9909f2eade,0x75aa17a9c6,0x990a8becac,0x2f0fe9c117,0x3c28251eba,0x29239929ecb,0x29233495fb1,0x178808e19b,0x29239913857,0x178a21fe57,0x2f0b69dea5,0x1789cfbaab,0x140a1ec6517,0x11a1ff5e7d0,0x98ea500bf2,0x9916a03cb0,0x3b1401e892,0x8d1652d1db,0x8d1652490a,0x2f0a9f99d9,0x17890575df,0x2f09a1e8a4,0x178807c4aa,0x76c099afa7,0x1edae5a647d,0x1eda81270d1,0x178808e54f,0x19046ad2d01,0x13d6f0f1e4a,0x8d230b30de,0x8d23044c54,0x8d1caba0c3,0x1794caec28,0x2f09a1e89e,0x178807c4a4,0x31e9ec5102,0x3adae7b4aa,0x179685312d,0x1afa4a82c7,0x3ad8bc61b2,0x3baef33522,0x2fee262411,0x186c8c0017,0x242d635a13,0x3cff52da0c,0x3ad0bdb6b3,0x421d4d46041,0x1794aa08ed,0x16d0445fa2e,0x16d0445f9d1,0x16c724362b5,0x13d6f0f1e7b,0x2f0febcc55,0x8da8585e95,0x76c0a08aef,0x2f195aa7bb,0x1797c0859a,0x3f1ae0583d,0x990c3be70b,0x1fb121d2f27,0x102d142b13f,0x102d142fd19,0x102e50db207,0x3b840859fef,0x75d43926ee,0x8d230b3bd9,0x3b84085ebc9,0x8d2397ad7d,0x3b85450a0b7,0x990a8bf053,0x1858a1a8487,0x31f4334d66d,0x438b1c8077,0x98eacee45c,0x990a8bf063,0x75a16dac64,0x76bf12dcaf,0x7704ecca2f,0x759b48082e,0x2f1679a1d9,0x75a17119e4,0x759b48068a,0x1794df7ddf,0x990a8c3c3d,0x75a16dde8d,0x76bf132889,0x7704ed1609,0x769f5271d6,0x301a840b81,0x1898e9e787,0x75a16fa57d,0x2f13c87d45,0x990a8c2251,0x990a8bf05d,0x990a8beca4,0x9909ee3a49,0x9a017d79d1,0x76bf1646cb,0x32bcfbfd393,0x76bf6891a3,0x3add6fa819,0x23ff3f5c027,0x7633744e7e,0x763370e0dc,0x13d6f0fdcdf,0x763374d5ad,0x13d7163a3a1,0x141bf91afa9,0x141bf91abf0,0x13d6f0f1f7a,0x763373945f,0x763373a24c,0x76337034aa,0x75a1710ee9,0x13d6f0f30ad,0x75a16a2a5f,0x759b112c6b,0x13d68af4e2f,0x2f164366d5,0x3ad0bda4cb,0x3ada2ea2e2,0x2f1084684d,0x2f10840653,0x30274732f9,0x18a5ad0eff,0x234338c1177,0x1833bd2b99,0x2343329451f,0x2f0fea56fd,0x2f0fea5679,0x2fc1c83cad,0x2f0ab79955,0x17891d755b,0x102b185c2d8,0x3b103863e4,0x3b1067bc38,0x8d233b2667,0x3b1039654b,0x3b108d6cbf,0x183fa5564a7,0x8d1ce22873,0x98ea500bd8,0x98ea5085dc,0x991699d5e9,0x3b135681ef,0x3b11356594,0x3b14167a50,0x8d1652a1b7,0x2f0fe9c07f,0x2343ffcfad1,0x3ade10da91,0x3add8b7f43,0x2f100c6ae1,0x2f100c08e7,0x2f1665101d,0x8d1ccdb2a3,0x3b10d8d909,0x3b10d94f4c,0x8d17348d1f,0x2f0fea22a1,0x3c0167830a,0x2f0a579b65,0x1788bd776b,0x2f09a1e899,0x178807c49f,0x8d100a8b1f,0x2f0ff32787,0x3ad0b83d35,0x3fcc9c9534,0x3add6c56e8,0x3c40eb752e,0x3ad855887a,0x3add7056da,0x3ad85586d6,0x3c40eb8ec0,0x3b2fff1402,0x2f6f3202f1,0x3add9faf2e,0x3b2fff125e,0x17ed97def7,0x2c1497e6ecd,0x23ae6f38f3,0x2f167a03ef,0x23ae6c2f4b,0x3bc849d6ad,0x3add6ecff4,0x3b70c917cc,0x3b6f73e808,0x3b6f8a4338,0x3add8b1d77,0x3ad7321f83,0x3aca6ef7ff,0x3053c762c5,0x2f0b067311,0x17896c4f17,0x3add6e55f0,0x3add8b7601,0x2f100c619f,0x3ae155aa4d,0x2f0a467731,0x1788ac5337,0x3add6d3f49,0x3c016e0572,0x3040a0f461,0x3c99e19110,0x3add8b1d79,0x3c01896950,0x3040bc583f,0x816f04af3b,0x3ad732c3f6,0x25184772a3,0x3ade10cc52,0x3add70214b,0x24bbb1bd693,0x3aca6f9c72,0x3c60af6382,0x178807c4df,0x191e482e77,0x365c1b490f7,0x2f0fe9c1b8,0x9696aa44e02,0x2f09a1e91e,0x178807c524,0x2f0fe9c1b9,0x3ade123fb6,0x3ade4b1959]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelNA s15_T 5 s15_d_5_0 := levelStepA_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 21 [0x88800c888500c500c81d888da81d81d6,0x91d600d91d91d]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := decSt W_tab 474 [0x3c6d6166d2,0x30ac9455c1,0x192afa31c7,0x2f09a28b61,0x24bae7af777,0x2f0bf9d5ff,0x2f09a1e8d9,0x3e88eef39a,0x3fdfb54d0a,0x341ee83bf9,0x104428e109,0x3aca70a184,0x34f06172a1,0xfd83fc307,0x3add701d97,0x234bf03227,0x3ad7ebe48e,0x234a0cced3,0x3ad918f1fe,0x24df1f8873,0x292f9ea8a3,0x3add702e79,0x3ad80b2702,0x251900933b,0x1b0aec7423,0x2f13dd3808]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelNA s15_T 5 s15_d_5_1 := levelStepA_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 0 []) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ s15_d_5_1)
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := (LevelNA_append s15_l_5_0 s15_l_5_1)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 266 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 474 [0x6d00308b3da4,0x6d06e78f72d4,0x3ad0bde616,0x5b39f6a9db1d,0x6d03e124a8c1,0x6210bbc2ab9d,0x70fc80196772,0x70fc801282e8,0x5b398460eb47,0x7bc670cc98973,0x6cf235715402,0xd177a78bef697,0x3abcaa6bd3cd7,0x11ef15abc609f,0x11ef127ed7468,0x11ef127f0e20f,0x11ef11b3edebe,0x77b3594fcb193,0x77b416274f3b9,0x77b4155c2f068,0x77b415c1bf79e,0x11b5c697289c6,0xd9d8b2de83c5,0xd9d8a62c8074,0x6ea51dbdb542,0x58e2220c1da1,0x2d5c2aa8ec87,0x3c278414f1,0x3ad0bdbc1a,0x6d030fab721c,0x2a2d7b0d289d2,0x187e4c296775f,0xd9d8e55b0eba,0xd9d8b25ccdde,0x11b5cc25735e2,0xd9d90b85aa82,0x3b3695be42,0xd9d90b412fe5,0xd9d90b3a549c,0x6da2924e2527,0x11b21d86fd774,0x6d5c665dc1fd,0x6d5c665dd5ea,0x105f7677ab4cf,0xd9a182c6b00d4,0x6cfdfb99aaa5,0x6cfdfb99be92,0x5725b8677bdf,0x743344da98b4,0x6da29252552b,0x3add6c5174,0x6da2927739fd,0x187e4c292faeb,0x187e4c8ec0221,0x187cd4751de27,0x2f0ff0aaa2,0x30fa642923501,0x30fa64265a3b9,0x30fa6428eb88d,0x30fa635dcb53c,0x30fa63c35bc72,0x1940a279a8bc2a,0x11c533a44a7e0,0x2a2d757ea3fe9,0x2a2d74b383c98,0x6cfdfa61c5a5,0x6d7f3d050762,0x57bc41536fc1,0x2c3649f03ea7,0x6cfdfa688967,0x1200b6143f502,0xd9d8b25d6966,0x985c3c57fd96d,0x985c3c578fe24,0x3a835e8420650,0x11b5c9c412a18,0x6fee3a5b6230,0x11b5c69edaca0,0x11b5c696eebf9,0x11b5c5cbce8a8,0x11b15d7ee8253,0xd9cce4d9bb9d,0xd9d9d0016fe8,0xd9dad442b3d0,0x6cfe8607e9b9,0xd9d8b39436b9,0xd9d89f7a52e2,0x6cfdf4354bbd,0x6ce6729b27c3,0xd9d8b25c2643,0x6cfdfa6369a1,0x64ba6a38893d,0x6d5c00d111e8,0x6cfdfa6889e1,0x6d5c00ca4dd5,0x6cfdfa61c57b,0x5723836f0d57,0x6cfdfa6889e2,0x6cfdfa61c576,0x6cfe00bc6d19,0x6cfe01f6f04b,0x6cf234d032e6,0x6cf285e3073e,0xa33a0d8ab4c20,0x6cfdf43561eb,0x572376e9a829,0x6d003c31de85,0x6cdb0437c0ea,0x571808862949,0x2b921122f82f,0x57317fb33b61,0x6cfe00bbe23b,0x6cfe9f6bf059,0x6cf23574c1a6,0x6e18076ee532,0x41550cded8bb,0x572383702879,0x572422203697,0x3ad0be19ee,0x2ba9425ff8eb,0x2ccf145a1c77,0x77f6f9db766d,0xb280f63804d,0x196aeb085caa3d,0x6cfdfa6889e3,0x5ec28868144d,0x6e0c5e638f77,0x6cfeeb9ec7c5,0x6ea510f044d2,0x58e2153ead31,0x2d5c1ddb7c17,0x3669a9c9ecf73,0x572f37a57be2,0x2ba9403edefe,0x5723836f1ea2,0x14be12c2b42b3f,0x14be12b60227ee,0x5e29bdfe367d,0x32a3c69b0563,0x2f12b2cc55,0x6f61afb2ba37,0x7a94f432dc57,0x3add6c39da,0x4c2d61ec2eb57,0x2f0ff0931d,0x4c36328668a1d,0x2923c5a4395,0x11b5db3869b57,0x6f6887a88357,0xd9d9fc73e91f,0xd9d8a5ad9048,0x6f61240fffc9,0x11b22ef854258,0x299a3898b30,0x3c27808ffa,0x3c277d2ad9,0x3ad0b6d202,0x29239913797,0x2923fea3ecd,0x1794a9c0b7,0x29239980a5d,0x3ad0bdc10e,0xde4cf2de889f,0xde4cc0130a0f,0xde4cb36106be,0x8abdf58b2fc29,0x8abeb58fd8b60,0x8abeb262b3e79,0x8abeb19793b28,0x6d01796b083b,0x58d65b504c37,0x7da869de5387,0xd9d8a5ad9049,0x6cfdfa6889e6,0x10552d67ab25f,0x3ad0becf65,0x5718cd4d5ca1,0x3ad0b7f418,0x2b92d5ea2b87,0x1794a9c291,0x11da2d551e07ff,0x11da2d486c04ae,0x11da21879ef39d,0x6cfdfa6889e7,0xd9d8b3bd4257,0xd9d8a70b3f06,0xd9cce63e2df5,0x6cfdfbc637e1,0x6cf4c764558e,0x5731cbb2bded,0x2babd44f8cd3,0x6d071a578007,0x58410f58e7cf,0x6d01796b0460,0x6d01796e7207,0x6cfdfa6889e9,0x735fa9c0cc2e,0x5d9cae0f348d,0xd9cce4e07f15,0x6d0140469119,0x5d32e6d2c8f7,0x5d32ed2bd02d,0x5723836f01a6,0x6cfe00bbe5ef,0x6ce67f21c3ce,0x6cfdf41b06d3,0x6ce67280e4b2,0x6e99502333c2,0x58d654719c21,0x350cbe015ddd7,0x6cfdfa61b6ef,0x572376ce2195,0x350d7a0ed37d3,0x6cfe00babe25,0x572f37a57b91,0x6ce67f209a2b,0x2ba9403edead,0x5723836f1e51,0x5deef9fce12d,0x6d072d6284ff,0x5f72ce130d07,0xe73b6015784f9,0x187e4c311d39f,0x6cdbef14fe32,0x5718f3636691,0x2b92fc003577,0x4155f7bc1603,0x57c8090cde35,0x6d030fab6e60,0x608ce153788d,0x57c80853bdd0,0x6e0cb2654553,0x5723839ef448,0x120c747f82297,0xae1b8b63b76bf,0xae1b8a989736e,0xae1ace8bc625d,0x6cfdfa6889a4,0x11b5c6972a933,0xd9d8b318b397]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 359 [0xddb021c9098208700d29c90b8c988829,0x1d6c96b88291b555860d2b6b2960d860,0x61d682d6dadaefd2b91d0872d0f3d088,0x99bd702972d714d004d2991d66982dda,0x6b81d8824d49857ddb657d05904d4986,0xd6b1d092d0b1d0889f91025988a1d759,0xb3982dc1d4a4aab63a5acbf3d700d91,0x960d384b7b0959598900d1900d322969,0xb8b0989896b89d9c9c960d685bf975b9,0x92da892b0ada2dac96b9934913789f96,0xd749b774a4934d3b791a042b06969fb2,0x48bda9b00789d9bada4dada9b789d934,0x91b4a1a4a44a4a792b04a19c9c9ca3a4,0xaa99b0cb7a1aa987d791a04792b0abd7,0x44d4a704a87dba8a2d1a79401e7944d1,0xdc974c989dbc9d944d4b709ab3a3ad98,0xdc9888296a9989d954d74899b77d9a2,0x6a7a00d4aba4a168c9094b83bfb600dd,0xdb2d1a5b05644dc9b0d0b0b55fb29229,0x2081d67da70da4a09aad9b2dc975d9b2,0x220da4cb2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 474 [0xd9d8a666b046,0xd9cce5999f35,0x6cfdfb21a921,0x57309b026e6d,0x2baaa39f3d53,0x64f52ef2ff25,0x120c747f88693,0xae1b8b6f49757,0xae1b8aa429406,0xae1ace97582f5,0x6cfdfb21aa3c,0x11b21a570ecbd,0x11b15d8ae6615,0x3b6f72a223,0x3add69cafb,0x3ad0b7c7aa,0x6cfdfa62acb9,0x2f0feab699,0x6cff5781171d,0x306d0920fd,0x6ce7d5e6f323,0x18eb6efd03,0x5724da3559b9,0x6da28782de5f,0x6da311423215,0x6d5c665dc1c5,0x6cfdfb99aa6d,0x6da29251ed7b,0x6da2859fea2a,0x11b5c9c712cb7,0x6fee93397d07,0xd9a52f06c5617,0x6de90b9eff6f,0x121020bf977e7,0xe1022f528ec7,0xdadb9ce092df,0xb4e7c6b891647,0x6da311422e28,0x6da311459bcf,0x6da2859f77dd,0x188cfd27290dd,0x72ea2e6cb738,0x72ea2e7024df,0x72ea21be218e,0x6cfdfa6889ec,0xb4e7bd334587d,0xd9cce4e07ed0,0x3b106b2457,0x11b21d86fd3b8,0x11b7443ede87d,0x6d5c00d11146,0x6d5c00ca3f40,0x3b103446a2,0x105f76773cab7,0x6d5c00d11130,0x1053b60fbbd6c,0x8d16591b10,0xd9a182c6afd18,0xd9a0c5eef565d,0x5725b86091c7,0x743344da94f8,0xdafcf5aa0edfd,0x11b21a570ec82,0x11b15d7f545b0,0x6e0cb2689910,0xa49580d336ca1,0xa49408b994a80,0x58e3a548ff9,0x58e2da28ca8,0x6cfe00bb4125,0x6ce67f211f04,0x5723836efe92,0x6da292f29bc8,0x6cfdf41a6209,0x6ce672803fe8,0x6d050522f182,0x3add695dbd,0x3ad0b75a6c,0x2f0fea495b,0x187e4bc1e91b1,0x187cd3a846db7,0x6cfdfa61b6aa,0x572376ce2150,0x2f0fe9c08a,0x6cfe00babde0,0x572f37a57b4c,0x2f1642c7c0,0x6ce67f2099e6,0x2ba9403ede68,0x1794a8a3c6,0x5723836f5eee,0x5723836f5eb7,0x5723836f5fbd,0x572cbccc38b8,0x684f28b3bc50,0x72bb24dc127e,0x2ce5183851863,0x2ce3d2662ce36,0xd9cfb8fb3c87,0xd9d6313e81bf,0xdef13e97f59e,0x5c5f586e67e9,0x6d05776512c1,0x722254201202,0x722254192d78,0x3add6c3a8c,0xd9d2eb59a71f,0x20a5f993ec529,0x5c7f9eb1cd8f9,0xdbddc8ec7e89,0x5826150eab73,0x5723836f3491,0x20a5f2d4f0c92,0xd9ccec6e4ae3,0xd9c11e282f36,0x572f37fea181,0xa5f03874b17d2,0x2ba9409b7067,0x6d0400e1ad50,0x6cf30b302a06,0x6d003c79dcf9,0x6cdb8984e3b2,0x2ce5181ce81a8,0x2ce39fa4fb7f8,0x6cfe038a9f67,0x2ce5188278353,0x6cf7683f051e,0x2ce45bb1cce96,0x6cf4029d525a,0x2d15936b38439,0x30fa8644c1db7,0x6cf76e9806c6,0x781a3c42a99c,0x40dd8fc9e8,0x6d027da8e3e9,0x30fa6430a1e07,0x30fa6430a1a58,0x6cfdf41b973f,0x6ce67281751e,0x30fa62f684c02,0x30f9a6e9b3af1,0x30f82ed0116f7,0x30f8eadd870f3,0x121b6a7ab3ba7d,0x6cfdfa68896e,0x121b6a7ab3bb6e,0x2f0ff0934e,0x2e5d31bf73dfd,0x6ebc98d9110a,0x2e5d31bf73e2a,0x1edae611aea,0x1edae62e5e7,0x2f104d22a9,0x3b6ff4847f,0x3bcea27817,0x3922c5b0ca097,0x39214dfcb8209,0x5723836f0163,0x392b964b03f5d,0x6ebc9935a129,0x1edaebdab09,0x11b5d5aa88427,0xd9d9a395d1ef,0xd9d8a5ad904a,0xdb8b835106fd,0x6ebc98d910e9,0x11b2296a72b28,0x11cd47665cddd,0x6ebc98d92361,0x1edae612d41,0x3bce9f13a9,0x3ad0b6d204,0x6ebc98d23ed7,0x1edae5a48b7,0x6ebc9f2b460d,0x1edb4b34fed,0x6ce67f21ba8b,0x1794a9c46b,0x39214dfcb8323,0x2e4147d86b5ca,0x572386c12c2a,0xdb2dbc66005f,0xdb2d899a81cf,0xdb2d7ce87e7e,0xd9cce4e07eca,0x2e4147d86b5a9,0x2e4207dd14899,0x2e4207dd144e0,0x2e47290a1416d,0x6d5c0d83147a,0x11c767cabdb08,0x11b15d7f545aa,0x19046ad2cf7,0x2e41515db7371,0x583d9056686a,0x6d01cbf01da1,0x5e357879125d,0x2e4203e53d932,0x2e4147d86c821,0x6cfdfa689b2e,0x2e4204afef7f9,0x2e4203e4cf4a8,0x2e4147d7fe397,0x6cfdfa61b6a4,0x2e41483d8eacd,0x6cfe00babdda,0x2e3fd023ec6d3,0x6ce67f2099e0,0x5723836f0066,0x2e41c07354327,0x57c80853bdca,0x18fe7761429,0x18fe7761070,0x2e47290a1419a,0x8d230b1e5a,0x2e4184f0e4ac1,0x5e357879128a,0x18fa7f8a4c2,0x2e4147d86c84e,0x2f0ff0a50e,0x18fb4a3c389,0x18fa7f1c038,0x2e4147d7fe3c4,0x2f0fe9c084,0x2e41483d8eafa,0x2f1642c7ba,0x2e3fd023ec700,0x1794a8a3c0,0x572cd6303f52,0x687e2be8008a,0x5723836f54a3,0x3add71ba1d,0x6cf2f8036784,0x15c53c8a45eab,0xd9d8a5ae9105,0x6cfdfa6b480f,0x10552e3002d9d,0x3addd31285,0x105539aab0d87,0x10547d9ddfe61]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 466 [0x2c2d1a4bcb2da9916da116bbda0220da,0x9da4d9c2d1bda198c2dbada2d2d1a794,0x2208f3d1900d00d91d299b62a6d9d2d8,0x6964d64d67cb209bd1941d41d9999efd,0x91919cb697d77da4419fbcbda97d682d,0xd00da7dd0d991900d00d991919ab00d9,0x9a7d79a979ffda900da9a904d19d0db7,0x98914d89f9f9b7d4ac7d8c7d79a90b47,0x9b7d7a7d087b04a7089f9e2d89489f98,0xa1daa6557d194b1a794493b1a4bfb0e4,0x7940791a74d1a4b190a9a9ffd6a94969,0x1df2d1b74d8874d01d7b0c7d49f2d1a,0x7dd9d984df971924df9884d01d79ae2d,0xb290aba66a2d7d777d849d994d9b746,0xb0e4a79a94a19d7dea3b791a043b79ab,0x922b0a0ad9f90af92d979a94a79a94a8,0x199892b1b7b20ad9f9ab2f90ad9f90af,0xb23b0a03d03d61a046651d991680d116,0xaa90928b89f93b0a089ba0220892b1b7,0xbb09d98a4d3bab203dd1d1a79426a4d1,0x61a90d0a67b16d9d1d890a489d9a4df9,0x907813db4dea1613d1109399bba0d9b9,0x4d90d90d00d0990d90d00d00d19195b3,0x9d9cbdd96bbd1a600d091a1a00d81a6c,0xd4db0d6a10b0d813dd9d98c4d090ed9f,0x1a6a126e4d1aa9092a9d4df93b0a0c4d,0xb1d9d9e4df9bbbbf98e4d3bab2bbde7d,0x69dbd49dbd5b27acbd00ff98d90bd4d8,0x49db6600d3663]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 474 [0x7ae739ce53d1,0x6e0c59874da7,0x3ad0bea4cf,0x2baa05105c53,0x6ce67f21dbdf,0x1794a9e5bf,0x6cfdfa6888aa,0x2f0ff0928a,0x57243b844a2d,0x58840ed624b1,0x3ad2935030,0x2cfe1772f397,0x6ce680fd14c9,0x1796851ea9,0x1189bebbc3fd,0x5723888c8fd5,0x5c6b1ff7e629,0x6cf233b7145e,0x6ce68070c82e,0x6cff4ad276cc,0x6cff4ad2b548,0x5992679199b5,0x6d8b04063cb0,0x57c80854a50f,0x6d8b0479ee48,0x15c47503d88a3,0x6cfe860b431b,0xd9d8b25fd5a7,0xd9d8a5add256,0x6cfdfaa2d48c,0x6cfdfaa31308,0x5723ef5f2f35,0x1defc7eaf8380,0x3add708e31,0x6cfdfa696ff0,0x3ad0be8ae0,0x3adde43fc9,0x6cfdfadd2188,0x3ad1323c78,0x2f10652b67,0x3ad78b43ae,0x2f16be329d,0x6cfdfa6ac109,0x2ce5d4f50c88b,0x572383ea6d23,0x6ce6833d4b12,0x6ce71dd8d416,0x2ce5d42a271b6,0x1795240ea3,0x6df61ba4dca9,0x6cff4ad276f9,0x12313943e0fc91,0x12313943e0f8d8,0x12312d7665521d,0x6e01dc71edb9,0x6e01dc7557a7,0x6cff4ad28524,0x6cff4ad5f2cb,0x6cfdfa689bf4,0x6f5563430132,0x599267916991,0x6cff4acf0e41,0x5992678a8507,0x59926de38c3d,0x57238370c227,0x4acfba7d036f3,0x5723836f01b2,0x3add6c394d,0x2f0ff093d7,0x6d0284054e49,0x3ad0bec446,0x6d0028fdb051,0x5b2dc39aac3d,0x70f0bf4c43e1,0x3cff52cb41,0x3cff52c788,0x3ad0bda42f,0x421d4d44dbd,0x5ddc8b44a29bc,0x5ddc8a79b9412,0x5ddbce6ce8301,0x5ddc8a794af88,0x5dda56b8681b3,0x57c808ff27a5,0x6d0342737f59,0x6d0342737ba0,0x60eae7bc010d,0x6cfe53446ccc,0x6d8b04069002,0x57c80854f861,0x6cfe53621611,0x6cfdfa83ff2c,0x6d8b0420cba0,0x57c8086f33ff,0x6d8b0a79d2d6,0x57c80ec83b35,0x125cbf3b442bd1,0x6ce67f436ed4,0x57238391d733,0x785500441172,0x15c474fe465fb,0x6cfdfa689b82,0x572383914922,0x6d8afdb6ab52,0x57c8020513b1,0x6ce672804750,0x15c4743213e77,0x15c5303f89873,0x6cfe00babe2e,0x572f37a57b9a,0x125cbf2e95926e,0x2ba941436cbf,0x6d0597221aff,0x6ce67f235598,0x6d8b0405cbbe,0x3ad0c06e22,0x1556445bc84d73,0x7afeaeb9dc8e,0x6ce67f209a34,0x2ba9403edeb6,0x5723836f1e5a,0x11c533b3138bb,0x70117069b85f,0x3ad0bfdf90,0x2234d19f3d82d,0x6cffb0a04661,0x5a4ee6a485dd,0x6cff4ad27659,0x59926791570d,0x701170141232,0x5a4e74627a91,0x7011700d2da8,0x5a4e745b9607,0x6092b62e9b0f3,0x6cfdfa6889ad,0x5a4e7ab499cb,0x5723836f0169,0x11c533a45081b,0x2a2d7589c6d27,0x2a2d74bea69d6,0x6cfdfb13f2e3,0x3a92cb9147047,0x11c536d13940f,0x2a2d842cad66f,0x11c533a44ab97,0x11c533a44f771,0x11c533d9dbdaf,0x11c542521e8cf,0x11c533a44ab91,0x11c533a44a7d8,0x11c533a48157f,0x11c532d96122e,0x11b15d7f545db,0x2a2cb8a71eef3,0x1581ed9f48280f,0x2a2d979d42797,0x2a3d9e98d1087,0x16d0445f9c7,0x2a2cc22c6ac91,0x2a2cc22ca167f,0x583d9056689b,0x6cfe860b4301,0x6cfe860eacef,0x2a2d757f115a3,0x2a2d74b3f1252,0x2a2cb8a720141,0x6cfdfa689b5f,0x2a2d757ea3119,0x2a2d74b382dc8,0x2a2cb8a6b1cb7,0x6cfdfa61b6d5,0x2a2cb90c4244a,0x2a2d7519134fe,0x2a2cb90c423ed,0x6cfe00babe0b,0x2a2b40f29fff3,0x6ce67f209a11,0x5723836f0097,0x2202e35f998fd,0x3ad0c06ff5,0x3add6c3a33,0x22039a442213d,0x6e2420ed7c1e,0x6cfdfa6b56df,0x6d000f99bfe9,0x5afec08f8bad,0x414be413d00ab,0x414be4166240c,0x6d5c00d1110b,0x6cfdfa6889fc,0x6cfdfa91ac61,0x5723839ef43d,0x6d034f2582a9,0x6d034f257ef0,0x6cfdfa6889fd,0x706f767c887b,0x706f76a5abdc,0x6eb0d80c19c3,0x6eb0d80c19bd,0x6eb0de8e2527,0x37c51e449de35,0x6cfdfa6889fe,0x6cfdfa91ac88,0x6cfdfa6b5e47,0x6cfdfcdc029f,0x711fcf2f37b9,0x711fcf5baf1f,0x6e0c59872e8a,0x6e0c59872e2d,0x6cfe00eaae2d,0x6cfdfa91ac5c,0x6cf28c3c08e6,0x572f908a7145,0x2ba99927402b,0x6cfe00bad3e7,0x6cf2345ba31e,0x572f38aa0b7d,0x2ba94146da63,0x6cfdfa6888db,0x6d7f3ce99a42,0x57bc413802a1,0x2c3649d4d187,0x6d07b2b311bf,0x6d0290e3de97,0x6e1814244757,0x41f94590b213,0x572f37a57bce,0x2ccf20df8e73,0x2ba9403edeea,0x572388b5b385,0x572708fddf45,0x5726116e9ead,0x11b5c9c892c33,0x6feebfa8889f,0x12887ff6a8b057,0x6df556dda951,0x6df556e1133f,0x3b108323d3,0x11b21d887d334,0x11b74705cf415]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 301 [0xeb2d923dc923db0d5b01b0d13d80d007,0x6a4d70d03d10d49d9f90af92d9f90af9,0xb7b2d9f4d0a23d1d9f4da0df4d1a26a1,0x6a1b293a33d7a32969aa560d0b889f91,0x3805d4a700be1d6a6b08e1d7a30c933d,0x1dc9799ab560d190b05d4b731b833d99,0x933b791a79369350d50dcbda6950d08f,0x68a15d3825d50d15d3c98882989d9498,0xa5515d9aebd10d4902d3ebdcb625d3db,0x76bf98b01d2b0a9da0dac9cb1b7902da,0x1bc9c9cb680b5599898f1d798e1d895,0xd1e20db3b4a6a89aa55c988829c94222,0xadb166a094b3b200030d000109b9600,0xa57a0b35d8f7db9635d1396610f61206,0x632ab145d45dbb1a044915b2589cb12d,0x9c9db098810f349830c350d338b49190,0x12d99ab00d00d0eab00d0e9922168dad,0x12d00d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := decSt W_tab 474 [0x1edae611abd,0x6d5c00ca3f05,0x10649ad0f4227,0x6d5c00d11178,0x1053b60fbbdb4,0x12884532a75758,0x128839652bb09d,0x57275b52ff17,0x22039a4487e9d,0x78784f59cb81,0x1597a4ca25031d,0x3add6c3948,0x6df4d8086881,0x22039a463d75f,0x22039aabcde95,0x6cfdfa689b7c,0x57238391491c,0x3ade10c7d8,0x6cfdf419f4cb,0x220399df9b711,0x220221c5f9317,0x6cfe00babe28,0x572f37a57b94,0x2ba9403edeb0,0x5723836fe432,0x3ad0bfe344,0xd9cfc5ad3fd7,0xd9d46e8f0c27,0xdf08c03217be,0x5c76da088a09,0x6d05b08621a9,0x7239d5ba3422,0x7239d5b34f98,0x5c7f9eb1d0caf,0xdbddc8ecb23f,0xd9cf6657488f,0xd9c1cf6fcdce,0x572fe9464019,0x2ba9f1e30eff,0x2f0ff23e0d,0x6d05b6df2351,0x6d5c012a33b3,0x6d5c02b477ff,0x6d5c0126f9d3,0x6cfdffabdcef,0xa74ddfe44a00f,0x6cf2e51a2016,0x6cfdfc4bef89,0x6cfdfabe715d,0x6ce9fe2d6412,0x6ce71e31c69a,0x6cfea5c4fef7,0x6e23c8208922,0x6d017fc773af,0x6cfe9fcbd637,0x736b70e0126e,0x6e18b8fe823e,0x6cfdfe962c0b,0x6cee3ba16cc6,0x6ceab042a296,0x6d05c40c91a7,0x7b5d40c51f87,0x6cfdfcb9a43d,0x98588fb226f8b,0x98588ee706c3a,0x6f0ede748885,0x70f0bf4c4415,0x6cfe01f6889b,0x6cf234103706,0x2ce5181d51e35,0x2ce3a068d950a,0x11b5c6bc6caaf,0xd9dcefd0443f,0x3a7fba334d5c7,0x3a835e8445135,0x3a8361b0a1737,0x3a8361b10f27f,0x3a83667362b17,0x3a835e8420a01,0x3a835e8420648,0x3a835e84573ef,0x3a835db93709e,0x3a7ef56c50a49,0xd9cce4e07f53,0x1b1e327fb82d31,0x6fee2de7180f,0xd9cce51aca3f,0x6de90aa82959,0x6de97caffb8f,0x20a5f993ec50d,0x6fee3a5b6604,0x6cfe860b4324,0xd9d8b25fe651,0xd9d8a5ade300,0x6cfdfa68dbdb,0xdbd214ce38b5,0x6fee3a5b97d5,0xd9d8b2bc234b,0xd9d8a60a1ffa,0xd9cce53d0ee9,0x6cfdfac518d5,0xd9d8e52b119f,0xd9d8e52b5d79,0x1df5aab501f5f,0x11b233bb8352f,0x75d43c7aaf,0x75d43cc689,0x6e34aad3e113f,0x11b5dffb98a7f,0x11b5c9c412dc9,0x11b5c9c412a10,0x11b5c9c3dbc6e,0x11b73eb0fd159,0x5c7fa837196a7,0x1defe14efae87,0x6e2ee16dda067,0xd9d9d001738f,0x5c9ff1b0a60f7,0x6f1081638ba7,0x6fee3a5b65e1,0x6fee3a5b6228,0x6fee3a5ecfcf,0x6fee2daccc7e,0x6cfdfa688a03,0x5c7f9eb1cd8dd,0xdb21fb921407,0xa5f2702d68c47,0xdf4390e20667,0xc9ce41a58d70ad,0xda2aeb49072d,0xd9cce4e07ec5,0x6d5c00d111d1,0x11b21a5ec5b07,0x1df3742b099e7,0x6cfe860b4307,0xd9d8b25fb09f,0xd9d8a5adad4e,0x6cfdfa68a629,0x1df3742b0e5c1,0xd9d8b2ec2243,0xd9d8a63a1ef2,0x6cfdfaf517cd,0x11b5c706c67fb,0x11b5c69edb047,0x98eacee80b,0x11b21a5ec5748,0x6cfedeecc453,0x11c533a44ab87,0x3a835e84209f7,0x11b5c69edb057,0xd9cddc6c554f,0x11b5c69724596,0x11b5c69725f28,0x11b5c5cc3c97e,0x11b15d7f56329,0xd9cce5587fc7,0xd9cd70833927,0x6e327449e8bc7,0x75a17119af,0xd9cce4e09c3e,0x7594bf165e,0xd9cce4e09c49,0x2f0ff0b009,0x11b5c69edfc31,0x11b5c6972912b,0x11b5c697242c2,0x11b5c5d503b22,0x11b15d881d4cd,0xd9cce558cba1,0x6e327449ed7a1,0x75a1fd8b53,0x75954b8802,0xd9cce56d0ded,0x2f107d21ad,0x11b5d87178fbf,0x11b5d8792facf,0x11b5d871e6b07,0x990a8bf053,0x11b5c69edb051,0x11b5c69edac98,0x11b5c6975b025,0x11b5d4147e77e,0x11b16bc798129,0xd9cdc964ba73,0x11b5c6cd90def,0xd9cddc6c5549,0xd9cddc6fbf37,0x58eddc5a6839,0x11b5c697245c3,0x11b5c6972540c,0x11b5c6975c1b3,0x11b5c5cc3be62,0x11b15d7f5580d,0xd9cce4e09157,0x11b5c697241e4,0x11b5c696edd29,0x11b5c5cbcd9d8,0x11b15d7ee7383,0xd9cce4d9accd,0x11b5dccf17d3f,0x11b5c6315e10e,0x11b15de477ab9,0x11b5c6975af64,0x11b5c6315df6a,0x11afe5cad56bf,0xd9b569989009,0x11b1b3fc0ae99,0x5723836f16a7,0xdb2ea73c625f,0x5ddc9d26ad07f,0xdbde61413c37,0x6f0f6a1742c7,0x6fee3a5b65d7,0xd9d9d001a58d,0xdbdeece760a7,0xd9d9d0017399,0xd9d9d0016fe0,0xd9d9d004dd87,0xd9d8a5ad90c9,0xdbddc8ec7e6d,0x6f0ede748859,0x5df1d8c0074c7,0x6cfdfae08a33,0x70f0bfc444f7,0x5ddc8b4c58601,0x5ddc8b44d85d5,0x5ddc98c1fbd2e,0xe1c9fcf0b0d7,0xdadb44770b77,0x789b923c69b7,0xd9d8a5ad9134,0xd9e27db1b73f,0x6f0ede74884c,0x3bfb1183a0,0x23ff3fc922d,0x5724619a3857,0x6cfe860b4393,0xd9d8b260b3d7,0xd9d8a5aeb086,0xd9dad442b781]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelNA s15_T 6 s15_d_6_3 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 355 [0x1a7946796912d0a2b0a9b89f91b7b20a,0x8296a990bc949a9a9db68a00d38b3b79,0x6939ba8855dea2b500aba66a255dc988,0x920098840f92d0cdb1d40f332a6830f,0x3d22d9953d344634349350d08d9950d1,0x3dea65d00d00dea28d2e00d18d091885,0x80b1b28d85dea6600dea75d6600d0b66,0xc490b63d16665d6600deb700d1cd32d1,0x2cd309349a95190444db384b18dea500,0x9919d93cd500c2138d092cd890a3cd44,0x8d9951d148d1932d19932d222d03053d,0x8dea50fba6a5b05cd0074cd222099194,0x2b7cd6a5b0c9fb65d887cd7afb03acb2,0x75d88dba5b0881b94fbaba063d4a74a7,0xd4a0a880b73d66a266873d4b3b25a98d,0x9a4fa8d4cdc1d097b50f895d0afb285,0x6a7bfb01978d49732d80b8b8d8888b8d,0xf17b7cd097b6cd2ba66a4b7a5cd0ba6a,0xdb5d32d88d0a5b68d168cdfb658d7b94,0xccd1966b0990b888b8d5ba8d9b0928b5,0x8989f983d79a9a95b7948d8b6e8d8b21,0x83d89f983d8b09]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := decSt W_tab 474 [0xd9dad446216f,0xd9d8a5ad906f,0xd9d8a5ad9136,0xdadb43fba071,0xdadb43fb9cb8,0xdadb374d070e,0x24bbf9bab9049,0x76337393de,0x763374d5a3,0xdadf94819bdf,0x141bf91af9f,0x7633739381,0x7633738fc8,0x7633702226,0x75a170fc65,0x13d6f0f1e29,0xd9cd7d354b3c,0xd9cd7d38b8e3,0xdacf76800882,0x583d90567acd,0xd9cd7d31d459,0xdacf7cd22b2e,0x583d96a89d79,0x235e524b209df,0xd9d8b30afd07,0xd9d8a658f9b6,0x6cfdfb13f291,0x6de90c394543,0x1defcfda365b1,0x1defcfda361f8,0x1defcfda6cf9f,0x1defc7200abad,0x6de90a6dde40,0x2a2d757f1031f,0x2a2d74b3effce,0x6de90dd13c7f,0x6e2ecff915791,0x6e2ecff94c17f,0x6e2ec73ee9d8d,0x6cfe860b4487,0x6cfe860b51cc,0x6cfe860ebf73,0x6cfdfa689b81,0x6de90a6df042,0x58260ebc58a1,0x6cfe8607dae9,0x58260eb57417,0x6f90b2e6fe77,0x6f90b2ea686f,0x6cfe00babe2d,0x6de910c012ee,0x5826150e7b4d,0x5723836fed39,0x6de90a6dddf4,0x20a5f2d4eda93,0xd9d8b27b0961,0xd9d8a5c90610,0xd9cce4fbf4ff,0x6cfdfa83feeb,0xd9cceb54fc92,0xd9d8ac220d46,0xd9cceb54fc35,0x6cfe00dd0621,0xdb21c8ca06d1,0xa5f26d00e7f11,0xdb21bc1b7ff2,0xa5f26c35ff832,0xd9b569bad83b,0x6ce67f42e227,0xd9cce4e09131,0x5723839148ad,0x6cfdfa689bd5,0xd9ccde91d50e,0xd9d89f5ee5c2,0xd9ccde91d4b1,0x6cfdf419de9d,0xd9b55cf7b0b7,0x6ce6727fbaa3,0x7b8bc50542a7,0xd9d8b25a9391,0x6cfe06196cc3,0x7b8bc508ac9f,0xd9c11dcfb50c,0x572f37a62757,0xd9d8b5cd36ff,0x1b5f7b72d05efa,0xdb21c8cd70bf,0xa5f26d011e8ff,0xdb21c26da29e,0xa5f26c9b21ade,0xd9c11dcf0ab3,0x6cf23357149f,0xd9cceb32b3dd,0x572f37a57b25,0x6cfe00babe81,0x67611cefbcb19,0xe051e34e8ed7,0x2ce5181d51e09,0xe59972be9fae,0x22422d094f544e,0xd9d8a5a84bbe,0xd9d8ac00e5b6,0x6ce6848625ea,0xdf4f45007e1e,0xd9d8a5ae062e,0xd9d8acf9f9d2,0xe051d69ff57e,0x226db300b2838e,0xd9d8a89c5afa,0xdb21bc1b6e45,0x2ce3a068d2f3f,0xa5f26c35fe685,0xd9d8a5af3f18,0xd9e2aa242cce,0x3ad0bf52d8,0xa5f03874ae5d3,0x2ba9403ede41,0x675fa4d61a71f,0x5723836f1de5,0x6d5e16022e78,0x109169df324fd,0x6d000f99b87c,0x6cfdfa689c3d,0x70c1bc181222,0x5afec0667a81,0x6d000f964199,0x5afec6b89d2d,0x74f9822519353,0x3a7fb5708be38,0x3a84d5d2d92bd,0x3a7fb570f9980,0x3a84d69df960d,0x3a7efef19c811,0x6cfef1f45f29,0x3a7fb2440c37c,0x3a7fb17922dd2,0x3a7ef56c51cc1,0x6cfdfa689bb7,0x3a7ef56be3870,0x3a7fb243d4c99,0x3a7fb178b4948,0x3a7ef56be3837,0x6cfdfa61b72d,0x3a7ef5d173f6d,0x3a7d7db7d1b73,0x5723836f00ef,0x1053bcce4d787,0x105534e7ef9a7,0x1060eef66f069,0x6cfdfaa2d46e,0x6cfdfaa2ee00,0x5723ef5f0a2d,0x6e0c59c15fd9,0x6ce6eb2bfa90,0x5723ef7a62ef,0x2c711a994e5b,0x6d080534b9a0,0x6d080b8dbb48,0x572376cf2bbd,0x57f7053957f1,0x2c710dd626d7,0x572376ce21d4,0x572d949e70d5,0x61552133b86d,0x5c6b8b7d96bd,0x6cfdfac56c1b,0x2f104d75fb,0x414be413d53ae,0x2343fde6a1a,0x6d5c00d1645d,0x6cfdfa68dc03,0x6d5c016484d9,0x6cfdfafbfc7f,0x3add6c8c9f,0x10552dcd721ab,0x6d5c00d1645f,0x6cfdfa68dbf7,0x1053b6196031d,0x572384094635,0x2f0ff0e5d7,0x3add71fccd,0x3ade031a8d,0x3ad151173c,0x2f1084062b,0x2f16dd0d61,0x179542e967,0x99d4559420817,0x7723781f0ea5,0x13229376f49015,0x414be413d00ad,0x414be419990a8,0x572383d2615d,0x6d5c012da157,0x6cfdfac518fd,0x572383d260d9,0x99b4bf6d3945f,0x99b4bea21910e,0x99b4029547ffd,0x6cfdfa6889bb,0x572fef9f41b5,0x3ad1138e1d,0x2ba9f83c109b,0x99d4559423a15,0x6f032a560d39,0x5c9ff1b0a92f5,0x414be419990f9,0x2343fde1719,0x2f104d2355,0x6d5c00cad4ff,0x6cfdfa624ca5,0x10552dc3d71d1,0x6d5c012da159,0x6cfdfac518f1,0x1053c0c5eea01,0x57242ed22d19,0x2f104d22d1,0x99b4bf73024ab,0x99b4bea7e215a,0x99b4029b11049,0x6cfdfac51a07,0x3addcc498f,0x6cfdfac52b4d,0x2f104d352d,0x3add696ab3,0x3ad0b76762,0x6cfdfa624c71,0x2f0fea5651,0x6cfeac1dea65,0x2fc1a5f445,0x6ce72a83c66b,0x18400bd04b,0x57242ed22d01,0x3b148b0da7,0x102b185a8f7,0x3b103b25ae,0x3b103b3f40,0x3b1037d19e,0x8d230b3bcd,0x1defcb17b0b55,0x10552e3293ec9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelNA s15_T 6 s15_d_6_4 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 405 [0xa8f8d7ea00dea770adb1166a1a090d01,0x14939eaeae8d6ecdea66dcd66ea793de,0x649788809d390bdcd80f7ea70f18c4f1,0x9d6fcd6b16c5d64929d609d394bf8d39,0xb93d4a1bb490b80b19d4b3ad9eaea83,0xf999941698b491b0b809d8e5d49d5d39,0x990f998ca3150d29b0d554b59038de4,0xad9c9c990f6829111c94415cb4c92db,0x94a791a4a30e4a89d96b893899b7b909,0xd9749d849d791a793798a00d6b00d301,0xdcb7a3083a20d7a329ca89d9a3d89389,0xb3d4b733a8b3d4a704a59d1a7940a9b3,0x589fb790dd794db363d959dc974c9d9,0x64669d69d126516f90a43fb795b230dd,0x5f791a79379eb1a79f4f790dd4ea798b,0xdd26f4f07989d905f8935b898921dd90,0xd20d7a307a89d91dd89389d921dba491,0x1a794263ddcb7a320b892dd3b0a0892d,0x90a469dd982dd0a3d983dd3bab20a4dd,0xd99ab00d00d1eab00d1eab00dd94dd8,0xd50d00d9bd0d9979dd0d1e9953d0e9bd,0xd0e00d8a00dd0d50da0f00d3d0d80e00,0x65d9999c0f199988f5d8ac3d00d38a79,0xd12dd0dd0d10dd0dd0dd0f998a0f399,0x22d110d2bf5dd0d31]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := decSt W_tab 474 [0x1df5a8b931368,0x10553d3d2ee75,0x11b21d83fe744,0x11b73eb0fe3d1,0x11b21d83c672b,0x11b21d8359525,0x11b73eb08ff80,0x11b21d8359518,0x11b73eb08ff47,0x11b21d8921fcf,0x11c6ac25a17b7,0x11b73e4b00153,0x6d5c00d1112c,0x1defcb2786d24,0x6d5c00ca3f26,0x3b10344688,0x1df4eb7955097,0x10757ff829cab,0x10757ff7bcaa5,0x2343fde16fd,0x10552dc3cdc83,0x2f0ff09285,0x414be413d12e0,0x2343fde294c,0x2343fe196f3,0x414be478f3001,0x414a6c5f50de0,0x2343fdab269,0x2343328af18,0x2f144755ed,0x3add6c3aac,0xeb4f326ed3777,0x6d5c00d1238f,0x6cfdfa689b35,0x6d5c00ec876d,0x6cfdfa83ff13,0x3add6c4bd1,0x6d5c0d9e8ab1,0x10552dc5f243f,0x10552e2b82b75,0x6d5c00d12391,0x6cfdfa689b29,0x10552e2b82803,0x1053b611e05b1,0x5723839148c9,0x2f0ff0a509,0x6d5c00d18b30,0x6d5c00d18b3f,0x6d5d3181608b,0xa33a10b735d07,0x6d5c07235c67,0x6ce67f20b229,0x1053b60fbd725,0x6cfe00bb1a43,0x6ce67f20f822,0x6d60449ac3e7,0x6d5c0126c600,0xa74ddfe446c3c,0x5723836efe87,0x6d5c00ca5b01,0x10554b850580f,0x6d5c01ac834d,0x3b1034c08c,0x6d5d317a8e85,0xa33a10b735958,0x6d5c00caa127,0x6d5c00caaa69,0x6d5bfa827d4b,0x6ce6727fd30d,0x1053b545af809,0x6cfdf41a3b27,0x6ce672801906,0x10552dc3d3df9,0x3ade10c80d,0x3add6936db,0x3ad0b7338a,0x2f0fea2279,0x6d60449ac038,0x10552d5f503f1,0x2ce5d8218d1f8,0x1053b545adff7,0xa74e9cbc012f8,0x5a5bbf21678,0x572376ceda45,0x6d5c00ca3f07,0x6cfdfa61b69f,0x10552d5f5007f,0x1053b545ade2d,0x572376ce2145,0x10552dc3cdbff,0x2f0fe9c07f,0x6d5c0723463d,0x6cfe00babdd5,0x1054715323829,0x572f37a57b41,0x2f1642c7b5,0x6d5c0126c9ef,0x6ce7234f527b,0x1053bffb3b6cd,0x2ce676d2b6c27,0x2ceaf883da67d,0x6ce67f2099db,0x2ba9403ede5d,0x1794a8a3bb,0x2f13687f49,0xa74ddfe446c3d,0xa74ddfe47670f,0x2336f8c5254ee7,0xa74ddfe446c65,0x6ce67f215111,0x2ba9419244b1,0x6d5c023231a7,0x1053b60fbdb14,0x5723836f4a84,0x5723836f4a90,0x8d1cab6a3b,0x5723836f4a59,0x1053deed237fd,0x10547152b7b28,0x1053b60fc0759,0x5723836f4be1,0x5723836f4be2,0x572dc7667e3d,0x11b1878cc8768,0x11b15d7f54635,0x6d047323ced9,0x6d009b3fdcec,0x6cfdfa689bb9,0x71c44db78982,0x6d009b3c6609,0x71c44db0a4f8,0x6cfe00babe65,0x6ce67f21ec8a,0x3add6c39ff,0x706f767c88f0,0x706f79047a40,0x706f79047b04,0x3cb97fb614,0x706f767c9ab0,0x3cb97fc7d4,0x706f7cceb7d1,0x6ce67f209700,0x7071528c96c0,0x3cb97fb637,0x3cb97c50f1,0x3ad0b6d268,0x6ce874ba6140,0x3fcc9c8669,0x3fcc9c82b0,0x6cf23372838e,0x6ce68070a326,0x6cfef1f45f7e,0x6cfef1f47910,0x58eddc5a85cd,0x11b21a5719c1e,0x11b2198c30674,0x6cfdfa68a678,0x11b15d8254df0,0x6cfdfa989112,0x11b2198f25ec8,0x11b15d8254db7,0x11afe5ce430f3,0x1defc7eaf5e78,0x3add7056a5,0x6cfdfa693864,0x3ad0be5354,0x3add9faef9,0x6cfdfa9890b8,0x3ad0edaba8,0x2f10209a97,0x3c40eb74df,0x3ad746b2de,0x2f1679a1cd,0x6cfdfa6a39cb,0x6cfdfabe413f,0x3add6fc494,0x2ce5d4f50c877,0x572383a5dc53,0x6ce68242e246,0x6ce71dd8af0e,0x3ad746b13a,0x2ce5d42a24cae,0x1794df7dd3,0x6cfdfa68d8a1,0x6f9033f696e5,0x6cf3442ef086,0x5730487d58e5,0x2baa511a27cb,0x3bc849d6a3,0x11b21a5714c85,0x11b21a570eca0,0x11b21a73fbdb4,0x1defd698c81d9,0x1defd698c7e20,0x3a7fb2440b0f8,0x11b21a570ec68,0x6cfef1f45fab,0x7bde0aa0ba21,0x6e0c5a095e4d,0x6cfef1f46df4,0x6cfef1f7db9b,0x6cfdfa689c03,0x6eb0d80c1252,0x58eddc5a7ab1,0x6cfef1f0f711,0x58eddc539627,0x58ede2ac9d5d,0x57238370dded,0x37c51e419ec33,0x11b21a571ef70,0x11b2198c359c6,0x11b15d7f648b5,0x6cfdfa689b5c,0x11b15d810bc18,0x6cfdfa83ff3a,0x11b21a58fd041,0x11b2198ddccf0,0x11b15d810bbdf,0x6cfdfa83ff15,0x11b219f36d426,0x11b15de69c315,0x169cd457454232,0x11afe5ccf9f1b,0x6ce67f42e251,0x5723839148d7,0x6cfdfcdbec71,0x11b5c69724188,0x6cfe00bb6279,0x6ce67f214058,0x11b15d7f54589,0x6cfdfff74558,0x11b21a571666c,0x11b15d7eedee9,0x800b9385c718,0x11b15d1a70169,0x11afe500cdf48,0x572376ce8add,0x6cfdf41a835d,0x6ce67280613c,0x11b2308f02440]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelNA s15_T 6 s15_d_6_5 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 484 [0x600dd3d00d889d00deb74a494979d06d,0xda9a9d192ad0fb9c0f4b5dd49f5d6c3d,0x54916d16d791a7947906d0e79e0f79a9,0x971d8934a4971d3b791a7930e3b790dd,0xb3a20d42d353adb4a7942d4b54a4a89d,0xb1b7b24b1a79449a0d83b1a42d3491ad,0xdeb56dd0e00d04a4971d3b791a793892,0x72ddf9c9d01db9d2b42da97ddb9d797d,0x5adbfb6e3d0e3d6689826d40d5d9dd9d,0x89da979a98b6a98dd49a9a926b91b895,0x9d792a9a9d3d0e798dde9d79a94b1979,0xdd1a7dd36964936d8a6dd349d5f0c66e,0x3d9dd887bb9d498b4946d1a7946936d9,0xf49cbdb4971d791a79359d46df9da0db,0xd40d3e9d988b26d40d79a3d5f0cf0ff0,0x9d9f9d8940d414b9f969d460d6d97bc9,0x10ed9d0d49aad0d894b6b189d9498934,0x791a7943b790e698cf898940dd98bd9d,0x194a4a7901f791a7947901f499cf0e3b,0xa1aa93b791a794493b79496b4a79a949,0xf111f4b1a79449a0d79793b1aa90b491,0xcd059a74a731da0d61a11f1c919b0d11,0x31fa0f21f3a0ad7a3297abdd79d15f05,0xddc3d8866d7a307a56dc90ad6a1b296a,0xdd6cd1b76d4a70f5dba2b66d6a6b06ac,0x7351f3a4b2b0ad9937cd9951f19992bb,0x93b21f358d3195dd1929b0f193b76d4b,0x1f19998cd31dc931dd0f3ad19c0f3ad9,0x8d0978d190b1adc97994adc931d3b3b3,0x5f4975addb605ad5830c6165ad673d19,0x95f920d001d79a92a4973b4a50d706d1,0x56d6a3b2d3d089dddd200afb207c98]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := decSt W_tab 474 [0x11b219273aca2,0x11b15d1a69b91,0x11b21a56d880e,0x11b219273aafe,0x11afe500c7797,0x6ce6727fbacd,0x572376ce2153,0x11da81183044d,0x11b0a10e3d193,0x6cfdfd87566f,0x11b15de47dccf,0x6ce684bd002a,0x11b2198c2cd0e,0x6cec4629e9ee,0x11b0a10e0c7eb,0x3ad0c0ad16,0x169cb11b302fd3,0x2ba9403ede6b,0x6ceb08c7971e,0x711fcf2f304c,0x711fcf329df3,0x711fc2809aa2,0x6cfdfa689c05,0x711fcf2bb969,0x711fc8d2bd4e,0x6cfe00babeb1,0x3ad0be6224,0x6e0c5983b91c,0x6e0c4cd52372,0x6e0c4cce3ee8,0x6e0c5987d2f2,0x3b6f72f92e,0x3b6f6f8b8c,0x6e0c59885a21,0x3b6f723f0f,0x6e0c598726c0,0x3b6f724cfc,0x3b6f6edf5a,0x3add6fb999,0x6cfe00bab877,0x3b6f67fad0,0x3add68d50f,0x3ad70fd71b,0x2fa8454ca8,0x6cfe92dc26a1,0x6e008c237640,0x6e00927c7d76,0x791cda94244c,0x41693cc9a0,0x6e0085b955f2,0x802ed5f067ef,0xb22f6742950ff,0x6cfdfb13f2b4,0x5730819e67cd,0x2baa8a3b36b3,0x6cfdfa627736,0x1def0b12d88a7,0x6626c3b90435,0x3ade1b234b,0x2f109c0ee9,0x3add699549,0x3ad0b791f8,0x2f0fea80e7,0x3053a51a5d,0x18d20af663,0x5726d605dc4f,0x6cfdfa689b30,0x6cfdfa83ff0e,0x3add6c4bcc,0x1defc7ece24e1,0x1def0b14f107f,0x1def0b7a817b5,0x6cfe00bb1101,0x6ce67f20eee0,0x6cffd6789740,0x6d086ac4d420,0x1defc7f53cf98,0x6cfdf41a31e5,0x6ce672800fc4,0x1def0b12d20f7,0x3add6e57ca,0x6d052b38fb58,0x3add692d99,0x3ad0b72a48,0x2f0fea1937,0x1def0aae4f031,0x1ded9294acc37,0x572376ce21a0,0x2f11cd1a69,0x3add6d3f4b,0x6d038849fb7f,0x738eb347459e,0x6d02b6d0c4d7,0xc94f459bb811e,0x6cdaf12cbbf2,0x5717f57b2451,0x2b91fe17f337,0x4154f9d3d3c3,0x6cfdfa689ca2,0x6d03884a0e03,0x738eb3698e06,0x7bf58ec9a99d,0x42f2cb3409,0x6d02b6d0d75b,0x6cfdfa689c07,0xc94f459ddc986,0x3add68d4b9,0x3ad0b6d168,0x6cff2b18ea8f,0x3ade10cb91,0xa33a0d8ab4fd1,0x6cfe00dd1c4f,0x6ce67f42fa2e,0x57238391628d,0x6cf272c6de12,0x572f77154671,0x6cfdfabe5004,0x6ce71df407d0,0x2ba97fb21557,0x6cfdfa689b0d,0x107dfd9a0132dc,0x6cfdfa841af7,0x6ce6b1fa6122,0x5723b648c981,0x6cff2b344e6d,0x6cff2b157cdc,0x3ade10da5c,0xa33a0d8ab5e9c,0x6cfdfa846a51,0x6cfe3394055b,0x6ce6b1f9e33a,0x5723b6484b99,0x6d038e9fa204,0x6cfe339454f9,0x6ce6b1fa32d8,0x6cfdfa83ff20,0x6ce6b1f9cd02,0x5723b6483561,0x6cfe3393ef6e,0x6cfe3393ef62,0x6cfe3393ef7e,0x6cfe3393ef22,0x3b09e90a12,0x6cfe3393ef21,0x2f491bf901,0x6cffaa099dfc,0x2ce5d4f50d73c,0x5723b6483387,0x7005af626500,0x2ce5d42bda570,0x6ce6b1f9cb27,0x17c781d507,0x6cfdfa83feef,0x5723b64831b9,0x5723b64831ef,0x5723b64831bd,0x57238391c0fb,0x2ba97fbc5e43,0xb2301a9505023,0x6cf272d1b002,0x572f77201861,0x572f77200403,0x6d0290bacd6b,0x6cf272d1cf7c,0x6cfe9f72c613,0x2ce5d4f5444e3,0x572f771f8d83,0x6e1814169f96,0x2ce5d4916aca6,0x6cf272d12523,0x2388592f03,0x6cfe00dd0625,0x572f771f8bdf,0x572f771f8bf0,0x572f771f8bb9,0x6cfe9f733abb,0x572422270c51,0x5a42b3956981,0x2ce5181d53081,0x6ce67f42e22b,0x2ba97fb8eed5,0x7005af9ca759,0x6e1814ee9ea6,0x3ad80a2016,0x2ccf2101d6db,0x2ce5ef24335c1,0x5f368675a61bb,0x2ce3a06af779b,0x2ba97fb8ef0c,0x2ba97fb8ef07,0x6cfdfbc9a931,0x637153cabe01,0x572708d4ce19,0x572383916683,0x572611458d81,0x5c6b193b8b71,0x6cf234395ab6,0x6ce71dd23f2a,0x6d8b03fe8338,0x5fffd7b6abcd,0x68bbd49133eb3,0x6cfdfa68893a,0x5723836f00f6,0x6cfe019cfc69,0x6cfe00bab879,0x6cfe00bbfc24,0x6cff2b19522b,0x6cff2b156e49,0x3ade10cbc9,0x6cfdfa6a0069,0x6cfe019d182f,0x6cfe00bad43f,0x3c016df2ee,0x3040a0e1dd,0xa33a0d8aeb9bf,0xa33a0cbfcb66e,0x6cfe00bbfc33,0x6cf233803a5e,0x6cf233803a1e,0x572f37cea27d,0x2ba9406b7163,0x6cfdfa6888e5,0x5723836f00a1,0x2f0ff092c5,0x6cfe02c063dd,0x6ce6812641bc,0xd9d8b258c0f9,0xd9d8a5a6bda8,0x6d023e35a55f,0x6761d8fc8dc1e,0x67611cefbcb0d,0x675fa4d61a713,0x6cfe03798475,0x6cfe00bd11e3,0xb2301a9496b99,0x6f9033ef7593,0x6cdad17a859a,0x5717d5c8edf9,0x5bc687b5e021,0x6cfe00bca2cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelNA s15_T 6 s15_d_6_6 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 422 [0x91b5993ad99d4b29851f01d79888866d,0x88296a990bc9dbc9c9cb689b6b94ad1c,0xd4a34a3b00d4a4af8d7792b554a9ac98,0x3d80dc99986dc9399c5dc90b3b4a8a86,0x74a4a6ad4a09d773b80d6ad3773bdcd1,0xd50d8bc90b96d17c9fcd80d3b4a896d6,0x1b96d16a0d86d6629de93a87ad373a19,0x9df0d999970d0b7ad3670d70d8a8ba0d,0xa909b0d96da9661a794649f0d8edd313,0xdbada09ad20d1b10da3b85091a70d61a,0x18a6dbada252d1a7942a6dcb1b12899a,0xb57979fdd02949d952d89da4d989adda,0xb679bb6969a9d5199ad8b6d61f79b6de,0x1ab6d1691ac6d1ae0f3b79c6d853b79d,0xb61f496916ddb6d6d1a794db8b61aaad,0x971f5569089d949894ab49890a8aad80,0xd3b80d00d380d80d00d80d0b4b560d6,0xd300d00d4b1a79423b1aa90921919d,0xd79e6d79a99a81f70edc9ca1980ed50d,0x1ed6a7aa90797988321c6900d6dd6b00,0x70ddb4aa962d1a20d79db8b6a7abad4a,0x93a20d20dcad1950d62da0d3b4a7962d,0xbe6db0d119b0db0d2b5f988b3a62dd9c,0xb619e3d6db60b6a89d9d89aac9f6d894,0x7d0919dad2949b907d69dade3d6696d,0x1db091917d10d4981f310d17d160ed36,0xdb09309892b1b7b217d89f9f920d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := decSt W_tab 474 [0x6d0290b3e8e1,0x6cfe00bd13bd,0x6cfe9f6be189,0x6e1807537812,0x4154da16cb7b,0x6cfe00babdb9,0x5717d5c86188,0x3ade630f38,0xa8aacbabc42e8,0x5b17009bfd8,0x2b91de629ed9,0x3ad1923a68,0x3c99bf48a8,0x2ccf143eaf57,0x6ceaafe2ade8,0x6ceeaddcb890,0x6ce67f2099bf,0x2b91de61c4a4,0x794bd10f9338,0x6388d55dfb97,0x1c6493719d9317,0x17352945cb8659,0x17352939198308,0x6cfdf44dc563,0x6ce672b3a342,0x6cdad25c40de,0x5717d6aaa93d,0x2b91df477823,0x2420eeb740f1b8,0x572bbedd243f,0x6d04b8f378f9,0x572a3ba7bf37,0x34187e1091,0x1c96e3ee70,0x72168d044482,0x5c539152ace1,0x30cd99ef7bc7,0x6cfdfa61b724,0x572376ce21ca,0x2f0fe9c104,0x1760a36fafa137,0x107dfd99fdbbf9,0x107dfd8d4bb8a8,0x5a94f92a9615,0x5717d6daa835,0x2b91df77771b,0x2436b1b2f28958,0x6d02c37bf621,0x5fffd7afd9c7,0x6f9034f3f8b4,0x7057ee93bc22,0x5a94f2e22481,0x68bbd3c725f97,0x6cfdfa61b734,0x572376ce21da,0x6cff2bf440fc,0x6cff2b15e48c,0x3ade11420c,0x6cfdfd19a791,0x6cff970c621b,0x3ade4b1901,0x3ad19915b0,0x2f10cc049f,0x6cfdf419f523,0x6f1a9f3ac758,0x5957a3892fb7,0x3add68d511,0x3c016720e8,0x30409a0fd7,0xa33a0d8a7e7b9,0xa33a0cbf5e468,0xa77d00e1617,0x944343a876b3d,0x6cfdf4e0cbf3,0x6ce67346a9d2,0x6cfdf671cc2d,0x3add6a18bc,0x6cdad1a32086,0x6cdad1a32046,0x5717d5f188a5,0x2b91de8e578b,0x244c74aea420f8,0x572bc53625e7,0xa77d00ab1a9,0xa77c358ae58,0x94434343f7791,0x9441cb2a55397,0x6cfdfa61b6df,0x572376ce2185,0x2f0fe9c0bf,0x3adf6e8075,0x3ad2bc7d24,0x773aed039368,0x6cdad2368ad2,0x6ce6738ef7e4,0x4560ddd2a0,0x6d023e2ed359,0x6761d8327fd02,0x67611c25aebf1,0x675fa40c0c7f7,0x6cf2334ccd82,0x572f379b35e1,0x2ba9403804c7,0x572376ce9977,0x519e20d8949d7,0x9b10324ff4597,0x2b91de6533db,0x5717d5c86183,0x3ae027a10d,0x125cbf3b40c3b9,0x6cdad17a8774,0x5717d5c8efd3,0x3accca54b5,0x2f0f4c0ce1,0x571c92265861,0x6cdad17ae054,0x5717d5c948b3,0x6cfdf41c32c7,0x5b50ffb33581,0x5717d5c8d99b,0x6cfdf41bc3af,0x519e2074171f1,0x6cdad17aa514,0x6cfdf41c34a1,0x9b1031eb76db1,0x572376ce24d1,0x2ce5d4f4d6059,0x5717d5c8631b,0x6cdcc6e73682,0x715a80333382,0x2ce5d3c538522,0x6cdad179fabb,0xbe702049b,0x6cfdf419dea1,0x5717d5c86177,0x5717d5c8614d,0x5717d5c8617c,0x5717d5c86151,0xc696e68b4b258,0x572376ce86f3,0x5a42b38e84f7,0x2ce5181ce4bf7,0x2b91de61c46d,0x2b91de62cb49,0x2b93d3d26dc7,0x1630056cc66788,0x2b91de62ddcd,0x3acc900cd0,0x30118d1e6ac7,0xc696e5bff4aa8,0x2b91de622a33,0x5f3685a973a37,0x2ce39f9ec5017,0x572376ce22f7,0x2b91de61c4e0,0x2b91de61c469,0x2b91de61c498,0x2b91de61c49f,0x6125abb68457,0x1776666b6138d7,0x572376ce3ec9,0x6154aeeac897,0x1ca5dc64b259f7,0x572376ce3ef8,0x1cbb9f6063f197,0x572376ce3eff,0x5c6b1934a6e7,0xb23019c9e3a4e,0xb22f5dbd1293d,0x2ba9413fff1b,0x2ba9411a4745,0x6cfdfa68893c,0x5723836f00f8,0x5db435fb8bdd,0x4154eec77e3f,0x248dbda1bc557f,0x572f3afb2351,0x6cfe00babef9,0x572f37a57c65,0xb23030ccc0baf,0x6d089d904f07,0xb2301a2f06f7e,0xb22f5e2235e6d,0x6cfe00babe6a,0x5bc694574841,0x519e213e2da11,0x4154ee1f81db,0x6cfe00babefa,0x572f37a57c66,0x6cf233578b23,0x4154edf9ca05,0x24b943991f84bf,0x5737a5c044cd,0x6cfe00babe6c,0x519e213e24d8f,0x572f37a57bd8,0x6d08aa425257,0x6cfe00bdd099,0x7564d351f01e,0x57359d3dbcfd,0x6cfe9f72b3e7,0x6cfe9f732a0f,0x3add701d3f,0x58551842bf8d,0x2ce518827532d,0x6cf2335714a3,0x4154ed1e6105,0x3ad71180a0,0x6cf2362de23e,0x45d488da4b53,0x6e1813f4fa1e,0x3ad7107b8e,0x6cf23417124e,0x6e1814cfc02e,0x3ad7eb419e,0x26176d04bb3f3,0x6cf236494f5e,0x6cf7ae121756,0x2ce45bac3aa13,0x6cf2335714ce,0x6cf2335714da,0x4154ed1e612b,0x4154ed1e6130,0x4154ed1e613c,0x6d008e9134bf,0x2f1972b605,0x5f9616d3476d,0x619b3a12362d,0x572f37a598f4,0x5be9d6bdf26d,0xa8aa0f9f603dd,0xa8aa0f9f60445,0x6cfdfa69a1ee,0x5723844a6b13,0x2ba99904f7c3,0x6cfe01b4f2db,0x3add702e21,0x6cfdfabe41c7,0x2f173cfc81,0xc69629b390b9d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelNA s15_T 6 s15_d_6_7 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 304 [0xd2ed1a7942db6a9a909a9827d7a8a19,0xacf66a83ed25f1ae6d16960bead2b50a,0x8521b79fad2b4bcb2a9a949a9079a949,0x98b498b498891f3bab24a88fadfada0d,0xa95ed0db685ed698dd491e69a98dd8b4,0xe9d4901d0b0bd850798b680bd4b1901e,0xddb7b321c33b13b796eda981bd01d7b0,0x66791a8b1fbad498b49eb6b1edb96936,0x1a7b5ac1f1abb6b09a9a9791adb61a04,0xed4b1a794263bcb1b121a0b81bd3b0bd,0x507970d2bd4b190a92ed8ed3bab22ed8,0x69a9498a600d349bb0b6492bda0d2bd8,0xa970d0921ae1f81a092a9835f835f5b3,0xa5663bd62dd983b1a9ed1ea9e1fe4d1a,0x71dfb71d71d01dcb0a0a52df1ff1f791,0xd860d2b6b2945f45f09e909bbf933a39,0xf12f3bcadb931855f2b9ed20d5313a10,0x3bdf90b35bd10b12f4bdeadaed560d02,0x9f9bbf96bd9b49b92b60d6bdfbf9e96b,0xd99bf]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := decSt W_tab 474 [0x5f36867381789,0x2ce5181d51e38,0x57238370e555,0x2ba9403efc10,0x3063df5ac153,0x9f2349cd2efb3,0x3b399c667c13,0x5f36868880525,0x24fa8c7f82484e,0x2ba943191983,0x6cf2356de483,0x234af5ee63,0x6ce67f209b03,0x2ba9403edf85,0xa8a897eae1513,0x6ce67f209a1b,0xa8a897eae157b,0x1794a8a3fb,0x2ccf20e06715,0x5f36905f0110d,0x6cf4029d89e6,0x3ad80a8412,0x6ce71dd9aade,0x2ccf21baf773,0x80d35475c9fe,0x3ad0bebcde,0x1795840c93,0x7c9a120f9be2,0x261789f91bfbb,0x6cf4029d205b,0x2518252a3b,0x6ce67f209b05,0x2ba9403edf87,0x6ceaafebfeb8,0x3ad0c02238,0x6ce67f2280aa,0x336b94392773,0xc694b1ff11cd3,0x6ce67f209a72,0x2d15936b3841d,0x6ce67f23b406,0x2baebafd4e9b,0x2ce3a068d2f6e,0x320afc312793,0x1b06fc89cb,0x2ba943bda843,0x361542af0513,0x130ab3d00d4f93,0x2ba946010987,0x16f3bd09f68e53,0x322e3e985ac3,0x57292462486d,0x572e530ca285,0x5723872152e4,0x572611457b38,0x572e5965a42d,0x572708d4bba5,0x5723895366fd,0x5c6b1f8dc84b,0x57237ab054f5,0x5726113eab86,0x5c6b1f8dab20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelNA s15_T 6 s15_d_6_8 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 73 [0x9d92ed890a4f1f898aa5d9c9c98989f9,0x75c9aed2b5298bed57bd660dbed69ebd,0x82960d89425fd9f6d491d92b4bd3edc9,0x9d9d6dab494ced5bdbc94bd91b5c96b8,0x22f40d722febc9d94bd]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3)) ++ ((s15_d_6_4 ++ s15_d_6_5) ++ (s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8))))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_6_0 s15_l_6_1) (LevelNA_append s15_l_6_2 s15_l_6_3)) (LevelNA_append (LevelNA_append s15_l_6_4 s15_l_6_5) (LevelNA_append s15_l_6_6 (LevelNA_append s15_l_6_7 s15_l_6_8))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 1982 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 474 [0x45b9b51237,0x1456bc476e27,0xcaff0519791c5c,0xc9d257acd7b301,0xc9ce41a58cc624,0xd133852ee74bd0,0x3add6c3ceb,0x1935b3c7392206f,0x6d002f946777,0x6d03e124a8b7,0x6d002f56b1f9,0x6d002f56ae40,0x70fc801954ee,0x5b398467bd4d,0x6da2924e115c,0xc9ce41a58ddde1,0x6cfe00bbe061,0x6ce67f21be40,0xd68e98a135be51,0x193621d437a8fb7,0x73e0ff3f1d88,0xd177a78c5c89d,0xdda3710abb49bb7,0xdda3807305aee27,0xdda371053143a0f,0xdda376e65f11057,0x11ef127ed7817,0x77b4162785818,0xdda371052d9ee7f,0x77b41627bc5bf,0xdda371052d9ee7e,0x77b4155c9c26e,0xd9d8b25c6d96,0x20c3c4c539b0e2c,0x6cfeeb9edf81,0x6ce76a04bd60,0x57246e5325bf,0x6f6130be9924,0x3c278092f4,0x6d5c0d8365cc,0x6cfe01519f21,0x6ce67fb77d00,0xcaff033d65a024,0x6da2924e26fc,0x1935bded6897f44,0xd9d90b4119b2,0x6d5c665dc194,0x6cfdfb99aa3c,0x20c3cf0eb01ba04,0x6da2924e112d,0x6da2924e251a,0x6da2925192c1,0x6da2859f8f70,0x187e4c26d53af,0x5aaf9d748e5f6c4,0x30fa64265a58c,0x30fa64265a3aa,0x30fa642691151,0x30fa635b70e00,0x1935b3a977ea090,0xadca59dd135cfc4,0xc9cee630c3b351,0xc9ce41a58cc4bc,0xcad36571dfdff0,0xa2885f6b0d21af,0x2a2d757ed9580,0x20c3c4c53455574,0xc9ce41f1b8d851,0x6cfe4ce6dad1,0x6ce6cb4cb8b0,0x5723cf9b210f,0x1935c311c24f300,0xcb9757ccb856b1,0x3efaaba2e03a16f,0x20ca91b3d9427e4,0x1935b3a44f63571,0x1935b22c35c1350,0xc9ce41a58cc47b,0x985c3c57fc33a,0x1935b3a3ede3ee8,0x1935b9851bb1530,0x11b5c69724190,0x1935b3a3f1bf470,0xadd127889296ca0,0x1935b3aca46add0,0x6cfe860b3f50,0xcc096c0db0a57a0,0x1935b3a3e9d33c9,0xd9d8b258cfc9,0x1935b3a3e9d33c8,0xd9d8a5a6cc78,0x1935b3a3e9d33d3,0x6cfdfa61c553,0x6d05514f08c7,0x6c507011fce7d44,0xa1588935c20a0f,0x20c3caa6636bd94,0xca7c70fe61658d,0xca7c70fe5aa1e6,0xca7c7104b3a391,0x1e3db6bd54ff82f,0x20c3c4c53156e86,0x20c3c4c596e7031,0x20c3c34d7d44e10,0xc9ce41a58cc4a5,0x376df82907e1ec6,0x376df8296d72071,0x6cfdfa688968,0xc9ce41a58d86db,0x6cfe00bb895b,0x6ce67f21673a,0x6cfe00e752b7,0x6ce67f4d3096,0x6cfdfa61c555,0xc9ce41990743a5,0x6cfdf4354625,0x6ce6729b2404,0x572376e98c63,0xc9a2c762712b02,0xa157c15b9e6cc1,0x6cfe01f62de1,0xc9ce4d59d45a82,0xc9ce4d59d45a42,0x6cf233683aa2,0x572f37b6a301,0x6cfdfa68891d,0x6cfdfabe3d88,0xa157c15b9e6ae7,0x6ce67f21c01a,0x6ce67f4d2b9f,0x6ce71dd1ce38,0x2ba9405371e7,0xc9d0b08a2deaaf,0xcad3665cc3e06e,0x20ca91b3e13043f,0xc9cf443158d9bf,0x1935b3b2fda35ef,0x1935b23ae4013ce,0x40ca84c89f,0x196af6d5d854a7,0xc9ce4877304f1d,0x572a551297dd,0x20c3c4c5551e01f,0x6d02181f9b6f,0xc9ce45bcf198ed,0x57279ad3e1ad,0x20c3c4c539b0e2f,0x20c3c4c59078293,0xc9d00bfef6fbcf,0x20c3c4c539b0a70,0x20c3c35c2b84e8e,0x20c2672c706b6ed,0xc9ce429070c523,0xcbc2ddbe4823df,0x6e0c5a05f09f,0xc9cf5ca3aa5e6f,0x6cfeeb97f569,0x6ce769fdd348,0x57246e4c3ba7,0x6ea51d9123ee,0xc9d00043fd438d,0x58e221df8c4d,0xc9a47a4c9a1273,0x2d5c2a7c5b33,0xc9ce429070c4fd,0x5723836f0102,0xa1597445c75269,0x14be12c2b0c147,0x20c3c4c55254ecb,0x6d01c59a85e7,0x6cea440063c6,0x5727484ecc25,0x3add6c3cf4,0x3add6dba33,0x1935d9d74fa0797,0x6f6130be9568,0x4c2d61ec9bd5d,0x3c27809314,0x6f617ceaacf7,0x3c27821053,0xd9d9fc707f27,0x11b22ef854607,0x299a3898edf,0x3c278092f1,0x3c27808f38,0x3c2783fcdf,0x3ad0bda408,0x2923998099d,0x3add6c3cd7,0x100e51650b3b0337,0xde4cc00fa017,0x8abeb58fd8f0f,0x8abeb262ea2d8,0x8abeb2632107f,0x8abeb19800d2e,0x1935b3b297dca7b,0x6cfee542a998,0x58d65ac09785,0x6d5c0d835367,0x6cfe012f901f,0x6ce67f956dfe,0xa2885f6b0d5b15,0x1935b9851be82f3,0x20ca91b3d942803,0xc9cf4430d9fd83,0x1935b3a44f66ed7,0x1935b22c35c4cb6,0xc9ce41a58cfde1,0x6d5c0d7c8a7c,0x10552e29625b5,0x20c3c4c5315a7ec,0x3ad0bda524,0x6ce67fb77772,0x6cfdf49f8d01,0x6ce673056ae0,0x57237753d33f,0x572f3820e9dd,0x3ad0bda409,0x2ba940bdb8c3,0x11da2d551a9e07,0xd9d8b25ce5e3,0x6cfe021f397f,0x6ce68085175e,0xc9ce41a6f136fd,0x572384d37fbd,0x4e182b9b8c7658f,0xc9cff4836022a7,0xa47ce40831a7f5,0xc9cff48390219f,0xccc7ea0f34652e,0x1935b3b29f9355f,0x1935b3d848567a7,0x1935b3dbda6768f,0x6d01796b080f,0x193467abf6baa0f,0xc9cf451bb3d0af,0x1935b3b297dc6a0,0x1935b3b29813447,0x1935cd59aad4c2e,0x19347129efbb48d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2890 [0x25e2977440909222929441e094e25e29,0x9881d77110909222929770909109093e,0x29771e31e0335e29c9ab6caca7b096b2,0x8399232932b3919ea2077f3d99330029,0xb936efd993932909092db29372d63196,0x9029775efd7190590294bdb29199bdb9,0xd8a8a0298a3b8b68a63e0222782d50d1,0x2d29992a991565f3d0bc90bc9cb46804,0x729890b72d490acb3e7ab7757d999988,0x36b54b29755db00b5db057d10d10d14d,0x5b953aa1d8bca6b2960d3ae92b09360d,0x39621b5abb5bc9a1d65b9297bc9b9991,0xb7724d661a088b6798b62b0002622646,0x89d924d72989f9ab494b891b89cb777a,0x2937740977d229990967d4773eb72989,0x22234d788b1d7294b9b670977d2fb297,0x992d09374a4a8abd088b668a4ab1d000,0xbabd9b2913a3ae91b5abbca0b0933a30,0x991c1d2a565c9c9cb464b96cb463a3a0,0xb7854d027a2d729706902c9c9887d829,0xb2d58c2d1b5a1b59191954d190a2d297,0x98d2d494979b49ba770bc2d566fb560d,0x74e04e29755db00b5557fb5eb73e02e2,0xd1e5377a7d597d1900290b5777195eb,0x83d0d5500d60d00d55d0d555d0d560d0,0x60d3a97d60d7b7abbca60d33ca4b5919,0xc9f3d7b1b560dab560d860d7abbca2b8,0xfd059b7dc96b6a7bc9cbc9c96a7bc90b,0x4d6788e2d0596069c7d55db00556ab5f,0xe2d50e19519a4d7c0d8d7d769c0d7788,0x91dc4d51919813d519190b529d1d1919,0x198cbd519bbd29291974d60d2b60d81d,0xd70009a29b9db296b4bf2d29e4d60d19,0xbb4d00dbd9a0659079a600f08b772b13,0xd199b60d60d1919f4d9a623d0599a9a2,0x3d550b565533d9b60d0b00f591919d7,0xd49aac7d705dfb77e1d560d66fb5560d,0x1d00560d590da008b7aa88f4d7592bc4,0x194a4a815d0599a80590043d5905da5f,0x55c92a558b3a0b15d3a590e8b3af1de9,0x2e27c959bbca629eb705c9825dc93bab,0xf021920fda835d02668ebd59da0ffd0,0x5bf1d60d5a1b7b15aab19b8181195161,0x562f7d5ab556144565564845d4b7a9b2,0xda2c7dda0ada89dada1b0a1eda0b45d6,0x1954de9220a2d2ea49eb7769812d0ada,0x80cd77b78fbd04a8b2b2930f65b2d65a,0x7272718d722d0e2dd0d2653dc0d697b7,0xd21cdc0d88865d77260b22d070fbdf2d,0xa26dada94d686598666784dc0d32d028,0xad7de95b3a5b65d4b7c0d698662cd86d,0x3d66048d3a38d3a2b22cd3a0cd8b3a3,0x4cdc938dc9c924b08d50ec92a666ab66,0x5d4a4aa4d4a6b4a20a68694a50f5b208,0x31929fb60959db29194a848d4a4a24a7,0xd753dab1b2967d996cd661961999fb29,0xd2987cd3722d00dd1d677d31aa72d6c,0x83ca1380b4d00d7928b6858d722913d0,0x2b1d8acb7c4dd0d9b789d0d68d3a8bca,0xf2963dc9cb6c1d9965dca3ca92d9b08a,0xb9295aab8ca19a79279fb85d34d359a4,0x88d20b577cd2b9292973933b90925959,0xae9188dbb0eca98d093ca3099a2937b9,0x66cb43a73d8bca19293a5b3a00f8bcac,0x1e19c973d61b5290eab6ab62a6156ab6,0x5d2bca4b2b3a81bca20dcaca0bcabbca,0x95d81b5cb0ec982dc91b51b51b2e53a9,0xd6b4f02558d43d602629cd65959626c9,0xab4f1b5a1b5aa8d7b4b7a8a5a5ba92ac,0x5652e68b8d7a5acb25b23dabd5a6b5a5,0x4a6b4a4a0bb8dbb65225d6a87d604d66,0x4a4a72f4d4a24d4a14d4aacd4a6b4a0a,0x9ccf60d33a10d3aaaf975b9915168a5d,0x109ab13d8d60da8d1998d593cd60d0e1,0x99ccd60de8d145d81a1db5d60dbcd1ab,0xa6b3b873d51938d02dc2d20d44df0d81,0xa4b719cb33dd2d3aab3ad8df90e3ae93,0xb9fb29b930909cb459db2929b95ba5d3,0x65560d596641f8d5bcd650b55b95560d,0x5cbe1ddbc9c5d7f8d7c5d5b5d2565626,0xd65b9560d8b2ab911cb45493d50eb955,0x654c960d660b51b5651b56593d654be8,0xdc9dcd0ec92ac94bccd6565665ab5661,0x116a5904bc8dc9c975c964dc957dc9ec,0x6ab2d19e9e97a54d30d695902020a2d5,0x441e9b00444099b00444099b00052a2a,0xb7b091020db3b03b008c4f44099b1e04,0xb75b39f970f39c4f9b09870f19b00410,0xd9f9f90b5b598960f89f9f94970aaaf,0xd7a7a4b5920de97a1b11edb093b9303,0x989f94970aaafb7da396b893939009d2,0x756a6a69007b959003308909d890b5b5,0x7393fcd1b949777559031295939b49ba,0xa7a8bcaa9a9e919e9eb719d80d49491e,0x98c9bb6ab6798d5da94bcb2db7adb2bc,0x9ba49ba84949849490bd5d79852791b7,0x1920df0dc2d20d19920d1829d49ba724,0x3af9f9e9d4ff9e97b7ae5d20dd5d20d5,0xae4f892a56ae5df929df9719f909dd2d,0x90b590e5d8939d9b7589d964dc989892,0xba8d4f4970497790f7849ba9bf97ab73,0x37b7849d004b93590db3b03b00090f49,0xa192949de9113a837a37adb0e0930029,0xb29a3d2a15c915f3d8c98c914b3d17a7,0xd494972949ba49aaf93e7ab7759d10e0,0x22774433002929441e30044336e298b3,0x3b070ddda441122004411444e2004400,0x799a79a94e0205f2b1e04f4f39469d72,0x92dd9b7771dd79791a0879fa3b791b4a,0x1dd72940d4b89f9490dd891b89ba5e73,0x90029294447194400444004e298989d9,0x1999b001997410099b003b03b0774411,0x4ddda44111e044411443e04442e03dd,0xf78c3d004a0f7990979d1e03b03b0070,0xdd19417090916b079d119297297eb7b0,0x41d554477744477114442e5759971095,0x5551e194e00e29191e3b029447711c0f,0x5dd4a79a97e0d0f3e07755191900290b,0xb5e09d3d4a89d7906da9003b079c0f4a,0x19192909111c3d0b1110eab1191997dd,0x411f5dc9112e5a7d58e499d0b1106d7a,0xba3ddf96e7e0f4e7a9dc91189d2b5529,0xe29a9d8999df9d3dba7729789f9894dd,0x3773297716d9933002929772e32e0335,0x7842d00292297093971d20203b000700,0x80d2e1671d113d0d3d0d80d119d0d7dd,0x88b68a4a4ab9d3e02000d0dd0d11b9d,0x149d5a42d833a33a8b3b1e8b4a4a826d,0x1a3d66dd516d2ec91413a0b126d19291,0xa5ba90594a1a00d9d70c9c91c9d82915,0xd31d5300d38aaf9e3d759d9ba77e3d1,0x35919d0d5500d00d31d55500d3e500dd,0xa31d2bca4b2b3a2bcaca3a1983ca3198,0x8c9c9bb6a0b1ec916dc9c931d531dc93,0x9b00779d500d00dd0d0971d73ddc931d,0xdca83a49d09cbc3d341d8bda69d8dd29,0x6ba4acbb0f595f0c29c98c9a3d16dde9,0xd5b796b00d9a79a979b9d8b66b00d8b,0xe89d0d8989d0d89d0d89d0d36d0e6b0,0x9b00293b05dd898936d89d0d0989894b,0x7099b00292911099b00094b3e2977109,0xd81b5cbc9c981b53b553b559dd1b5557,0x26da906d1a0e7b5aa9a95ba95ba9c9b0,0xb61b791aaddbb67946d1aa9a99b07a7a,0xb6b4a6b4af9d1a6a2b506a1a79c9d6ab,0xb46d4a4a7036d4ae3d4acb1dd4a4a3bd,0xa3a99dab3a3ab3d3a3b0e3af93ae93a0,0x1e9d61151b51564e151d946d3a4b7093,0xfc9d9c9c92ac9f0fc911add69dd52911,0xb3b0d9f9dc9c975d9c9c959dc989d9f0,0xa8b2590028888cf204b96309ea0b6b2d,0x5a8cfe915adb09830933888bdd20663e,0xad999cf6991ab2e54856d5a5a4b59bdd,0xafb70b390a2b11f8b28b20b56d665590,0xd9b02866d0a0a5b590a10d89cb70a0ba,0xb9391956993e9090a1b85a31b5941f30,0xcdd25942bea29090b59db29d9d8b2b95,0xbb693bb959b96cdd6b1ea688881adc0d,0x1f5ad53ad2a10ad351fe9bdd3691ad49,0x494adf92]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 474 [0xc9cff47cddfd59,0x6d014049f578,0x6d01404d631f,0xc9d45108f7523d,0x5d32e6d99afd,0xd174e6881dc9af,0xc9cf5c9d4def20,0xc9cf5c9d515cc7,0x6cfdfa68891f,0xc9cff47cddfd5b,0xc9cff483302cf1,0xccc7ea0ed47080,0xa47ce40801b23f,0x6cfdfa61b719,0xc9cff47cd72b55,0xc9cff47cd72b80,0x6cfee53ef3c1,0x6e99566b0ba8,0xc9cff47cd72b47,0x58d65ab97407,0x6e995cc412de,0xc9cff48330327d,0x58d661127b3d,0xccc7ea0ed47433,0x350cbecb6bcf3,0x6cfdfa6888f5,0xc9cff47cddfd5d,0xa47ce40801b460,0x5723836f00b1,0xa47ce40801b429,0x20c3c4c55142a97,0xc9ce454aaf7b1f,0x6d01a5dd7d9f,0x57272891c3dd,0x1935b3ebb8eb8cf,0x6d02775346a0,0x5f72ce19df0d,0x1ac23efedb358c37,0xe73b6015ae958,0x1ac23efe825adeff,0xe73b6015e56ff,0x1935bded6897f69,0x6da2924e699c,0x187e4c26d9831,0xadca59dd135cfe9,0xc9cee630c3f7d3,0xc9ce41a58d093e,0xcad36571e02472,0xa2885f6b0d6631,0x20ca91b3d942809,0x1935b3a44f679f3,0x1935b22c35c57d2,0xc9ce41a58d08fd,0x6c507011fce7d69,0xa1588935c24e91,0x20c3c4c5315b308,0x20c3c4c596eb4b3,0x20c3c34d7d49292,0xc9ce41a58d0927,0xc9ce41a58eaf1b,0x6cfe00bcb19b,0x6cfe01662b6b,0xc9ce4199861c59,0x6cfdf4b41ed9,0x6ce67319fcb8,0x572377686517,0xa157c15c1d4575,0x6cf233e71356,0x572f38357bb5,0x2ba940d24a9b,0x6da2924e10db,0x6cfe534399b3,0x6d030fab720f,0xa49585fbbea37,0xcaff033d659c68,0x2d59e3483251e1d,0x4e1835d65d31a77,0xcb0005762a8423,0xa495806e156e3,0x2d59d8ffe705495,0xae1b8b6380cc7,0xd9d8b25c8d03,0x20c3c4c531c9967,0x6cfe017aaabf,0x6ce67fe0889e,0xc9ce41a64ca83d,0x5723842ef0fd,0x6d05710c750b,0xae1b8b63870c3,0x11b21a57153e3,0x6cfe92bdaa43,0x3add6c399d,0x3ade28c757,0x3ad176c406,0x6cfdfb21a915,0x2f10a9b2f5,0xca7d15899887cf,0xc9ce43da854edf,0xcaff02eb3d172f,0xcafeeb69a2f50e,0x1935bded6897f75,0x6da2924e10f5,0x1935b98aa993007,0x1935b3a3fd518af,0x20ca9bfd579b017,0x19476219efd67e7,0xcaff03702dad57,0x1935bdf557da057,0x6da3114231d7,0x193612672a82967,0x72ea2e6cbae7,0x1935bded6897b88,0x1935bded68ce92f,0x1935bdec9dae5de,0x194762106a8aa1d,0xcaff02e48af2e9,0x11b21d86fd767,0x3c278092e7,0xca7d15899853fc,0x6d5c665dbdd8,0xca7d15899853fd,0x105f7677a9cbd,0x6d09031cff8f,0xd9a182c6b00c7,0xc9ce43da851b0c,0x6cfdfb99a680,0xc9ce43da851b0d,0x5725b86763cd,0x6da2924e10c7,0x743344da98a7,0x20c3cf0eb01b648,0x20d57331b20e4dd,0xd1758a35297e97,0x6e0cb2689cbf,0xcaff037cdfacf8,0xa495806e13cfc,0x58e3a57f458,0x58e3a5b61ff,0x58e2da95eae,0xcaff02e48af2eb,0x6cfdfa6888c6,0xcaff02eadd2281,0xcafeeb69430060,0x2d59d8ffe405edf,0xcaff02e48420e5,0x6cfdfa61b6c0,0x3add6c3962,0xcaff02e4842110,0x6da2924aa8a9,0x6da28598a558,0xcaff02e48420d7,0x187e4c2666997,0xcaff02eadd280d,0x187e4c8bf70cd,0xcafeeb69430413,0x187cd47254cd3,0xcaff02e48af2ed,0x6cfdfa6888b0,0x2d59d8ffe406100,0x2d59d8ffe4060c9,0x5723836f006c,0x2f0ff09290,0xc9ce42132c9e33,0xca7c7100115f83,0xc9ce44c5625857,0x6d0120905ad7,0xc9ce44c5625856,0x6ce99ef638b6,0xd9cfb87fd177,0x6d05776512b7,0x6d00ce07db61,0x6d00ce07d7a8,0x7222541fff7e,0x3add6f74b9,0x7cbd59d8fa98,0xc9d0b089af0e69,0xc9cee630c3da33,0xcad36571e006d2,0xcb9757ccb87d93,0x1934560339a5b29,0x193f38f207f1c79,0x1934560a5dc78f9,0x193466252f7b4b9,0x58260ebc4639,0x193455fc7aaa293,0xd9cceb32e3f3,0x193455fc7aaa292,0xd9b56998c1d2,0x5723836f341d,0x6d0400e1b0ff,0xc9ce4211760778,0xc9a38f3c94ef32,0xca7c70fe5ac8c8,0xca7c7104b3ca73,0x6cfe012f512b,0x6ce67f952f0a,0xc9ce41994f4219,0x6cfdf47d4499,0xc9ce41994f4218,0x6ce672e32278,0xc9ce41a58ceb92,0xc9a2c762b92976,0x6cfe01f654c3,0xc9ce4d5a1c58f6,0xc9ce4d5a1c58b6,0x6cf233b03916,0x6cfdfa6a0d4b,0xc9d160d5b30e59,0x2ce5181d51e19,0x6ce681f07d46,0xc9a3ed42fd77b2,0xcf6a8689560292,0x2ce3a068d6132,0x5aaf9d748e5f6db,0x5aaf9d84075374f,0xadf48461932d687,0xc9cef13fd7ef3f,0xc9d69d09df5497,0x5aaf9d748e5f308,0x5aaf9d6f00b49ca,0x5aafa63f9a8163e,0x5aae4a0fdf67e9d,0x5aaf9d8a60551cf,0x4e4256115ea9907,0x5aaf9d6f68d6ed7,0x5aae3fc7941b515,0x20caa9363e4e337,0x5aaf9d77bae03f7,0x195fde286a0fa18,0x195fde286a467bf,0x195fde279f2646e,0x5aaf9d6f00b4989,0x6cfe038e0d0b,0x6ce681f3eaea,0x5aaf9d7e797201f,0x20edef49b1934d8,0x20edef48e6a9f2e,0x5aaf9d6f00b49b3,0x6d0916280487,0x40dd8fcd97]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2592 [0xdd9aeb8b62b069a9a01a28b4931f8693,0x9ddd4bab99e9995adb0983093386d66d,0x7f9490aaafb74b3996d893939b96ad19,0x3e90b499a68a0b59668989886d5b599b,0x87ad00869069049394cb292869db29e9,0x490adb3b8b65edd7b5a37ad286939b49,0x96b9a4988ad00690690049db79690202,0x92ba9ddd5a8ad0a9a90499a699a699a6,0x6d850794b1a8b69ad6798a6da9a99b0a,0xd86de3d4adb494961f01d49498fdd79a,0xf0d9956d99119911fdd01d52d01d7001,0x3af97e9d6df9e938c6d99a6d20d51b99,0xd892a51bc6df952df97bbf96adf966d7,0x2598891bfdd9b758976dd9c989892a0e,0x70b1bb6d78b710d5ad759aa4b9291b5b,0x1f7778996d7bb49cb739db490b0b59b9,0x93309093302981faa96d0b1b61f77aa8,0x7ab7e6d20d0eab2920de917b7aab80b0,0x3919ea2089e6d494972949aa9bf99b77,0x1ed79798a08793b8b68a64e02003321c,0x98910d1ed72940d4bab490aba4e7ab77,0x90934a4a79bad088b661b80002037298,0x3a20dbad9b2918b3a20d5aab80b09330,0x598fb7aa62d9a61a0596b1a9a0b9293a,0x1b5b9fb529ca3cab9293294b89d962d7,0xb7529994b50b5b9620dcae91e0ea8497,0x33fb5291b5b999ca30b9b02b08a4b89f,0xdcacae9bbcaca7b8ca20d093ca36b529,0xb1bca2bca1ab11e8b3a20d2bca192920,0xb7a1adb7a7adba95ba903a20d2bca4b2,0x1b8b68b4e68cad7a7a1901aa9bad7a4,0xa7062d4a4a1ed4adb496b4a0bcad8b64,0xda1d111ab1ab13a10d3a4b9b78f6d4a4,0xad9f93ae93a1bcad20d20d41920d6b20,0xdb1ec9892ac90bf6d3a4b719ab3ae6d3,0xb778319191e029598dadc9c974c9dbc9,0x7d199cb20bbda412590007199919029e,0xb293cb27b09594b59ab1db291b29b7d1,0x94149194b8b84919ead1991927d1999f,0xb17d72ed496927d08b49149fb49fb493,0x5fb53ed61d65930d30d61d4229ffd490,0xc7d725f30d4141d41d5da44130d6b119,0xfad204b96309acf0b6b26b22db3b020a,0xf308886ed2046699195ed8b259002888,0x96ed7b11fade9113edb0939925ed32ac,0x5590bd61191f6111e51e4b1f15a5a4b5,0xb7da0b390a1bdda4ed39da28b27ed166,0x1f0a0a5b59890a17dcb70a10d0aaadaf,0x2c1f199cb20bbda4199cb22591e08b,0xed995906b08882bd2046699198ed2259,0x96625590993bd1199ed194119ab19928,0xb69eda98b63e05e2da46165441f1f611,0xab112bd7b11be198855f645fa9006b28,0x41135f6113e55e48aed1145f5a194b59,0x1f0eda469919da259085bd1155f65559,0xdda1bda0adada0b0b02fda89da3bddad,0x9da89f9890ac1f0aaadaaadaaadadabe,0x9109939044996bd894bdf912f0aaada5,0x822f002929869ced72a6467bde95a19e,0x74d0df40192b22fe2d7c0d8ecf029777,0x77082b32f05ed0f2d851c6b091df0dcf,0xb92994d6da69ced84d30d6b99b682df6,0x265f61d883df0e61d851cbbda861d41d,0x9951c3ebdabb0b59c0d59c0ddb8bda8b,0x93df069888875fc0d25959c0dc51c29b,0xfcf03d4196dfe94df6edecfd7d6975f4,0x4d86949b493b65f1bd779df47df2a0bd,0xeab100d32f1191952f99ab1d1d49a1fa,0xb00444094b7e2999eed119dedab11990,0xa9b4d85f99eb7744099b0029294441e9,0xb0deda9a92b0a979bdfa9adf00da90a9,0xff99b7eedcdf1962f790e0b479a9a902,0x479b789f90e89f99b789c4d89edf89dd,0x39430927b09db29cb29698989f962f89,0x95b21dfdb291b29bbd4916b09695b69,0xb2d4d809ab99fdf10995f19430b7b091,0x9aeb79a995f7b00a961a9a9a02699a05,0x8aafb7e4d39f9fdfab79b09a5f1aa9a9,0x2929d9f9f9a5f5b5989f977f9f9490a,0x91e7d7199919029eb77831952f99192e,0x5959192932b0b4b119a51c5b2db291b2,0x71c9a471cfaded08b5f99119471cdb09,0x163ed1e70b59661d6297aaabeed3bd77,0x5f4979911d5f77739ab7399712df1f1f,0xa0e4941d49a96b4a493948994b8b849d,0x9a4a9a4a493b794941d499a49498e5f9,0xf7906fa99a4a9b3b7949fa3b79a94a49,0x10be5f194b59ab11e9e911be19fa4916,0xa110bf5f55594112a2a113e55e4e9e91,0x49fb292309869598cb29492699592a2,0x26ffb49826f005985f6906906900dbd0,0xb49aa3bf5f8b664e71c5e5f7b5a23d19,0x69028a699a05b24969081c9a490af4dd,0xa9a0498181c0069adf06906906900049,0x9bdf79a99a09a09a049db7969381c699,0xa681c4946f79481ca99a08db7949c5f4,0x2b81a7b5a481ca9181c1ea949699a699,0x46f7936f60791a60fed81a4b190a906f,0xe498881c791a79407916fa0d79791a6,0x4a0a681c01d4901d49b81c01da81c01d,0xaed19c81c01d8fed01d7001d4b62f62d,0xf9b1fab3a33d0ef9e9e81cf9d81cf9e9,0x91c892a5bd4f81cf9d9fedf9719f94bd,0x5b896bd897ede1d7c95b9b72a191c890,0xa29393095b2593939689d9881c9b7489,0xb71b1b981c7599b7771c76b9df1e759a,0x773910df949cb739bed72fcb7291c49c,0xfb71b1ba81c77aaddf7772f7f97291c7,0xedf9fb7fb7aa05d78972f691cf98491c,0x9e81cf9abf71cfb759aaedf89f9890b2,0xca0b093309093393049b0296b09191c8,0x891c694e9791c0e7a39e9e9ab17ae9bb,0xc0e6a392a59912a5c9c9991ccb42b4b9,0x93876feaea0066f656fea2024e02a791,0x9ebb9b93686f0939333939bfb65b2db2,0xd190394bfb586f1980d1e0294bdb291,0xa6f8a8a0398a3b8b6498a4e0200796f5,0xb152a76fcb63b516d0bc90bc9cb499fa,0x22004411444e2004400222a9999896f6,0x93b7979a92b00021a1c2b0030dda4411,0x99ca3e90b89939fa79791a039799a3b7,0x6f4a1c0000d39ea82a1ce91e91c9992a,0xa1c4939db5941dda30d30dda399b56f6,0xe9c6fe97aeac0d39886a1c41d41d30d3,0x2f682f6db6892f7a7ae9396a1c8b3a0e,0x499b49491b92f6a6aab3958c976f62aa,0x190bba1c49ba4939ba4a49d91c0e49bb,0x6f19990959393992b9b092a1c5b2db29,0xb7b000d2b0798a8991d6f0e0d999919d,0x7a20dca2bcacabbca1e19e92bca3e910,0x96fc98c91b551b1e53a0fd2bca4b2b3a,0xab2fdb7a7adba95ba90c90fd81b5bb6a,0x1c6070d1fd7a7a19070d2b8cb7a7a4b7,0xa0d796aa6f6abb66a3b1c679a0d8b62b,0xccf331d991519914b139a0d1fd6a2b50,0x11ab131b31db2f19ccf5931dc6f1931d,0x20d791c831d19986b1c1f0d1f0d84b1c,0x95b2531ddb29f0d0b0fdf0d51992f6b,0x1c2943392a54b1c6395b956545939b93,0x9b953951b2b1c52aab395495931d4189,0x2a68b2a6b1c6b955645b91b9631d455b,0x1991c9b1c4c9b919b1cb9a2f8b1cc98b,0xab1c29b98b7372a2b3b1c52a5a2f531d,0x102949775c9c959386980b937773db29,0x707dafb7da5a1b5af1ddb3b028bda8b7,0x29fb51ec98b1eeb020761d8b76da0070,0x5a5a4b2b3a5b3ae915a0edb0934a4adb,0x8b7ebc9f6f665cbc9ab69912e543af6f,0xb709db2972978b3adb29fb511c99a080,0x9194440909eb7eb716b0969190394128,0x4409098cb1c191944471e87744409091,0x77]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 474 [0xc9ce4883e2526c,0x6cfdfe1e2af0,0x6d027dac4848,0x6d027dafb5ef,0x5aaf9d6f00b498b,0x5aaf9d6f65d7921,0x5aaf9bf74c35700,0x5aae3fc7911bf5f,0x5aaf9d6f0047785,0x6cfdfa61b767,0x30fa642622739,0x30fa635b023e8,0x30f9a74e312d7,0x30fa63c092b1e,0x30f9a7b3c1a0d,0x30f82f9a1f613,0x121b76482f64e7,0x9c7840a19c7,0xc9ce41a94c97bd,0x5723872ee07d,0x2e4213c389ef7,0x190a5dd6a87,0xcd0933025374f9,0x39214e035bdb9,0x3add6c6ec5,0x1935cf8e9c318b7,0x6ebd312dcea7,0x6ebca587a688,0xcd094a7d3129dd,0x3922c5b13729d,0x6ebcf1b3be17,0x3bcea2adb5,0xd9d9a39267f7,0x11b2296a72ed7,0x6ec7baf18e8f,0x3bcea27bc1,0x3bcea27808,0x3bcea5e5af,0x3ad0bda40a,0x6ebc98d910dd,0x1edae611abd,0x55a4df06bd68079,0xc9ce41a5f6f366,0x55a4df06bd680a6,0x572383d93c26,0x55a63cb3b407a37,0x195d25c8f3dce87,0xdb2d899717d7,0x2e4207dd1488f,0x20eb36ea3b60947,0x11c767cabdeb7,0x2e41515db7367,0x55a63ceb3ed6217,0x6d01cbf01d97,0x2e4204b026011,0x2e4204b025c58,0x2e4204b05c9ff,0x2e4203e53c6ae,0x2e4147d86b59d,0x55a63cae265cd2a,0x6cfdfa6888aa,0x2e414d66162d7,0x18fe776141f,0x2e4184f0e4ab7,0x18fb4a72ba1,0x18fb4a727e8,0x18fb4aa958f,0x18fa7f8923e,0x2e4147d86b5ca,0x2f0ff0928a,0x1935b3a977ed9e9,0xa2885f6b775079,0x6cfe0124f606,0x6d8b0ac1c27a,0x57c80f102ad9,0xc9cee62ad4e071,0x57c808b72931,0xc9ce41f2230719,0x5723d0054fd9,0x1935b9851bebc2d,0x20ca91b3d94613d,0x1935b3a4560643b,0x1935b22c3c6421a,0x193455fc814aa79,0xc9ce41a5f6f345,0x6d5c0d834db7,0x6d5c0de67fe0,0xca7c71051dd259,0x10552e3001b19,0x20c3c4c537f9d50,0x20c2671dc8ce539,0x7ae739ce53c7,0x6e0c59874d9d,0xc9cf5bb27458e7,0x6ce67f8ae61e,0xc9ce41a5f705bd,0x572383d94e7d,0x3ad0bda41c,0xc9ce41a58e1745,0x572383706005,0x6cfdfacbf41f,0x6cfeb8cfe829,0x6ce73735c608,0xc9ce425da1e5a7,0x57243b842e67,0xc9ce4e1e6efc45,0x572ffc514505,0x3ad0bea4c5,0xc9a2c8270bcb2b,0x2baa04ee13eb,0x5723836f01f6,0x572386c1655d,0xa157c220390b21,0x36c6692f99bdd4b7,0xc9d0b089af0e6b,0xcad36571e00a86,0xa2885f6b0d4c45,0x6cfe00baf187,0xc9ce41a58cef06,0x6ce67f20cf66,0x36c6692f99bdd4db,0x6cff4ad27673,0x6cfe53433634,0x6cfe534374b0,0x6d8b040597e6,0x57c808540045,0x819b2ec20f0b,0x6df4d7e9884b,0xd9d8b25c292b,0x6cfdfaa2d433,0x1defc7eaf44ab,0x3add6c3d44,0x3add6c7bc0,0x3add6fe967,0x6cfdfa68cb26,0x3ad0bde616,0x2f0ff0d505,0x4e182b926c83f77,0xadca59dd135e9a3,0xc9cee630f39a37,0xc9ce41a5bcaba2,0xcad365720fc6d6,0xa2885f6b3d0895,0x6cfe555a05a7,0x6df61ba4dc9f,0x6d000f99a9a7,0xcb97581f40c581,0xc9cee63123992f,0xcad365723fc5ce,0x6cfe53bea0c7,0x1935b3b8f0de4cf,0xc9cf4489b4aa97,0x1935b3a977ea441,0x1935b3a97820e2f,0x1935bc74840c3be,0xc9cee62aabbcc0,0xa2885fd6fd010d,0x706fcf573567,0xc9d6a9c23ba63f,0xc9cee77adb62b9,0xc9cee77adb5f00,0xa28ace4f2f6b8d,0x12313943e0fc87,0x6e01dc71edaf,0xc9d0b089af0e51,0x6cff4ad27659,0x6cff4ad272a0,0x6cff4ad5e047,0x6cfdfa688970,0x6f556342eeae,0xc9d0b089af0e4d,0x59926791570d,0x3add6c3e8c,0x79c165c7a588,0x17f8f85191989d,0xc9ceeab40e3a09,0xcadbcc3e24d3ee,0x3add6c3d63,0x6d0028fdb047,0x3cff52cb37,0xadca59dd135cfc1,0x5ddc8b44a1af1,0x5ddc8b44a1738,0x5ddc8a79b818e,0x5ddbce6ce707d,0xc9cf5c0b4eccc1,0xc9cf5c0b5236af,0xcbada7cbb47c9e,0x6cfe5343924b,0x6d0342737f4f,0x376df82e95f8f41,0x376df82e95f8b88,0x376ca4c9e70171d,0xc9ce41a58cbf2e,0xcad36571dfda62,0xa2885f6b0d1c21,0x6cfe53433661,0x6cfe5343448c,0x6cfe5346b233,0x6cfdfa689b4e,0xc9cee62a718762,0x6d8b040567c2,0xc9cee62a718761,0x57c80853d021,0xc9cee630c3a481,0xcad36571dfd120,0x6cfdfa61b6c9,0x6cfe533fcda9,0x6cfdfa61b6c4,0xc9cee62a6aa2d8,0x6d8b03fe8338,0x57c8084ceb97,0x6d8b0a578a6e,0xc9cee630c3aa0d,0x57c80ea5f2cd,0x125cbf3b442bc7,0x6ce67f21266c,0x5723836f8ecb,0x53218c5346dbbf7,0xa2885f6b0d1693,0xcad365732fc0a6,0xcad3661097cc8e,0x78550043feee,0x5321951e52fdb7e,0xcad36571dfd4d3,0x15c474fc21d93,0x6cfdfa6888fe,0xc9cee62a7174ed,0xa2885f6b0d14f4,0xa2885f6b0d14fb,0x5723836f00ba,0xa2885f6b0d14c9,0x4e182ba83e79a8f,0x20c3c4e0919bdeb,0x27d291f2b8aea7a3,0xc9d16c9d0244a7,0xc9ce41a5bcad15,0xcf804985375a36,0xa735437e649bf5,0x3add6c3dfc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3008 [0xdb1c1b5b60e802699acb1c5b24a80959,0x8068b60e802694a1aa94a4a594a2b049,0x4b2b3a0b120d5a1edb0935b6607f4a59,0x15d8b3acb243d8b7fb1c2b3a20d3a07f,0x90c1c9a6b4a4acb7aa8b625d51b57b5a,0xc00690069000279698a699a05b2699a6,0x2f4b190a907f2b7b5a1c1c0ea94981c1,0x90bc2f850791aa0d8b62c1c8b679a98c,0x17f4a39001d4a01d4adb4901d04a7b07,0x2f20d51920df6f6b20d02d19920d14a8,0x3919f93af93a3af91bcae9e9ca20d1bc,0x5dbc9dbc9c9dbc9c92a2ac93a0b17f3a,0xb1119b0e0918b222db3b00c98d2fc939,0x909109093e21e009092287c1c109206,0xb390a7c1c398b289c1c110909220011,0x41111e0913e21e0d9f90a0af928fb739,0x10909109095e21e00909228bc1c10920,0xa51d0abc1c0a51d28dc1c11090922001,0x43322d9f90a0af922b0af91b890a37f0,0x63946622fd21d44332200441e34e2004,0x2f2f62ab461654413fd61fb646251904,0x3964603f661a028b68b68b68b61e0262,0xafb78989395d1c894d1c8988951d21d,0x89d903f7b240df989f9492fd891b8989,0x26d1c199092099ab4199092221e00989,0x287d1c441122004411441e20044002,0x1991906b088847f2046699099d1c2220,0x19099fd1c109ed1c1941090919929d1c,0x551e19ce0ab461654413fd61fb64625,0xca98b63e0222f2f2e280e1c551919002,0x13edb5e09883e1c62e1ca900228b6ed1,0x56e4867f112e1c5a19cb8091147f7b11,0x1d2190887f113e1c6552411bd1c6113e,0xc8951dfd1cf957f0a7d1c89ba4699095,0x91b89ae1c51df951d1b89ba0b0b2b0e1,0xc7b251d89f9898d1c0a6d1c1b0e89f98,0xc1c39bc1c11d297f8977ff95e1c0a1e1,0xf2b0a0af90b390ace1cdc1c11da7f0ac,0x1dea11d0920d9f90a0af922b0af90a27,0x198885fd20166ea09394fd2220002231,0xb084f1c11823f6e134fd61100d1900d1,0xeac7f1098bdab1109091ea239190ea09,0x1daf1c1616d7f141143f610939627190,0x112216b1139b99bfb68b2dbdb2911211,0xd7f1e1923f1e0295900cf1c1b916bf1c,0x98bda933f1e01e28853f19025bf1c90d,0x35fd5a1edb2e09888002c028b61a6dba,0xd65c9b0d6a141118f7f1002ccb21e1e9,0x6ea0911d21908602c12b53f21e12a66f,0xb2b63f289cf1c39f94f1c390afb728b1,0xb7f0af9fb20a4b99b098b2db2920b0b0,0x912222e0280b0b2bff1c2d91bc7ff93b,0xab1119ab1196a02c1ea0920ea902c110,0x2c1e1c02c6b02cab3e14fd63e11900d,0x12c1616f02c1e143f61fb6627b1908d,0xfb1919002090df02c1919b02c1919be0,0x900221a68bda9c02c1a63e05e288112c,0x809115fd7b113edb6e0988512c6412ca,0x11b0d6a11bb66e18812c11412c5a19cb,0x1d21908a12c11512c6112c6a21116fd6,0xcd9012cc7ff9d02cb7f0af9db16ea091,0xf90ad98d12cf9c12c0af9ba0b0b2b212,0x2cf92a7fe02cd9f92b0aa02c0af9ba0e,0x1cba490911d0b12cd9912cf9712c0a31,0x149022c694b3b25a7b1093f12c5a336d,0xc49490afb249db49498022c616a216a1,0xadada21ddad910d0ef92d9f910df9122,0x2b0a0afb2d92b1b890a2fd0a0ada30d0,0x3966fd222c5a5fd47f229d1c0164fdd9,0x1e00db02c23f3e0b0a13fdd1c322c57f,0x2cab69663608f90d90d00ddb0990d90d,0xc1a6600d091a1ac02c33f66600da9652,0xb493ed98d0dd9722c0ed94f1c609622,0xb29fd1c5b398bded1c0d9d9622cd908f,0x2c2216b11212113969b09168b21611dd,0x63143f11d1393fd111380d711d611682,0x90d5922cd7f5822c011d3161922c31fb,0x10b0d6a112c53f8c91b5b0d90da22c6a,0xf97fb7f97f963f70e1c70b22cb0d6a6a,0xb22cf9baf90a008fbaf9ba1e1c89f9,0x922001109091e200090922111090922,0xb739f22c0a802c0b39c22c3988c22c09,0xf90af9ab22b0af90a0ad22c2bdb491ec,0x693032c61a20161a22f2f622336266d9,0x2c5a5a2e1c6b5a5a7b5a4b35abb69bb,0x668b3e6232c1e6132c6b5aa9092412c0,0xa202c494e1c49218f1a66a12512ce7f,0xe1c03f0a0aba4a032cdb490a0afadb49,0xf9f7fe967fe9090b132c0a3bab2622c5,0xb09d977fd90ef93af99bf99bf9e9f9e9,0x1222c66e1b0d6a11bb611d9132cf9f9b,0x2c2a432c2a18432c11232c621a22c6a1,0x122cdbc9d9d9532cd95b894bd94bd960,0xad9632c890a0afb7d918fd9b22c8b1d9,0xf92b0af94937f2b0a0af97d9f90af920,0xeb7329722c4d1c398732c0ad9f9ab20a,0xbbca3ae980b098330938991929119293,0xb91929b9293a932c7abb6b29bbcabbca,0xc9996b8c9c92a3b515a32c99cb40bc94,0x333696903991b29377c9932c8c9829c9,0x50db32c0059190d32c999938b32c8997,0xb4969c32c1900198e32c50d50d0350d7,0x90be32c30bc986a999949042c698a038,0x910d49f32c349d32c10d49849142c999,0x2970e6b0292e73196b2e00e29142c4,0x7319ea1e03b00499b996b007b73196b0,0x2c33995b69031b297b78342c0069242c,0x2c777319996906b07297742c99319854,0x29291e750d542c3e05e29997999984,0xb0842c498a498a642cbe07788942c50d,0x1b3b99ca2bca5e3f42c4988c42c8a003,0x2c99c42c7a942c6b293993a342c6b998,0x86a0bc9352c735b690252c29152c3a05,0xe9928f99552c99452c991ba42c0bc90e,0x999960d442cc9997bc9c9996b8c938f0,0x49babe7852cc9052c99e42c6ab42c829,0xb1b152c10df42c497729710d742c49ba,0x96919409269ba6a1157ab903130d202,0x309809109db29491616973f63224916b,0xbbbc9bb51973f1954916b09695b698b2,0x42cb963b1bb4916b0969ab13b1090925,0x1442c309e9342c350deb7196b3bb9312,0xb14939414910909eb849198642c9912a,0xc69c32c150d48f491991bb491490b49a,0x2c39399349b931b995b2992db2949d32,0xc49b93b9313b9363b1899d52c99998b5,0x19090d2959db29299b49b9b9f52c6e52,0x5b23b18888062c31bb52c750d01973f,0xca30933662c663b062c36c52c68a269a,0xdb29762c1992b162c3f52c99e91091bb,0x62cb9cb6262c3b9cb66b9393b9809092,0x962cb916362c399b9141415b91313698,0x949490a8fb84939a62c49d52c6b139b9,0x441e30044335e298880b462c310d10df,0x9fa496969069083f0e7b774433002929,0x98934949849739c62c0e49db791a7936,0x771e31e0335e290bc950dd62c4989d94,0x969b95b299b9db2977e62c9933002929,0x933696072cb9b936f62c99b999393330,0xc698172c99b91e369669b933ab1c899b,0xd59172cdb292959572c49472cb933372,0x50d8a3f50d93f35272c50df62c295950,0x8b49c3f8a93f369372c6966906906969,0x849899d3f990ba3f35e62c0bc9cb4994,0x549d3f10d49b3f349572c49072c49849,0x9b90bc94e9f52c3e93b87e52c50d750d,0x92121db29b72c199120bbda4121e02a9,0x2c05e72c19918c72c491993939318090,0xdb29299b491bb72c769d72c842ceb5c7,0x9f72c350dd62c548f190fb77aa5c93b5,0xf4a79062c09af72c01900198082c50d1,0x50d3a20d162c1e1901919088858f2093,0x50d07a19a9292950d59878f50d58f9b0,0x62c550d58982c50d382c30db7a882c75,0xb482c10a3fc9b0d81b5082c5b82c553,0x2cf9ba7aa182cfb7e82cb3f7fb781b1b,0x9690066a164b09220b1b0b68f7b08946,0xa4b09a929b80b491aa902695b2249db7,0x690898f8a58f0929b3b1a562ca9c42c8,0x49b8f8a382c32698b49db795b2699a9a,0xa0d79cb042c6a11a616798b6d42cdb79,0x662c49f42c6b4a3e4980b9b482c12c3f,0x9052c99932c611611c8f499b68f49249,0x92c10de93a38392c997b78f11b99f0d9,0x909d9762cf9152c10d3a0a10df90ae95,0x4b9492393091b69db29392c10d7b88f4,0xcb69913b559999cb44949692c349882c,0xa497bb49792c996b982c1399022c692c,0x2c10d49a82c49310d49ab49db0e49aaa,0x1a32c89962c452c49893892c2a352c79,0xc38b2a15b92cb9c914128fa92c45992c,0x2ac999e92cb9d92c2a38fc92cb916b82,0x9122c89852c142cc9c92c892af92cd3f,0x493494b929b090bdb292b84bc82c491d,0x849849ab73b9498b492c49d82c34910d,0xe82c49490a2c0e49a62c49bb49bb4977,0x3130d11a2c22070a2c49a62c8b592c49,0x6a2a2c5a7b16b513b2b920b92221a2c0,0x933002929771e31e0336e290e0aba411,0x773a2c9]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := decSt W_tab 474 [0x6df68134f71f,0x1935b3bf49dff4f,0x6cffb0a04657,0x6cff4ad2764f,0xc9cf5d686e27cf,0x6cffb06290d9,0x6cffb0628d20,0x70117013ffae,0xc9d16c96801f4d,0x5a4e7462680d,0x4e183afab6ea81f,0x20e7219e325b1e3,0x4e182b8d46fb797,0x4e182a152d59576,0x4e16cde5723fdd5,0xc9ce41a5bcabb3,0x2ec1acd5426c5167,0x4e183afab6e91e7,0x19591139c2907a7,0x2a2d757edf5bb,0x3add6c995b,0x4e182b8ce27ddcf,0x4e18316e104b417,0x20e7225b0a14267,0x11c533a44ab87,0x4e182b8d1433a6f,0x27d4c7cc16339e67,0x2a2cc22c6ac87,0x379155bee09f2a7,0x4e182b959904cb7,0x6cfe860b42f7,0x2a2d757ed9931,0x2a2d757ed9578,0x4e182b8cded923f,0x2a2d757f1031f,0x4e182b8cded923e,0x2a2d74b3effce,0x2a2cb8a71eebd,0x4e182b8cded929b,0x6cfdfa6888db,0x1935c311c250cdf,0x3efaaba2e338855,0x20c3d4323eeb1f3,0x6df4d1bd1427,0x6ce67f508c43,0x2202229306435,0x6df4d7e984c7,0xcb9757c68f3bed,0x22039a47184ad,0xca7c70febaa1ab,0xc9ce424ac6d667,0x6cfea5f4d8e7,0x6ce7245ab6c6,0x20ca91b3d9441c3,0x1935b3a45261c57,0x1935b22c38bfa36,0x193455fc7da6295,0xc9ce41a5bcab61,0x6d000f99bfdf,0x6c507011fce9723,0xc9ce42117cbdbd,0xa1588935f1f0f5,0x20c3caa6636d773,0x414be413d1a43,0xca7c70fe61656b,0xca7c70fe8a88cc,0x1e3db6bd57fdf15,0xc9d8208b73f453,0x6d034f25829f,0xc9d31f7423b083,0x706f767ca213,0xc9ce439b0b246d,0xc9ce439b0b0acb,0xc9ce439b342e2c,0x20c3c4c531c4bb3,0x20c3c4c531f7c2d,0x20c3c4c53a8dae7,0x20c3dff30bfc2f3,0x6eb0d80c19b3,0x20c3c4c531c4bad,0x20c3c4c531c320b,0x20c3c4c5345556c,0x20c3c4c599e5717,0x20c3c34d80434f6,0x20c2671dc529d55,0xc9ce41a5bcab8b,0x711fcf2f37af,0xcbc2ddbdc96163,0x6e0c59872e23,0xc9cf5bb274396d,0xc9cf5bb8f644d7,0x376df829084e24b,0x376df8290ae05ac,0x376c9a819bb4d95,0xc9ce41a5bcbddb,0x6cfe00eac05b,0x6ce67f509e3a,0xc9ce41a5bcbdd9,0x5723839f0699,0x6cfdfa68888b,0xc9ce41a58d47e7,0x6cfe00bb4a67,0x6ce67f212846,0xc9ce41a58d47e5,0x5723836f90a5,0xc9ce41f1b8c981,0x6cfe4ce6cc01,0x6ce6cb4ca9e0,0xc9ce41f1b8c97f,0x5723cf9b123f,0xa157c1b44ff29d,0xc9ce4db285e07a,0x6cf28c19c07e,0xc9ce4db285e01d,0x572f906828dd,0x6cfdfabe412f,0xa157c1b44ff0c3,0x6ce71dd8916e,0x6ce71dd8ab53,0xc9a2c7bb22af03,0x2ba99904f7c3,0x5723836f00ee,0xa157c1b44fef2b,0xa157c1b44feef9,0x6cfe00bd3337,0xca7d67cf33ff3f,0xcb9757cd183c8f,0x1935b98d7083b9f,0x1935b3a40b75cf7,0x20caa121b152787,0x6df556dda947,0x1935c311c24f6b1,0x1935c311c28609f,0x1935c310f765d4e,0x11b21d887d6e3,0x3bcea27bb7,0xca7d67cf33cb6c,0x6d5c92ccc970,0xca7d67cf33cb6d,0x10649ad16142d,0x12884532a75b07,0x6cfdfc7beac8,0xc9ce457d77885d,0x57275b59d11d,0x6df4d7e98837,0x78784f59cb77,0x20c3d43309d3171,0x20c3d43309d2db8,0x20def87fcfc0a3d,0x6e0cded7a857,0x6e2ec809d32b8,0x6e2e0b3218bfd,0x6df4d7e996fc,0x6df4d7ed04a3,0xcb9757c6662ac1,0x22039a4487381,0xcb9757ccb847e1,0x6df4d7e98487,0x6cfdfa61b685,0x6df4d7e62019,0x6df4cb341cc8,0x6cfdfa61b705,0x22039a4418ef7,0xcb9757ccb84d6d,0x22039aa9a962d,0xcb97404b1e2973,0x2202229007233,0x26d94e2d73e967,0x572383700725,0x6cfdfa6888f8,0x3efaaba2e0394b4,0x3efaaba2e039489,0x5723836f00b4,0x3add6c3dfe,0xd9cfc531d4c7,0x6d05b086219f,0x6d00dab9deb1,0x6d00dab9daf8,0x7239d5ba219e,0x7ce09c402dc8,0x193f38f207f502f,0x1934560a5dcacaf,0x193455fc80a618f,0xd9cceb92a2ef,0xd9b569f880ce,0x572383cef319,0x6d05b6df2347,0xca7c59ef09949f,0xc9ce42117cd7a9,0xc9cf153457dd6f,0xca7c70fe61991c,0xca7c70febabd71,0xca7c70fe6198f9,0xca7c70feba87c4,0xca7c710513896f,0xca7c598379674e,0xc9ce41a5ecaab1,0xc9ce41a5ecbcd3,0x6cfe011abf53,0xc9ce41a5ecbcd2,0x6ce67f809d32,0x6cfdfac1ab33,0xc9ce424a96e0b1,0x6cfea5c4e331,0x6ce7242ac110,0xce91002fae06ef,0xc9a2c81400c80e,0xc9ce4e0c9f4f6f,0xc9d2e4b6d4659f,0xc9ce4e0b63f78e,0xce9100365ff76f,0xc9ce4e0b63f74e,0x6cf2e4f7d7ae,0x6cfdfc4bef7f,0x6cfdfabe7153,0xc9ce41a5ecaa84,0x6ce9fe2d518e,0x6ce71e31b416,0xc9a2c81400c66a,0x1935b4207cc9517,0x1936999060c6ce7,0x98588fb1e9305,0x20ca91b3d942815,0xc9ce4283bec1d5,0xadca59dd135cff5,0xc9cf4430d9fd95,0xcc029e62316baf5,0x1935b3a44f6902b,0x1935b22c35c6e0a,0xc9ce41a58d1f35,0xc9ce42117ca405,0xca7c70fe616555,0xc9ce41a58d1f2b,0x6cfe00bb21ab,0xc9ce41a58d1f2a,0x6ce67f20ff8a,0x215551217d39157,0x1935b3a40f5127f,0x11a13fa1823e7ef7,0x1935b458d2b8047]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelNA s15_T 7 s15_d_7_3 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2434 [0x93230316b1ea204a2c19912019912200,0x9939380910923db296a2c13165a2c1b9,0x950d59039b93393478a2c1b9367a2cb9,0xc50d50d0250d7197a2c50d5a2c4e0295,0xa2c8a8a028a3b8b68a62e022122189a2,0x2992a9914141153a2c0bc911412a2c8b,0x10d3910d21d739ea2c1da2c9910b9a2c,0x2c492fd10d0a2b0afb710d75b398fa2c,0xa2c066da2c10d10d0baa2c240d0b0b4a,0x200ebd0a0ada39ab246b915a9b2b9221,0x30d8d8f204669911b2c22000224665b2,0xdda441122004411443e2004400224b2c,0x10330d30d4096b2c420b999095b2c430,0x9b2c2391b2c08b2c010f327b2c0930d2,0xd188888cb2c8092bb2cb9ab2c096b2c2,0xcb94c2c396270682c2c26b06bab2c230,0xbb9630d248c2cb9b97c2c66c2c6b15c2,0xc2c30d239b93fb6698b230d61ddb9b63,0x2c50d19cb2c3e02959003bb9b9ac2c69,0xba9db2c0002da22da0888bc2c0251b6c,0x3d2c309eb2c109330d888fc2c028b66d,0x211b7c2ce91d8f17fd5abbca7a35d093,0x6af7dcb4cb4b9cb46939b9883b2bbc2c,0xb2b2bcc2c2991fb2c2b43b2c4e3f65c9,0xdf93930d30d0afb7da20ab930dda2081,0xf2db294b2c2da0b0b2b2bdc2c2392b10,0xc26b0c2c01f0aba20f20b1b693093901,0x4ad2c15a4b3b21626b0b9680b2b2bec2,0xad2c490afb24a2c491696521694bd2c6,0x2d90eda4f8f6bb1a02660cd2c625b249,0x5a7fd7b17b17b1e1da2408989d9f8f7b,0x666a21e3f6464664667fdf3f5a4b3b21,0xf6249b0cbdafd2c26e92622ea0e3ff3f,0x5a2c7a2c0b929925b2c991e2c161b909,0x555b96b96b2c00d1e2c6a2c8a2c0a09f,0x7d330d4182e2c5430d1da44130d39314,0xbda420ad9d9ba2b3e2c602b2e2c26084,0x88e2c120e6b1130d18ebda18b2121db8,0x5430dda44130d6b16b5195430d1ae2c1,0xb9e2c21be2c2239508e2c030d418be2c,0x3de2c639b2c33009390de2c0308b2c31,0xc1b966b93b17b2cb933b93b9663bb2c3,0xe2c050d0cb2c50d50f2cb9fe2c6b9ee2,0xb68a2db2c8a02f2c3bb92021f2c9b09e,0xd39699b9fb2c86a4fe2c5a35aeb2c4bf,0x71c2c3483f2c250f2c0a10d0aebba30,0xc2c3231030d6b96f2cb95f2c4213930d,0xc2c3bb9393b97f2c3ed680d74b9b9214,0x2c030d9f2cb96b98f2c30d3bb9666165,0x2c2496f2c7c2cac2ce911b5f2c6c2c9c,0x2c3a2bca19fb7b7a7a50d19fb1900aaf,0x2c2b5552b52b5819f7a1b107a20d7abc,0xdc2c7da700b19f6a6a406a6acc2cc99a,0xfba3b0a089babaaa2c1bda7aada7bada,0x47d25b2224939336b09269598cb29829,0xb15abbca1a0935a3091a2349b98fd204,0x5c9b9b98ff2c4b1b125a6b0e5ae98fd7,0x3901f3980bff2c66a426668b2ab914b9,0x8f0edb490a0af90ecb701f399d2c0a0b,0x14b7a7b7b18a7b1a9228003c0a3bab2f,0x696694849f4b1b12fc2c5a7b5a7fd17b,0x20b49f66a420d2c6ba2c68b6e3f1466a,0xa4adb492b0a0ada490ada1d2ccbda492,0xd910df9d9f90a8403c0a3bab2ca2c0ab,0xd45d20da1d11104f104f13d2c8603c3,0x7fde8fe97be95a4b2b2b19f418b4d2cf,0xf8b1d9ad2c12df93ad9f910d7be9a03c,0xb269309091643b1db29cb0b53b2b2b29,0x161593db95514489db4949412eb54698,0x9b96a69612a2c696b03c1b96548b2a1e,0xe3f2ac03ce3f7d2c2ae3f2ab94904f26,0xb39f0a4d9da2cd955ddbc949ab49b03c,0xba03c0afb20ada0ada10d0afb72b2b2,0x7aab109330d39f03c390afa2c8d03c0a,0x1013c22990b12bca6b2910b183ae917b,0x96992495b26013c2066b0969f2113c42,0x1e9e9413c577313c49696413c69313c6,0x80d11991116013c1513c9980d1194664,0x441e094e2004409092299713c11613c,0x2797979f6226247d6813cab440909220,0x3c79791a79479792792613c6a979a979,0x890a5b1e89c13c5b8951d713cb13c1a1,0xb269fdb298989d9a13c894813c0e89f9,0xb29b99e13c109d13c194319b09091095,0xb09f13c6a96a9fb6a9d13c622669a065,0xc89f9f9d949490afb739f9e13c3951d9,0xc996b1e03b0d9f9f9f13cf90989f9813,0x91165b216db29023c0e6b00997319513,0x5123c80d5223c6116123c098b2319b0,0x3936116169918499b713c023c696613c,0xa794669a97969014f698b89911680d11,0x94989d9498949bf9ab4976db68b3b791,0xd523c7979423c201b4a79a92b002b007,0xd20d423c1020d3a20d2bca191990d90,0xc7b089f98989ba7fb7823c9b758623c2,0x69bb1a794662b069695a8fd189898523,0x979f5b22690496989f8a69699a069049,0x21a2bdb7a1a24f5a1a81a1adb624f026,0x28b68b68b6b962662b9b23c1a1a423c1,0x1a794279696965b2696696099f61a794,0x23c4984b523c492493ba13c6b4a4edb6,0xc491d9ad2cf93af9d9d9e9e23cd9e91d,0x91b895b890a2af23c892b46d9d93b623,0x14691b69db0b589d999fab494895bdbc,0x9db49d90e49fb7bbdb64941652394309,0x46239309690bdb2989d949ab49489ab4,0xb7033c498db6d23c6723c4649b13c649,0x49c13c49d949033c49bb9bf949bb497a,0x2929772e32e0337e298e23c49823c6,0xea20333c6233cea2e21e0277133c9933,0x6633c0939333939bfb6092db29834fea,0xeb75633c750d1e0295950d590ebb9b93,0x98a3b8b6498a2e01e27733c50d50d039,0xf1665133c0bc999cb499fa833c8a8a03,0xb62b000262262a99998733c6b12a2a34,0x33c333c933c2639ea0fa661a0398b668,0xe97a39e95ae9b33ce95aea6939a33c22,0x3c49690bc33c666a39634f6668c33c5a,0x98d33c8b495b39db49533c4a491b69f3,0xd66cb6043c09393936999bfb66092db2,0xdbb21d3243307030439909043c0399e0,0xa3e913b0b3b792798a049143c7050550,0x543c49443c399fd2a6460bc98243ce95,0xe903a7a7a20d1bca198b3a50d1919043,0xcc91b58943c52b5c98743c03a643c83a,0x6143c622db6266c9643c8ab60c96a733,0xe5ab43c5a5a7b5a8a5aa92db6b43c20,0xb62833c68b5e670da9f4b7ae926b5a7b,0xb33c09e9ccf1b99116809393a0da9f6b,0x998f43c1f3f1f0d8d43c1ab09e909113,0x29f0da9ff0d643c6e9f0dc33c20df0d1,0x96743cb9243c43939b93fb6cb427bddb,0xdb6e43c263b343c626641662ab9d43c3,0xccb42ab916465c92ab96b99949153cbb,0xc053c66a43c666166642af43cb96943,0xc0d39553c23c0d39453c20998253c474,0x453cc0d3b1e077b78753c0069653c594,0xced6b30d553cc0d9b6a53c3b0953cc0d,0xd1b296b4a2959853c2ac9753ce93a7b7,0x93ca309c0d4b29702922f00d329409c0,0x2bca6b293a3aecf83aab8cae919b53c0,0x53cc9cb4c9fcf4b9d53c29b9293ac53c,0xfbdc9c53c8c9829c9c981b59912a5e,0xb91b6969f53c09b08b653c40f00f53c,5]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := decSt W_tab 474 [0x11a1ac7bae92ceff,0x11a1ac7ba1e0cbae,0x6c573d00a80beef,0x6c573dbd7c21dc7,0x3a835e84209f7,0x1935b3a44bf46cb,0x1b1e327fb82d27,0x1935b984546cb0f,0x1935b9851f8ce5f,0x20ca91b3dce736f,0x1935c254ee397cf,0x6de90aa8294f,0x1935b3a3ede4299,0x1935b3a3ede3ee0,0x1935b3a3ea3f78d,0x1935b3ab0e614cf,0x1935b232f4bf2ae,0x1934560339a5b0d,0xc9ce42117ca3d9,0x1935b9851bb1904,0xd9d8b25c2934,0x1935b9851bb4ad5,0xd9d8b25c5b05,0x20ca9273ddebacf,0x11b5c9c412dbf,0x1935b98523683e7,0x193f38fb8d3da27,0x3774c5d7b408fc7,0xca7c718a041f97,0xcc096c10dd26887,0x193f594506ca477,0x1b3b8ceb4ec6ba47,0xca7f613e544277,0x1935e2a7e96d457,0x6fee3a5b65d7,0x1935b9851bb18e1,0x1935b9851bb1528,0x1935b9851be82cf,0x1935b98450c7f7e,0x1935b3a3ea3f761,0x193f38f207f1c5d,0xca7c70fe616529,0x20ca9270b0fd257,0xd9d8b25c2917,0x20ca9270b101e31,0xd9d8b25c74f1,0x20ca9270b8b3d57,0x11b21a5ec5af7,0x3778de0ff8e9eb7,0x20c3c4cdebeec37,0x1935b3b362fcd9f,0x2e4204b026007,0x20ca9270b0fd251,0x20ca9270b0fce98,0x20ca9270b133c3f,0x20ca926fe6138ee,0x20c3c4c531c31c9,0x1935b3a3ea3f733,0x20ca91b3d9427e7,0x11b5c69724547,0x75a16d9227,0x20ca91b3d947775,0x11b5c69729121,0x75a16dde01,0x20ca91b3e0c28f7,0x11b5c69edb047,0x20ca91bc936e257,0xcc0d84492207777,0x20ca91c351ffe7f,0xd9cddc6c553f,0x20caa7be24ac117,0x18fb4a72b97,0x20ca91b3d9427e1,0x11b5c69724541,0x20ca91b3d9427dc,0x11b5c69724188,0x11b5c6975af2f,0x20ca91b3d9427de,0x11b5c5cc3abde,0x20ca91b3d9427e9,0x11b15d7f54589,0xd9cce4e07ed3,0x1935d4b2327f7e7,0x1935d4b2f5e9027,0xd9d9d001738f,0x195d250c23a2537,0xadca59dd1add0d7,0x5ddc8b4c585f7,0x1934679d509d7d7,0xc9cf443151fe77,0x1935b3a3f1bf821,0x1935b3a3f1bf468,0x1935b3a3ea3f7f5,0x1935b3b2328329f,0x1935b23a18e107e,0x1934560a5dc78dd,0xc9ce4283bec1a9,0x1935b3a3f1bf817,0x3bfb11874f,0xc9ce4283bec19c,0x6cfdfae085e8,0x572461a10a5d,0xd9d8b25c29a3,0xadca59e5cd88a37,0x1935b3c6d391ec7,0xd9dad442b777,0xadd127889297051,0xadd1278892cda3f,0xadd12787c7ad6ee,0xdadb43fba067,0x7633739377,0xd9cd7d353c71,0xd9cd7d3538b8,0x1934679d491d6bf,0xd9cd7d38a65f,0xdacf767ff5fe,0x583d90566849,0x3774c5d4878df1b,0xd9d8b25c859b,0x1935b3a406f5e83,0x376df831c279c77,0x3774c5dc76ca3a7,0x1defcfda365a7,0x2a2d757ed9927,0x3774c5d48788291,0x3774c5d48787ed8,0x3774c5d487bec7f,0x3774c5d3bc9e92e,0x376df829084e209,0x1935b3a3ea3f780,0x19366d7d5fc6d27,0xcc029e6aeb97537,0x6e2ecff915787,0x1935b3aca46b181,0x1935b3aca46adc8,0x1935b3aca4a1b6f,0x1935b3a3ea3f77d,0x1935c254ea94c3e,0x193466252f7b49d,0xc9cf4430d9fd69,0xf091aa00cd7797,0x1935b3aca46b177,0xdf500c6afa3bb7,0xc9cf4430d9fd61,0x6cfe860b4301,0x6cfe860b3f48,0xc9cf4430d9fd5f,0x6cfe860eacef,0x6cfdfa6888fd,0x6de90a6dddbe,0x58260ebc461d,0x1935b3a420755bf,0xcc096c0db0a5b51,0xcc096c0db0dc53f,0xcc096c0ce5bc1ee,0x1935b3a44f62fe3,0x1935b22c35c0dc2,0xc9ce41a58cbeed,0xd9d8b25c37dc,0x1935b3a3ea40983,0xd9d8b25fa583,0x1935b3a3ea40982,0xd9d8a5ada232,0xd9cce4e09121,0x1935b3a3ea4098d,0x6cfdfa689b0d,0x1935b3a44f626a1,0x1935b22c35c0480,0x1935b3a3e9d24f9,0xd9d8b258c0f9,0x1935b3a3e9d24f8,0xd9d8a5a6bda8,0xd9cce4d9ac97,0x6cfdfa61b683,0x1935b3a3ea3f73e,0x1935dcc782e4bd7,0x19c9f4b36bd3087,0x1935b3a3ea3f7fa,0x1935b22c35c0a0e,0x193455fc7aa726d,0xc9ce41a58cbb39,0x1935b3a44f62caa,0x1935b3a4631844f,0x1935b3a44f62c79,0x1935b3cbfc19e47,0x1935b3a44f62c6e,0x1935dcc7831b5cf,0xd9cceb32b42a,0x19c9f4b36c09a7f,0x1935b3a44f62d2a,0x32af376d4772df7f,0x1935b3a3ea3f6ff,0x1935b3a44f62c2e,0xd9d8abffc4de,0xd9cceb32b3cd,0x1935b3a44f62c39,0x6cfe00babdb9,0x1935b3a3ea3f734,0x1935b3bee44fda7,0x195bc99938c36e7,0xdb21c8ca06c7,0x1935b3a3ea3f7d5,0xa5f26d00e7f07,0x193455fc7aa7093,0xc9ce41a58cb95f,0x1935b22c35c08cb,0x1935b22c4abf406,0x1935b22c35c08a9,0x1935b236213ffee,0x1935b22c35c086a,0x1935e41f3825d1e,0x195bc9986dd9d8e,0xdb21bc1b6d6e,0x1935b22c35c090b,0x13349ab7e61c3a2e,0xa5f26c35fe5ae,0x1935b3a3ea3f6fe,0xd9b569988fd3,0x1935b22c35c083f,0x6ce67f2099bf,0xd9cce4e07ead,0x5723836f0045,0x1935b3fa66bf617,0x19367b72534b157,0xc9ce41abb5af19,0xc9d843cddb0da9,0x6cfdfa688951,0xe0ed848d85c229,0x67611c8a995e9,0xa87bb0a98c76cd,0x6d5e16023227,0x6d000f99a9b1,0x6d000f99a5f8,0x6d000f9d139f,0x6cfdfa6889b9,0x70c1bc17ff9e,0x5afec06667fd,0x6c507012008c520,0x6c4f12714c4e14d,0x6c507011fce7f04]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelNA s15_T 7 s15_d_7_4 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2245 [0x53d5b2163c809b909853c08d753c0cd,0x288888663c80926563cb99b0988263c2,0x9363c8b8999969b9f43693631b99db29,0xd669563c6b09ea6e63c09463cd63cea9,0x73cb96f63cb93163cb93b936693a1c61,0x1b99396696763c1bb9f19663c173cb90,0x173c9bf9cb991963c4073c9909863cb9,0x19ea0003b0003273c741ea0a63c49909,0x238773c41ea0673c78473c004373c73,0x39083c1888888973c2046631ea8b2200,0x8283cea6ea013c183cea00dea32f22d1,0xa883cea88c9f114fd3939ea483ceaea6,0x6373c439a83c1f73c983c1ea67114fde,0x321203f9f41ea773c78e9f1383c30dfb,0x8d39e9f6b483c2f9f309ea0944f3273c,0x3c21d933c8b244f2113c4a1cdb290df1,0x39391b8983c09e83c09b9083cdb309d6,0xd9f0eb5f83c7519c9f0c0d88888f83c2,0x8593c3193ce913b473c369093c3b791a,0x41ea693793c69c0d4293c2a1bb3b573c,0x673c369b93c349493c89d954f788893c,0xea7d73c0003b00030c93c0893c49ab4b,0x28b2002301a3c78f93c00998d93c7319,0x985a3c11d83a3c2062a3c63ea11de73c,0x99a3cab109398a3c109697a3c19c93c6,0xaf36e93c81af1f73c3bd93caa3c11d10,0xe0918b222db3b00b93b12af3939b9311,0x93950d0190c0de22c11d1092041119b0,0x399112b0a3c3092bf93c31b5b29a3c06,0xea0700ea77aa3c09269c0d2b1a3c809,0xa81b3cea8fa3cea0ea0ea8da3c19eaea,0x3cea1e084b3cea3b3c183ceae63cae0e,0xb3cea2ea6bb3ceaea0ea072ea088886b,0xa0c3c283cea61e23e0222ea8eb3cea8c,0x94bbb3b3c883c3c62c3cea22001c3c6e,0xea64b3c88888ac3c0988abcbda3c28d0,0x61ea3963af69f10d3c383cab5b3c666,0x2ea03d3c662d3c61d3c6616ea3963962,0x110909109093e21e0090922ea097a3c,0xb3c004d3c7000707f22ca7f110909220,0x22023988884af3901905bac3c19c9f0c,0xb28bd26bc3ca9d9f00b3c02ad3c39fa7,0xb5a6b3cea7a65d39e909ea88884b4af8,0x62e3cea83b3b6d3c9b09095fdeb2c3cf,0xeb3c65b1b3c6a63d63e3c16783c67b3c,0x3c2ea3982b2b3b7d3c6b116fddc3c13b,0x2b3cba75dbb096e3c0939fa13f8b9b9b,0x1b1b2b3b8d3c393d3c883c4bfb3c0a6b,0xb9d3c39fc3cf9ea85df92639bbea2ea0,0xd3948ae3c8c3c29e3c7c3c80b5e3cea3,0xc6c3c51da33cde3c19953c5a1c1cd4af,0xc3c88888fe3c4e83cee3c99099c3c6a3,0xab9e3c5b697f3cea9985f3c7a3c8e3c0,0x9cf3cae3cbf3c8b4989f3c698f3c169,0xc20f3c8f3cac3c0fe3c1df3c6be3cafd,0xf3c5fd1f3c099f3ccc3c339ef3c69bc3,0x3c13f4f3c093493f3c39af3cdc3c6fdf,0x4409091919440909195b697a3c264fec,0x4409098004c19194448a3c1e0964fab4,0x6a99a05b25b2004c695b809239204cab,0xc1a0ea9091a9a3c81a22a949104c79a9,0x4c89f9f949390af9fb7d90ef9390a304,0x36f3cea0003b00d9f9f9304cf909d920,0xb9669b939b9404c7b78504c0069404c7,0x4c69b9637f3cea496969a53c4932d69,0x4c0b1b504c3db8f3cc0d8b498804c697,0x649cf3c1ea62ea2db60ea0ea77af3c60,0x72df84977e04cead04cea8b04c1bf3c1,0x8498114cdb6ea649014c666497eaf04c,0x4c0707714c49614cea514c6414c6314c,0x4c80396278a14c788af39590d314c7b0,0x1e9e91ea1bbdb662b8af3961a414c6c0,0xc6ab664668d14ce91b9af6b1e93ae90b,0x91bb497f14c6d14c6a14c6b1514c6d04,0xe14c49b14c39714c49e04c496b4a4494,0x30d8024c20469913900024230df14c49,0x30dda61dda69396324c6b092af39224c,0xe2db3b02824c30d888424c39324c9969,0x4c0203c30d8924c2039b9b93091af8b2,0x9447b124c411b4b024c5b2524ceb5042,0xfdcb9969df3cea20824c5b2669224c26,0x96dac24c78b498d24c698b24c996943a,0x6b9649694dadb626696e24c42d24ce96,0x41db92959da3b0eb96f24c693930d61d,0xd19da313c70fbbb2959dafb61ddb8bda,0xda5b269da8888034cb9424c05f63c50,0x634c663b034cb9524c2668a641d3df9a,0xc4dfbbca2cd834c093073c309734c093,0x2b2b134cb9624c924c17fd413ce916a1,0x4cb966b6f5df621b69b93098b2db2988,0x969b9d34c69b9c34cb9934c6234cb972,0xb9a34c6334cb9a24c499166482f5b96b,0xf949390a65ffb7da30d390ada41de34c,0x3c6b0969f64f0b83b0b434cb9173c10d,0x91b58c9bbca81bca7b83a488b24c690d,0x4af00070070ba4a8b69db2929fb5c98c,0x6d3c1950d7888aaf2079034c8af93fa9,0x134c9af3a2bca7b83a1950d344c50d19,0x944c5334ca14c844c58883baafe9020d,0xb044c2a0a3fb0d7d3cc981b58c9a44c5,0xc39089434cb3ff977707d44c770085b2,0x80ba5f44c50deb74a2959071b4b2b144,0xae95a0b4b2b244c690b14c8d3c4ababa,0x5ae93aa98a054cdba95af698adb62a65,0x688bafaafe921a534cc14cdb7a7afbbb,0xcd3c796a6a2aa0d62aab68b68b66db8b,0xbb4972db67b023981bfb044c2a2c3f1a,0x9a0490bfb144c8b249634c49304c6b4a,0xbfb244c5b2496af490e5b2db79698a69,0x8092e909654c39734c09fd3c113bb490,0x10df94910dbbea9917af1997b3ea9b09,0x9754cb53cc6f3cd383e91e3c49309093,0xce9834c3113e9093e9b33c3e909854ce,0x54ce9388bbb344c39e93b090ee909954,0x54c1e54c309ea09339d54cd54ce9093c,0x92f38d199a54c164c1064c1a34cd14cf,0xb7aea8fbbb444c2ae9f0dc33c20dc53c,0x39e9d9b34cf93a3af910d5ae9464ce94,0x4c1664cfb8bbb0b0935ae91bebbb544c,0x4c69e9e14c70dd33cba1c48db54c5a76,0xb9624316d34c092e3c6b091b0bebbb64,0x4c6744c2244666b16593c62d53c065b2,0x96b090af6db29cb29db642964c396e5,0xe34c498961b8b49b9f54c69844c69b93,0x4c4c9c9b64c4a64cf14c964c4b9cb489,0x74c4274ccb42a8074c40bf5e64c2a8c6,0xcbb6574c46cb4474c4b916b9613e3c43,0x4b0bf674c6064c6944c640bf41666e53,0x69b91b9165a74cb9c9a2f6b988774c0b,0x960e2a6bb64b966946b91bf164c6a44c,0xac74ccb7bb44c392ad3f5bdbc9c91bf8,0xc37d4cd674c6d74c9912aa0d5c9cb462,0x2ea620c74ccb7bc44c692a4e3ca0de33,0xb49fb7e74c6464c6d44c666d9993c776,0x49e44c69394ae74c0e496bab4910d49b,0xa6e3c8b6b4a69b93940923eac74c564c,0x69b93c6db64969336b096969598cb290,0xdb498b493b698b498b49b9664c69f44c,0x9919909109119f949d74c764c69fb249,0x2c1901909f192959084c19909f74cab1,0x6906b096b0988284c19184c09b9f707a,0x19db1e0bdb6692b184c0969626f74c26,0x90969db29684c199584cdb1b99e9131,0x141561411db69969284c1bcb6668b238,0xbf91e2cf9497bb49784c616384c1bcb6,0xfb6784c49684c49484c0b498a2c084c9,0xdb]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := decSt W_tab 474 [0x6c507011fd0c829,0x3a7fb5708c1e7,0x3a7fb570f9d2f,0x3a7efef19c807,0x6cfef1f45f1f,0x3a7fb2440b4b1,0x6c507011fce7d3c,0x3a7fb2440b0f8,0x3a7fb24441e9f,0x3a7fb17921b4e,0x3a7ef56c50a3d,0x6cfdfa688933,0xca7c59ef0960cc,0x6d5c010b58e0,0xca7c59ef0960cd,0x1053bcceba98d,0x6d5c0dbd5c30,0xca7c7170a382ed,0x105534e85cbad,0x6cfdfaa2d41f,0x20c3c4c535679a0,0x20c2672481295cd,0x6e0c59c15fcf,0xc9cf5bb2ae6b19,0xc9ce42117cb650,0x6cfdfaa2e2e4,0x6ce6eb1096b2,0xc9ce42117cb651,0x5723ef5eff11,0xc9ce42117ca411,0xc9cf1533f7e8c1,0xa1588935c1fb3f,0xc9ce421175d20b,0x6cfdfa61b83f,0xc9ce421175d200,0x6cfdfa61b707,0x6cfe6ca3d449,0x6ce6eb09b228,0xc9ce421175d1c7,0x5723ef581a87,0xc9ce41a58dc219,0x572383700ad9,0xc9cf1533f7ee4d,0x57f711da370d,0xc9a38f3c94bd33,0x2c711a7705f3,0xc9ce42117ca408,0xa1588935c1fd54,0xa1588935c1fd60,0x5723836f00f0,0xa1588935c1fd29,0x6cfe00bb0231,0x3add6c6ef2,0x2343fde1aa4,0xca7c70fe61b86e,0x6d5c0d7ff9fa,0xca7c70fe61b86f,0x10552dc44012f,0x3add6c3e0a,0x3add6c8c6a,0x3add6ffa11,0x3ad0bdf6c0,0x2f0ff0e5af,0x11c98b051085a497,0xcd8bdc635aed49,0x414be413d3609,0xca7c70fe61656d,0xca7c70febdf568,0x1e3db6bd5b34bb1,0x99b4bf6d02a67,0x6cfe011e1a73,0x6ce67f83f852,0xc9ce41a5f017f1,0x572383d260b1,0xca7c70fec14ea9,0x11c98b051085d695,0x6f032a564295,0x2343fde4c75,0xca7c70febdf5b9,0x6d5c0d7fa6f9,0xca7c70febdf569,0x10552dca03e29,0x99b4bf6d05c65,0x6cfe92bd7845,0x3add6c6ecf,0x3add6c3969,0x3addcc370b,0x3ad11a33ba,0x6cfdfac518c9,0x2f104d22a9,0x6d5c0d831457,0x3b103b255f,0x6d5c0d8363e5,0x1df5a8b931717,0x6d5c0e055e53,0x11b21d83fd879,0x20c3caa6636bd8c,0x11b21d83fd4c0,0x11b21d83c671e,0x11b73eb0fd14d,0xca8092d327fe17,0xca7c7196b61f38,0x376dfe096ed6a7c,0x1defcb1774e18,0x1df4eb79c229d,0xdc980a7c3baf17,0xca7e762e4ee988,0x236af7a40b6a6c37,0x1e79906931deb5c,0x107580c313248,0x10552dc43ae89,0x2343fde1a81,0x414be413d005c,0x2343fde16c8,0x2343fe1846f,0x234332f811e,0x3add6c3e97,0x3add6e94af,0x1b3b201096d319bc,0xeb4fef46fb038,0xeb4f326f4097d,0xca7c70fe6177a0,0x6d5c0d7fb92c,0x6d5c0d8326d3,0xca7c70fe6177a1,0x10552dc43c061,0xca7c70fe616561,0xca7c59831972ad,0xca7c70fe61652b,0x6d5c00d1110b,0xca7c70fe616551,0x6cfdfa6888b1,0xbf6b32614102557,0xca7c7104b394c1,0xca7c59831972a0,0xc9ce41a58cb603,0x1e3db6bd54fe95f,0xca7c70fe5a935b,0x6d5c0e80c5b4,0xca7c70fe5a9325,0x6d5c00ca3f05,0xca7c70fe5a934b,0x6cfdfa61b6ab,0x6d5c0d7fa6dd,0x3add6c394d,0xca7c70fe5a9350,0xbf6b326141021a8,0xca7c70fe61651c,0x6d5c0d7c4249,0x6d5c00ca3ef8,0x6cfdfa61b6db,0xca7c70fe5a9317,0x10552dc3cdbd7,0xca7c7104b39a4d,0x10552e295e30d,0x6d5c0126c9af,0x2ce5d8218d5a7,0xca7c5983197653,0x1053b60fbbf13,0x6cfdfde07917,0x3add6e1c55,0xa74e9cbc016a7,0x5a5bbf21a27,0xc9ce41a58d70a1,0x5723836fb961,0xca7c70fe616558,0xca7c70fe616564,0xca7c70fe61652d,0x6d5c00d1110d,0xca7c70fe616545,0x6cfdfa6888a5,0x1e3db6bd54feb74,0x1e3db6bd54feb80,0x10552e295df9b,0x1e3db6bd54feb49,0x1053b60fbbd49,0x1e3db6bd54feb61,0x5723836f0061,0x10552dc43ae05,0x2f0ff09285,0x11b1878cc8b17,0xc9d325ecdedcef,0x6d047323cecf,0x6d009b3fce21,0x6d009b3fca68,0x6d009b43380f,0x6cfdfa688935,0x71c44db776fe,0x3add6d9ab9,0xd02e78dddc13fc,0x706f832b1dd8,0x706f767de9cd,0x3cb98116f1,0x3cb97fb909,0x706f767c882c,0x3cb97fb550,0x3cb98322f7,0x3ad0bda46e,0x20c2673d1a0fc7c,0x11b15d9041b18,0xc9ce439b0b1d00,0x6cfdfb77709c,0x6ce8749efd62,0xc9d1ede5a20aa1,0xc9a667ee3edb60,0xc9d1b31c5d5b48,0x6cfff6323af9,0x6ce8749818d8,0x3fcc9c865f,0x20c3c4c57c5405b,0xc9d00bfe781f77,0x20c3c4c53157414,0x20c3c34d7d4539e,0x6cfe00bacc7f,0xc9ce41a58cc9fe,0x6ce67f20aa5e,0x20c3c4c57c5406b,0x6cfef1f45f2f,0x11b21a570f046,0x20c3c4c531c4f5c,0x11b21a57109d8,0x11b2198c2742e,0x11b15d7f5631d,0x7bc689069807,0x1defc7eaf4497,0x3add6c3d26,0x3add6c56b8,0x3add6fc45f,0x6cfdfa68a61e,0x3ad0bdc10e,0x2f0ff0affd,0x20eb362d63aae75,0x20c3c4c531c815f,0x20c3c4c531c32f6,0x20c3c4c53a8c100,0x20c3c34d867a08a,0x20c2671dcb608e9,0x376df8290853195,0x6cfe014e196b,0x6ce67fb3f74a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelNA s15_T 7 s15_d_7_5 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3660 [0x4cab11991b991b99363c1ab199263c09,0x4c80d1113116463c180d199984c10988,0x991b916c84c3941b9fb66799b84c11a8,0x936d84c109393333939bfb6b95b2db29,0xb58c84c0e19db19b9f0663c2959e0d1b,0x69294c5b2763c269e0d88f84c19e84c6,0x98883be84c5b8b66dba9a90b884c9a02,0x9794c1394cdb09131995a863c19db2e0,0x894c13bf84c09141cb6963c5c9141119,0xd39f90b984c490afb7bbf9b909e0d99,0xb993939b095b2db29880b3b094c0939e,0x9f74c09994c99993b194c1b1e99b63c1,0x4c0909a94c1a0ea9091a8a884c1a81aa,0x9f9a94cf909d9084c5b89d9f9f910d98,0x909b94c8b66795b7979a84c8b68b6d9f,0x9d9b94c8b09895b0e89c94c5b89b84cb,0x4c993198d94c339919e63c6b01b29898,0x131b99396b961399710df94c8ae94cf9,0x4c00190a4cc84cd84c19e0d31160a4c3,0xd581a4ca9a961979a9e84c809a0a918,0xb0db0d1a4c419f84cc9384c2b55b0d5b,0xcf93b89f9484cf97fb7f9094c77192bf,0x490adb49584cdb991b1b292bff9f92a4,0x9a9db6a9a90969a949699a9a6904a4c0,0xa9a9fb66a96db66a9660269294c5a4c6,0x63bf1aa9a9fb6394c0e7b5a2ea96a4c6,0xbf594c49db64bf1a61a4c46494c68b4e,0xcb99882b2a4c2b68a94c01d4adb49495,0x909d9f9d9f989f9490afb739994cf939,0x9f989f9e9f9794ce99909d9f96a4cf9f,0x94c2a991d9f93bff9f909684cf9f93a8,0x93b2bff94784c5bdbc95b89d9d94bd98,0xbf9d9f9490afb8490a8aa4c731b29d9d,0xbca33093c94c39ca4c39f9d9f95bff9b,0xbb6b29bbca19ab1bbca3ae90909197b2,0x4331e0441e300444330044433000b17a,0xa4c554442e37744335544433558da4c4,0x4c00dfa4c2b06b00d381b4c37744338f,0x790b4c4a79798a791a792b05b4c7983b,0x9b78910dda4c387b4c16b4c79791a793,0x89ea4c896b895b899b7bb4c8989b4c5b,0xb5577553e06e298989d96b4c893895b,0xb01b4a8a4a791ace07755cb4c90d0029,0xa1112bca5e3fb4c4aeb4c79db4c1a003,0xb11db4c7acb4c6b29311473c0b111bc,0xc2b5529411573cc9113e53e419440c4c,0xa77297895b89baebbace71c4cc911eb4,0xafd2c4c409db3201c4c890c4cd9fb4cb,0x1e5443773c21d3c4c242c4c39afd3943,0x85c4c54334c4c21d1e433f9f391e4334,0x60288c4c35c4c7928b606947d37c4c43,0xa8b2e2db3b0289895b89d9ba2b6c4c8b,0x117a5abbca33093888bc4c204b96309e,0x4fc4c15a4b3b2973c7b111bc4ce90909,0xc16652a73c611cc4c6111e50d4c64464,0x1d0b390a54f0adc4c3951d21d28b21d4,0xa0a10d0a813c890a0a10d1b890afb72,0x4f2d4c41ea021d4300bfc4c0a0afb289,0x433d4c55e45e32d4c21d44f245550434,0x443e34d4c21d4443355444335521d21d,0xd4c8b6088c4c37d4c21d443385d4c554,0xc79798a61a2b02b0797983f7988d4c65,0xdda4c38bd4c1ad4c79791a793791b3d4,0x89ea4c2e89fd4c898dd4c5b8921d8910,0x31ea22200028989d9ad4c893895b895b,0x616544113631646254508880e4c20466,0xe4c554e4c90d0020551b90d55ce021d4,0xe4c67e4c1a00228b6eb1a8b63e06e285,0x3b23110e4c7b11120d1b117a5a5e3888,0x113e51e40d4c1e48be4c117e4c5a4e4c,0x63121d2508de4c118e4c65524111e4c6,0xb0b2b5e4c894bfbd92e4c0a7d1c89ba4,0x1b0e896b891b89fe4cfbd921d1b89ba0,0x9ae4c0a6e4c7b221d89d98d1c890a10d,0x991980d80d00d1380db96ee4c89ce4cd,0xd00d80d00d380d00d380d80d00d3352f,0x13cab00d800d3330f4cab0e00dd0d380,0x2f4c00d3331f4c9bd0d2bd73c00d3335,0x1636b930b65f4cd0d334f4c993f4c00d,0x980d17f4c366600d36f4c2be73c63661,0x9396b1396b16b1116f4cf73c1191f4c9,0x1b96eb31163b93b919940d18f4c80d19,0x80d780d3b80d80d00dc9f2edb199f4c3,0xc00d340dcf4c50dbf4c80d80daf4c377,0xf4c8a00d8aded6ef4c8adf4c66d9f613,0x98a005c8a3baf4c3ab8a8a498a8a63b3,0xa16783c14f4c9980d111205c091105c1,0xd3910d40d40d99305c1ff4ceb32a9912,0xb7f4c10d713c5f4c10dd0d10deed0940,0x364fb6710d10d1b3bbf4c339395b10d0,0x605c79505c3b791a405c99498a4a4939,0x94fa79793b7979a98f4ca97979705c79,0x9f90e895b1e8940d88940d796bf791a7,0xfd4ea093c4c78989d96bf894393940d8,0xc33f9f41ea4c4c70e798a8a4a493393a,0x5c7949a05c8a496c4c791afa4c349905,0xc791a793798a791a790b4c1b4a0e79b0,0xc4c895b9b79b78989bfd890e40d79c05,0x90d5e58989d9c05c89389d9497d4c897,0x7755015c90d8e05c391e57775577551b,0xbe05c2e493e2c491a6b4a49394493157,0x4a3b1b4a1b4a493b79498a3b79494981,0x315c1af05c4abb49fa7949ab8a3b791a,0x1e9e911e9e91120d0b15e3fa49415c79,0x2a113e52b5e4e9e9110b8015c3a39311,0x44335e292a2a110b215c553942a112a,0x1e33e200443322774433002929441e30,0x615c79695b20269515c21d4433220044,0xb79b7bfd8940d7974f791a7939a02b02,0x8815c00d8989d974f89349515c890af,0x92b0c15c798a15c00de05c2b06b00d9a,0x791979f05c4a7979af4c79a909a795ba,0x20d3e1920d191920d00d198bf79797bf,0xd7bf091920d015c3a0e20d4e4c20d7a,0x5c9b789bf4c5e4caa58025c199bf20d2,0xc896b8908f74b894b899b7525c898822,0xc722932943898988bf40d3b89f9896e4,0x94791919725c4928b603cb262679625,0xcf4c143c28c4c21a61b4c00d58d8825c,0x9c4c791a2b4c47d388a25c79f815c4bb,0xab69698cd499b092335b2369db294969,0x20498d25c69915c38b49696e2c69522c,0x115c6b5acb7a31ba25c60924949f25c3,0x135c5b29a23215c8b666a4e25c6035c4,0x3c622c3bdb49c25c10d235c791ab25c3,0xe00d8a6967b069335c2b0798a490aa1,0x98a79435c8a6600d38a505c689f8a666,0x935c61a335c8735ca9635ca9535c7b06,0x35ca15c47d035cbbdf4c3b4c00da35c2,0x9f8a5b29a0494b4c79935c8a79f8a88b,0x5c698b49db79698a69db798b49db7928,0x98a791a795b4c1e79935c8a498e35cb1,0x8adb7969045c79791a79379b05c3b797,0x498a3b791a793b0e791a49db7969145c,0xa79445c49345c79245c1ac15c793db79,0x4949545c604949ef4c069a35c79db798,0xb35c1a61aa960b6495b28b6026947d32,0x315c3b1a1aa9db4ccb7a7b5a245c1a1b,0x745ca98b6a9a979645c1a1a7bf5b791a,0xca0d79ff4c79eb4c0e8b6345c79f35c6,0x99a9a2b0227969845c791a7947979415,0x98a791a7979c35c8a8945c7949a98b67,0xb005c4a49498c45c1ab45c791a793797,0xa2b045c497b435c498888e45c74f496,0x5c8bf40d798a94c01d7b6b4c4a62f36d,0x55cfbd9e9d9be4c3a1b38355c31b0b64,0x4cab3af9d9d9f9d910dd0de9755cd985,0xd9645c9bf40d09d9ce4cd9fc4cd9f90c,0x955c09091343c0d4c46114519855c5d9,0x3c4119545a55c4147d035c54105c0af4,0x55c41745c5b55c42a2b4b909205c1859,0xb89892a305cde4cc9c55c4d55c1440dc,0x91c4cdbc92e89a55c892af55c89e55c5,0xb5589d9845c8940d489ee4c891d4c5b8,0x494369eb5699b0923218b49443131db0,0x43383feb55441e38b494431355443355,0x944339335b2793c543cdb0b55065c494,0x65c44335544335540d165c43945c5093,0x1393bfd465c4433a45c135c55441e382,0x7665c4b8898898910d165cbb49aa565c,0x895b895b1e895b89065c49890aaa4b9b,0x20324093902932940989d9b45c8940d3,0xd7b4cd0d48b09b9765c2b889b967098b,0xc5bc45c025c439390e40d993cbd4c640,0xb298940d8910dcd4c8b4c40d0940d565,0x10d40da93c40d8940d38b093931b5b2d,0x865c9b789d0d40d7b5bd45c125c3895b,0x940dd9f9d9d0dcb7a65c491b89d9ba78,0x65c1ed9e45c225c091ed9f939d9b65cd,0xcd940d40d865cf98d65c89c94cfe4c7c,0x25c40dc55cdd4c722c9b4cd0d392bb65,0x7ed4cab4c40dabfd940d40dfb4bf45c3,0xd940da65c40d965c40d3940dbb490afb,0xfd96b4b055c425c40d165c40dc65c40d,0x895b89fd4c89ac4c895b89bb4c1e89ab,0xc65cfbd98175c89075c8989d9155c893,0x3465c895b897e2cfb5b0e895b8968d89,0xea09cb19f55c89755cd9255cbb525c89,0x618b21db9b61ea1475c09375cab1ea09,0x190eb71929591930d1b916575c28b8fb,0x90391b6b8778775c19675cab7075575c,0x49a75c691b675cbb49249696375c2bb6,0xb29e910b975c2b6b1e9311e90edb1e0b,0x775cbb49475c49a94a23945b8091b69d,0x75c392a2a1112a15c9c9114498b75c69,0x122004411444e2004400222ac75c10b8,0x9db7949495b249ce2c26944930dda441,0xb79793b79fa79a979a99a0a94a2d75c7,0x1130d6b16b55195fa79791a793979fa3,0xa1155441e530d418e75c5430d30dda44,0x1930dda44118085c5544430d114430dd,0x775519198285c391955571eeb775557e,0x85c2e49f75c49a96b4a4939489909eb7,0xa94a493b79785c49685c49a9494980b2,0x5c4abb3b79fa49fafa3b79a94a49a94a,0x9e91113edb6e09fa49985c79885ca938,0x113e57e4e9e9112b485c192b9b09111e,0x9375c392a2a112b585c553942a112a2a,0x804aab675c0019eb1a0e8b391aa9dba,0xd54aa85ca94a49194a4aa9385c1b4a8,0x9a85c119c9b0d875cc91b590db85cc99,0x2ea9aba75c66169b975c5aab3bc9b0dc,0xc1a6793b1aa9a90b491a885c1a1e7b5a,0xd64b1a1aa85c1494b1a79bb61a1ac85,0xb111c85c6b85cc93e12a61e12a2a1e1b,0xa833093998a31929119293002932aab6,0x7abb6b297abbcabbcabb0b09ab8ca2bc,0xc99cb480d0bc94b9191929b9293ad85c,0x8c98298c9c90bc98c9153b5bb680de85,0x99974e33afde2c6b0991b29300c9d85c,0x750d50d0fa3c59eb7195c999938f85c9,0x3c3495c750d7395c50d295c350df85c7,0x5c8a295c38a095c4a8a8a08595c8a00b,0x95c992b395c3c99986a1b3c0e998a879,0xd895c7310d195c10deb1beb77eb7999,0x292e73190f4c996b3e00e2910d995c1,0x5c7773191f4c0e6b06b0d93c72970e6b,0x291e72f4c50dd94c4e05e299979999a9,0x8a4a3f4c8ae94cce07788b95c50d0029,0x2a5c3e31a5c4a88e95c8a003b0a95c4a,0x3993a6b3cf93c6b9981b3b99ca2bca33,0x5a5c294a5c3a3a5c99e95c7ab95c6b29,0x997b3c86a0bc98a5c737a5c19996a5c0,0x5c99aa5c999a5c991bc95c0bc94f4c0e,0xcc988c9c90bc98c9da5c9999ca5c99ba,0x3a5c990a5c6ad95c829990bc98b3c0a3,0x975f4c10df94c023cbaebbace7ea5cc9,0xc19fa5ceaea03b3b4a5c10d1a5cba772,0xb99eb3c16a8bd028adb3c0693950dcb3,0x15abbca0b5c30936f4c22a3c421eb5bc,0x81b5c5a4b3b22c3c3a3c5aab09095ae9,0x5c666a23c3c4a3c69911669915666cb4,0xb1b]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := decSt W_tab 474 [0x572384025fa9,0x20c3c4c531c91ff,0x11b21a5714c7b,0x11b21a73fc163,0x1defd698c81cf,0x3a7fb2440b4a7,0x3778da63b8d4971,0x3778da63b8d45b8,0x20c3c4d4aa80869,0x20c3c4d4aa804b0,0x20c283c350e116d,0x7bde0aa0ba17,0x6e0c5a095e43,0xc9d00bfe781f71,0x6cfef1f45f29,0x6cfef1f45b70,0x6cfef1f7c917,0x6cfdfa68897f,0x6eb0d80bffce,0x58eddc5a682d,0x20c3c4c531568f8,0x20c3c34d7d44882,0xc9ce41a58cbf17,0x11b21a570f073,0x20c3c4c531c4440,0x11b21a570febc,0x11b21a5746c63,0x20c3c4c531c4442,0x11b2198c26912,0x11b15d7f55801,0x6cfdfa689b37,0x20c3c4c531c31cb,0x20c2671dc22a7d8,0x212456beed8e987,0x20c3c4c531c3218,0x6cfdfa6888d8,0x20c3c4c596e6161,0x20c3c34d7d43f40,0x20c2671dc22a79f,0xc9ce41a58cb5d5,0x20c3c4c53155ffb,0x20c3c4c549c297c,0x20c3c4c53156009,0x20c3c4c53155fc5,0x20c411e73e6c6f8,0x11b15d7ee73b0,0x212456beed8e5d8,0x20c3c4c53156012,0x6cfdfa61b6d2,0x20c3c4c531c31bc,0x11b21a56d87d9,0x20c3c4c53155fb8,0x11b2198bb8488,0x11b15d7ee7377,0x6cfdfa61b6ad,0x11b2308f027ef,0x11b219f148bbe,0x11b15de477aad,0x20c3c4c5371ea6f,0x11b21a5745a14,0x20e9daba80471a7,0x20c2671dc22ab53,0x20c3c34d9242ec6,0x20c3c35768c3aae,0x11b219f148a1a,0x20e9dab9b55d84e,0x169cd457452fae,0x11afe5cad56b3,0x6ce67f2099e9,0x5723836f006f,0x6cfdfcdbec67,0x711fcf2f2181,0x711fcf2f1dc8,0xd174e59d43f65f,0x711fcf328b6f,0x711fc280881e,0x6cfdfa688981,0x3add6c3d2e,0x6e0c5983aa51,0xcbc2ddbdc9477c,0x6e0c5983a698,0x6e0c4cd510ee,0x3b6f723e8e,0x6e0c59885a17,0x3b6f723e31,0x6e0c5987143c,0x3b6f723a78,0x6e0c5987143e,0x3b6f6eccd6,0x3add6fa715,0x1def149885438,0xc9cf5bb2743200,0x6cfe92bd551c,0xc9cf5bb2743203,0x6cfe92c0c2c3,0x6e008c081262,0xc9cf5bb8c64f21,0xc9cf5bb26d4d79,0x6cfe92b9de39,0x6e008c012dd8,0xc9cf5bb8c654f9,0x41693ccd4f,0x6e00925a350e,0x2ce5d4f50c867,0x2ce5d42a22f0e,0x6cfe00bd38c5,0x376df829084e264,0x376df8291304c04,0x376c9a81a3d93ed,0x6cfe016cf42f,0x6ce67fd2d20e,0x572384213a6d,0x379155bee0a4f3b,0x376df8291304c6c,0x1defc7eaf4140,0x1def0b1df0425,0x6d06161698b3,0x3add6c9965,0x3add6c3980,0x3ade1b10c7,0x3ad1690d76,0x2f109bfc65,0x6d097bb81f07,0xc9ce44f82a6594,0x6cfdfc33ec54,0x5726d60cae55,0x376df829084f480,0x1defc7eaf535c,0x1defc7eb2c103,0x1def0b133aca1,0x376df829084e20b,0x37ce8a22c4199c7,0x376df829084e22c,0x6cfdfa6888ac,0x376df8296d711a1,0x376df6b153cef80,0x376c9a8198b57df,0xc9ce41a58cb622,0x376df82907e103b,0x376df846c94f090,0x376df82907e1005,0x37ce8a22c419618,0x376df82907e1026,0x6cfdfa61b6a6,0x1defc7eaf4108,0x3add6c3948,0x376df829084e1fc,0x1defc7eabdc79,0x1defc71f9d928,0x1def0b12cc817,0x6cfdfa61b6fa,0x1def0b785cf4d,0x1ded935ebab53,0x1def0b1339a2d,0x5723836f00bc,0x6cfdfc451437,0x3add6d3e25,0x6cfdfd650e07,0x6d0192d278a7,0x6cea11385686,0x7769f03ea9ae,0x6d02b6cd5adf,0xc94f4601b4f3f,0xc94f453694bee,0x6cfdf42afd39,0x6ce67290db18,0x572376df4377,0x6cf2335df1b6,0x572f37ac5a15,0x2ba9404928fb,0x6cfdfd650e11,0x6d0192d28b2b,0x6cea1138690a,0x7769f03ebc32,0x79cd269836c3,0x6d02b6cd5ae9,0xc94f4601b61c3,0xc94f453695e72,0x3add6c3918,0x3add6fa6bf,0x3ad0bda36e,0x6cfdfa689b0f,0xc9ce41a5aefe09,0x6cfe00dd0089,0xc9ce41a5aefe08,0x6ce67f42de68,0xc9ce41a5aefe07,0x5723839146c7,0x6cfdfa83ff31,0x6cfdfa83feed,0x6cfdfa83ff18,0x6cfdfa83fee1,0x3add8b1d21,0x6cfdfa83fee0,0x3ad0d919d0,0x6cfdfa83fedf,0x2f100c08bf,0x6cfdfa689b42,0x6ce67f42e3f6,0xc9ce41a5af0395,0x572383914c55,0x6cfe00dd0661,0x6cfe00dd0656,0x6cfe00dd0672,0x6cfe00dd0616,0x3ad7322106,0x6cfe00dd0615,0x2f16650ff5,0x6cfdfabe4139,0x6cffaa098f31,0x2ce5d4f50c871,0xc9ce41a5af01bb,0x572383914a7b,0x6ce71dd8a3f2,0x7005af470122,0x2ce5d42a24192,0x6ce67f42e21b,0x1794caebfb,0x6cfdfa689b11,0x5723839148e8,0x5723839148e3,0x5723839148b1,0xc9ce41a58d3563,0x6cfe00bb37e3,0xc9ce41a58d3562,0x6ce67f2115c2,0x6cfe53433208,0xe0d7c191d42a7c,0xc9ce4d59b98143,0xc9a2c762565202,0x107dfd9a012407,0x5723836f980d,0x6d02c37f5e2f,0x7057f4e2660e,0xc9d1b31b4e85ad,0x5a94f930ce6d,0x6cfdfa6902b0,0x6df4d7e98478,0xc9d075c5adb8fc,0x6cff2b18d7fc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelNA s15_T 7 s15_d_7_6 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3651 [0xafb27f4c0a10d890b390afb70e0b390a,0xe19921b2c506b06992321af082b5c0a0,0x940e9b0919999930d1185b5c44b5c991,0x8b5c393cb99394b5c1699e0d1097b5c1,0xb39319b09091095b22afdb291e0d9918,0x5c5198b5c1980d5b5c599e0d109ab5c2,0x5c50d50d7cb5c7980b7b5c8f4ca95cbb,0x31b99b969db2910d10d39195c10e8a09,0x6b96b93998496969969db5c698b23693,0xb7db292959e0d3b9b96eb5c399339939,0xb80d50d7eb5c7191d3cee2cdb5c0298,0x8afa68a69a0662698888fb5c38b5c195,0x31310935c5c663bfb5c39b5cab5c61a6,0x5c1992b0c5c310912d3cfe2c995abbca,0x999b9cb6b909393b99b09b95b2db296c,0x91466b95b9b9313117c5cb9cb61c5c39,0xb7e0d39f91e0d8c5cb9162c5c31412ab,0xb3c5c39f4c10d39e0d39f90f2c490af,0xdfa5c4d3cdb2929fb5c93b59a009a888,0x5c750d8ac5c199c5c35cb5c191980d50,0x9af4c09a9c5c9a08dc5c93f04af9a0cc,0x1eeb719eb719888fc5c8a1979fb5c4aa,0x1950d82bfc5c091920d0c5c50d7a6d3c,0xd3c1b5ac5c55d5c580d52c5c80d550d5,0xc7eb77eb781b1b0d5c119c9b0da3f6a7,0xb1b1d5c393b893c5cbf4cb3fba7aabc5,0x9d3c19f9550d73a9d5c0292950d590b0,0x4c2036931987d5c50d2d5c38b3af950d,0xdb2969ad3c495c8b8090920202ad5ccf,0xbd5c69cc5c3692f2c6b09394698b2369,0xcd3cbb6cd5c2a8a5a5af7a3bd5ce9498,0xd3ce95b29a23490a3bdb49fadd5cc3f6,0x690e5c8a698afd5c0a92ed5cfa008a0e,0xf4c0595c020e5ca9fa21e5cfa60df4c0,0x695c8afa2497b049882e5cdc5c39fa6e,0x85e5cec5c698b49698a49279698a29a0,0xb2e5c49dba9497e5c5b2ad5c0269bb49,0x88e5cfc5c09eb1a4c5ca9e95c8a7a5a1,0xb3e5c679be5c8b6ff4cf95c679ae5c8a,0xaf82b8e5c0d5c18b4b1a797b795cbb61,0x5c5c005c01d7b895c4adb49a9fa49a96,0x96b9a9a8a02690b1b9e5c1d5c398a74f,0xde5c8a2d5c39b70d8a8a4e5ca98a8b64,0x5c0917e5c83096b10b5cfd3c2a5c3198,0x91b5c7af993a5c99d85c9911991113fe,0xe9fe5c09e9e909cb996b8e5c3d5c11b9,0x5c9b09d96c5c10d2b5cf94a5c10d3a39,0x39309105c31f5cfb66a5c7e95b9e5c4d,0xa5c992f5c1ae5cdb09162e3c7a5c992b,0xc5c305c9a5c10d892f5c309b909205c8,0xd11b95f5c16ba5c4f5c53f5c1e85c898,0xda5c4999bbe5c80d09163e3cca5c9980,0xab98f5c165d5c31b96657f5cb9c91141,0xb5c89ea5c995cc98f5c896f5c12a2a12,0xf5c6559999cb47b2bce5c6d5c6b1d3f3,0xf5c99de5c7d5c31f0d995e3c9910e99a,0x910de9f9e98910d39e9490aaaaa10d79,0x4b98b2694f2c3db299f5ce9bbf8d5c33,0xeb75f2c7298b849af5c369699d5c0939,0x690391b697b77888bf5c390509c2c50d,0xb093309093496962bbf5c8b262669649,0x9881bcf5c39e911ac2ce96f2ce9bbca3,0x2a6006c6df5c392b499162a566cb4b9e,0x6c69ef5c3966db628b2693091b69db29,0x6c9933002929772e32e0337e29db610,0xa4cb04c50d050d922c295950d8b1e72,0xd406c50d306c3919557719d84c77780d,0xafa26964949c04c5b2db608b26931750,0x98afa498afa8b68a491a8a69a08a08a4,0x206c0bc99912a1411ab8a506c8a306c3,0x72a9918406c6b14419911d04ccb69915,0x8606c77333777333f04c7733997f2c4e,0x643f11d6393fd16b9380d77733806c99,0x6c2e711d3666906c311d3014c11d633,0x780deb5c314c7750d906c80d8f2c777a,0x491b96777e06c50dd06c80d8b06cab4e,0xc4949414cdb66db666606cdb66393963,0x6c4ad5f66fadb6db6664949f06c6b06,0xc6c06c4a3968afa49fafa68a64a498a7,0xb9991b9b93931b91b97fa49116c8a016,0x62ab91b91b91b912acb680d11b91b961,0x1992a2a514c2a6cb62a2a99806cc980d,0xa19d3a7e32a2a216c99016c6d06cc96b,0x3a393e999e9614ce9e9999f2ce9e9993,0x9391a64a316c8b6e9e9216c990b8e06c,0x4a804a804ab06c8afbf5c07078b661a7,0xb74a516c4a416c654a1b4ac06c4a306c,0xcf5c3a1bca19fb8b3a8b3a3a50d19fbe,0xb5551b51b53a616c3a416c153a20d9af,0xc98516c45c9d06cc9406cc9a14cdf5c1,0x1adb81aa96c14cff5c5ae95ae9716cc9,0x6c163b1a2bdb7abb5a3b1a816c2ba9eb,0x1a016c6506c6a0d8b5e670d916c70d41,0x19db09091edb098a16c3a0d62b516c46,0x9118716c19db0909110909e9e9090911,0x6cf0d6b20df0d2e1f0d1f0d1e9e99b0,0x9145b26db0b5f0df0d1b616c41d14c0,0x654111b966555441392b4165b9394b93,0x2bca6b2910b13aab17b2bca10938b2a1,0xe9117a5abbca110937b2c16c7921b0b1,0x111e51e4d16c15a4b3b2024c7b11924c,0xfb7da0b390ae16c16652124c611a24c6,0x6c0a0afb2890ab72c0b390a10d1b89da,0x9401f6791a792b014f791bc16c30d8d1,0x26c894895b89898630d8679026c791a7,0x5be0126c199120bbda41221e08989d90,0x5e2326cda55226c90d0020555b5cda5,0x1f526c6426c1a00228b66b5c1a8b63e,0xc3b2111d8f7b1120d1b117a7b5e1626c,0x13b2c6113e55e4726c7fd11426c5a226,0xddad9da0adada826ce3f11526c655241,0xda895b890a126c1b89da89da89dada30,0x909db29826c89726cd9626c0a326cda2,0x8b495b280b4916b0969ab16939430980,0x9091a7b5c79a9ab5c49fa79a96a99a02,0x39f9f9491b89fb7d9f939f9926c1a0ea,0xb26c2b00a26cd9f9f9926cf90989f939,0x9e26c79cbf854a7979a92b09a0c26c79,0x153a20d20d226c20d2bca191990d90d7,0x989326c89ba779b778920df26c20dcbf,0xc16c524949223b589898e26c39589f98,0xc69ab6978d49398b2309469598cb2969,0x36c498036c69a26c46405c8b4969af2,0xcdb2b05b224490adb3b8b64136c6b7b1,0x690797920e4969436c792336c505c236,0x49db7969236cdb798b4927928a699a9a,0x943b79791a1e794988bb26c69696605c,0x9db7969936c69836c79db79736c791a7,0x9316c49bb5c49705c791a793b0e791a4,0x2269c36c49b36c79a36c1ac26c794db7,0xbf1793b1adb7a5aa36c1a536c81aab5b,0x98b6b36c79636c3b8b6491a1ad36c1ac,0x3b736cdb6fadb679e36c1a79479791a7,0x96988dbe26c397974f926c6bf01d4a0a,0x91a79479a0d798b6793b791aa99a0227,0x9726cd9d16cf93af90ed9e9e9d9f36c7,0xdbc9394bd98b2ab939d9d9cbf26c6b1d,0x6674bd9e36c89394895b89826c89e16c,0xb5b89046c49890afb789ebd968945b89,0x1db29cb0b554bd9f36c894889bb89394,0x46c5494169eb54469398b23098b49441,0x114feb55444114448b49441155445551,0xb90297573939b06b229db29046c49441,0x5bcae91246c3a2bca19bb0b09375246c,0xcbc92a991c91b551b5453a346cca7a4b,0x2b5ab992acb63b553b545c9346cc92b5,0x46c00b5593953b939b00022959ebc918,0xb1446c1bca4b2bca19bbca0b09375b94,0xb991ab681b55c91b545e93a546c7a4b4,0x7a7adb7aa9db7a5a2ea92ac9546c2b5a,0xb791b7979bb60e8b6798dbf190db7adb,0xba4a4a6b4a4a6b4a0bdbf50791b796a1,0x90e20d18ebf7001d4a01d4a4a01d4a7b,0xd0fd20d95d546c20d346c20ddbb0d19,0xaf93af9f93a3af93a3ae93a1bdbf5192,0xbc9c9dbc9c92ac90bebf719f93af93a3,0x5902929598fbf75dbc9dbc9c9dbc989d,0xb46c3a7a1eeb758a46c029757750d190,0xec9b0d1b2e53ac46cca7a4b5bca1bca,0xc9b0d2b5cb0ec92b2e5c9c46cc92b5cb,0x9292b1bca20d7a4b5bca1bca7a2e19c9,0x2eeb7581cf00b5fb558d46c50d191e02,0x2b3e5ca3a156c7a4b5bca1cf1bca7a7a,0xb8b63e05e2c9c9156c2b5cbc9b0dc96a,0xedb5e09fa492cf6256ca9006b28b68a3,0x5e4e9e911256c5a194b7b0911e9e9113,0x293b0592a2a112cf655594112a6113e5,0x5815c02b000656c7556c50d456c19079,0xb7a1950d58fdb7a19a90050d88756c02,0x5a0aaf7a423c7a7adb83a7a756cca19d,0xb5d56c792b5792b5856cc56c0058a56c,0xba56c60044c6a482c6a1b798c96ab0d1,0x956cbaf97aa4aba7bb144c4aba780082,0x79a9001bb56c7b0523cba68fba4a6b89,0x466ca91e08266ca920a9166c00066c4a,0x66c20c56ca15c866c00166c0766c4a88,0x204a4adc5c000866c1b4ac66c81e0889,0xedb7aa9a94aa9f66c09a0382c4a8d66c,0x76ca9376c0ea9883cf4b19fc5ca97bf0,0xf416c7adb7adb7ad66c7a966c7aa9a94,0x6ca909a079888576c256c4b7bfb0a9cb,0x6c6579516c791a4c0e79a66ca76c4a97,0x6a266c1b79d76c79c76c0e791b794b57,0x2cf855b0790d5ca85c1b791b796ae66c,0xe4aba4a4a086c4aa9080244c86b4b3cf,0x4a286c0e4a1b5b776c497e26c4a1d5c0,0xc4a01d4a7bbab66cba366c4aba4a386c,0xd029592b1b5b176cfa4a7ba04a8bf2a4,0xb19f66c6b590d20d19fb1990d7193b90,0xdb0ddbb0dc9b0d81b590ddbb0d5486cf,0x73a191950d586c3cf1193d5cb0d78fb0,0x3af989486cf9ba79b3af972b4d5c3af9,0xa20d7a1919586c176ce9199bff988ff9,0x3a90d7a19198786c4b9b07a0e19686c3,0x3a1919986c90d376c09190efb0e1990d,0xab86c476c098b3a344c191920d3aa86c,0x19f0e3b90dd86c3ac86c2bca191920d3,0x86c0edbb0d20d6cf576c1520d616c20d,0x6cdbb0db86cb0d786cb0d20d096c20df,0x56c120d55b1920d444c643c156c20dc4,0xf93a3a396c3a2bca191950d87cf676ca,0x6c0e3a1b7cf776ce97f26c3a544c0e3a,0xf93af9f9986cf9886c3af93a696c3a59,0xb6cf876cb56ce94b7f98b3a623c29f3a,0x6a50d1919796c843c56a90d29fb5fb52,0x550d052959896c5c86c0c56c45844c70,0xfb5996c51990d976c3550d719b0d5b0d,0xca76c41b55c950d1990d5844c0744c29,0xaac984f789dbc9cfd75dfd757cfd5d86,0xcf2a5892bf8939fc989996c89896c9b7,0xcf96cb0de96ca43c90d2e5d96c556cf4,0x55d96c5fbf86c856cd56c45a44cc9b82,0x6c90d90dc76c455d5cc9b82c2b551a6c,0xc455d5cb0d90da44c6a944c2e51a6c2a,0x6cc9c9b0dc981b51b5dfd3a6c096cd76,0xec9897cfe76c2a76d5cc9b44c0ec93a,0xc9892a6c890a6cdbc9dbc95a6cc94a6c,0xb4b5cfe56c2ac97895c9c82cb22cc9db,0x59b77025cd44c758950d196a6c02959b,0x90ba77789ba7a6cf97776b396c086c39,0x9225c9a6c7789f98a6cf977db596c5b3,0xc77ba6cf9aa6cba775a6cf9286c3919f,0x3094b294b696c386cab7cfd325c779a6,0x6c2bca19293a2bcaca3ae98cabb0b093,0xc92a9915c9da6ccb46a4b969b9293aca,0xb496961e009283bc9ca6c81b529c9ab6,0xc8a22495b269626969649ea6c698a028,0xe4910b4919418b80931b69db9b66ea6,0xdb29d9f99bf9492d94949ab0e49fb7bb,0x1665c9cb46fa6cb9132099392e3091e2,0xacb7392b6c0b393980b6c1cb66a262a6,0x690b6c0a10d0afb20afa6c10d0adb490,0x6c9a625c6906906904969006906904b8,0x8b496961a026966962b005b228bdb63b,0x66966966966696693696695b26962693,0xdb64b6c00d69]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := decSt W_tab 474 [0xc9ce4d59b9035b,0xc9ce41a66ef0b3,0x6cfdfa6902bf,0xc9d075c5adb90b,0x6cff2b18d80b,0x3ade10cb87,0xa33a0d8ab4fc7,0xc9ce41a58cd167,0x6cfe00bad3e7,0x6ce67f20b1c6,0x5723836f1a25,0xd2bb525cabd8bd,0x944343a8e217d,0x6cfdfa69a012,0xd9d8b25c2558,0xc9d8961376850c,0xe7792a41f05d3c,0xc9ce4d59b952f9,0xc9a2c7625623b8,0x6d023e323b67,0xbf6b2c800f9037f,0x6761d9628aa3f,0x6761d8976a6ee,0x67611c8a995dd,0x6cfdfbbf5c8c,0xce91002fadd31c,0x11f1d5ad044140fc,0xc9a2c76255bde2,0xa157c15b82ffa1,0xc9ce4d59b8ed6e,0xc9ce4fa1a45bc1,0x6cfdf419dedd,0xc9d2e4b67470f1,0x6d007b7f5dc1,0xc9ce4d59b8ed62,0xce9100360002c1,0xc9ce4d59b8ed7e,0x11f1d5ad0a9370a1,0xc9ce41a58cb5a1,0xc9ce4d59b8ed22,0x6cf2334ccd82,0xc9ce4d59b8ed21,0x572f379b35e1,0x6cfdfabe3d80,0xc9ce41a58cb5d6,0xa157c15b82fdc7,0x6ce6727fbb0d,0x6ce71dd1bf68,0xc9a2c76255bc3e,0xc9a2c76255bd1c,0xc9a2c76255bc07,0x2ba9403804c7,0x6cfdfa688889,0xc9ce41a58cb5e1,0x572376ce2164,0xa157c15b82fc2f,0xa157c15b82fbfd,0x6d04ac44da08,0x7c248f6f1cc8,0x17352945ceeab8,0x6cfdfa61d281,0xc9ce4198ec5647,0x6cfdf41a58c7,0xc9ce4198ec5646,0x6ce6728036a6,0x572376ce9f05,0x6cfdfedab92c,0x6cfdfe099918,0x2f12a515c4,0x6d00c7ab71a1,0x6ce946114f80,0xc9ce446c7d6f1f,0x57264a5fb7df,0x796f202c2e18,0x107dfd9a012058,0x6cffd6789763,0x6cfdfa61d28f,0x6cfdf41a72b3,0x6ce672805092,0x572376ceb8f1,0x6d02c37f5a80,0x6cffd67532b1,0x7057f4db9408,0xc9d1b31b47b3a7,0x5a94f929fc67,0xc9ce433bcd1fad,0x6cfdfb43facd,0x3add6cb34c,0xc9d075c5a6e705,0x6cff2b120605,0x6cff2b156a58,0x3ade10c7d8,0xa33a0d8ab4c18,0x71d01b331dc7,0x6cfdfa6221e9,0xc9ce4198ebf24b,0x6cfdf419f4cb,0x6ce6727fd2aa,0x572376ce3b09,0x6cfdfede26d0,0xa77d00e1608,0x71d01b2fb959,0x71d00e7db608,0xd2bb525ca506b7,0x944343a874f77,0x3add6d50ae,0x6d038e9f8f80,0x7d03dea760f8,0xc9ce4198ec41e9,0x6cfdf41a4469,0xc9ce4198ec41e8,0x6ce672802248,0x6cfe009f41bc,0x6d023e3237b8,0xbf6b2c800f23179,0x6761d9621d839,0x6761d896fd4e8,0x67611c8a2c3d7,0x6cfe00bab821,0x6ce67f209600,0x5723836efe5f,0x6cfdfa61b6b8,0x6f9033f2d9a8,0x9b10ef281be58,0x6ce6727fbc72,0xc9ce4198ebdc11,0x572376ce24d1,0x6cfdf419dede,0x6cfdf6a8a661,0x6cfdf419df0e,0x6d003c054d31,0x6cfdf419ded2,0x6f9033ef7549,0x6cfdf419deee,0x9b10ef27e59f9,0x6cfdfa61b679,0x6cfdf419de92,0x3aca6ef982,0x6cfdf419de91,0x2f09a1e871,0x6cfdfa61b6ae,0x6cffaa098b78,0x2ce5d4f50c4b8,0xc9ce4198ebda37,0x572376ce22f7,0x6ce6727fbb25,0x6ce6738e8c80,0x6ce6727fbb2f,0x6ce8e0813500,0x6ce6727fbace,0x7005af401c98,0x6ce6727fbbac,0x2ce5d429b5d08,0x6cfdfa61b678,0x6ce6727fba97,0x178807c477,0x6cfdfa61b6b9,0x6cfdfa61b687,0x572376ce2129,0x572376ce2158,0x572376ce215f,0x572376ce212d,0x6ce67f217f4c,0xb2301a94cd3a7,0x6ce67f212492,0xc9ce41a58d4431,0x5723836f8cf1,0x5725fe3a7605,0xc9ce41a58d2fd3,0x5723836f7893,0xce91002fadd31d,0x519e20d901bdd,0x9b1032506179d,0xc9a2c7626004f3,0x2ba940424db3,0xc9ce41a58cbb68,0xc9ce41a58cbb74,0xc9ce41a58cbb3d,0xa157c15b8d4514,0xa157c15b8d4520,0x572f37a57b5b,0xa157c15b8d44e9,0x6cf23357fa2c,0x572f37a6628b,0x6cfe00bc8ab9,0xc9ce4fa1a4614d,0x57317f86aa0d,0xb2301a9503d9f,0x6d007b863011,0x6f9033f64799,0x6cf233579f72,0xc9ce4d59c3bf11,0x572f37a607d1,0xc9d2e4b674767d,0x5bc69456bf3d,0xc9ce4d59c3aab3,0x572f37a5f373,0x6cfe05484caf,0xce91003600084d,0x519e213e2510d,0x6d0290babae7,0x6cf23357beec,0x6cfe042f2e27,0x9b1032b584ccd,0x5723836f03ed,0x6cfe9f72b38f,0x2ce5d4f54325f,0xc9ce4d59c33433,0x572f37a57cf3,0x6cf4a14e4b9e,0x6e1813f4572e,0x2ce5d48f4643e,0x6cf233571493,0x2348df1e73,0x6cfe00babde8,0x6cfe00babdf4,0x6cfe00babdbd,0x572f37a57b4f,0x572f37a57b54,0x572f37a57b60,0x572f37a57b29,0xa8aacc771ae47,0x5b17cbf2b37,0xc9ce41a58d91f5,0x5723836fdab5,0x6cfdfa68fefe,0x6ce67f508bb6,0xa158e73c2a8773,0xc9ce424444b147,0x6cfdfabe416f,0x3add6c3d07,0x6cfe9f733ab1,0x3add702de1,0x57242226f9cd,0x6cfdfcabed6f,0xc696e68b4b607,0xc9ce41a58d1d4f,0x5723836f660f,0xc9d160d5b30e3d,0x5a42b39556fd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelNA s15_T 7 s15_d_7_7 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3635 [0x6c691958b49266b6c05a5a1a3b6c5b6c,0xb9ab6c699b6c5725c66906db6496987b,0x90e690b6b6c696947d825c26697b6c49,0x369649b9bb6c69456c69825c66969664,0x6c00d99b91e369669b9333fb1c899b93,0x8b49db299cddb6c49cb6cb93389f6955,0x49498eb6c49656c8b2b9309925c4491b,0xc6c1a090c6c093a25c4b30919b96b093,0x2b43c6b5ab4feb6ce913b1919ab6cca1,0x9b914b9550eb92b92b982c6c24f756c1,0x9bb490b2c6c6856c42666fb6cb9cb6c9,0x5c4949032cacddb6c10d1e49aaaa4984,0xc6c0a6c6c0b3939883c6c49956c492c2,0x8b71b892b1b7b20af90adb490acb7397,0x4988c6c9a690690690069003906904b,0xb498ac6c01b696669a9ad5c0008b2239,0x9c6c5a5a0b8c6c25b25b20e5b25b20e8,0x20494939f25c3b93091e20bdb292660b,0x5ae95a5abbcaab0933092349b9b9cc6c,0x6a2611e65ab6cb4e98dc6c4b3b21cc6c,0xb49db494939cb74a8b498bdb60bdc6c6,0x4969626969069369369398ec6c49fb2d,0x61995b22695b2a92693491aa92a9098b,0x6ca8f132c10df9490adb4998f1a9911a,0xa7b5aab097b5aa8d091d6c1b5a5aa90d,0xb0984d6c4b0925a3d6c095a2d6c5a6b5,0x6c1aa9a90969a92b81aa984b38a5a33a,0xa5a37bab092b3d6c091a1c6c6b7b136d,0xa5a3095b2237bab099d6c054ce98d6c5,0x9bd6c1aff2c11a49f12c6cad6c5a7b18,0xafa9fd5db8ddc6c6b20dca6c1a4d6c19,0xccaf70dec6cfbbb5ae98cd6ca56c65ab,0xdd93c6cf93a85d6cf97b70ded6ce9564,0xb146969cd6cb56c495ab23c403c29da5,0x4035c8b4926969fd6cbb696906906943,0x4c6c490adbdb665b280bdb6ad6c2c56c,0x9426b9680e6c661a68b66b999f503c89,0x1a663e6c66a740c146da6c6642e6c1a7,0x666e6c6648bbd6c6d56c4696a0d64e6c,0xc2ac74ceafa0dfc6c2aa0d6687e6c664,0xdc8d0b6c5bdbc91b2e6c103c89a0d9e6,0x693091b69db29cd6ce56cdb6c8f18f39,0x9bdd6c69f56cbb49dd5c498b6b4a2694,0x2497bb4949db49db6b4a491b5b280b49,0xfae74c490adb49490adb499bed6c5b8b,0xb008ae6c8a8a0298a3b8b6498a020200,0x791a0879fa3b793b79a92b02029a2b02,0x49498de6c088b68a7b0202000ce6c79,0x498fe6c0690335c496906902b009a69,0xb27afe6c7b5ade6c7acb7adb7adba9a9,0xaae6c6abb6790f6c8b626081f6c2bca3,0x49be6c1e490b1f6c8c96a21b8b6ee6c6,0x3b8b600022282f6c4a84926b4a49ce6c,0x66009a60022205f6c1aa9a90eb794f6c,0x7b2e09a005e27f6c66f6c60eb798b68b,0xa9a99f6c68f6ca9fa7b006b28b68b6fa,0xc5a4bcb25a8f6cbb5a5a6f6c0e7b5a5a,0xf6c685269f6ca0d661a791b8b1e68af6,0x4949ff6c0aef6c3bdb4901d2df6c00ba,0x968bf6c0a3bab20a7f6c0a5f6c7bba4a,0x95b79fa3b0e792a99a0a9283f79db796,0x66c5b8b68a2499a026969007c79791a7,0x9083f6969307c1a2a9031a49498107c0,0xa92a92cb491a1a166c1691aab0edb796,0x96a1a679407c1aa909a921a107c81a0e,0x901d0e49507c1a266c11a21a6207c1a7,0x2221a8407c366c4949249307c49007c4,0xb69807c66707c02607c668a89f68a600,0x7c4b7a325abb5a707c4b7a907c698a2,0xb4928c07c6a07cbb626a0d66a1a1e68a,0x3bab20a807c435c0a4a307c4949e07cd,0x698017c698b496969f07c0c07c0ab07c,0x9a8bdb68217c6969535c496960698b49,0x49635c8b69a9a499a69a9a0690690690,0xc617c49517c6417ca99a9a5908b6fd5c,0xe8b49690bf07c696979f735c0e69017,0xf8a696ab8bdb6717c466c6969735c696,0x8a566c38a3b7928a498a69a08a00d283,0x81c68a0b6696696145c696698817c8a,0x7c8a666c00d369436c68a498a60c1c49,0x5c9a0214f498b498b49c17c49b17c6a1,0x921a06649498d17c766c3b79268a4983,0xe690490e6914f6969027c261a04f17c4,0xbb8b498127c866c696960e5ca35c0790,0xc7a527c1a8327ca98ab35c1adba9a962,0xd6c2127c6b5afe6cd17c70d417ca9317,0x817c66517c8b66626268627c966c8fda,0x90b627ca66cb962227c1a0f6ce17c61b,0xd35c027c0e491b917c4949617c01d2e4,0x9927c3b8b60001a2228727cb66c49492,0xa3b8b63e0222f17c2e2a27c1aa9a9027,0x6b5a5a1afa49c27c6b27c1a008b28b6f,0x696669d27c5acb1b125ab27cbb5a4b7a,0xdb4928e27c61a79426c27ca0d661a679,0xbab20aa27c0a4a027c4949137c0a037c,0xa9a499a4a9a80690690690690a8d27c3,0x337c79237ca99a4a5907949fa3b79a94,0x8a8ac66c398a28b6496b9a026969fa49,0x79db679a9799a0214f79db7969fa437c,0x2e5cdba9a949bb69fa79791a79397922,0x7abb5a127c1a70d237ca970d7a2ba98a,0x7c8b68b6266970d537cd66cfb70d270d,0xa0d6437c1a337c79a0dbb6637c68b622,0xb8b600222a0d537ce66c2aa0d23e5c6a,0x45c737c68a600491e20491aa97b020e3,0xb4b7a5a8a5aa9249db66837c0249db65,0xaa0d6bb665a8937c7a9b25a837c4b7ab,0x49db49498b49496960b937cbb6261a66,0x8fdbbca7bab093498a37cba492db49db,0x66cb48c37c3b2ac6c5a6b5a7b5a5ae91,0x490bc37c6a2bc6c6ea6c68b662a615ab,0xfb249db49db6b4adb49db49cb84949bb,0xaf66cfb61a66a961a68b69a02698d37c,0x9497e5ca96a9a99a0a9269907cf37c61,0x1aa949a981a9a0269047ca979a9a909a,0x79bb6b8f1a1a679a9147c1aa9a909a96,0x247c3cf1a98e5c1aa6d1aa07c1a1aa0d,0x70d347c493b9e5c70d147c49dba9498a,0x45c3bf52d46d5b407c8f37c01d4adb49,0x47ceb1a8a447ca98a7a247c176ce9a96,0x5a5a81a7b5aa98647c276c3698a5aa95,0xaa47c1a7bab0925a947cbb5a5a847c6b,0xad47c0ea98b47ca99b02edb7adb7a4b7,0xa5a8ae47c1aa9a9095ba92b81ab2f6b5,0x47c1a376cfb61a1aa9527c1a81adbdb7,0xc81aa909a9a92ba97b5a057c81a0ea9f,0xc476c0b499b70d2b81adbdb7a5a8a157,0x909a981a1aa97b5a357c2ba9a970d257,0x1a0e7b5aa9a949a969a0269a9457c1aa,0x1a657c1adb7a5a1a81a557c1aa909db8,0xe1a757c576c161a916c1acad1a627c1a,0x57c1ab47c1a647ca57c1a957c1a857c0,0x2cf1a256c1ac2f1fd2b537c7b1f6c1a2,0x7cdb7a5adafa98a8b57c676cdbf1c37c,0x49d36c70d17f70da37c70d457c3b1ad5,0x67c70d067c70df57c70d1bb57c776ce9,0xf6d4b727c7b2f6c0b80b0b1b747c70d1,0x57c876cebfe9d37cfa557c256c70dfed,0x9a9ae5ca96a96267c3b79a99a02693b7,0x976c31a6db1e61a606269367c79a9a90,0x76c42e681a745c602b1c2696467c661a,0x98e36ca0d567c3b8b668b6567c6657ca,0xcdad4b827c8367c01d4adb49a0d667c4,0x92e68b68b679757c4cf2a6845c4bf881,0x926a0d61a66a637c1abb66767c1a7946,0x9408b68b6967c791a8b679eb857cbb6b,0x679466a0d6b67c1a61a6668b6a67c1a7,0x979be5c8b61a6d67c0e8b679c67c957c,0x1ac76c4661a6bb6661a666e67c1a794a,0xd664b1a7943b79a0d61a0e8b679f67c6,0x6077ca57cd76c4661a1a66a3b1c666a0,0x79177c1a7948b68b68b1e6db6a960269,0x2fa0db37ca0d077ca0d4b1a79bb6faf6,0xd377ca0d277cb57ce76c2a49ce5ca0dd,0x3f6c80b0b0b8767ca0d577ca0d477ca0,0xbf2ae37cfa177c2cfa0dfddf9d5b7b7b,0xaa9491adba98b69a0269c57c247c5cff,0xac45cfa68b68a69a0269fa1aa98b3981,0x7c49677c4901d49fa6d57c086c39666f,0x7cf57c186c498b4949877c49ba494977,0x4abab77c4a49baa77c4a977c4adb4937,0xa49c77c5bf01d4adb49477c067c4a390,0xb49577c347c286c39a9147ce45cd77cf,0x67cf45cfa490b1b877ce77c5bf01d4ad,0x529991c93b58bb61143b167c386c3965,0x8f77c3204b96339338b22db3b0c9181b,0x98b2187c16bb6261f77c616561141b6c,0x3bab210d0a1b89db490afb7390a087c3,0xf90b492bdb49d90e497bb49187c10d0a,0xafb7287c39fbd94b39b9393d9f9499b,0x9d9d9f37c486cfb09d9f9d9f940dd949,0xaf9fb78939487cf98939fe5c39387c0,0x3e91b3e98989f9047c8b0989f989ab49,0x939d9e9147cf90989d9e939d9490afb7,0xc90e5b89f0dd92a7b0f5cd9d92a99119,0x29247c586ce91392cd9c6dd9d9187cdb,0x3af97e9355cd9b93090933090923094b,0xf9d9f9587cf9f93ae93910df9490a10d,0xb3910df9f9fbd9347cf99b09e9f94b39,0xb0d1990911b0d99b0d99111555c287c4,0xb73bbbf93af9f93af93ae93a687cb47c,0x9754c119787ce9113db0e09687cc47c4,0x87cf9f9e9ccf09987c19887c15a1b1b5,0x7cf9f9ebbbf9d9f9887cd9d8d3af9e9a,0xc87cb16ce9095abbca4b0933b87cd9e4,0x7c33097c125a830988d87c2d6c686c21,0x1d87c9920d99111197c0913d6c8309b8,0x6b10de87ce9e93297c4d6c786c199091,0xc5d6c886c0a10d098097cf9d910df93a,0xf9d9d9f93a097cf9e9497cf9e9098297,0x7c6bfbd9d9e9597c13d9f96d6cf949bb,0x47c986cd9fb09d9f9d9f9d910df93a69,0x7c15a5acb27b1797ce9310edb0e09d9f,0xd9f9197cf9e98a97cf9e9f909997c389,0xca3b0933f9d9157cf98bbbf9897cf93a,0x8d97c8d6ca86c39e9091c97ce9703cbb,0x7cb86c19909a54c11e97c9920d9911e9,0xc15a5acb2c54c13e9110edb1e09f0d25,0x9e9bbf9d9f9f97cf93af93e9d9e93f97,0xf93a89d9490afb7e9e939e9e9d9457cf,0xb5d10930a7c31d9557cf909d9f910df9,0xc86c4f54ce9104fe43c104f1981a7cca,0x4c5ae54cbbcae6f093113a7c18fdad6c,0xa7ce91e94a7c1657cd86c4f0d11f0df5,0x9f93af9d9d96a7ce9d9d9f0d4a7ce915,0x2e1757c6cf2a1d959fd907dd9d93a7cd,0x57c20d20d41920d6b20d8a7c17a7c20d,0xd053c20d88ca7cccd18aa7c2e19a7c9,0x7c7b1c3e1fa7c2c6cbd6cf86c41164cf,0xc2b7ca57c096c41164c1b7c064c20d0b,0xd2b7cd9f0d4b7c20d3b7c199f0d15a7,0xf0dd9b57c7cf2ae9264cf0de2ff0dd9f,0x7cd99a7c0ed9f0d7b7cf0d6b7cd95b7c,0xf4bd9e9cb1f0deb83dd9297cd9687cfa,0xe9cabbca8ca2b0b093c57ccd6c296c0c,0x7b15abb0b093e93b7c2bca3919e92bca,0xc5abb0b093e94b7c4b7a395a5ae95ae9,0x57c396c6b1d9e9464ce9d9597c1d98b7,0xe9d910dab7c10d9b7cf910d3ae95a7cd,0xb7c3af93a5b7ce57c496ce93e9a97c0e,0xd6b7c067c3a39e93a3acb7c0ee9ab3ab,0x596c39e9ec6c3ae9e9d9a03cf93af910,0x9cb7ce9db7ca03cf93af910d7b7ced6c,0x2db3b006a7c167c696c39e9cb697c0ee,0x4400225c6ceb7c412043944309118b22,0x398b27c6cfb7c441122004411443e200,0x89ab20adb490a2b0afb7390b390aeb7c,0xc5b95b95b95b9b95b95690b929892b1b,0x5261a24cb9115556946941c7c60d60c7,0x9663c7c5652c7c5b891c7c892c7c16b9,0xc0695c7c855c7b7069694c7c60d69656,0xa7cdb00290b57775b93e05e2949b91a7,0xb49169613b11194c7c693c7c67793d52,0x11696114e093edb090b491693b1796c8,0x7c5dbb49496c7c4911fd6c6b090919ab,0x896c4a55cdb49496c7cf90e49d949849,0xe0b4940909db29cb2919b03c3a7c4949,0x2864cdb29fb494096969db0969393280,0x9b09387c7c7c409267c833949b0e095b,0x98940dab490afb7f98892f5c7c7c9b09,0x9d910d39b96b189f9367c898b098989f,0x7c996c3f95b89d9d9490a8fb78c7c39d,0xed946]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := decSt W_tab 474 [0x53202ea64998853,0x53218c4db930f9b,0x2ce5181d51dfd,0xc9ce41a58cb98e,0x6ce67f2099c3,0xa157c15b89d770,0xa157c15b89d77c,0xa157c15b89d745,0x2ba9403ede45,0x6ceee704997e,0x1630056ccd398e,0x2ba9403ff7a5,0x7005af47a40b,0x6ce67f222416,0x3ad710f976,0xc9a2c9d0573a23,0x2babae3982e3,0xa8aacbac314ee,0x5b1701091de,0x6ce71dd891e3,0xc9a2c7625d6ff1,0x2ba9403fb8b1,0x7005af9ca74f,0xc9a3ed42fdaf3e,0x6ce67f21033e,0x6ce71dd907ee,0x3ad0be19ee,0x6e1814ee8c22,0x3ad80a0d92,0xc9a3f5b79348ce,0xc9a3ed42fd45b3,0x2ccf20df8e73,0x6ceaafe97fee,0xc696e5c061cae,0xc9a2c7625cfb4b,0x2ba9403f440b,0x2ce5ef24335b7,0xcf6a868955d093,0x5f36867381953,0x6ceeade38a96,0x53218ad604cb926,0x6ce67f2232e6,0x6ce682163352,0x2ce3a068d2f33,0x5723836f0213,0x6ce67f2099ee,0x6ce67f2099fa,0x2ba9403edeb8,0x2ba9403ede70,0x2ba9403ede7c,0x2ba9403ede77,0x6cfdfc4f5d23,0xc9ce41a93ee13d,0x6cfdfbc9a927,0xc9d3893b59303d,0x57292462485d,0x6154aef19a9d,0x1ca5dc64b92bfd,0x5723836f1e14,0x637153caab7d,0x27c8a33099c2dd,0xa15e4659e3522b,0x572708d4bb95,0x1cbb9f606ac39d,0x5723836f1e1b,0xa157c83367a0e9,0xa157c15b8687e6,0xa15c7bfaa5b889,0x572611457afd,0xa157c15b8687e8,0xab1e4cb81de6e9,0x5c6b193b78ed,0x53202ea64998689]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelNA s15_T 7 s15_d_7_8 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 1012 [0xf9c55c490afb742b42a12a9c7c552b44,0x7c4b9b929392a4a7c567ccfd4ab3910d,0x42a6ab39b9cb4b99916b95b9b9392a9c,0x3c490abc7c8dbc9ac7c72a5a7c6dfd39,0x9dc7cd9cc7cc03cdbc9ab39bb89889c0,0x46a7c667c84f398b2a8c7cd92abc7c88,0x7c16a2b529b64c2a11c91593d2b56544,0xc91967c529111b64c6a64c555c9444ec,0xd9a67cc97c94c9c989d9c9ec7cc92a0e,0xd7c699141e54fc7cab16555115155151,0xe51e15e51551d7c8a7c65659c64cab50,0x92a2d7c5882d7cb67c65511fb5d64c61,0x93d7c5b89891d7cd9fc7cc9892a5d7c8,0x1e12a60bf61e51e49a7cc67c8989aa48,0xc65524110bf6113e55e486d7c10e6c52,0x6d7c2a2b4ad7c12654164188d7c111e6,0xe6c891b894ad7c895b89dbc9bb89bb89,0x565bd7c11b96d96cb92e161115b96d92,0x7c2b580b51b5ab56c92a99141e54cd7c,0xed7c69b9c9b9dd7c60db9666b965c9ca,0xe7c6bbb6b95b95b95b95fd7cda7cb96,0x6c61e7c80b54f5c60d074c6a92c6c9c9,0x1b9dd7cb9cd7c61112e7cc9ea7c60d3e,0xd8b1cb0d68e14e7cb961e96c1b93e7c6,0x85e7c4e6c611f96cb0d091174c61e1b0,0xf2a5e7c740cc9b97e7c740cb93e7c6c9,0x891bfd7cc9ecd8ad7c892a8e7c740c1b,0xc4c6c5e6c0a6c494c92c6e7cd94e7c5b,0x9374c2a1e1353c11589e7c551444fa7,0x11374c6274c5554441ce7c1be7c6e6c5,0xbb896f5cde7c2a12b48de7c1d67c5091,0xcd9e67c0e8945b895b89ce7c89dbc9d9,0xafe7cb914b9fe7c1161a6c5e1b9659b1,0x4c92c5bdbc95b89abfc7c4bd9d98f5c2,0x5392a2a112a15551e4d9d9f67c2a6cd9,0x292b5ab645991bb6554552a10f7c7e6c,0x6a2474c6446699156b9cb4c90b7c2b58,0xcdbc9fe7c42a12a2f7c2b41f7c1b7c66,0x92a2a2b7c077c3a6c2b48f5cd91bf1f7,0x94895b892c7cdbc95bab490afb72aab3,0x958c92ac92f7c5c9991bb6cb4d9177c8,0xb7c66a391e62a699156cb42a3b7c8c93,0xc892b44bd92a4b5b8983f7c0edbc92a4,0xac9c91e2a7f7cc96f7cc95f7cc9d9277,0xa2a9f7c5bdbc98f7c896b7c477cc9392,0x5bdbc95b897b7c9e6c4a6c396fc6cc92,0x9cb2919d9577c5a6c6b1d9d90e2aaf7c,0x68491096969ab1093394121b3b109db2,0x9696a6c765c48b23930969b949db2939,0x497ab7ab77bf7cab77396bb9db68b7c6,0xb7ab7776f7cbb7c494972949ba9bf9ba,0xc10d10d977c72989cf7cba4c490aba7a,0x2989f9ab490aba7ab77394b9b79b77f7,0x7c7df7c9b77bf7caa72f78989d9a77c7,0x497bb0e49dbcb7cb77c79c7c7865c7ef,0x49499f7c4910d497a6c249ff7c49bb49,0x97f94989d9497b29bf9ab49bb49497bb,0x8c4939e03cf949849849008c49bb494,0xd8940d8940daf7c587c49498a6c0b491,0xd9c77c8b0940d39f9491b89fb78939bf,0x5c0ed9208c89d9008c7bfdc65c5b8989,0xd8308c72fdf7c7d9d9d77c9a6c1d9b6,0x49bb9bf9f03c497bb4949ef7c39408c3,0x508ce65c508cdbdb7c4949aa6c69d65c,0xfb7d0d39bfd10d40dd90e40dc65c208c,0x10d10de77cba6c340d39ca4c490a832c,0x889dc7c]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ s15_d_7_3)) ++ ((s15_d_7_4 ++ s15_d_7_5) ++ (s15_d_7_6 ++ (s15_d_7_7 ++ s15_d_7_8))))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_7_0 s15_l_7_1) (LevelNA_append s15_l_7_2 s15_l_7_3)) (LevelNA_append (LevelNA_append s15_l_7_4 s15_l_7_5) (LevelNA_append s15_l_7_6 (LevelNA_append s15_l_7_7 s15_l_7_8))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1993 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 474 [0x6cfdfa688a4b,0xc9d257a6857494,0x6d002f56b1ef,0x6cfdfa68891c,0xd68e989ae37fe4,0x73e0ff3f2137,0x77b4162785bc7,0x6cfdfae764ec,0x6cfdfa68d9fc,0x6da2924e10c4,0x30fa642658f54,0xc9cee62a7174e4,0x6cfdfa91ac34,0xcb9757c6661844,0x1935b3a3ea3f704,0xd9d8b25c2560,0xc9ce42117ca3d4,0xca7c70fe616524,0x20c3c4c531c31c4,0x376df829084e204,0x6cfdfa6888ed,0x6cfdfa68a093,0x6cfdfa61c546,0xc9ce41a58cc471,0x6cfe00bac6f1,0xc9ce41a58cc470,0x6ce67f20a4d0,0x5723836f0d2f,0xc9cee62af0513f,0x1935b3a3f22d35f,0x6cfdfe175357,0x6cfdfc9e36df,0x20c3c4c539b0e1f,0xc9cf5bb2f2fbdf,0x6cfdfae76130,0x6cfeeb9ec76f,0x6ce76a04a54e,0xc9ce429070c4ed,0x57246e530dad,0x6cfdfc71a58b,0x6cfdfa688a4c,0x6f61240fffe3,0x6f6130be9917,0x3c278092e7,0x8abeb262ea687,0x6cfee5425bfb,0x6cfdfa68e537,0x6cfdfa68c797,0xc9cee62a717503,0x1935b3a3ea3f723,0x6d5c0d831473,0x20c3c4c531c31e3,0x6cfdfa688a4d,0x6cfdfa68d9f9,0x6cfdfa61feac,0x6cfe00bb0057,0x6ce67f20de36,0x5723836f4695,0x6cfdfa694907,0xc9cff47cde1733,0xc9cff47cde311f,0x1935b3b297dca4f,0x6d014049f927,0xc9cf5c9d4df2cf,0xc9cff47cddfd4c,0x6cfee5425820,0x6cfee545c5c7,0x6e995671ddae,0xc9cff47cddfd4d,0x58d65ac0460d,0x6cfdfc608157,0x6d0277534a4f,0xe73b6015aed07,0x6da2924e10e9,0xc9cee62a717509,0x1935b3a3ea3f729,0xc9ce42117ca3f9,0x20c3c4c531c31e9,0x6cfdfa68898d,0x6cfdfa68e515,0x6cfdfa6209c8,0xc9ce41a58d08f3,0x6cfe00bb0b73,0x6ce67f20e952,0x5723836f51b1,0xcaff033d65a017,0xcaff02e48b0cc3,0x6cfdfa68f027,0x3add6ca0c3,0xcaff02e48b26af,0x1935bded6897f37,0x6d5c665dc187,0x6cfdfb99aa2f,0x20c3cf0eb01b9f7,0xcaff037cdfb0a7,0x58e3a57f807,0xcaff02e48af2dc,0x6da2924e0d08,0x6da292517aaf,0x6da2859f775e,0xcaff02e48af2dd,0x187e4c26d3b9d,0x6cfdfc1882e3,0x6d00ce07db57,0x7cbd59d8fe47,0xc9cee62a7174f9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4143 [0x109094e25e2991d72929fb2981d41e29,0x2297291b1e2977110909221e29770909,0x8872d229297756767226b27f3ddb3e29,0x3221929192959382d3292933293b0297,0x997333933357d2e314d304d2992336b2,0x29fb2930e2977d767d991e324d2a1d29,0x892d221e0b57775b93e22929b1d4e297,0x25fb5db0b5292922971e291b297734d5,0x3b029755abd2290b5755195726b26b22,0xd2445946b244221252959429294290b5,0xd71e41144d252944391e41734091e487,0x2b2d254d28b729297292972973b029a2,0x97d272943e7378764d778c2dab76b272,0x954b4e59059e2d4e2292292291e78888,0x1e2994d784d5f2d4b596b2220b5774d1,0xeb74e0729298d7d0e3b06e2930e2982d,0x297713d60dd1d19001e2977719a4d60d,0x198bbd01efb5c4d0b4d070b5b1d29f3d,0x9dbd000f291efb57e7d4b59e4d59d4d5,0xe1d07fb0b52972933d75959f4d523d1,0x7290efb578b78b71954b1e8b770505d,0x3b02054d21232598b7715d543d19f1d,0x22888ebd20202d75625d222abb4ddb3b,0x20f1e205d00c4d2e026b2e243e26b26b,0x2992fbdda30f5812d2200225645dda56,0xd20257519540f225fb5db0b5020b2d24,0x70bbd0e2d207398b287d204d208d550c,0x20256702d1953d22240f225d2869db29,0xb707700cbd7077078b22727228d7822d,0x788848d7072882cd7778885d778865d8,0x9c2d64b914d360994f196294b2986cd7,0x19651958d1963d6620e4b594bdb29191,0xd2d40d3350b529445531fb68cd619196,0x5d52525565db0b529d4d519a4dab5519,0x173370998d55878d5a4f5775568d5197,0xddb297297e7d774d83372972964d776b,0x7b4f78873d775671968d02d285d76b45,0x275fb5db0b557554450b529739445599,0xe294b29db2e0b5758acd57755195525,0xf674e27292900f2e2922e29fb0e29b8d,0xb29598b77d8d68a5d222929db291e7a4,0x70e0b50e29a1d1e2959db292edb290ed,0x7b5d5bcd1900292959fb577195eb74e0,0xd22244d22224d4e2e8d2226b2226b227,0x226b2acd673d4a78d6f1d00dbd2e097,0x959192909db4b29293c5d4af8d68ccd0,0x19a7de9192d3372d090919eb7196cb25,0xd194b95d1988d1948d4bebd1e19d1d1e,0xa8b3a19c4f1b5aecd19db0983ca82bcc,0xca23dbbcaf2d1919b7d3ae9ca10bc1dc,0x8dca5919a8d3abb22d5a2b55d5a43dbb,0xb509d652929480f3a85b83d5abcd19c,0x55ffd644534d5699165619fcd652db29,0x453b60f65656565cd530f565f4d555ab,0x7dc92a65b9bd16656539d65529d5d5d6,0xcdc9cb18d635d615d51b513dc984d55c,0xe7ab777e5dc93b0bf8d6b5d5d8d6fb59,0xbfbd0af7d0a33d2e794d77a2d77777da,0x90029202b1b3b0bc5dcb1e78b73b8cd1,0x7b75d4f19019059359000309b00025,0x906906900259003b0e2d2049e4f69190,0xd000549d49691990f869593939069393,0xd41e9b2e0099b0098099e59088b498a3,0x1e9b0059fb51096b509090dd099b0959,0x5f1951950390309b7e020be59869d15,0x904dd2974d1982dd551dd191e059fb55,0x80d59359079d02b391905f3095b290f5,0x5b25db297588f5d1919c3d195a0f1919,0x7d0f7c0f1953939545fb559393905149,0x9a6e02020203b00223b075706d54b555,0xda91e06b27949c3d3b79a99a0009a000,0xa1e19f2d3edb09832e1999d49d3d7989,0x1920d06d1919e90e191dd19a3d7a20d7,0x4d5e542e588a9d20d191989d7a194b59,0xfb5f5db0d552a55515b3d6ae4f2b1e58,0x9593900772db2981ba9db0d55d3d2b55,0xb84939ab8492dd4969d492e756dd74b5,0x9ab77dd49849770be0f494979b7b0f7f,0x49f4faa49ba9bf9fb7fb794d777b9d7f,0xf9aa4999d49fb78b789f9aa493ddaaaa,0xb03b02959082d0293b00292942d8916d,0xd0910926d03904000307b9b3e0099b03,0x9fb3b00e298dd7e3d1d9d9b2e02917c9,0x9b001e0b57096b5099b1e0094b5e2972,0xe0094b3e294b2e2970e3b00e29771509,0xd7d297715099b001e0b577096b5099b2,0x41091929594e9d429294442929193b0,0x74109347b0944090936d0445f0c42444,0x3d2946d71e41099dd05294439391e4,0x94098cf04f0f0f9d0919294add29193b,0x931f721f40ad09bdd015f29411f79cf0,0x9591956d72929eb729291929193b072,0xb77b87090941f10926d72076d701066d,0x4b294b291e751f11ad09cdd072942e7a,0xb7594b17b1e092ad0505907b0e4b2909,0xe9d1e294ad715597b09093ad04b0b578,0x1e0b5771955193e00e2935e2942e29,0x94e00e2933e2975e2956d1e297715119,0x27786d31dddd19001e291e7195ad31d1,0x3099b00db29329093066d09f9d1099b0,0x976d70394b36d00026ad139b00093731,0x96d00db3b03b1e02ad070026d6903b02,0x16b555091109a6d788ad0005edd73098,0xd32e5195ad55935519195519a4d541f,0x9fddd0d535552d00d5ab10932e596d0,0x307addb293297709377399cf10909c9d,0x29db1e2921e2937109b6ddb093109093,0x99b1e0094b3e294b5e29fb0e2961f129,0x29598b7711099b002929db2977090910,0x93e070e2915f51e3b00e293edb293edb,0x77c6d5191900292959fb5719195191,0xa52d1aa93e03ad00cdd0007b9ddae020,0x90971f4ad6d1aaada91e05901a4ab6d4,0x91ad0e090ad11e09d9d7e097b0e097b0,0x97b09118ad0b1119ddd19ab11919d1d1,0x1515581f111450ed0b11aad7a19db090,0x1586dc9155513dc951f111e3d1e15155,0x777e6dc911d6d6ac6d511fb5119adc91,0xba6adf97774ad2e79b46d1e78dd9e7ab,0x59e6dd90edf971fba1e78b7fddd9f9d9,0x1ed2e2322321c28b2422232222e5905e,0xb000db298862d5bad31e259fb5638319,0xd000530d4505002020dad05959020239,0x25059590390393309b00db2917d5507,0xb3b02ad077ead9fd27d0007399fd6700,0x9c0dc0d3ed3192ed09ea70691edc0d2d,0xd84edc0d58fad86959825fc0dc0d393,0x309193ed61e52534b7e4b10e59885edc,0x58b1f1e5a1f31bd659fb1e5395383383,0x5fb55939395737309fadc1f0565db297,0xb235f9a0309db29757588ed1e5393954,0x99a64ed02b09a9a02028a3e070d1f596,0x55f045f20f1f9a0a90089ed9ae1f09a4,0xafa0e9a1bd9adba979a99a09a03ad000,0x938812f799a9a02fa99a0590798ed9a9,0x107d33bad33edb0930932933093094b2,0xbe1f194b7b0912bd33e9333a1f37b27d,0xbead5562d59915515e544e5885bd1334,0xb2987bd555bd14b9ed55fb5552a59917,0xed849cad1e75dcf59593922ffb73870d,0xdaa1baed79b7fb73b39ab7aab1f10d76,0x74ad77fb7732fab7fcffb7f97ecf777b,0xaa7ed4b89f98917daaaaf6daa10df9fb,0x2929ced89aaaabedf95b3bdfb78b7aa,0x5039040590309b6e03b03b029590293b,0x3293b029951c75581df2e00b550df755,0x5033233031929191929593e9d329293,0x551e32df050b553339333592e353a51c,0x503df0fb5290b5290b50b53b029c51c7,0x5884df0529395fb1e5356b5771e52070,0x94475f00e59441050b53b0b1d0b55775,0xdf75959441196df05290e594414b4b15,0xb90010db3b03b03df03303b02939b027,0x3b029739390a51c00288842f0008df74,0x4b978df19eed00db3b075f0005690,0xb5b953509594bdb294b0b5b9bdf7885f,0xf51919619541962f19604194b594bdb0,0xb297291eb733529729739337090df7cd,0x1e29fdf788ddf774b971980d8df0eedd,0x7553e0290b57e29fb29db1e294b0e292,0x95edb29598b77558a5f002929db0b557,0xb557195193e050e0b50e3b00e2959db2,0xf0002df8e020007755b5f1900292959f,0x68c5f1e05908b6ddf4a8b6006df2e04d,0x411905959192909db4b29293e5f4ad5f,0xab119195dfe93320d0909191df92deb7,0xdb0983caf5f1c5f191bedfab11942f1e,0xf3ae9ca851c7ac1dca8b3aab17b1b119,0x1cca59ab13a85f0b17abbca10ebbca65,0x4fb544fb5516f3a06f1771c7ab5f1947,0xdf652f155512e52a555155534d554545,0x8e7ab77726fc906f1d5f61e559495f1a,0x789cdf89badedba7df4e7c51c777951c,0x59e71c1b29b4d26f890b8e5fba1e78b,0x9593081c1999413091919f71ccb21901,0x29381cab1991936f1919181c49199975,0xf41404242440481c01040c4d0059b1d0,0x42223222be59fed4410004681c30d446,0xc19419981c2224222f71c222881c28b2,0x1c25e5988c81c4b81ccb1e2595946a81,0x1c1972f2595948191c19419091c242f8,0x595903903944006b1e0db2988591c449,0x79fd856f000739ab79fd8891c7002020,0x6f7069981cc0d259876f3b075f08bbd7,0xdc0d3939c0d48881a1c9919a6fc0d88,0x9d4d19892fc0d88b6fc0d8695985a1cc,0x2f1919440944b891c4e42e19442941e1,0xd598b2f1e419198d6f19195e437d444a,0x4b991c4109092b1c098090e4b16e59e4,0x95941090940e093b1c099b0937d41e09,0x98b1c1b29119e7d86b1c141e0984b1c5,0x1198309a2f1196b0a6f19191c19a81c5,0xb119ab1c4b593599b1c99192b3939194,0xa1c4291c4646fcb1c0545db29799f6fa,0x8b7447107f5439394447414db1c71191,0x98fb1c59591e3942b393943b181c4b5e,0xf9a04c2f04b595902939392c1c41c1c1,0x9a9a02022b036f1e0dbd0007596b217,0x7c1c9a8d2f09afb1c499a9a4b5bb6f,0x9a00bc1c20ac1c9a9c1c9a08c1c0a99a,0x2bab1ca99a9ae6f9a0fd79a99a06df00,0x1c79cc1ca99a05909a9a0c1cfa9a9a79,0xab10e1923d0edb09835e19827f9a9adc,0x919ab11cb56f1919491c19b81cab1119,0x9482fd19ab115bd2f194b590e191c1ce,0x44591c4c81c4112e5f4d544294413e42,0x15be2f55594442c1c2b44114414cb66f,0x59395d1cfb744d1c7eb70db298f2f441,0x7f6f7aa4b4b92f849691caad81c2e759,0x7f976d1c77aa0b0b27f7fb73b39ab79b,0xf77fb7aa33d7ab79d1caa8d1cfb77d1c,0x89f9aaaa791caae81c4b892b381cf97d,0x893fdf96b7c1cfb78b7aaaa7b1caa1fd,0x1e0393903b029590293b02929aaaa03f,0x292e39847f390b59394000309b00e39,0x59356d3292933293b029393988857f2e,0xe393330e1c39cb6b03321e339391929,0xc991e33e1c02e1c291e0b5939331e1c3,0x410390b59429294290b53b02939394e1,0x90b59595e3934091e43939445e1c421e,0x330390393309b0239391e41167f05293,0x87f000494939577f0007b0db3b03b010,0x4997f49]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 474 [0xcb9757c6661859,0xd9cce4e07eb9,0xc9ce42117ca3e9,0xca7c70fe616539,0x6cfdfa68c775,0x6cfdfa61ec28,0xc9ce41a58ceb53,0x6cfe00baedd3,0xc9ce41a58ceb52,0x6ce67f20cbb2,0x5aaf9d748e5f6b7,0x5aaf9d6f00b6363,0x195fde286a0fdc7,0x6cfdfa6a0f25,0x20edef49b193887,0x6cfdfe1e2e9f,0x6d027dac4bf7,0x5aaf9d6f00b497c,0x30fa642658b98,0x30fa64268f93f,0x30fa635b6f5ee,0x30f9a74e9e4dd,0x6cfdfa6a8ee7,0x6ebc98d94a3d,0x6ebca587aa37,0x3bcea27bb7,0x55a63cae266065d,0x2e4147d86eefd,0x2e4204b026007,0x18fb4a72b97,0xc9cee62a71ae3d,0x6cfe5346d90d,0x6cfe53436b69,0x6cfdfa91e58d,0x1935b3a3ea4305d,0x6d5c0d834dad,0x20c3c4c531c6b1d,0xc9cf5bb27458dd,0x6cfdfa68c1e7,0x6cfdfa68893b,0x6cfdfacbf410,0x6cfe0124f5bb,0x6ce67f8ad39a,0xc9ce41a5f6f339,0x572383d93bf9,0xc9cee62a7174fb,0x6cfdfa68889b,0x6cfe534335db,0x3add6c3ceb,0xc9cee62a718ec3,0xcb97581f40c577,0xc9cee62a71a8af,0x1935b3a977ea437,0xc9cee62aabc06f,0xc9cee62b804e27,0xc9cee77adb62af,0x6cff4ad2764f,0x79c165c7a937,0xc9ceeab40e39ff,0x5ddc8b44a1ae7,0xc9cf5c0b4eccb7,0x376df82e95f8f37,0xc9cee62a7174e1,0x6cfe534335c1,0xc9cee62a7174dc,0x6cfe53433208,0x6cfe53469faf,0x6cfdfa6888ca,0xc9cee62a7174de,0x6d8b0405553e,0xc9cee62a7174dd,0x57c80853bd9d,0xc9d16c96803933,0x6cffb06290cf,0x4e182b8cdedac23,0x2a2d757ed9927,0xcb9757c6663223,0x6df4cb3b08b3,0x6df4d7e99e5f,0x6cfdfac1c50b,0x1935b3a3ea410e3,0xc9ce42117cbdb3,0xca7c70fe617f03,0xc9ce439b0b2463,0x20c3c4c531c4ba3,0xc9cf5bb2743963,0x376df829084fbe3,0x6cfdfa68a26d,0x6cfdfa6888cb,0x6cfdfa91ac2c,0xc9ce41a5bcab57,0x6cfe00eaadd7,0xc9ce41a5bcab56,0x6ce67f508bb6,0xc9ce41a5bcab55,0x5723839ef415,0x6cfdfa6889d3,0xcb9757c6664c0f,0x1935c311c24f6a7,0x6d5c92cccd1f,0x6cfdfc7bee77,0x20c3d43309d3167,0xcb97585ebad607,0xcbacd449f7e2d7,0x6e2ec809d3667,0x6df4d7e98831,0xcb9757c666183c,0x6df4d7e98478,0x6df4d7ecf21f,0x6df4cb3aeece,0x6cfdfa68890b,0xcb9757c666183d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4247 [0x5519500050db3b04403903944006b002,0x7e00e390e1c3ebb4b55ae1c000539395,0x9888b7f1e039bb4985fd4988a7f1e059,0x294b93095f1c19e0d9b093947f64f1c4,0x98bd19e0de0d519e0d39a7f7b00e4bdb,0x3953944553340d09bd1c40de0dc7f191,0x1c5050500d54bdb0b529195ad31d5335,0x95940d55843f540d5393955540d519ce,0x95194e050e292e1c0e3b01e297edb295,0x200077bf1c5af1c1900292959fb57771,0xafa49fa490b8bdfa4e067f0003e1c9e0,0x92909db0939393fa49888cf1c1e0590f,0x3e909091957fe92b3919002c19059591,0x90ee919d7f196b87f1e19ddd19ab1e93,0x9302c7b7a202c19db0983e9e93bcf1c1,0x7ae90ebbcabbca10ee9dd1c0ee919e91,0xf7aaf1c19e9e959190ee913fe9e9ae1c,0x2cfb7b0db29602c2a539394e9e985b53,0xe531d4452a52a991ed1c6802c2a53970,0x2c2b452a4b63f52a52a2a553b23f52b1,0x12afd1c0e2ac02c2a5b02c5a02c55590,0xa33f2a2a97f6a2a55586d1b5c94e1c2a,0xe1d2a2a2b0bff1c6abf1c52acbfb52a2,0xf02c395e02c309cb21907b08b7d02c29,0x91988312c19212c1919112c595937198,0x50059590202712c39612c00005d00db2,0x72939ab7775912c5812c000455102020,0xc0d739f02c19c0d7a12c7b772390b8b7,0x2ae59f12c73988c12c78698b7775b12c,0xb1e259fb577195eb74e2728b24222322,0xc0eb7a12c8b772939ab777122c5022cc,0x938b77195222ceb737db09393980df02,0x98b78e8b759522c2b3908f19322c4b5,0x987099b09722c41e877510909622c098,0x4bbe8b77151e098822c59fb577096b50,0x59fb2e5395719583509eb771e525112c,0x90c22c04b5959029771e5b22c19a22c6,0x2c12c02b0212c1e0f1d00596b277003,0xc0a99a009a88d22c09a69a822c9a9a02,0x22c4a79a9fa009a09a020132c8080032,0x99a05909a9aa22c4a1b4a9a9a922c4a3,0x3ddb09836e199a4a432c4a18f79232ca,0xe91919022c19d12c3b20d812ce92e194,0x532c20d3bd22c194b590e19b22c1920d,0x412cb0d2a2e515d55546e51919632ce9,0xbe22c55fb5551508f2a55122c5e12c2a,0xcf94e7297efb293955732c2a532cb0d3,0x775939fb777fb77789f9fb777892b512,0x909226b229277732c89632cf93bf22c,0x1e200110909109093e28832c228b21e0,0x8c32c1e21e009092202228a32c110909,0x32c1109091e200110909109092e80922,0xc42244422121905942944404db9b028e,0x44242c4109340909440909142c244042,0x40db9b028442c1e4109342c25044394,0x2c048942c09409842c24742c2642c219,0x2c32c1222e0288e42c4d42c09c42c2b4,0x2202228152c1092201e11e0912e8091e,0x10909109092e80922d32c11e21e00909,0x191900190db9b028352c1109091e2001,0x2c1093928f22828f2212552c259193b0,0xc52c11b52c11d3973f0909873f090985,0x8262c11d162c1062c09f52c2e52c0418,0x9662c10938f212562c2190190db9b028,0x2028883f1a62c09962c2862c01bb48f0,0x9e62c212eb552c22642c122303039b0,0xe21e03001e2f62c1309220311d313093,0x92272c49172c1072c31e200163491367,0x19011333133e098090921901903330e0,0x24222042c1e23e02e28372c11330e092,0x42c220002028572c1e11e2004e12234e,0xf2201663098a3f1e2e62c2828f2395b1,0x9111091900d31119ab1196ab109888c3,0xc6109d72c832e1a3f6133e1cb852c110,0x939942c109093030db098f72c1311e72,0xf109182c098310909332b3f1093873f0,0x139242c411382c61398b211d19057358,0x1616168f1e1482c63fb616216b52c11d,0xe019008be52c1e0b42c59e03b059011d,0x8ffb19191e02090d68f1919d72c19192,0x91e2398b1e2982c128092e26b2292887,0x9220022110909109092e8092221e0090,0x7b342c1e24e03e2c82c7e28a82c11090,0x92200221a6182ca9e72c1a68bf52c1e2,0xe09d42c11e094edbee0988e82c6d82ca,0x2cab090919cb80911c3f7b1118b062c1,0xd6a11bb658e1392c11141118b8f11d8,0x61178f6a2111d3f61172c18b162c1e1b,0x911d23911d8b2211d1908492c11e82c,0x1d152c39390a9b4b2ba32cf90bfb7163,0xfd911d58ff92bb72c0a0b372c49262c1,0xb39792c3911d692c0af9ba1b0b3b1b88,0xf9ba0ef90aaaf970ad9892c11df911d0,0x9d993f0a0b1bf62c9b4bf32cd9b32c0a,0x8ff9a8f0ab82c0a882cf9211d082cd9f,0xd02c06b02e300992c01039b02592cd9c,0x29db3b029db298b92c33000373a92c30,0x9e71c0e2930e3b00e29729fb2940e293,0x7788d92c3001e2977383191e03070e2,0x373331a2c2e36906903030a2c06b0330,0x295a2c494a2c991e33a2c02a2c099493,0x2c737388a2c07a2c0307296a2c2933b0,0x21e02020b2c788da2c3ca2c0ba2c29aa,0x908883b2c220d8f30d4b9212221b2c23,0x6948b2c16937b2c1091121219057a2c6,0x3e0249113b169ab2c1498b493439b2c1,0xd49cb2c49bb2c22049bbdb6491e21232,0xb2c6b09ea492e62c21900698a2c69025,0xfb2c493693391b6969391b6969eb2c3d,0x9a2c383db098b492c2c691c2c690c2c1,0x2c1309093c2c83e0d3131b990e095b23,0x1339313095c2c11e095b237319db094c,0x695b23631a2c3a92c1904913090b49ab,0xc2c99399387c2c4936c2c33399493309,0x62b9311e02c77f1b9ab1b29b931d4f69,0x9939b93133133091eb2c68b2c1b99b2c,0xd2cb9fc2c3ec2c68cc2c1bc2cb9ac2c,0x944313555934d2c3293443355881d2c1,0xc49334433e8feb5533393933441e38b4,0x1e36c2c1493309695b234937371906d2,0xc8998df336902d498d2c3493497d2c49,0x99491e38b4969d8f335939d2c3293f02,0x49fd2c9933f3f698cd2c33bd2c3ad2c3,0xb49134930b495b21649190584973309f,0x91e2c4914939bb494bc2cb949349339b,0x7d12111905aa2c998493e2c49492e2c4,0x9186e2c4913435e2c199993941309114,0x91e01901929329594b5939b0218e2c19,0x90cd2c75cc2c00190190594bdb3b0291,0x190193b059ce2c591901900889e2c1,0x50d4b7c2c50d1950d190c2c0ab2c0190,0x50dee2c19de2c0303b2bf8f50d77d2c5,0x1e22e0225b26b09091e809208888fe2c,0x8095b20495f2c694f2c08b496965b25b,0xf09a697b3a2c008a025b26b096f2c5b2,0xfa49e8f694b8c2c8a498a3c2c212c036,0x888f2c697f2c8ade2c0327e2c49f3f69,0x92c319ebd09309323309092309319f49,0x2c34bbb2c13b2c1987f1942f33da2c3d,0x29f1331b4bee2c830912e2c33e9333fc,0xfff2c33934333233093359593329388,0x8b49694b2c33072c3312c8999df33691,0xc49003c99338f2c694b9e2c3399491e3,0xa2c99e92c203c13314143095b2190103,0xe2c992b4411d2c1991115b2c11152f5e,0x3c994111503c1403c149f9917b0f2c13,0x97f5999b3b2bb92c991e4f35d703c160,0x1fd2c992a8d2c9914bcb2c1172c1412c,0x95b219086b003c9929f13b2b5bae2c3,0x9512c494984971b03c39339a03c49493,0x909f494939bb49492d2c10d0e49372c4,0xc4949d03c0e492b04f4939f498b8e2c4,0xa2c7c92c10d6ad49f7d49f03cbb49e03,0x4c2c496b2c0b1bf62c381cdedaa499b5,0x10d19f496bbe2c3496d2c498b9c2c10d,0x9215e2013c1e22e02024b0b103c498fd,0x29330302888313c22069f30d4b9113cb,0x3c1233042c3223322612c010593713c3,0xc01c13c3339333b13c2e3a13c379f281,0x2e2013c200020288f13c11e3e13c2d13,0xf2888423c2204b9b969f114f4e2223c,0x21b2c259823c3b0712c00481c0dad002,0xc30d8d23c3924f8b23c2224f30d2289f,0x733c03934f888333c30d3233c0988f23,0x89f2124040020288d33c30d8888833c2,0x40001e2143c44122046464141043c212,0xc4343c11e20046243c1413e2813c2200,0x41444223c21250404445002543c49443,0x3e02e28743c1e411643c250430d44411,0x30d630dda943c643e230d2e299f1e2,0x398b279f200020230ddaa9f68a43c1e2,0x88e43c2204b96d8f1d43c22043c2224f,0x3cb9a13c3b909b13c1b9809250619b98,0x1116b9453ccb41353c16411253c162d2,0x244111e23c40d310914040455195553c,0x4418853c54753c30d44653c41943c424,0xd39309c53c1b53c398b250daeb7a53c,0x188f53c130d1e53c411da111d53c2123,0xb14f3933113c6b50263c045deb730d11,0x2463c2d43c30d1243c13369f2363c28a,0x657888888763c48563cb930d1653cd8f,0x3bb939633cb9b9398b2c13c130d46f50,0x41b9073cb9f63c16646e63cb9621333c,0x34f6b11405553bb9b9273c6b9173c30d,0x904573c418373c530d4414424230d441,0x3c5453c00052e0733c000d13c9e03b05,0x1e26b22928844f58673c1e02058b6bf5,0x53cb9222643c3e23e02e28b254f1e809,0x288e73cb98c73c220022373cb96b6b8,0xc6833c222e13c2224e01e230d3e212e2,0x5088383c68183c220022473c66b6b953,0x9107d112d1992d130d41e1809109223,0x3c111a43c113b2c111933ce933313c09,0xb1783c1e1ab09137b17ad9f13b4baba6,0x423ce95a812c1b17a7a55d5a7b7ac1d7,0xa773c3b211273c1bb43c7b1343c1a33c,0x4b9224e9fcb45488883c1283c5ad73c5,0xf16b954cb4164441b33cb91141e5cb41,0xf65534db9cb414e83ccb448f9fb95464,0x2c11c33c523c2ab98b513c1152b51530,0xc1383c6e73cb944f524b63c11ba9f65b,0xd130d30dda23930d8b2230d5085b883,0x23c39390a023ca32c912cbadafb74b93,0x30d053c30dda0a743c49572cd33c30d6,0xd193c0a30dba4b3b3b4b2b573c30db9f,0xaba70a30d393c30d293c30d30d0b3930,0xa9b613cb32c0afedba17dbabafbd0aa,0xc0aa73cfb230d3bbb1b2b143c6b2c93f,0x9db2930e3b029db292b0b2b8c9f0a083,0x450041e05292942e3b0290b529fb2942,0x92224299200027754493c1001e294577,0x250069040fdb660af22049bbdb6593c4,0x694a93c69663b1993c698793c492043c,0xb49698c93c69b93c4694391b6969391b,0x93c11440940b593c4424111553e42e58,0x191982a3c1e41180a3c554e4f93c444e,0x9099b2c0980919194db09097b4b2909,0x94a3c099b09f93c41e09893c64117b2c,0xb786a3c141e095a3c6191941090940e0,0x11309e93c115b2993c1243c58a3c6b0e,0x4550992af1118aa3c3349a3c99113941,0x944616544439441414da3c6116465b25,0xe5494641653e4141114695b246545504,0x44434094114448b49441159429455441,0x53b0fb505050044fa3c4944113afeb55,0x7555aa3c90d55191e5b93c0500ab2c00,0xe25b212082b3c1e51b3c90d0b3c04055,0x6966960a3c5b1e25b2000226954f5b1,0x5b3c6b3c5b225b3c5b25b20496964b3c,0x695a3c61a3c8b62b09a69002b02b0269,0x7b3c1a0b3c0423af69fa68b61af49e8f,0x20d0cd1109135e1ab3c499b3c698b3c6,0x91114b0af1343c120dae1cab1493c111,0x11e424448bb3c1e11b1b1b3c20d4111e,0xe42b4114414d93c6115544541e544244,0x4094e9f445942948db3c44118b3c6551,0x469644443c41155441e5fb3c43942443,0x915b2500c3c4944119b3ceb551e41144,0x4949743c49ab49497394391c3c649464,0xbfa3c494939bb49ab492af49492b2a3c,0x490bbb3c491]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := decSt W_tab 474 [0x22039a44860fd,0x6d00dab9dea7,0x7ce09c403177,0xd9cce4e0b26f,0xc9ce42117cd79f,0xca7c70fe6198ef,0x6cfdfa68bc59,0x6cfdfac1ab24,0xc9ce41a5ecaa4f,0x6cfe011aaccf,0xc9ce41a5ecaa4e,0x6ce67f808aae,0x1935b3a3ea3f735,0x6cfdfa6888b5,0x11a1ac7bae8f6507,0x1935b3a3ede428f,0x1935b9851bb18d7,0x20ca9270b0fd247,0x11b5c69724537,0x1935b3a3f1bf817,0x6cfdfae08997,0xadd127889297047,0xd9cd7d353c67,0x3774c5d48788287,0x1935b3aca46b177,0x6cfe860b42f7,0xcc096c0db0a5b47,0x1935b3a3ea3f701,0xd9d8b25c2911,0x1935b3a3ea3f6fc,0xd9d8b25c2558,0x1935b3a3ea3f6ff,0xd9d8b25f92ff,0x1935b3a3ea3f6fe,0xd9d8a5ad8fae,0xd9cce4e07e9d,0x1935b3a3ea3f709,0x6cfdfa688889,0xc9d21ce2be6acf,0x6d000f99a9a7,0x6c507012008c8cf,0x3a7fb2440b4a7,0x6d5c010b5c8f,0x6d5c0dbd5fdf,0x20c3c4c53567d4f,0xc9cf5bb2ae6b0f,0x6cfdfaa2d419,0xc9ce42117ca3cc,0x6cfdfaa2d060,0x6cfdfa68890d,0x6cfe6caaa64f,0x6ce6eb10842e,0xc9ce42117ca3cd,0x5723ef5eec8d,0x6cfdfa6888a4,0x6d5c0d7faa84,0x3add6c3cf4,0xca7c70fe619ac9,0x6cfdfa68be29,0x6d5c0d7fdc55,0x3add6c6ec5,0x11b21d83fd86f,0xca7c7196b622e7,0x1defcb17751c7,0xca7e762e4eed37,0x107580c3135f7,0x2343fde1a77,0xeb4fef46fb3e7,0x6d5c0d7faa61,0xca7c70fe61651c,0x6d5c0d7fa6a8,0x6d5c0d83144f,0x6d5c00d110fe,0x6cfdfa6888e1,0xca7c70fe61651d,0x10552dc43addd,0x6d009b3fce17,0x706f832b2187,0x3cb97fb8ff,0x11b15d9041ec7,0x6cfdfb7761d1,0xc9ce439b0b0a7c,0x6cfdfb775e18,0x6cfff6390cff,0x6ce8749eeade,0x20c3c4c531c31c7,0x6cfdfa688887,0x11b21a570eff7,0x3add6c3cd7,0x20c3c4c531c8155,0x6cfdfa68d815,0x3778da63b8d4967,0x20c3c4d4aa8085f,0x6cfef1f45f1f,0x20c3c4c531c31c1,0x11b21a570eff1,0x20c3c4c531c31bc,0x11b21a570ec38,0x11b21a57459df,0x20c3c4c531c31be,0x11b2198c2568e,0x11b15d7f5457d,0x6cfdfa6888b3,0x711fcf2f2177]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelNA s15_T 8 s15_d_8_2 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4417 [0x908dbb494c3c49493c3c49d90e492c3c,0x93a3c89d91b2b143c498aa4971e89d94,0xcb3cd9ab3c493b3c894496d2c497a3cd,0xcb6b05935c3c3291e3020c3c49eb3c89,0x7c3c30e393336c3c39cb992332232239,0x23939ac3c991e39c3c28c3c03e3933,0x439394499f422442212390b594291e45,0x3e02222e391e411bc3c2506e3934091e,0x393900696698cc3c62e20e396c3c3939,0x69b09399fd01961d3c690d3c68ec3c22,0x4d3c63d3ce0d39e0d66624b93092d3c6,0x99fd06d3c0891c00d1940de0d64af666,0xc943c63340d3940d394440d40d3340d0,0x39390e40d63d3c40dcc3c4927d3c2593,0xc3c8e03b059040d8889d3c40d8d3c40d,0x778886af1e03901e72b4d3c74e050008,0x9d3c6bc3c2229c3c2224e05e21e3c5e2,0x9fd0fa494e3c682e3c22008b2fa6fa49,0x27d3a19e9e9395e3c649809e90939393,0x4afe9ec3ca43cbb2c7b1e933e90909e9,0x9e93e97e3c3ae92b2e3ce96afe9e93b,0x3c7b12ee956f3a7a5a192ee9888e3cab,0xe3c5ae9e9ed3c3a391ee9fc3ce90afb4,0x968ee3c662de3c6b93939460e9e986b3,0x5af62a66a9f664462ab9699166f65663,0x81f3c660f3c6466c92abe3c66fd3c2a6,0xc6ac3c2a162a2aeadc9bb652a2a662a6,0xb0b4e3c62a67afc93960e2a0d3c2acb2,0x76f0007393904f3c03f3c0ab7202a2a4,0x78bf3c00089f3c7886f3c005f3c69070,0x929729db2940e2930e29fb29db29df3c,0x1e292e78ef3c3e072929d91c2e3b02,0x919404c705f3c690065d7b777888004c,0x498804c69c0d69704c5604c4969504c6,0x4c39e0d65b219ef3ca7fc0d063d698b,0x214cb96309888e04c9b9909d04c0988a,0x1cc0d8b14c086f96d75d888888414c48,0x4c40dcc3c698d14c2793ca3f19ff3cce,0x4c4524c488224c31124c098f14cea8f0,0x2cab7888888b24c3693888724c393962,0x39f14c698434c23939c0d8234c0eb7a1,0xc1b28f724ca34c18834c3938634c0939,0x7ad90f5b53d8044c39888c34c3369b34,0xceab3fea8344c0244ccb6f3ca6feedea,0x44c024cea114cea8644c2544c993cd43,0xaf44c1b38fe44cea888a44cea944c098,0xedc0d01cd954cea8888eafea888054ce,0x88a54cd04c11ddc3c698b2197f3c4fd2,0x69e54c944c634c844c124c828fd54c39,0x9097b4b29091919888888264c188f54c,0xe09964c11d11db2c09099b098092edb0,0xc0e0910909f44cb34c09099b09a64c41,0x932dd64c11d111e098b64c19ab111734,0xf54c69e54cea496969e64c690698f3c4,0x498374c69274c69174c69074c690bf49,0xebbdb649771a1c70e39fad84977698b,0x4db6491064c224c6674c39574c393966,0x57ab7c74c491bf6393988874c6774c7,0x4cf74c991834c324c698d74c23939c0d,0x88484c4469384c8b24f488084c393972,0x98b2bb9f3c5fd3a1cc0d02cd8884c398,0x39396cb164ca44c214ca84cd04c30d66,0xdd49d3cd68888888c84c698b184c624f,0xb12c6fd30d0b2a1cb959494c29b991fe,0x4c09b9594c30d6a93c6b93962b9fb2c6,0xb9384c533c39b9934c30dfb314cb9369,0xdd94cb9c94cb988994c68794c0b084c,0xb1b44c524c49696905af3c4938de94c3,0x4981a4c690a4cc84c69b84c4969f94c3,0xb02959c0d59000390c0d0c0d7002698b,0xc0059c0ddb3b0297000c0d0c0d007003,0xc0d7005a4c782bf05794c7cd2c19054,0x414c700b93c00c2c03b059c0d0070c0d,0x7bbb774c7f8f274c19fbbafc34c7b24c,0x25b25b2088ba4c788886a4c039056b9b,0x669b64ccaf2225b25b21e02398b1e28b,0xfa5b221b5b25b25b2708b498ea4c0696,0x49c24c514c9a6900c12c00b6f04ed039,0xaf699b7bbb874c49f3f697bebdafd34c,0xb2c0d05b4c694b4c498888b6a4c08b23,0xd48d096b0939b4c38b4c3939ea86b4c5,0xc714ce9ec3c1c2cc3f19004cb7fbcf8a,0x974c3374c309564c09eafe34ceae9d24,0xc4c3883c4ce9888888888b7b3bf1a94c,0x4bbf3cd12c13fe982f85fa3dbb22d096,0xab7baba74ce9e9fc3ce9c93ce43c195b,0x88ac4ce988c4c1b4b3b2bf397c4c14b,0xd4c69cb41d4c48fc4c6398dc4c5b2c0d,0x8af2a6d93cf43c5204c23fc6fadf5cd2,0x42a4c4ab194cb9ab1bf2a6991fafe24c,0x8ed4c488bd4c2a88888889b8c4c7b5bf,0x54b5bcf3ce12c33f2a5ed9adb3dcb18d,0xc474c1eb654caaf2a2a0d3c2a2c2cd3f,0x9881e4c2adb5b2b3b4b4a4c390e4cfd2,0x92f76ed8497720e394e4c3e8b2393903,0x94b764c034c9af49053c49b72caa4977,0xb4b4c49ba4c73939fa3c49ab294c09f4,0xc696e4c69391b69c0d05e4c49cb7bdb5,0x4969fb754c496969df3c496cd22697e4,0x598e4c298b492e4cbc4c69ca4c69394c,0x8d2ce4c4948ae4c6939e4c096939fa69,0xc72cf12c4f1c49ba1cbdf0bda6d69db2,0x44c49134ca14c69fa1d3c4969153c69,0xeb5b5b4c696b5a4c1b69abc74c49854c,0x4110e1b990911e090edb095e4c49db6b,0x9659199b6db09196de4c1609fb619cb6,0x4c10936b09096961253c66b0909fb491,0x69fe4cab16e04c6939641b13c69909ee,0xedb094f4c493f4c12f4c691f4c090f4c,0x95f4c194110e0911e1bcb6a04c99090,0x7f4c19e0d1962fdb091958d996f4c109,0x4c9928f4c8b04ce0d1353c9909591929,0x1bf4ce0dcb99091b99090989f4c109e0,0xce0d105c1005c0988df4c2b6b1cf4c99,0x9091983330909db09091919305c99205,0x9099f4c0909f04c3d3c3330909ee4c0,0xe4195091958605c331e098405c1981e3,0x65832e4af4c109014c631e4110919531,0xc99093b05c319db098905c43441096bf,0xbfd10909c05c8310909331b993936114,0x9cf4cb91399bfb6b96b961e0d19b9573,0xb9116f05c14141e05cb9309bf4ce0d13,0x53c1919fe4c1904e19294b590e19e0d1,0x5f05c191951919df4c0e19414c4d3c54,0x26809096919888215c51e198015c0919,0x63c2c60f4c65b2629a0a966e0d4b9309,0x5c66874f6615c6015c64bef4c6514c66,0xa98bda96a9a95ba9066a15c666a92691,0xca9fb61a6c05ca91b505c1a8b5f4cfa6,0x98097b4b2909887bf6c15ca9b15c6115,0xc61109091edb090919db09099b0934e0,0x10909b15c619db090911090910e09614,0x111f4c0e092edb0e0919dbae098025c1,0x94b615c19db090911005c0e09714c4af,0xf5155115614314431114548225c11090,0x15c509411105c1118af6113f4c1115c7,0xb999b0909e0de0d61988425c1e17bf62,0x939f99afe0d49a32cf9e0dfb74b9309c,0x9b315cd9e0dbfdf91b2b205ce0d6f4c3,0xdf939e0d925cf9e0d825cf91b0b0b0b,0x2cf9f9cdff9f9aaf97f9f98cdd9a25ce,0x9e0d1b705cd9d9553c4c2cf95bde4cb3,0xe29525cd9325cf9125cf96b1b415cf90,0xe0b529fb2937d42929db29329db3b00,0xe29453831900403050e2941e2930e3b0,0xc30344431355444353557754b25c3001,0x533d25c733444333433b14c6d3c33c25,0x529add42933b0298035c3344338e25c5,0x4435c3335c0235c29473731c14c04030,0xc40d1e43109130304555195635c7535c,0x38835c34343d14c7d3c3331e43131735,0x22200403002226b2292c35c3438a35c5,0xe14c22241e23222d35c28b2f93c41e23,0x34443535588f35c4e35c31e200463131,0x334443334338245c4443135533c25c30,0x4030028845c3344338645c55338445c,0x45c2c45c04b45c3131a45c2742c42325,0x40d333a2f180d80d68d88f45c4e45c3d,0x14c40d333e93c1653c3355c3255c380d,0x939333391e3655c3555c140d3455c38f,0x54195533b55c40d33a55c188755ceb33,0x1340d309224c4b45c464c55c40d15474,0x442e540d4440d1d55c54393944440d14,0x4094555c111e4324c40d444111444554,0x44065c40d44118e55c5543939444391e,0xd3445c3835c165c40d4155373519545,0x40d340d43265c53335e44e30943624c4,0x365c40d44431333d25c3535544435355,0xd44338465c5544433341e3545c3935c3,0x93139394753c31393945375733665c40,0x554433553939b65c4a65c388765c53e3,0x3e3d65c323724c40d4433593c65c3293,0x919519195833075c40d44338e65c5544,0x45c501e550dd72c195190b5fb5591951,0x65c72e5755c50d1951919b24c8d3c55c,0x36091988475c1e5375c198175c319557,0xd7978dc75c40d2328a75c69488775c3,0xc790a3c953c8ae72c1a69a0e25c0d6f0,0x55c6405cc24c9d3ce8f795b2b35c21a3,0x8285ceb1a798888ab1b4b865c494b4b8,0x790fd0e7952d1a8985c279888585c798,0x955ceb1a1b505c1a7943f9a792bf25c0,0x5c793b85cabf79965cfa1b1bf55c792b,0x330933093388e85c79d85c79c85c1a27,0x33435c3b25c319ab11988d1091e30909,0x3111d24cad3c33e45c3e35c311119d7f,0x448195c3311db8b375c830933a65ce93,0x535c4542e5495c44091e4094395c4419,0xa55c11e24c5af44f45c4f35c41115544,0x2938595c4411dbe75c553444b65c2b44,0x558995c33393092e38795c3323595933,0x34441e3433f24ccd3c44431355444353,0x940d40de95c1988b95c4433dbf75c553,0x7b2fd0d3933981a5c40d48f95c40d310,0xd496b6b045c2a3cf72c8940dfb7035c,0xc40d8940db55c5b10d40d1b605c034c4,0xb4b2b0bf85c2b075c40d89393940d065,0x8a5c40d86a5c40d5a5cd940d4a5c40d6,0x135c7891fd0e89fdd5b8998d3940d888,0x6b3bc35c3a3c89a53c10d082c84b893b,0xd9eb9b575c89340d1b705cd96d2c896b,0x75919297db09eb77c95c89695c89295c,0xb10936b09090e6b1d53c6b09093939eb,0xb5c090b5c69fa5c2b4e394188ca5c396,0x942944454db0919539393b5c12b5c691,0x9093939444b5c42444e53c4109390b5,0xb739391e410985b5c52bbe3934090944,0x394093939487b5c5c2c09393945db09e,0x939192b3939db5c4cb5c09889b5c2b3e,0xe3933110909ca5c393933319db09093,0x590e83311090939398eb5c1983130909,0x1eeb7790df53c1919fa5c1904e19294b,0x72c5cfb1e1980c5c39eb1e71e199b5c5,0x29a06b4a496b1493092492391b69eb77,0x3b5b5cdb60e49163c49a90b5c495b249,0x49249fa49a9494983c5c490c5c49492b,0xfa6b4a49a94aa94a9a800e491a495c5c,0xbb491afa49fafb5cfa1aa93b6b5cfa1a,0xdbae09fa497c5c1a6c5ca9fa491c5c4a,0xb5c11e09e9e9111b5c0e092edb0e0919,0x42e1e9e91109091b3c5c192b9b09111c,0x3b5c1112a2a115111b0dc92e18c5c111,0xc72a2a1e11b0b2c5cc96b12a112a2a11,0x30244c33377997334dd776b179b099c5,0x29db3b00e2937cc5c3bc5c773ac5c733,0x8b1c0e2930e3b00e29729db2940e29fb,0xc5c3001e2977319255c3192e03070e29,0xfb234c799263c3377997330d5c77788d,0x75d5c9933882d5c7331d5c399774e303,0x34c08a3c0307297d5c2933b029336d5c,0xc3ad5c09d5c298d5c737355c3b05cfb3,0xfd5c6b1363c9b093030eb7ed5c788bd5,0xe5c3611d2e3644c434c544c463c3873f,0x42228b2221e030226b2292383e5c3880,0x55c36744c534c3e2322f44cb34c228b2,0x8e5c11d7e5c66e5c31e2005e5c6311d4,0x11ae5c19e5c995e5c834ceb758d5c997,0x1994ce5c99139393be5c1093939555c1,0xc31d5c3ac5ceb71996b118bbf343de5c,0x9939e0d1e33939b0936c44c563c99363,0x1b29b931a0f632f5c9999380f5c33399,0x4c61663cb93f5c62b931222ce0d1b9ab,0x39b9311655c331394f5c393091d44ca3,0x9f5cb98f5c37f5c687bce5c1b9de5c99,0x9329594b8b7ab7838719bf5ce0daf5c1,0xcd2c0054c594bdb29729eb7eb70eeb72,0xeb719ef5c7df5c19cf5c55f5c191980d,0xaa3c763c50d1929759ff5c59eb7eb70e,0x1919755c50d19f8f50d00e5cbafc34c7,0xc788206c198006c3919550d4b0bbbf77,0x6c3939806c1706c309eb7606c50d506,0xc8a182c9a03d5c0c3d73d2328a06c699,0xcf3f8a5b22e5c2dafd34ccaffa1af963,0x316c8a888888ab006ce65c649eb5c855,0xc322cfaab1cddf8ab6d28a888516cfa8,0xfafb5cfa955c8ac05c9a8a4b4d5c0bc5,0x16c8a3bcf5c39916cabf8a4b0bfe5cfa,0x9393f16c093093093e16c8ad16cfa88a,0x3bd5c3dc5c319e919edf1995d3933090,0x338f5c31e9336e5c3eafe34ce91a63c3,0xc1eb733126ce9026c1cb8b206c2b9b09,0x9ec5c195f331414426c393326c091226,0x99112a11a55c111cb6faf1b63c5cd5c9,0x726c1626c199526c1b16c306c414af5c,0x8f2a991f5d9cda26c9941926c11826c1,0x2b3e5c654caaf2a9915996b4b1bcc5c0,0x6c2a026c1db7b5bdf5c6b12a11fd2c99,0xf6f710d7b0f7093e9b093e39c26c99b2,0xd2b4e5c2afb9f10d58faa10d6b6d5c77,0x3939075c10d7b2f5cb55c10dbfd09f10,0x933293cbf10d4b2b126c10ddb7b506c7,0xdf335ddb4f093343333933e26c323595,0xe92e3954c144ce999d63c33522ce999f,0x7cbfe9c26c9933db7b6bef5c39399e93,0x69e63c66960e0b8cb297cb1c7c1f77b7,0x73e39469633c6393936bfb6c55c60e1b,0x3939436c69336c688036c69f26c]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_3 : List (List Nat) := decSt W_tab 474 [0x6e0c5983aa47,0x3b6f723e27,0x1def1498857e7,0x6cfe92bd4651,0xc9cf5bb2741f7c,0x6cfe92bd4298,0xc9cf5bb2741f7f,0x6cfe92c0b03f,0xc9cf5bb2741f7e,0x6e008c07ffde,0x6cfdfa6889d6,0x376df829085423f,0x6cfdfa68e8bf,0x1defc7eafa11b,0x3add6c995b,0x6cfdfc33f003,0x1defc7eaf4491,0x376df829084e1fc,0x1defc7eaf40d8,0x1defc7eb2ae7f,0x1defc7200ab2e,0x1def0b1339a1d,0x6cfdfa688900,0x6cfdfc56386b,0x6d03a80399cf,0x79cd2694ba47,0xc94f46017e547,0x6cfdfa61bfb8,0x6cfe00bac163,0x6ce67f209f42,0x5723836f07a1,0x6cfdfc563875,0x6d03a80399d9,0x79cd2694ba51,0xc94f46017e551,0x3add6c3cc7,0x6cfdfa689b00,0x3add6c4b9c,0x6cfdfa689b03,0x3add6fb943,0x6cfdfa689b02,0x3ad0bdb5f2,0x6cfdfa689b01,0x2f0ff0a4e1,0x6cfdfa6888c1,0xc9ce41a58cb5f1,0x6cfdfa6888cf,0x6cffd6789abf,0xc9ce41a58cb5ad,0x6cfdfa68888b,0x71d01b332167,0xc9ce41a58cb5d8,0x6761d96254047,0xc9ce41a58cb5a1,0x6cfe00bab821,0xc9ce41a58cb5a0,0x6ce67f209600,0xc9ce41a58cb59f,0x5723836efe5f,0x6cfdfa61b6bb,0x6cfdfbe8803c,0x6cfdfa61b6c9,0x6cffd6789710,0x6cfdfa61b685,0x71d01b331db8,0x6cfdfa61b6b0,0x6761d96253c98,0x6cfdfa68887c,0x6cfdfa61b679,0x3add68d4b9,0x6cfdfa61b678,0x3ad0b6d168,0x6cfdfa61b677,0x2f0fe9c057,0x6cfdfa6888fa,0x6cfdfa6888c9,0x6cfdfbbf603b,0x6cfdfa6888be,0x6f9033f2dd57,0x9b10ef281c207,0x6ce67f209b8e,0xc9ce41a58cbb2d,0x5723836f03ed,0x6cfe00babe2a,0x6cfe01f615cf,0x6cfe00babdf9,0x6d007b862fc7,0x6cfe00babdee,0x6f9033f6474f,0x6cfe00babe0a,0x9b10ef2852bff,0x6cfdfa68887f,0x6cfe00babdae,0x3ad70fd89e,0x6cfe00babdad,0x2f1642c78d,0x6cfdfa688915,0x6cfdfa6888f3,0xc9ce424444b10e,0x6cfdfabe412f,0x6cfdfa6888b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_3 : LevelNA s15_T 8 s15_d_8_3 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4201 [0x33482c3390b593536c3293173373c0f7,0xf4c32e3933e05c3574c393933231f63c,0x7d0f7393933936c13388636c76e3933c,0xc39393b36cda3c073c39393a36c7db1c,0xe53939146c38888c36c73e3934f5c674,0xc655414440e393e4396b114544439391,0x2c68f77555297fb575751e4396b11246,0x36c7636c7eb7774c775173cf26c7071e,0x5777ebf577888346c3957557775f05cc,0x2db6499a0db66393964b9262391b6961,0xb649d36c6736c6874cdb1e6036c65b26,0xd5b6fadb6626fa66db649db663b346cd,0xe36cfa836cfafa64afa4907f69a8068e,0xfa683b446c4a396fa246c0efa49d55c6,0xbd1e1394109109393931657fa49b46c6,0x13e9309109974c136ce92e2c1e919e92,0x90913e91c46c13ae91e92b546c11e92e,0x36c3ee913a190ee906d0b11e911d46ce,0xe90b0bdbf3a6b1e911a74ce9e91273c2,0x5b9393941cfcb414cb454e9e9e46c1e9,0x2ab9165444141f36cb91164b96b95455,0xa552ab951562acb442a056cb914cb454,0x936c2a111bf2a6336c62ab93e2c152a2,0xe2ab9e46c1b46c6ebf53942a11046c2a,0x944e0b529db29fb29db2930e3b00e290,0x7754156c1001e2945577450040005292,0x4411e4d74c30d441134f3939411401e5,0x20041e02226b22924456c418256c530d,0x74c222422247d222384c28b28b222322,0x756c30d656c4556c11e200469e5c141e,0x1e41411444856c30d4411440455441e5,0x25040500244b56c30d44118956c5530d,0xe56c2d56c0430dae5c141b23c242c56c,0x9097b4b29091919166c30d066c4f56c1,0xf74ce0d410909266c098091919419db0,0x1be5c090940e09de5c099b09399b1e09,0xb5fb6e5566ce0d141e098366c191941,0x5195bbf72e5d56c505484c7556e2c90d,0x9915755966c755866c90d8666c39571e,0xc1a9a079acd2428c66c69b66c394a66c,0xce55c3af795b22cf2584cfa79473c7e2,0xa798376c1a7988886b666cdb6e65c366,0x91a9a2b07979fa0e791a2798888576cf,0x6cfa246cfaabf79466c1afe5c1af55c7,0x76c79d76cfac76c794cf1a766c7939a7,0x911ab1156c120de91120da8d09137e1e,0x4b866c20d6b1e91e1f56c1556c1684ce,0x1144543e5391e439413e4115cfe911bb,0x66c5539444141144066c4656c4784c2a,0x9b7186c1e39186c4e3944086c2a11bbf,0xb2b1b456c89573c8e2c84b9b779b79b7,0x73939075c89566cd9065c89d9fa3c894,0x4594294286c89086c895cfd9bb5b966c,0x41155441e51cf443944340948386c442,0x4411bb176c5539442b4411444984c2b4,0xe294b2974e03edb291edb2959286c2b,0x293b0059fb577195192929fb0e29586c,0x9331edb291edb290e8b77786c5686c19,0x59fb572929fb0e2919292e31e0292922,0xb291edb291edb298b77886c529293300,0x94471929294b2944002929229440059d,0x3edb298b772929441190059db2929fb2,0x29294b29719519292923b4e0291edb29,0x77b86c5a86c190059db2929986c0b577,0xa0009a2e09a0009a0009a8e02000fb29,0xc79c86cab5901b4acf5c4a79a99a0009,0xc0eab10e19686caedb0983196cf4ad86,0x20d7a1919af1c0e19b5f0e19bcd19a86,0x96c3af86c20dc86c7a591920d3a2bf3a,0xd555b5d5b86c555886c555786cce5450,0xfb5df5cc94a4cc9ae2c2b55bf1c555c6,0xb777fb8e7ab7777cfc9f86cb0dd86c6a,0x989babe2cf9fb777fb777fb2e7fb777f,0x2974e06e597cf89096cf96cf7b8b789f,0x59fb57719519292970e29296c0e2919,0x293b03b006e8b77496c5396c19293b0,0x59fb572929190e2919291919519191e,0x293b03b1e07e8b77596c5292919190,0xc190059db292970b557192929190b519,0x9719519293b03b4e07e8b77290b55696,0x896c190059db2929796c0b5772929192,0x591e39309393942325edb292977996c5,0xc0001903b0590393984f4dfd09cfd259,0x15c6a4c0000b3c000de2cce07000d96,0x88888e96c20666c346c006c0c5c175c,0x75c115c09a09a09a06a6c05a6c04a6c0,0x988888bbcfd0590766c446c106c1c5c2,0xcee2cceeb70e19da6c0e19019294b591,0x546c206c0e19375c0e193bf6af90d673,0x191b6c191988ea6c90d7be96c091990d,0x3c896c19696c19396c19193b6c192b6c,0xb2bdfd4b5919866cdbf4bfed3c1b3c77,0x6c5559b6c51958b6c5050b5fb5888ab7,0x55215c55bffd3c5544f50f2c90d7e5ab,0x585b4b6c90d7b0a6c4555ebf5306c90d,0xf996c5596c5496c5fb6c5eb6c5db6c55,0x7b3b84f5fb5406c2c5caa4c7af1f2c78,0x7e7572c6c777eb777072978b789b5b2b,0x77475c315cba4c7772b3c973c2f2c88f,0xc773b3b5b2b7b2a6cab7966c777506c7,0xc3f2c882c7fb7fb7fb75c6c74c6c73c6,0xb5b2b7b3a6cab78b7575c415c3b3ca73,0x27e29729fb2940e2930e29db29293b3,0x86c6c022929db291e7675c515c702002,0x5b25b1e204969bc6c69ac6c269007788,0x7b4b290b498cc6c0695b25b25b222022,0x190190099b02ec6c099b0940e0930909,0x96f2c21900909111e095b2118090922,0x6c22e38e21e06b22923322fc6c491109,0xc0690881d6c622332200cb6228b2220d,0x5b1e25b20496986d6c69695d6c2694d6,0xc3b0db68d6c069775c5b25b2225b2022,0xb69dd6c38bd6c096945b3c69595989d6,0x69c82c2c22c0c2f0d1f00e8d2ed6c491,0x6cb9706c498875cb9691e3c25b3c5b22,0x6c491e6cb98fd6c6b3c2d96c0e9f69a6,0x22441128092448e2006b22924400222e,0x2695e6c069083e6c224411220022398b,0x25b2002e25b25b208e6c697e6c696e6c,0x22923e02224989e6c0696806c5b2225b,0x6c2b66c628092906c49c75c628b6e26b,0x936938b2fe6c49ee6c68ce6c220022be,0xc6c2f6c491f6c60f6c69a9226b9a0280,0xaa9ccdce6ce91fd6c33ab0909cc6c196,0x2e3c1a183c7f2c8a4f2cd82c7b5ae1f7,0xa3883f6ce96cc06c3c5cd75c615c0b4c,0xc1b5a7c6c7a8888887f6c5a6f6c4b095,0x7a89d7a83d5ade6c5ae99e6c15a6b8d6,0xbea4c3e3c5a1b4b3c283c5ad22c7ad2f,0xcb4694888ff6cf96c3b2ef6ce66cfbf1,0xe6cb966158c6c6db68307c6962266022,0x68b3c66383c669f2c6e2f68b662b4461,0xae73c6464bff6c0a6cf66c6e75c62b4c,0x1dc6c569c6cbb6907c68707c6607c666,0x6a9ed6ad3d6af8d6ee6c62aae6c1d6c6,0x6c4c5c2bfa4c4e3c63b5f2ce82c6e22c,0x8b239c07c8b4988bbb3f6c1a6c6a26d0,0x92d6c49fb8db649d07cfa8b4922497b0,0x98ff22c496b4afe6c494939bb493e6c4,0xc3cf49e06c494b4c4949fa0e49483c49,0xa49e07c49495bbb495e4c497b107c2a6,0x3d6c0afc6c491bcb84949017c49f07cf,0xc1cba3bdba99d49c5d0a4e6c0a2e6c49,0x249085c74fab3c49c9f0a19f49a8f0a7,0x217c000117c0004b1bcb4f6c3a6cfb,0xc49185c815c4e0202417c020022317c0,0x22917c49888517c0029200276c49016,0x17cfa1e2b17c222a17c29a009a2e03e2,0x17c6d17ca922006b28b6116ca98b622c,0x227c49fa69127c1a915c695ba90088e,0x491aa9a90a90a9025b2427c69327c222,0x7c1a527ca94a6c00920f6c691a49216c,0x5c8a61e02202001e2327c1e2727c4962,0xc8a0022376c622fa222827c28a5c5c28,0xc915c69f27c9a8d27c0088a27c622927,0xc222427c5b2417c0437c49fa69888037,0x498385c6032c08c1c045f02637c69537,0x7c68737c5a6c054f2307c69476c6316c,0x7c28b60022021e022537c3e2a37c4993,0xd37c1a001e2c37cfa228b6416c1a22b3,0x47cfafa69147c9afa8008f37c22e37c6,0x55f0fa222637c5b25b20347cfafa692,0xa69fafa49516cfa49985ca15c800bc1c,0x23e0fa4e202fa49888447c6a6c08b2f,0xe2947c2576c622847c2616c49a85c622,0x280926b229222d47c49c47c68a47c001,0x2225d6c222ac6c2224e02e28b22254f2,0xc6e47cef6c00a76c6916c49b85c66e6c,0x9157c1a5ba90a92a98f2c8a057c49f47,0x27c8a527ca9a9517c357ca9ab8a257ca,0xa9cf1ca9c5f02fa9aada94b447c1acb9,0xf6c1a0cfa16c8a6c5ca9c85c1ac15ca9,0xc5b617c8888888888457c1a7a6ca909e,0xc4cfa46c232c53fcc1c771c4b6b3b837,0xb3c6888067c8a6cc86cdfde47ccfdf57,0x17c667c6fa79567c6467c799a6079269,0xdc1c79d5f6791a66be37c6937c661a67,0xc76c79b46c6b16c1ad85c797bf67963f,0xb4b817c8888888885b067c1a9a6c7946,0x7cc16c7c5c18fff1c12fd6d3b747c2b6,0xc498fbbb457caa6cd86c84ff47ccfd17,0xa49577cfafa49477cfa9a7b04a2495b4,0xd4ad47c49fa49f37c49b27c49f17c49f,0x6cfafa49f85c8bf432c4afa4927f4aae,0x9b3bbb557cba6c4abb49d76cfafa49d1,0x3b5b5b917cfa977cfa877cfa777cfa2b,0x57ccfdfa095c9bf37fe5f4bd71f4bcb,0x29db293b00e299b3bbb657cca6c6cf39,0x2977309339b1e034b7e291929fb2940e,0x242223226b229277a77c139b002929db,0x200221630933095e21e030922b77c28b,0x91edb09097b4b2909191988c77c13092,0xab113e099b0e09109809098b491111e0,0xe31323593293f77c49111e090f6c6919,0xb4c611130919002c19ab130919613391,0x7c11309157c6da6c8331113093309096,0x9440e09194b7b4b2909440e091919808,0x9099b0944f16c6e097b4c5e3c090980,0x919198287c0909440909257c1f6c19db,0x98098b4ce91109097b4b29091edb090,0x57c2f6c19db0909109111099b2e0911e,0x77c151a77cae1419b09487ce91109093,0x29f111b0de7f5bd111b0d93d112a111c,0x57c3f6cea6cb0d091026c111ab4c6e3c,0x9e9e9887c19787c9b093933e98587c4,0x3939e90b087c49d77cfb71987c33e909,0x25cbb4ce939fb8ff9e96bd3a487ce9f9,0x7c557cfa6cd9e9126c6b10d0ee9195c2,0xe9c87cf9e9b87ce9a87c39e9cbf10d58,0x7cd9f77cf9e77c10daaf97f9e9d87ce9,0x8ff9f9f5fbedf90edf9f9dcd387cf918,0x6cf909e9295cd9325cf9d9d9f8fd10dc,0x909833383338333687cd9657c4f6c0b,0x93313adb4c0b17a3edb093db093093db,0x9db0909f87c3ae87c1957c7a1919290,0xe09097c0919202c19ab11919ecddb3e,0x9194b7b0911eb4c7e3c110909e90e091,0x97c333133383338197c11a57c6f6c090,0x7b7a7b7a1bab093597c093497c0e0933,0x17f6c5a1b6ccb809331c46cfb4c7b15a,0xdb0909db0919db1e09497c1e0988697c,0x909110909e90e091090c4c8e3c1111e,0x1333133383338997c11090988f6c19db,0xc11119302c19ab119c4f09310e093093,0x7c11b57caf6c2b6c8309331111c4c9e3,0xdb091edb0e0910e09597c0909db098b9,0x9112c4cae3c0909d97c091119db0909,0x3338e97c090911c57cbf6c19db1e09e9,0xb3a8b3ae90e09309309313330a7c3338,0xb6c2b9b09331e93c4ce9e91783c19e98,0xdb093e19e96e09e9e91a7c1d57ccf6c3,0x1e0910911109092a7c094c4ce9110909,0x97b4b290e093a7ce911e57cdf6c19db,0xe091e830e0919db09099b0e0930e098,0x57cef6c19ab1130e0930e097c4ce9113,0xa7c1115a7c111ab111091314a7ce911f,0xe3c11883c120df7f1106f120d60f7e16,0xa7c067cff6c4b6c20d4111e46c18c4cb,0xa7c1697c1e87cba7c1aa7c19a7c11187,0xc84f1dfd19c4cafd532c502ca9d70f11,0xa7ce909e93e98ca7c167c007c5b6cf86,0xb4b197c0b1e90b7c0ee9fa7ce919e9e,0x3c632c0ee92fd3ae0f3a3a7c0ee91b0b,0xc6b6c3a39e95cf0ee9ac4c0ee9bb3c98,0xb7ce93b7ce92b7ce93b3b7a7c267c107,0x83c3fd16f16d80f1b0b0b4b1bf87ce94,0x367c207c7b6c096c394a7cdfde9cb3ca,0xe29729fb29db292930e3b00e293b8a7c,0x292774411002929db294477440044008,0x45e20044002285b7c228b242232226b2,0x955cb411e45487b7c441122002244114,0xb418b2aab7c4b91e16444b914559b7cb,0x51fb58db7c29cb7c5fcd6bb7c1b9654c,0xc09fb7c169ee3c644e83cb93b1154945,0x6c1395c412d4c69bb492e83cb93690c7,0x49f9f45a7c154f69307c698b6c54b922,0x99b09309092c7c098097b4b29091c7c,0xdc4cfe3c440e091919440e0919193c7c,0x440909467c407c19db090944326c3e09,0x84c7c]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_4 : List (List Nat) := decSt W_tab 474 [0x6cffaa098f27,0x53218c4db930ebe,0x2ce5d4f50c867,0xc9ce41a58cb953,0x5723836f0213,0x6ce67f209a4b,0x6ce680708586,0x6ce67f209a29,0x6ce71dd8916e,0x6ce67f2099ea,0x7005af46ee9e,0x6ce67f209ac8,0x2ce5d42a22f0e,0x6cfdfa68887e,0x6ce67f2099b3,0x1794a8a393,0x6cfdfa6888b8,0x6cfdfa6888c4,0x6cfdfa6888bf,0x6cfdfa68888d,0x5723836f0074,0x5723836f0080,0x5723836f007b,0x5723836f0049]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_4 : LevelNA s15_T 8 s15_d_8_4 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 1029 [0xec4c61413323335702c1455932933356,0x6c7c141e3567c69b6c514133393095e3,0xe4b911141b9664b95554544414cb4548,0x99c7c5802c2b455156b98c7c1652acb1,0x495c412d4cb9268fc4c64b9203c1fb52,0x7c6ab6c5ab39cb442ab93b9091426c11,0x39b93944ab39b9ac7c2a056c46a7c166,0x497b7cfb7442acc7c8b2a9912a65bc7c,0xc892af2fc9ac7c2a8c7c39392a0b4c7c,0x90e2a526c2a595c425c3d4c2adb3cf83,0xc7c392a286c897a7c767cbb6c086cbb8,0xc894b9b7892a2a8fc7c4bd92aec7c2ad,0x6f89895b8919d7c7cd95c7c894b1b8b7,0x5c89525cd9eb3c892b64f49fd903f892,0x1d7c4448a7cd9867c507ccb6c8942a69,0x5d4cc9112e529d53e45442d7c4441444,0x7c54545443d7cc911b67c2b552944411,0x3c1552a5556d7c11e55d7c1e511e544d,0x7d7c9a7c1c67c61e5594626c16d4c640,0x113e51e4bd7c1e489d7c1e4144454448,0xd7c44548cd7c11607c6552444117d4c6,0x15a02c5155888fd7c539d6cb4ed7c14b,0x7c603cb94e7c13e7c18d4c1f3c6503c1,0xcb9707c6db6c5e9f4726c1fd4c8b2a5e,0x49e7c4448e7c444544486e7caa7c11e6,0x5509444826c119d4c2f3c1114e54413e,0x14144ed7c144d7c548ae7c11d67c807c,0x2e1ad4c6603c2e15b02c55115156ce7c,0xc44454448de7c1e1e67c6eb6c534a26c,0x7c5539444112a2a113e52b5e41444fe7,0xa51562b44ce7c14cb4542a2a11f67c90,0xcb92f7c68bd4c6703c15580f7c5c02c2,0x1077c6fb6c51cf4a26cb911926c11fd4,0x4094e9f424594294cc7cb93f7c2aba7c,0x40e4c644ab7c4115544541e51cf43943,0xe2b42a4f7c2a11177c655442b411441,0x8b3b7d7cc92a2a10e2a6f7c2a52a5f7c,0x2c732c0e2a7bdc971dc93f7c0e2a1b2b,0xc0c6cc9392ab26c0e2a1e4c0e2a04f49,0xa9f7c2a8f7c2a7f7cca7c587c277ca07,0xede6d42de5d1b2b8b3b3b3d7c2aaf7c2,0x7cb07c1c6c7cf394f7c84f2a59f592cc,0x9db293940e2930e3b00e29da7c687c37,0xb292e39d95c625c039391e0290efb4e2,0xb229239395f7cbc7cea7c787c002929d,0x20e8b1e239391e02228b239422232226,0x39396f7c6fa7c887c2200221e39e95c6,0x192b9b093940e09bf7c098097b4b2909,0x90e6b10909396b110909393919db0909,0x7396b110909477cd07c19db09090e9b0,0x9186c393ef7c09b9df7c62b959cf7c29,0x4c39396b9b03c60e394d1c7dcf76dd73,0x577c62c6c71cfb9186c3e398f95cb94e,0x8c777ff7c7773939cc7cb90b7c987c,0x2c3cbac03cba4e739208c6e39108c777,0x7c2b7ca87c777cba7739ab773a5c725c,0x49193c0a308c49692c0aaa49778f7cdc,0x25c49db490a6d1c7ecf849776e39408c,0x7cb87ce07c493c6c73939fe6c494a5c8,0x25cf98508c692cf9aaf9779f7cec7c3b,0xd03cf9f97f97f9739808c5e39708cd99,0x7c4c6c73939487cf95a5cd9f9d9293c,0x93ca08caa908c77af7cd9c87cf9877cf,0x39808c2e39208c398e08c925c88b08c1,0xc3c3c393cf03c892c7d1c732f7b9d71e,0x77c017c5c6c73939ac7c018c86a5ca25,0x8fc7c4b7cd87c9]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := ((s15_d_8_0 ++ s15_d_8_1) ++ (s15_d_8_2 ++ (s15_d_8_3 ++ s15_d_8_4)))
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append (LevelNA_append s15_l_8_0 s15_l_8_1) (LevelNA_append s15_l_8_2 (LevelNA_append s15_l_8_3 s15_l_8_4)))
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 447 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 474 [0x6cfdfa688884,0x6cfdfae764df,0x6cfdfa6888a3,0x6cfee5425bcf,0x6cfdfa6888a9,0x6da2924e10b7,0x6cfdfa688899,0x30fa642658f47,0x6cfdfa68c1dd,0x6cfe534335b7,0x6cfdfa68a263,0x6df4d7e98827,0x6cfdfa68bc4f,0xd9d8b25c2907,0x6cfdfaa2d40f,0x6d5c0d7faa57,0x6cfdfb7761c7,0x11b21a570efe7,0x6cfe92bd4647,0x1defc7eaf4487,0x6cfdfa688881,0x3add6c3cd1,0x6cfdfa68887c,0x3add6c3918,0x6cfdfa68887f,0x3add6fa6bf,0x6cfdfa68887e,0x3ad0bda36e,0x6cfdfa68887d,0x2f0ff0925d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 447) (nx := s15_x_8) (decHints s15_P 1306 [0xd2904d595982d7fb298872d298881d29,0x8b1d2867d224d2a1ddb2957ddb295914,0x97d7888854d2a2d5944d2987d7abd788,0x7d0e59ffd59b7d050a7d03e5904d5959,0x959f2d059fb58e2d1954b59590b0e59c,0x8813d1d1d29a4d081d298894d584d4b5,0xe4d2959d4d29cbd0e5914d29bbd7fb29,0x9f4d291723d09dbd10900f010e7d0959,0x1e59cbd1e5943d7f1d105d09e1d033d5,0x5910f5938319802d525d595915d5934b,0x12d5595945d38f7d59fb535d59590b0e,0xdb290cd5fb2940f5d1d29fbd072d2988,0x28d75822d05053d0db2908d0e59d4d29,0x957d592cd732d58875d063d5965d0b57,0xd59594cd5948d59483cd4b595908d2e5,0xd0b59594894f4b59597cd596cd41985c,0xd0e39898d595988d478d19868d1e598c,0xedb2959e4d29db29b4f0e399cd0e3995,0xcd0d8d594e3988b8d3939a8d0acd00b0,0x93d3958f8d2b0b4e59a1d5939398888b,0xffb50b5959c4f59ecd3954b5959dcd59,0x81d2595919d39fcd509d19870f1e5960,0x8d4f8b28829d1d5d2190190db9b02590,0x22dd01805f09f4f10969d210dd288888,0x88b0f3e7dfb24d88a0f179d094dd23dd,0x6d3e0f38888fb88a3d9bacd9b53d5938,0x88885f0c3e9d38888887dd339842d381,0x8f9dd5d2c5d038d025d0067d259072d2,0xad088888880ad28811feb0dd288cf8b2,0x8d59496d54551577d8888882ad251f21,0xa6d142d49ad18ad4187ad8811f89d15a,0x9880ed471f4d6d18861f5b6d439fdd48,0xd21ed0e39321c2e395cd002d002590e3,0x3939f6d01e39862d39bad397ad0ad2d3,0xb8d39dbcbab00fcb8b1d39398888dad2,0x8acf39bad39edd21f99d69d59882ed9b,0x88888c1fb6d88880bd397dd888891f39,0x1918ddb095919d1d0919c1d88f1f3988,0x9b099b62d131fa9d09802fd5d0919a5d,0xcf09ecf0988cedab18bed0985bd18aed,0xd59388851c56cd453dbd1534d8832f1f,0xd19bcad42d38882df8ad456d3f4f15c8,0xd3889df542f38df398875f485df3185b,0x2e39eb7db09590e39eb788adf385f4ee,0x1e3995f6b1098ddf3e6b166de0f09cdf,0x23dcbabd3939c5f1b5f09393988fdf2b,0x39fb76d305f593888771cecd39eb28d3,0x826f393995f395df3bed7dd3806f891f,0x4d7881c3fed3988481c3888081c42f38,0x81c0e39b9d1dd0e3958d7590e3935d77,0xfb7bdb81c39a81c0e390bd3939fb41f9,0x39398291c39398888d81c739c81c1e39,0x1bd394cdd26d1594491c55394551587d,0x3942f4991c126f3975f41b6d4888591c,0x59a6f496f3986f4d91c18856f539c81c,0x594a1c0e593a1c0e592a1c0e591a1c0e,0xc9d05959d8d0e5963d0e5933d0e59a2d,0xb6f56a1c195a1c057081c19519c1f050,0xdd9d2dda2f59ba1c5992f59c6f5982f7,0x88837d59bbabdbab9dfced8edbb61f1a,0x98cb1c2889b1c287b1c6b26b1c088888,0xe3d4dd270f068d0f7d0f2d054d207f23,0x6f0bbabdbab52ffb82bddad28fb2ad28,0xdcfbbcbfbdb9be1d8888888888888fbd,0x8888827f8b5a1c37ddc1cbbabdbabded,0x38d1c097d1c36d1c095d1c37b094d1c3,0x919b5d19db45d305d0919b2d9d1c0939,0xb5f09eed3fcf09d1f07d13ade9d379d0,0xd888888888847f1dbdbb2fab1ab481c3,0xe1cab191ce1fbbfb4adabdbeb1cd9bc2,0xa7f4fb5ae1c488867fdbdb9b6a1c37d5,0xb88d432d5515d2d8b7f3946fd15fd488,0xb46f185f432f19edbb71f485ad36d15d,0x4d888888888ab67f1dbdb2b1c586f48b,0x1cebc5f3bdead9dda0f9b83d9bf1d8b6,0x5939ff1c39853fbb7bdbdbabb6f37dcf,0x5d7d7d73939202c0e39e7f0e39002c0b,0xfbf1f0e39fb86d46dc3d19d0e3998d75,0x8bbb7bdbdb4b1c796f0e39fed0e39bdf,0xb43d9b97d39602c39502c39f7f394b9b,0xbb82f37d3962f1dffb6adaddf5dfbdba,0x9b8bbb7bdbdb]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 30 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 474 [0x3add6c3cc7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 30) (nx := s15_x_9) (decHints s15_P 30 [0x8888888888888888888888888888881d]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 18432394371875602429
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,4,20),(5,3,35)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (3689348814741910323,11,[3,4,0,2,5]) := mkSliceA (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(3689348814741910323,11,[3,4,0,2,5])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,3,5,9,12,23,24,29,34,51,54,60],[1,21,28,35,38,52])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,8,32,512,4096,8388608,16777216,536870912,17179869184,2251799813685248,18014398509481984,1152921504606846976]
def s16_QM : List Nat := [2,2097152,268435456,34359738368,274877906944,4503599627370496]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 63 12 6 64 (ofL [18300341342965825,65]) (ofL [1152921504606846975,4095]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 474 [0x28357de88d6367]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1bfe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 18432394371875602429
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.L_lib_25192

theorem PEqualNP.Outside.L_lib_25192 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432394371875602429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25192.lower 11 h
  omega
