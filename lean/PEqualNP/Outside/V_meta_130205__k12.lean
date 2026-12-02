import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130205__k12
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xf0f0f0f000000000,0xcc00cc00cc00cc00,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xff000000ff000000,0xf0f00000f0f00000,0x3333333333333333,0xf000f000f000f000,0xffff0000ffff,0xf0f0f0fffffffff,0xffffffff00000000],[0xc8c8c8c888888888,0xc0c0c0c0c0c0c0c0,0xeeaaeeaaeeaaeeaa,0x5555555555555555,0xf0000000f0000000,0x33ff33ff33ff33ff,0xfff0fff0fff0fff,0xfafafafaaaaaaaaa,0xffffff00ffffff,0x3737373777777777,0xeaeaeaeaeaeaeaea,0xf0f0000000000000,0xcccc0000cccc0000,0xf000f00000000000,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0],[0xfcf0fcf0fcf0fcf0,0xc000c000c000c000,0xfffffff0fffffff,0xc0c00000c0c00000,0xf000000000000000,0xcc000000cc000000,0x3f3f3f3f3f3f3f3f,0xfaaafaaafaaafaaa,0xeaeaaaaaeaeaaaaa,0xfff0fffffffffff,0xfff00000fff0000,0xf0fffffffffffff,0x1155115511551155,0xa0a0a0aaaaaaaaa,0xeaaaeaaaeaaaeaaa,0x1515151515151515],[0x8888888888888888,0xaaa0aaa0aaa0aaa,0x30f030f030f030f0,0xeeeeeeeeeeeeeeee,0xfaaaaaaafaaaaaaa,0xf8f8f8f8f8f8f8f8,0xaa00aa00aa00aa00,0xeeaaaaaaeeaaaaaa,0xcfcfcfcfcfcfcfcf,0xcf0fcf0fcf0fcf0f,0xc0000000c0000000,0xfff0fff0ff00ff00,0x5f5f5f5f5f5f5f5f,0xff33ff33ff33ff33,0x3fff3fff3fff3fff,0xfcf00000fcf00000],[0x3030303070707070,0xc800c80088008800,0xffff0f0fffff0f0f,0xf00ff00ff00ff00,0xf8c8f8c8f888f888,0xc8c8000088880000,0xfcfcfcfcfcfcfcfc,0x33ff000033ff0000,0xfefafefafefafefa,0x3700370077007700,0xfffffffffffffff,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc00,0xfcf0cc00fcf0cc00,0x3333ffff3333ffff,0xfff0000ffff0000],[0x3737000077770000,0xc0c0c0c080808080,0xffff00ffffff00ff,0xfafaaaaaaaaaaaaa,0xa0a0a0a0a0a0a0a,0x3f3fffff3f3fffff,0x33ffffff33ffffff,0xfff00000ff000000,0xfff0f0f0ff000000,0xfaaafaaaaaaaaaaa,0x5500550055005500,0xa000a000a000a000,0x8800880088008800,0xecececececececec,0x1515555515155555,0xeaaaaaaaeaaaaaaa],[0x3f003f003f003f00,0xaaaaaaa0aaaaaaa,0xf0ff00ff00ff00ff,0xff0f0000ffff0000,0xfff0ff00ff00ff00,0x55ff55ff55ff55ff,0x8080808080808080,0xcf00cf00cf00cf00,0xf3f3f3f3f3f3f3f3,0x3f3f00003f3f0000,0xfcfcccccfcfccccc,0xf737f73777777777,0xc000c00080008000,0xf000ff00f000ff00,0xafa0afa0aaa0aaa,0xafa0afaaaaaaaaa],[0xf0fffffff0ffffff,0xff0fff0fffffffff,0xf0fff0ff00ff00ff,0xf0fff0fff0fff0ff,0x3030303030303030,0x5050505050505050,0x2a2a2a2a2a2a2a2a,0x7777777777777777,0x3ff03ff03ff03ff,0xeaeafafaeaeafafa,0xc0c0f0f0c0c0f0f0,0xccc0ccc0ccc0ccc0,0xeeeaeeeaeeeaeeea,0xea00ea00ea00ea00,0xeaea0000eaea0000,0x1555155515551555],[0xfefa0000fefa0000,0x1155555511555555,0xcfcfffffcfcfffff,0xf3330000f3330000,0xf3f30000f3f30000,0xfcfc0000fcfc0000,0xe0a0e0a0e0a0e0a0,0xeeaa0000eeaa0000,0xf333f333f333f333,0xfc00cc00fc00cc00,0xf3f33333f3f33333,0xff0f0f0fff0f0f0f,0x3300ff003300ff00,0xf737000077770000,0xf800f800f800f800,0xc000c00000000000],[0xc0c0000000000000,0xff00ff00f000f00,0xc800000088000000,0xfaaaaaaaaaaaaaaa,0xff0f0f0fffffffff,0x1111111111111111,0x2222222222222222,0xffccffccffccffcc,0xfafafafafafafafa,0xec00ec00ec00ec00,0xd5d5d5d5d5d5d5d5,0x5757575757575757,0xa8a0a8a0a8a0a8a0,0xe0e0e0e0e0e0e0e0,0xeeeaaaaaeeeaaaaa,0xc800c800c800c800],[0xccc00000ccc00000,0x30fffff030fffff,0xc0ccc0ccc0ccc0cc,0xf3ff0000f3ff0000,0x3ff33ff03ff33ff,0xcf00ff00cf00ff00,0xc0cffff0c0cffff,0x30ff30ff30ff30ff,0xf3fff3fff3fff3ff,0xf300f300f300f300,0x3030f0f03030f0f0,0xcf0f00008f0f0000,0x3030ffff7070ffff,0xf8c80000f8880000,0x737073707770777,0xf8c8f000f888f000],[0x7ff07ff07ff07ff,0xf8000000f8000000,0x30f030f070f070f0,0xcf0fcf0f8f0f8f0f,0x3030f0f07070f0f0,0x8c808c888888888,0xf8c8c8c8f8888888,0xff0f0f00f000000,0x3f3f3f3f7f7f7f7f,0xf8f0f8f0f8f0f8f0,0x37ff37ff77ff77ff,0x3737ffff7777ffff,0xf0fffff0fffffff,0xf000ff000000ff00,0xf0000000f0f00000,0xf0ffff0000ffff],[0xf000000ffffffff,0xaaa0aaaaaaaaaaa,0xf0f00000f0000000,0xfffff00ffffff,0xa0aaaaaaaaaaaaa,0xf0ffffff00ffffff,0xf0ff000000ff0000,0xf0ffffff00000000,0xf0ffff00f0ffff,0xf000f00ffffffff,0xfff0f0f000000000,0xff0f0000ff0f0000,0xf0fff0ff00000000,0xfff00000fff00000,0xfff0fff000000000,0xfff0f0f0fff0f0f0],[0xff0fff0fff0fff0f,0xfff0fff0fff0fff0]]

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,4,1,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 211 [0xb155,0x15f2a,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x83810]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 3399988123389603631
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,4,8,32]
def s1_QM : List Nat := [16,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3386195639074172670
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s3_QM : List Nat := [1,256,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 3 31 11 5 32 1162219258676257 36028797018963967 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,3,4,5,6,8,9,12,13,7,10,11,15,16],[17,19,20,21,14,18]]
def s3_d_4 : List (List Nat) := decSt W_tab 211 [0x1af8be1,0x1af8bd6,0x127adc8,0x1af8bdb,0x1af625c,0x1d15950,0x1420246,0x1af7735,0x1af709d,0x12783d2,0x1278643,0x11f5f62,0x1af717b,0x1aec38e,0x11f6c84,0x1af6b6e,0x1b0c6b1,0x1216fa7,0x921550]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 19 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 211 [0x163b03c74,0x1af8bd0,0x1638da50c,0x1638d9bfb,0x16395bdf5,0x12783c2,0x1af61da,0x1638d998a,0x1af644b,0x1aeb65e,0x11f5f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 19) (nx := s3_x_4) (decHints s3_P 44 [0xab6088cb09b8188ab11846b388888883,0x81beb05b20b1bdb07182bcb029]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 11 = s3_d_5.length := by decide +kernel
def s3_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelNA s3_T 6 s3_d_6 := levelStepA_fast (nl := 11) (nx := s3_x_5) (decHints s3_P 22 [0x9b2ab1886b8183b26158810830]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 7 := lowSearchA s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64]
def s4_QM : List Nat := [1,4,16,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,4,2,7,3]]
def s4_d_2 : List (List Nat) := decSt W_tab 211 [0xeea,0x373]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelNA s4_T 2 s4_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := decSt W_tab 211 [0xbcc3,0xeda,0x15cb9,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 3 [0x80]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 4 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 6 [0x548120]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,5,2]]
def s5_d_3 : List (List Nat) := decSt W_tab 211 [0x186af,0x15cb9,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 3 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 4389950722111454444
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SlicePropA s6_R s6_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SlicePropA s6_R s6_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(6148914691236517205,5,[1,2,3]),(17361641481138401520,5,[0,1,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[]),(0,[(2,0,0)]),(1,[(2,0,0)]),(2,[(2,1,0)]),(0,[(2,2,0)]),(1,[(2,2,0)]),(2,[(2,2,0)]),(2,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s6_QM : List Nat := [1,2,16,256,512,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 10 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,9,0,3,10,6,4,5,7,8,1,11,12,13,14,15]]
def s6_d_4 : List (List Nat) := decSt W_tab 211 [0x1216fa7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 211 [0x1638d9bfb,0x4627803be2,0x1638d998a,0x1af644b,0x1638d9987,0x11f5f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 23 [0x194508588504780736880282]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 6 = s6_d_5.length := by decide +kernel
def s6_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelNA s6_T 6 s6_d_6 := levelStepA_fast (nl := 6) (nx := s6_x_5) (decHints s6_P 21 [0x83b1188b00111881122e0200]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 7 := lowSearchA s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 8029759185026510703
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[0]],[0,1,2,3,5,6],[4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,4,8,32,64]
def s7_QM : List Nat := [16,128]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 3 6 2 4 1365 4095 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,4,5,8,2,15,7,10,11,12,16,19,9,24,18],[25,23,3,13,14,6]]
def s7_d_2 : List (List Nat) := decSt W_tab 211 [0x1ad5,0x2f1b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelNA s7_T 2 s7_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 2 = s7_d_2.length := by decide +kernel
def s7_d_3 : List (List Nat) := decSt W_tab 211 [0x186df,0x16ac8,0x303c92,0x15f45,0x1763e,0xc851,0x15cf1,0x15f93,0x15ca9,0x16c5a,0x2c190,0x18ad1,0x26bc35]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [0x8080]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 13 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 211 [0x11f5f7c,0x1420241,0x11f5f6b,0x15cc5,0x55ac623c,0x11f5f57,0x15f2a,0x11f5f53,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 13) (nx := s7_x_3) (decHints s7_P 23 [0x9db4295bbb319cb884272b682cb8800]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 9 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 9) (nx := s7_x_4) (decHints s7_P 14 [0x888388885b88880]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 7705213584706267886
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (14757395258967641292,6,[0,2,3]) := mkSliceA (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(17361641481138401520,5,[0,1,3]),(14757395258967641292,6,[0,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(0,[(2,0,0)]),(2,[(0,1,2),(2,0,0)]),(1,[]),(2,[(0,1,2),(2,3,0)]),(1,[(2,2,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(0,0,1)]),(2,[]),(2,[(0,0,2)]),(2,[(0,1,2)]),(2,[(2,1,0)]),(2,[(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[1,2,3,5,6,7,9,11,13,14],[0,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384]
def s8_QM : List Nat := [1,16,256,1024,4096,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 19 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,4,10,14,16,2,17,18,19,7,8,22,20,15,21,6],[13,3,5,23,25,26,9,11,24,28,32,33,38,39,42,43],[44,1,12,27,29,30,31,34,35,36,37,40,41]]
def s8_d_4 : List (List Nat) := decSt W_tab 211 [0x7481d1f,0x7482a4f,0x1aec39d,0x9cf3e0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 4 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 211 [0x1638d99da,0x169b65717,0x1638d99bb,0x1638db0a6,0xecdba53a,0x1638d99e4,0x1638dc39b,0x16300763f,0x178d53094,0x16395be05,0x1638d9995,0x169b65753,0x178dca997,0x169b6570b,0x1b6dadd,0x169b6570e,0x1aeb66d,0x1638d99f4,0x1638d99d9,0x163005966,0xecdb9b56,0x1638da724,0x1638da709,0x1aec38e,0x11f6c84,0x921550]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 49 [0x9fb1a91b188156999899994950900800,0x199b9b027b55bb3b18829294950900ba,0xaa39017919]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 26 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 211 [0x1638d999e,0x1638d99b5,0x16395bdf5,0x1b6dacd,0x1638d9992,0x1af61da,0x1aeb65e,0x11f5f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 26) (nx := s8_x_5) (decHints s8_P 139 [0xb009b13b359b9189885b897b1103b889,0xb41a114143401496b0909b5980a0059d,0x10d32008fa4482a0404440008cb4401b,0x40d2930d2284a22a225fb29ab22020d1,0x66197b665e17a56a292232293b1a3e25,0x72b5a30777793b775e08a19662b4a316,0x8a797]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 8 = s8_d_6.length := by decide +kernel
def s8_d_7 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelNA s8_T 7 s8_d_7 := levelStepA_fast (nl := 8) (nx := s8_x_6) (decHints s8_P 19 [0xd90c91338b9185b3e30eb13b33]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 8 := lowSearchA s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 3242359731213249791
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceDA := [(12297829382473034410,6,[1,2,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[0,1,2,3,4,5,6,7,10,11,13],[8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,8,16,32,64,128,1024,2048,8192]
def s9_QM : List Nat := [256,512,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 1 31 11 5 32 1162219258676257 36028797018963967 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x7fe0]) s9_cfg (LevelNA_nil s9_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 7 := lowSearchA s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 2893606913523066920
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceDA := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,32]
def s10_QM : List Nat := [1,2,4,16,64,128]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,5,2]]
def s10_d_2 : List (List Nat) := decSt W_tab 211 [0x1a91]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelNA s10_T 2 s10_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_2 : 1 = s10_d_2.length := by decide +kernel
def s10_d_3 : List (List Nat) := decSt W_tab 211 [0x15f4f,0x15cb9,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelNA s10_T 3 s10_d_3 := levelStepA_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 1 [0]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 3 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 5 [0x43210]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 2948776850784790764
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SlicePropA s11_R s11_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SlicePropA s11_R s11_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(14757395258967641292,4,[0,2,3]),(12297829382473034410,5,[1,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(0,0,2)]),(1,[]),(0,[(0,0,1)]),(0,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(2,[(0,0,2)]),(2,[(2,1,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(0,[(2,1,0)]),(0,[(2,0,0)]),(0,[(2,2,0)])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,2048,8192]
def s11_QM : List Nat := [1,2,16,256,512,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[4,3,1,5,14,6,15,8,9,11,7,17,20,21,23,26],[10,49,16,18,22,24,27,28,38,50,51,54,12,58,13,63],[19,25,29,30,31,32,33,36,37,41,42,44,53,55,57,59],[61,62,64,0,2,35,43,45,46,47,48,52,56,34,39,40],[60,65,66,67,71,74,75,76,77,78,80,81,82,83,84,85],[86,87,90,91,92,93,96,68,69,70,72,73,79,88,89,94],[95]]
def s11_d_3 : List (List Nat) := decSt W_tab 211 [0x11fbe1d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 211 [0x1aecdc7,0x1aef1ce,0x1edfb40,0x9432fb,0x1aecde2,0x1aedbaa,0x1c3eab0,0xa53c97,0x2b1ddfa4,0x1ede462,0x34a6bad5,0x563b0df3,0x9445df,0x1aee09c,0x1aecdd0,0x1d37c9c,0x943327,0x941bf3,0x922925,0x3ee335d,0x1aee5a6,0x1b0ef18,0x9240ff,0x22b9e6ba,0x2532339,0x1afe0b5,0x1af623d,0xecdbaaff,0x1b6db15,0x1af6262,0x11f9aac,0x2b1e8b08,0x11f5fc4,0x11f6261,0x11f6c91,0x1237ffd,0x9428ee,0x12177e8,0xecdb9cfb,0x9220d9,0x3ee22dd,0x941c0b,0x22b88104,0x1bba541,0x12c4e37,0x9cf3e0,0x11f5f61,0x22b9d63a,0x1b0c6fe,0x24589b9,0x9254c7,0x3a3c0db5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 4 [0x44b0db0d]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 52 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 211 [0x1638d99e5,0x1638d99db,0x1638db0c3,0x1aecd9b,0xecdd9809,0x1638d99f6,0x1638fc85c,0x16300714d,0xecdbb33d,0x1638d99da,0x1638dc3a7,0x16309cf0c,0x18a300f95,0xecdd97f8,0x169b65717,0x1638d99bb,0x1638fba59,0x16300634a,0xecdba53a,0x1630063a9,0x19710e192,0x16300639e,0x1aee07f,0x163025609,0x941bd6,0x16300637f,0x1aeb693,0x16300634e,0x1b0d731,0x922918,0xecdd980f,0x1638d99e4,0x1638fcd4e,0x16300763f,0x1639f40c1,0x1638db23c,0xecdda366,0x1638da51c,0x1638d99a5,0x163992603,0x16309cef4,0xece510e4,0x1638d99ca,0x1af6212,0x18a3833ec,0x18d8cc52b,0x2b1e8af8,0x18a30baf9,0x20c550160b,0xf3919b63,0x1638d9c0b,0x1638d9994,0x16391ad00,0x1630255f1,0xecdd9835,0xecddb096,0xf3bdbe1f9,0x11f61d8,0xecdd97ee,0x11f5f61,0x12372cd,0xecdd97e0,0x941bbe,0x16395be05,0x16395c076,0x1638d9995,0x169b656ff,0x1638da6ba,0x1af717b,0x1638da6b6,0x1aec38e,0x11f6c84,0x1630052ce,0xecdb94be,0x19d3a4ce0,0x22b873d4,0x1638fa9d9,0x1b0c6b1,0x1216fa7,0xecdb9172,0x1aeb6ab,0x182594ce3,0x921550]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 52) (nx := s11_x_4) (decHints s11_P 200 [0x628159c0d49c0d839888b9b0d80b4624,0x94bd9ab45888ab45587b6a969698025b,0x9bbcb508d0d702b6bcb351d38da29cb3,0x80b7900a89fa0db550a09d0d0aa00d0,0x20d30d32820d2266010d0b7098861d1b,0xd12911d29ba1230d1f0d001d32f0d1c9,0x31d1b0b991ea12881b21d1da16b18821,0xb60d801a7860d20095b994a81b1a11b,0x93b41d1191900d2194b3a6a85a10894a,0xd7050d733b5a120a2a4b60d3280d90d1,0x2b70d13a0d6a80b90]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 83 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := decSt W_tab 211 [0x1638d99af,0x1638d999e,0x1aeb676,0x1638d99b5,0x1638da50c,0x18a30bae9,0x1638d9bfb,0x11f61c8,0x16395bdf5,0x1af61da,0x1638d998a,0x1af644b,0x1638d9986,0x1aeb65e,0x11f5f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 83) (nx := s11_x_5) (decHints s11_P 268 [0xd900bb1692488eb0fbc0d88ab0081634,0x61d5800d0fa00bb0588888ba0aa58888,0x1d0830d00abd90036926e0d5810d008,0x60d241d79888881a321999a021d0418,0x139915b00d0690d23280d1870d25a232,0x21a803d299be929b29f2d1888a0d17a1,0x802d113b5a2991f906988d1d288c1d4b,0xd4a88832d004a02d4a5b1b8b2a4e8188,0x83b32d26ba1d22ab10d2fb1122320272,0xb021912d0901d09abba63d8b253d26b2,0x2d33be1d33a3ca132803c2d1986b42d3,0x36a7bb1d711d76b6b383d3773d31b5b5,0x5b50d899bda89c94e1e2d6a3b0b62d70,0x1b83b0b72d4b81]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 15 = s11_d_6.length := by decide +kernel
def s11_d_7 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelNA s11_T 7 s11_d_7 := levelStepA_fast (nl := 15) (nx := s11_x_6) (decHints s11_P 22 [0xf9188886981c91888cb0bb08604]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 8 := lowSearchA s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 2920844719947312332
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceDA := [(17361641481138401520,8,[0,1,3,4])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[2,13,15,19,23,27,29],[0,5,9,12,18,28,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8192,32768,524288,8388608,134217728,536870912]
def s12_QM : List Nat := [1,32,512,4096,262144,268435456,2147483648]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 127 7 7 128 4432676798593 562949953421311 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_8 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x12fe0]) s12_cfg (LevelNA_nil s12_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 9 := lowSearchA s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 2920628923610441864
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,2048,8192]
def s13_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 7704087667619293930
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceDA := [(14757395258967641292,5,[0,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s14_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 3237011625050123500
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s15_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x5e0]) s15_cfg (LevelNA_nil s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 6 := lowSearchA s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 3380566053639302890
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SlicePropA s16_R s16_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SlicePropA s16_R s16_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SlicePropA s16_R s16_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(18374966859414961920,4,[0,1,2]),(14757395258967641292,5,[0,2,3]),(6148914691236517205,5,[1,2,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,2,0)]),(3,[]),(3,[(2,2,0)]),(2,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[],[2]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[3,5,0,1,2,6,4,9,7]]
def s16_d_4 : List (List Nat) := decSt W_tab 211 [0x921550]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decSt W_tab 211 [0x16395bdf5,0x11f5f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 1) (nx := s16_x_4) (decHints s16_P 7 [0x5488882]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 2 = s16_d_5.length := by decide +kernel
def s16_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelNA s16_T 6 s16_d_6 := levelStepA_fast (nl := 2) (nx := s16_x_5) (decHints s16_P 14 [0x4b3721100283e13e0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 7 := lowSearchA s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 3182967604875373612
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceDA := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32]
def s17_QM : List Nat := [1,2,16,64,128]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4]]
def s17_d_2 : List (List Nat) := decSt W_tab 211 [0x823b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelNA s17_T 2 s17_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_2 : 1 = s17_d_2.length := by decide +kernel
def s17_d_3 : List (List Nat) := decSt W_tab 211 [0x186af,0x15cc5,0x15cb9,0x15f2a,0xb13d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelNA s17_T 3 s17_d_3 := levelStepA_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 1 [0]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 5 = s17_d_3.length := by decide +kernel
def s17_d_4 : List (List Nat) := decSt W_tab 211 [0x15ca9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 5) (nx := s17_x_3) (decHints s17_P 5 [0x88880]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 5 := lowSearchA s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 3233633873789201632
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (12297829382473034410,5,[2,1,3]) := mkSliceA (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SlicePropA s18_R s18_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SlicePropA s18_R s18_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SlicePropA s18_R s18_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceDA := [(12297829382473034410,5,[2,1,3]),(6148914691236517205,5,[1,2,3]),(18374966859414961920,5,[0,1,2]),(17361641481138401520,4,[0,1,3])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(0,[(0,1,2),(2,3,0)]),(0,[(0,1,2),(2,0,0)]),(0,[]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[]),(2,[]),(0,[(2,1,0)]),(1,[(2,0,0)]),(2,[(2,1,0)]),(3,[]),(0,[(2,0,0)]),(2,[(2,2,0)])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32,64,128,1024,2048,8192]
def s18_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 15 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[7,8,0,15,17,18,19,12,4,16,9,10,11,13,1,2],[3,5,6,14]]
def s18_d_4 : List (List Nat) := decSt W_tab 211 [0x1237e4f,0x11f5f61,0x12372cd,0x941bbe,0x1b0c6b1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelNA s18_T 4 s18_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 4 [0x8882]) s18_cfg (LevelNA_nil s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 5 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := decSt W_tab 211 [0x1638da50c,0x11f61c8,0x1638d998a,0x1af644b,0x1aeb65e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 5) (nx := s18_x_4) (decHints s18_P 29 [0x884960b039839488088eb234b1e23809,0xb964b05]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 5 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 5) (nx := s18_x_5) (decHints s18_P 20 [0x116784001116b1732e00900]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 7 := lowSearchA s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 3233844705143876768
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (6148914691236517205,6,[1,3,2,4]) := mkSliceA (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SlicePropA s19_R s19_T (12297829382473034410,6,[2,1,3,4]) := mkSliceA (w := 1) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SlicePropA s19_R s19_T (4919131752989213764,5,[3,2,4]) := mkSliceA (w := 2) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SlicePropA s19_R s19_T (5787213827046133840,5,[1,3,4]) := mkSliceA (w := 4) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SlicePropA s19_R s19_T (12249977906276641280,5,[1,2,4]) := mkSliceA (w := 9) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SlicePropA s19_R s19_T (14757395258967641292,7,[0,3,2,4]) := mkSliceA (w := 2) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SlicePropA s19_R s19_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SlicePropA s19_R s19_T (18374966859414961920,6,[0,1,2,4]) := mkSliceA (w := 8) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SlicePropA s19_R s19_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SlicePropA s19_R s19_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SlicePropA s19_R s19_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SlicePropA s19_R s19_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceDA := [(6148914691236517205,6,[1,3,2,4]),(12297829382473034410,6,[2,1,3,4]),(4919131752989213764,5,[3,2,4]),(5787213827046133840,5,[1,3,4]),(12249977906276641280,5,[1,2,4]),(14757395258967641292,7,[0,3,2,4]),(6148820867675914240,5,[1,2,3]),(18374966859414961920,6,[0,1,2,4]),(17361641481138401520,7,[0,1,3,4]),(17294086455919964160,4,[0,1,4]),(18374686483949813760,5,[0,1,2]),(18446462603027742720,7,[0,1,2,3])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[(2,2,0)]),(9,[]),(10,[]),(5,[(2,1,0)]),(8,[]),(11,[])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[[]],[5,7,10,15,22,23,27,29],[1,2,4,6,8,18,20,28,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,128,1024,32768,4194304,8388608,134217728,536870912]
def s19_QM : List Nat := [2,4,16,64,256,262144,1048576,268435456,2147483648]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 14 511 8 9 512 (ofL [18049651735527937,8]) (ofL [1152921504606846975,4095]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[5,4,0,7,2,12,3,10,13,8,11,1,6,9,14,15]]
def s19_d_7 : List (List Nat) := decSt W_tab 211 [0x25067182f,0x24fd715a9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelNA s19_T 7 s19_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 49 [0x116e8490b18684402182e85e42e28222,0x771959295b1103719778882b1112b1]) s19_cfg (LevelNA_nil s19_T 6) rfl rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 2 = s19_d_7.length := by decide +kernel
def s19_d_8 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelNA s19_T 8 s19_d_8 := levelStepA_fast (nl := 2) (nx := s19_x_7) (decHints s19_P 25 [0x96b35500cb20982e55e009ab8255500,9]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 9 := lowSearchA s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 7998233506591239935
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (17361641481138401520,6,[0,1,3]) := mkSliceA (w := 4) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceDA := [(17361641481138401520,6,[0,1,3])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[0,1,2,3,4,5,6,7,9,10,11,13,14],[8,12,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [1,2,4,8,16,32,64,128,512,1024,2048,8192,16384]
def s20_QM : List Nat := [256,4096,32768]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 7 13 3 8 78536544841 549755813887 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelNA s20_T 6 s20_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x7fe0]) s20_cfg (LevelNA_nil s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 7 := lowSearchA s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 3386477118345916159
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SlicePropA s21_R s21_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SlicePropA s21_R s21_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SlicePropA s21_R s21_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2]),(17361641481138401520,4,[0,1,3])]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[]],[0,1,2,3,4,5,6,7,9,10,11,13],[8,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [1,2,4,8,16,32,64,128,512,1024,2048,8192]
def s21_QM : List Nat := [256,4096,16384,32768]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 3 15 12 4 16 18764998447377 281474976710655 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[3,1,0,4,5,2]]
def s21_d_3 : List (List Nat) := decSt W_tab 211 [0x234a9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelNA s21_T 3 s21_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelNA_nil s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := by decide +kernel
def s21_d_4 : List (List Nat) := decSt W_tab 211 [0x1af8bd0,0x1aec1e4,0x1af644b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelNA s21_T 4 s21_d_4 := levelStepA_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 2 [0]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 3 = s21_d_4.length := by decide +kernel
def s21_d_5 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelNA s21_T 5 s21_d_5 := levelStepA_fast (nl := 3) (nx := s21_x_4) (decHints s21_P 9 [0x154211320]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 6 := lowSearchA s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 4539134736135503614
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SlicePropA s22_R s22_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s22_QM : List Nat := [1,256,16384,32768]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 1 15 12 4 16 18764998447377 281474976710655 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := decSt W_tab 211 [0x1af61ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelNA s22_T 5 s22_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x5e0]) s22_cfg (LevelNA_nil s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 6 := lowSearchA s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 3380794820777410298
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SlicePropA s23_R s23_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SlicePropA s23_R s23_T (14757170082422194176,5,[0,2,3]) := mkSliceA (w := 18) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SlicePropA s23_R s23_T (6124988953138320640,4,[1,2,4]) := mkSliceA (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SlicePropA s23_R s23_T (4919131752989213764,5,[2,3,4]) := mkSliceA (w := 2) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SlicePropA s23_R s23_T (6148914691236517205,8,[1,2,3,4]) := mkSliceA (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SlicePropA s23_R s23_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SlicePropA s23_R s23_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SlicePropA s23_R s23_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SlicePropA s23_R s23_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SlicePropA s23_R s23_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SlicePropA s23_R s23_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SlicePropA s23_R s23_T (18374686483949813760,4,[0,1,2]) := mkSliceA (w := 24) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceDA := [(17361641481138401520,6,[0,1,3,4]),(18374966859414961920,7,[0,1,2,4]),(14757170082422194176,5,[0,2,3]),(6124988953138320640,4,[1,2,4]),(4919131752989213764,5,[2,3,4]),(6148914691236517205,8,[1,2,3,4]),(18446462603027742720,7,[0,1,2,3]),(14757395258967641292,6,[0,2,3,4]),(17361376567555522560,4,[0,1,3]),(6148820867675914240,5,[1,2,3]),(5787213827046133840,4,[1,3,4]),(17294086455919964160,4,[0,1,4]),(18374686483949813760,4,[0,1,2])]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,1,2)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(1,0,1),(0,1,3)]),(3,[]),(1,[(1,0,1),(2,1,0)]),(1,[(2,1,0),(0,4,0)]),(4,[]),(1,[(1,0,1),(2,3,0)]),(5,[(0,0,1),(0,0,2),(2,5,0)]),(5,[(0,0,2),(0,1,3),(0,5,0)]),(2,[]),(2,[(1,0,2)]),(2,[(2,1,0)]),(2,[(2,2,0)]),(1,[(1,0,1),(0,2,3)]),(1,[(0,1,2),(1,0,4)]),(0,[(1,0,1)]),(5,[(0,0,1),(0,0,2)]),(5,[]),(6,[(0,1,2),(1,0,4)]),(1,[(0,1,2)]),(5,[(0,0,2),(0,4,1)]),(5,[(0,1,3),(0,4,0)]),(1,[]),(5,[(0,0,1),(0,4,3),(0,0,2)]),(0,[(0,1,2)]),(7,[]),(1,[(0,1,2),(1,0,1)]),(0,[]),(8,[]),(5,[(0,0,1),(0,0,2),(1,5,1)]),(1,[(0,1,3)]),(5,[(0,0,1),(0,0,2),(0,1,3)]),(1,[(0,2,3)]),(5,[(0,0,1),(0,0,2),(2,4,0)]),(7,[(2,1,0)]),(1,[(2,1,0)]),(5,[(0,0,1),(0,0,2),(2,1,0)]),(1,[(2,2,0)]),(5,[(0,0,1),(0,0,2),(2,3,0)]),(1,[(2,3,0)]),(9,[]),(6,[(0,1,2),(2,4,0)]),(10,[]),(6,[(0,1,2),(2,3,0)]),(11,[]),(5,[(1,0,1),(0,4,2),(2,5,0)]),(7,[(2,2,0)]),(5,[(1,0,1),(0,4,3),(2,2,0)]),(6,[(0,1,3),(1,0,4)]),(5,[(0,0,2),(0,1,3)]),(5,[(0,0,2),(2,4,0)]),(1,[(1,0,1),(2,4,0)]),(1,[(1,0,1),(2,2,0)]),(5,[(0,0,2),(2,1,0)]),(1,[(0,1,3),(1,0,4)]),(6,[]),(0,[(2,1,0)]),(12,[]),(5,[(0,0,2),(1,4,1)]),(5,[(0,0,2),(0,4,1),(1,4,1)]),(5,[(0,0,2),(1,4,1),(0,1,3)]),(5,[(0,0,2),(1,4,1),(0,5,3)]),(5,[(0,0,2),(0,0,3),(0,1,3)]),(5,[(0,0,2),(0,0,3),(2,4,0)]),(6,[(0,1,3),(2,2,0)]),(5,[(0,0,2),(0,0,3),(2,1,0)]),(5,[(0,0,2),(0,1,3),(2,4,0)]),(1,[(0,2,3),(2,1,0)]),(5,[(0,0,2),(0,1,3),(2,0,0)]),(5,[(0,0,2),(0,1,3),(2,5,0)]),(5,[(0,0,2),(0,1,3),(2,1,0)]),(5,[(0,0,2),(2,3,0)]),(5,[(0,0,2),(2,4,0),(2,0,0)]),(5,[(0,0,2),(2,4,0),(2,1,0)]),(1,[(2,1,0),(2,2,0)]),(5,[(0,0,2),(2,4,0),(2,3,0)]),(1,[(2,1,0),(2,3,0)]),(5,[(0,0,2),(2,0,0),(2,1,0)]),(5,[(0,0,2),(2,1,0),(1,5,0)]),(5,[(0,0,2),(2,1,0),(1,5,3)]),(5,[(0,0,2),(2,1,0),(2,3,0)]),(5,[(0,1,3),(1,0,4),(0,5,2)]),(1,[(0,2,3),(2,4,0)]),(5,[(0,1,3),(2,0,0),(1,5,2)]),(5,[(0,1,3),(2,0,0),(2,4,0)]),(5,[(0,1,3),(2,0,0),(2,1,0)]),(5,[(0,1,3),(2,0,0),(2,2,0)]),(5,[(0,1,3),(2,4,0),(2,1,0)]),(6,[(2,2,0),(2,3,0)]),(5,[(0,1,3),(2,4,0),(2,2,0)]),(5,[(0,1,3),(2,1,0),(2,2,0)]),(5,[(2,0,0),(1,4,1),(0,5,3)]),(5,[(2,0,0),(1,4,2),(2,1,0)]),(5,[(2,0,0),(2,1,0)]),(5,[(2,0,0),(2,1,0),(1,5,3)]),(5,[(2,0,0),(2,1,0),(2,2,0)]),(5,[(2,0,0),(2,1,0),(2,3,0)]),(5,[(2,0,0),(2,2,0),(2,3,0)]),(5,[(2,1,0),(1,4,0),(0,5,2)]),(5,[(2,1,0),(1,4,3),(2,2,0)]),(1,[(2,2,0),(2,3,0)]),(5,[(2,1,0),(2,2,0),(2,3,0)]),(5,[(0,0,1)]),(5,[(0,0,1),(0,4,2)]),(5,[(0,0,1),(0,4,3)]),(5,[(0,0,1),(0,1,3)]),(5,[(0,0,1),(2,4,0)]),(5,[(0,0,1),(2,1,0)]),(5,[(0,0,1),(2,2,0)]),(5,[(0,0,1),(2,3,0)]),(5,[(1,0,1),(2,2,0)]),(5,[(0,0,2)]),(5,[(0,0,2),(0,4,3)]),(5,[(0,0,2),(0,0,3)]),(5,[(0,0,2),(0,1,2)]),(5,[(0,0,2),(0,2,3)]),(5,[(0,0,3),(0,1,3)]),(6,[(2,2,0)]),(5,[(0,0,3),(2,1,0)]),(6,[(2,3,0)]),(5,[(0,0,3),(2,2,0)]),(5,[(0,1,2),(0,4,3)]),(6,[(0,2,3)]),(5,[(0,1,2),(0,1,3)]),(5,[(0,1,2),(2,0,0)]),(5,[(0,1,2),(2,4,0)]),(5,[(0,1,2),(2,1,0)]),(5,[(0,1,2),(2,3,0)]),(5,[(0,1,3),(0,2,3)]),(5,[(0,1,3),(2,0,0)]),(5,[(0,1,3),(2,4,0)]),(5,[(0,1,3),(2,1,0)]),(5,[(0,1,3),(2,2,0)]),(5,[(0,1,3),(1,0,4)]),(5,[(0,1,3),(0,4,2)]),(5,[(0,2,3),(2,0,0)]),(5,[(0,2,3),(2,1,0)]),(5,[(0,2,3),(2,4,0)]),(5,[(2,0,0),(2,2,0)]),(5,[(2,0,0),(2,3,0)]),(5,[(2,1,0),(2,2,0)]),(5,[(2,1,0),(2,3,0)]),(5,[(2,1,0),(1,4,0)]),(5,[(2,1,0),(1,4,3)]),(5,[(2,2,0),(2,3,0)]),(5,[(0,0,3)]),(5,[(0,1,2)]),(5,[(0,1,3)]),(5,[(0,2,3)]),(5,[(2,0,0)]),(5,[(2,1,0)]),(5,[(2,2,0)]),(5,[(2,3,0)])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[[]],[1,4,6,10,12,14,15,19,21,22,23,25,26,27,29],[0,2,8,16,18,20,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,16,64,1024,4096,16384,32768,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s23_QM : List Nat := [1,4,256,65536,262144,1048576,16777216,268435456,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 155 1023 15 10 1024 (ofL [1127000493261825,1127000493261825,1049601]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[11,27,7,29,46,24,30,57,26,37,13,59,50,14,19,36],[58,52,1,42,34,12,48,39,44,51,119,22,55,113,0,2],[18,21,131,132,155,32,149,16,66,95,121,41,152,156,160,184],[23,104,134,158,161,10,166,187,162,163,164,165,167,168,173,17],[73,142,148,157,4,159,169,171,172,174,177,182,20,188,200,201],[223,224,140,143,170,175,176,181,190,192,204,219,229,234,242,243],[253,260,90,124,153,180,183,191,197,198,202,205,208,212,213,217],[218,220,221,227,230,232,237,238,239,241,244,245,248,254,284,289],[69,405,76,422,9,185,189,193,194,195,203,206,209,211,214,216],[222,225,226,228,233,235,246,247,249,250,251,252,255,256,258,259],[261,271,282,286,294,303,304,305,311,338,355,366,367,379,381,395],[402,403,410,84,424,427,108,141,178,179,186,196,207,210,215,231],[240,35,257,264,265,267,272,273,276,277,285,288,290,292,295,297],[301,309,315,316,318,319,320,322,327,328,334,335,345,356,359,361],[362,363,380,382,391,394,396,68,398,399,401,404,406,408,409,411],[412,416,418,420,421,423,431,114,115,116,133,146,5,199,236,262],[266,268,275,278,281,287,291,293,296,299,300,302,306,307,310,312],[313,314,317,321,326,329,330,331,333,336,339,340,341,342,344,346],[347,348,349,350,358,364,365,370,371,372,376,377,378,384,385,387],[392,393,400,71,75,414,415,417,425,426,428,430,105,109,110,130],[136,3,8,15,25,38,40,43,45,263,269,274,279,280,283,298],[308,60,323,325,332,337,343,351,352,353,354,357,360,368,369,373],[374,375,64,383,386,388,389,390,397,70,72,74,78,86,429,432],[102,106,107,111,117,118,123,126,129,445,446,451,452,455,457,459],[463,469,470,473,474,475,476,481,147,150,154,33,270,53,54,324],[61,62,63,65,407,77,79,413,419,85,87,88,89,91,92,127],[128,433,434,435,436,439,440,442,443,444,448,449,450,453,456,137],[460,138,462,139,466,467,468,472,479,480,151,6,28,31,47,49],[56,67,80,81,82,83,93,94,96,97,98,99,100,101,103,112],[120,122,125,437,438,135,441,447,454,458,461,464,465,471,477,478],[144,145]]
def s23_d_3 : List (List Nat) := decSt W_tab 211 [0xaa44de2,0x52e6ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelNA s23_T 3 s23_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 2 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := decSt W_tab 211 [0x1263d70,0x1262d0e,0x1310b8d,0x2ce215b,0x2df1cf4,0x13117d9,0x2d19c2e,0x1239713,0xf22f62e,0x2ce30ea,0x2ce152d,0x2e89355,0x2d9aa8b,0x2d9cb62,0x16300730a,0xf6edd3d7,0x12bae90,0x635a6ca,0xf6edb21d,0x635d593,0xf3b4ec2db,0x1281d340,0xf3b4ea121,0x23d7a1a6,0x12648fa,0x1262d3d,0x13a8e4b,0x6449d97,0x7a13012a,0x43ef3ab,0x200e71d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 4 [0x50d80eca]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 31 = s23_d_4.length := by decide +kernel
def s23_d_5_0 : List (List Nat) := decSt W_tab 211 [0x24fe8c1e5,0x24fe8c1e7,0x24fe92239,0x2502b5507,0x261444c2a,0xf2849705,0x24fe8c1ea,0x24fe8caea,0x24fdb34d0,0x25ddab4bb,0xfb6c7a8e,0xf2849208,0x24fe8bce7,0x24fd71849,0x25dd69834,0x24fe923df,0x24fdf4f88,0x163947794,0x254528edd,0x250672d9f,0x250671d3d,0x2507818d6,0x1639f45af,0x24fe8c263,0x2502b6578,0x24fe8c1e9,0x24fe924b2,0x24fddf3b6,0x1263d61,0x24fe8c1d9,0x2ce2560,0x24fe8c1f3,0x2ce14fe,0x2df1097,0x1310b7c,0x163947799,0x16394624f,0x1639f40ce,0xf284920a,0x25067215c,0x250781cf5,0x24fe8c5eb,0x2506690f7,0x24fd739ed,0x1638dbdd0,0x25dd69908,0x1718d1ceb,0xfb685fad,0x24ff65809,0x24fe35bae,0x16394880a,0x250673e11,0x25067189b,0x25085aa18,0x163acd6f1,0x250676669,0x1250db5b6d5,0x24ff24493,0x24ff244a5,0x25067391a,0x2ce30db,0x25067187a,0x2508196a2,0x24ff23f98,0x250672715,0x24fe3529f,0x26136cdcf,0x24fdb296c,0x24feedc91,0x252bb8fba,0x2507c363a,0x2509762a2,0x24fdf48fb,0x163947107,0x254528850,0x250672718,0x25067264b,0x25072b29f,0x16399df78,0x2613edce2,0x24fe36c1a,0x277a4769a,0xf27f27bd,0x24fe352a2,0x24fe35ba2,0x24fdb34cd,0x2595ffc63,0xf6f1c236,0x2614bce30,0x26136b392,0x2613e2c84,0xf3eb41f3a,0x24ffc753a,0xf276fe6d,0xf27e775f,0xf0411b3c,0x24fdb2980,0x24fd93c4a,0x252a5ef73,0xf037b546,0x252af5583,0x258ce9f14,0x258ce9ee9,0xf66064bc,0x26f363f0c,0x345180f87,0x2613ad33f,0x174effb4b,0x18645686f,0x24fdf4906,0x163947112,0x250672f5c,0x25072bbb0,0x277a06cf7,0x18b559503,0x1aaaa823a,0x24fe4b832,0xf27b1e1a,0x24fdf48f5,0x24fdf3a40,0x24fe34da0,0x2560c0b0a,0xf39dd0dd,0x49e95a36d,0x163947119,0xf2808d62,0x163947101,0x16394624c,0x16399d186,0x168a3e0d2,0x254527995,0x2545e05e9,0x24fe34da2,0x250672159,0x25072adad,0x250668e7e,0x1638dbb57,0x25072d2c4,0x1eed58acba,0x16d126493,0x163948f75,0x25067189d,0x2508bc749,0x16394b06d,0x16394831e,0x16897a914,0x1250db5951b,0x168be5f4d,0x2613ed800,0x24fe34dc4,0x24fe364bf,0x277a471b8,0xf27f22db,0x24fe34dc8,0x24fe368c8,0x24fd72e87,0x2595bf61d,0xf6edbbf0,0xf40f226cf,0x1d8a5b1b7b,0xf27f22df,0x24fe34de0,0x24fd731d3,0x2595bf969,0xf27f39d4,0x24fe364b3,0x24fea1dc2,0x2596ee558,0x21b6afd977,0x3b89af5dcc,0xf27f22f4,0xf27f27cf,0xf27f22cf,0xf27f27b7,0xf272ed76,0xf6eda5c0,0x51e385442,0x24fe34dbc,0x24fe34dd1,0x24fe35ee4,0x2595bec39,0xf6edb20c,0x24fdb2fdb,0x2595ff771,0x24f4bf3de,0xecddb9b1,0x24fe37c85,0x2598293cb,0x25981ead4,0x1ef641e7fa,0x8c54e3a53,0x26151dd7c,0x24ff66a20,0xf292283c,0x24ff6531b,0x24ff65803,0x24fd71899,0x269096510,0x1069b2ae3,0x250179ca5,0x26132cd4e,0x26145be2f,0x26132a034,0x261490b0a,0xf3b62f388,0xc33aa45b03,0xf40e60ae9,0xf40f8f6d8,0x1d8a61eb84,0xf40e61c38,0xf40ea1cb9,0xf40e5eef5,0xf40ea0261,0xf3b509c06,0x1d8abb97a8,0x1d8a4ee3a1,0x1d8a52f70d,0xecdd987a,0xf298456d,0x24ffc704c,0x24fd7189b,0x26e137473,0x2400516483,0x2400645072,0xf285f062,0xfc8b1d2b,0x523d5cbad,0xfc8b1d54,0xfc89226f,0x25ef75c62,0x24fddff40,0xf2b371d5,0x24005175d2,0x2400557653,0xf28e14c6,0xf28e19d5,0x12648eb,0xf276fe9c,0xf28ab1c1,0xf04d559e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelNA s23_T 5 s23_d_5_0 := levelStepA_fast (nl := 31) (nx := s23_x_4) (decHints s23_P 124 [0x2ca882b6a88ca0e6a1b0e6a7a0b6a86a,0x7a0b0bd1d26a6a81bb0d250dc1d88b0d,0x21d7ba926a288c0dc5d850d80b60d24b,0x4dd41d6a91fd9d9e0d021da9831d7a88,0x1d5941d2929b1d0ca6a0a1fab6ad951d,0x2ddb6a8c2dc2d6ae1d4b11d6b60d59d,0x22d883bc2dd2d84b51df1d3b41d861d8,0xf2d019d088819dd0de2db1ff1d08]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := decSt W_tab 211 [0x517980420,0x5142846a4,0xc33aa43949,0x514264bbf,0xf275036d,0xecdb9d12,0x514264b94,0xf0379f16,0x517824d98,0x135a7cb8d,0x7a12f097,0x5340e96eb,0x250452328,0x4bb0a92245,0x251040e73,0x26ea4e196,0x1eec2fdf4c,0x787112e9,0x1ac587b09,0x163948323,0x16394627e,0x163a8c38c,0x168b2d2d8,0xf28e14c8,0xf272eb75,0x1c9e0777db,0x1ca3118727,0x164b3d6e0,0xee8f18d0,0x515d9b474,0x16351239c,0x1493c9e98,0x78773015,0x1638faa78,0x3d62382e7c,0x1eede3482c,0x1df508389,0x24f4a4f84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelNA s23_T 5 s23_d_5_1 := levelStepA_fast (nl := 31) (nx := s23_x_4) (decHints s23_P 15 [0x70d1b884b12d5b2b61de3d9b02d32d00]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ s23_d_5_1)
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := (LevelNA_append s23_l_5_0 s23_l_5_1)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 278 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := decSt W_tab 211 [0x1e8450a88e0,0x1e8450a88e2,0x1e7dcd3a61a,0x1e8450a8dc2,0x24fe8c1d5,0x125135e8a1c,0x1e8450a88e5,0x1e8450a96cd,0x1e844f8ed47,0x1e852f86d32,0x1e7dcd3af22,0x1251c425f21,0x1e8450a88c5,0x24fe8bcd8,0x250672d90,0x2ce2551,0x1e8450aefc6,0x1e8450af099,0x1e845011b6f,0x1e844ffbf9d,0x16394778e,0x1e849745ac4,0x250672d95,0x1e8450a88ee,0x25067184b,0x2507813e4,0x24fe8bcda,0x1639f40bd,0x1e845181f04,0x1e7d1ac7bea,0x1e845181f14,0x250673e06,0x1e844f90ee6,0x125134cfb97,0x1e844f8e1cc,0x1e8450f4ca2,0x1e8447ff593,0x1250dc9e782,0x1e845140b8e,0x1e7d1ac7d90,0x1e845140ba0,0x250673914,0x1e844fd0f67,0x24fdb437a,0x1e844f8e1e3,0x1e844815165,0x1e7ce5c9355,0x1e845051988,0x1e7d858edc2,0x1f61cbbef84,0xc7d4b9a205,0x1e7ce48e00e,0x1e7ce505900,0x1e75b87a523,0x1e845051e7a,0x250672703,0x1e856588ae6,0x1e7d500fff9,0x125135101dd,0x1eb7ffe3308,0x1e844fcf52a,0x1e845046e1c,0x1e847d12145,0x125111b1334,0x24fe3528d,0x1e81327bdbe,0x26136bef9,0x1e7d1ba04ee,0x1e7d3e251e3,0xf27709d4,0x1e7d1ac6353,0x24fdb293d,0x1e7d1ac6342,0x24fe2a22f,0x252af5558,0xf0411b2b,0x125134ce300,0x12513586f5e,0x1250dbf0903,0xc7d4c10f83,0x1e844f8e1ee,0x1e844f8e1f7,0x1e844fb082d,0x1e8446bb11e,0x1e7ce46f30e,0x1250db5a30d,0x1e84df06298,0x1e7d7cba488,0x1e761a6e32b,0x124a115932a,0xc340ccebfa,0x24fd71619,0x3dd85adc3a,0x1e845051998,0x1e856552629,0x1e84505199c,0x1e845053091,0x1e7d50918e5,0x12513591ac9,0x1eb80064bf4,0x1e84505198c,0x1e845051e74,0x1e844f8e433,0x1e84e7dabc9,0x12517c79db8,0x25067270e,0x1e8450587e9,0x1e86cbabfe1,0x1e8450588bc,0x24fdf48ea,0x1e844ffb905,0x1639470f6,0x25452883f,0x2506726fd,0x1e8450519a3,0x250671848,0x1e84505197e,0x25072a49c,0x16399d175,0x1e845181ef9,0x1e8565484a0,0x1f6236fe781,0x13361bfe965,0x141ab28de11,0x1e8451e3c2a,0x1e8451e3c49,0x250674571,0x125134cfee3,0x1e844f8e1e4,0x1e84482ad37,0x1e7d50fe8ee,0x125135fead2,0x1e8450be71f,0x1e8541b2334,0x1e7d9779bca,0xc7db6d9a02,0x1e7d4fce10b,0x1e7d500f477,0x1e7ce48dffe,0x1ece1dd0aaa,0xc8c10312a7,0x3ceb5497d6b,0x125134d1032,0x125135110b3,0xc7dfe8525a,0x125134ce2ef,0x1251350f65b,0x1250db79000,0x12935023e82,0x1eb7ffa141a,0x1eb7f6ed077,0x1e7ce48e000,0x1e844f8e1c0,0x1e844f8e1d5,0x1e8446ba31b,0x1250db5950a,0x1e847c7a51f,0x1e8451f97f9,0x1e86453ebfd,0x1e863c8a868,0x197d96064eba,0x1249aecd5b1,0x1e7d858edd2,0x24fe34dab,0x1f61d535f7b,0x1e7d858edd6,0x24fe34daf,0x24fe364a4,0x1e7d8b3f0bb,0x20893111223,0x1e7d8b49ea4,0x1e7d3ea6acf,0xf27f22c0,0x1e7d858edc6,0x24fe34d9f,0x24fe35287,0x1e7d858eddd,0x24fd71846,0x1e7d858edb8,0x2595bdfdc,0xf6eda5af,0x1e7e8067306,0x24ff6530c,0x1e7ce490d40,0x1f61cbbfcb4,0x26132b8b3,0x1e7ddf67dd9,0xc7d4b9af35,0x1e7ce48e026,0x1e7ce5b3790,0x1e7d1b741c8,0x1e75b9283b3,0xc33ab88bb0,0x1f61d474395,0x1f61d5a2f84,0x1f62251396b,0xf40e5f15c,0x2046bba2e17,0x1d8a4ee608,0x1f61d4727a1,0x1f61d4b3b0d,0xc8e563b4049,0x1e7ed10826d,0x24ffc703d,0xc7d4b9b281,0x1e7ce48e03e,0x1e7ce5def34,0x1e75b953b57,0xf285f2c9,0x1e7ddf66531,0x24fea1b32,0x1e7ddf66523,0x25ef95747,0x20ae1bc9305,0x1e7d3e260b9,0x1e7d3de32f5,0x1e7ce48e006,0x1ebf5938e88,0xc7d4b9c3d0,0x1dac48961e37,0xc7d4b9b0db,0xf27718aa,0xc7d4b9968d,0xf272eae6,0xf276fe52,0xc7d4b99696,0xecdd97f7,0x514284679,0x1e7ce48e01a,0x1e7ce48e02f,0x1e7d1a2ef50,0x1e75b7e313b,0xc33aa43938,0x1e7ce46e535,0x234e0cc20a9,0x1e7ce46e54a,0x24fd92e3d,0x1e7ce46e50a,0x24f49d72e,0xecdb9d01]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelNA s23_T 6 s23_d_6_0 := levelStepA_fast (nl := 278) (nx := s23_x_5) (decHints s23_P 1110 [0xd7a60d8a8b0d7a50d0bca8facafa8ca,0x1d31d42d21d42d11d69c0d6960d8888c,0xdfac2da97a851d28e0d27a29b2fba927,0xad3d6acaa98822dfa8812dfa802dfaf1,0xe5d7a52d6a88870d7a832d7af2d8aeb7,0xd71d8803d71d9b4be0d71d9bf1d9bc2d,0xd22bab5b51d29d7a8806d203d2261df5,0xf5dfafa81b0b16d2ab5be1d71d881b06,0x6d280b5dd7a2ab22d7a42d0b0b0b39d2,0x56d6934d846dfa88834d89a23dca26d2,0x7a80d866d7a64d50d54d54d20b80b36d,0xd0a4d50c1f3b0b64d853b66d42d8876d,0x8a3b71d84d5b74d086d6b08886dcb8d0,0xb23d71d96da9a9e1d0141d2e0d09a92b,0xb4df1d96dc6d49f88843dd98b4d8a5bd,0x4de2d012dc4d50b543d61d33b6d02d15,0x853d23d94da9a9b0da923d6c6d22d03d,0x3da4d0953dd1d3b9a8b1d8888f4dd988,0xd094b09d6df6dd3de6d09825d59f0097,0x5bebd0d6b09e4de3d60d36fd0d032d73,0xd99df4d27d1ab599d99dc0d12098845d,0x5d35d1905d70d47d528837d6b1292b25,0x7dc5d15907d82dc5dd5d01dc5d57d19c,0xdf915d52d21dd1f000977d809d1f83b3,0xd8e1f63de5d31de1f1e01b2b83d9b192,0x7df5d17d13d003d45db90b2b55dbb1e6,0x2f39dc5d16d055db9f1fc1d83d8f1f22,0x9f144594869f14594524d02f93d862d0,0x49887d23a494912f2887da996d594e97,0x1f88ddd9498b9d49d94933d69a969492,0xdd3ab9db4d8bd946f289dda9a6d3a499,0x2f1a22f1ab6d85b4bc9d33d8888881b9,0xadd95b97d49d90e4943db1f8887be9d5,0x9d999925b4dd83ad2d96bf9d1e249882,0xd4d49a92edd56f0b3ad21b6b6b8dd997,0xd66f875d2b7d4ad9d4afdd66f6b6b0ad,0x987d2a1f1bedd3b21add949c6d0e49c7,0x7ad69336ad4989f80edd96ad49287dd0,0x4891f9d433e9d6197d4d9d67c9d61b9d,0x52f6442f872f5766bdd601ad30ad4add,0xd3960b65d88ad662f89cdd482edab660,0xd23d3a87b885ad093ed175d4b90abbdd,0x9d6dd9e7d4988eda953dd7d8888888f7,0xd4994da94949f7d0e498aedd98aad0e4,0x2498a2fa96dd92f4ed23a498bedd98da,0x82ba2fe4dced1a4b5ed4bdad94d9be7d,0x2bd25bead05d998c2f299a94dd2a9888,0x92d981b2bd21bdd99ad22a9a9283bd99,0x880bd2f9926bbed89d5b6ed56f29999a,0xb81b3bd2fad4acad889bfed15d08d492,0xdb27fd3a3b3fdd91fd263dd97ed0e494,0x8d0986f7fdd7d28de7d88888888fd26d,0xd5bd00f7d8fd6bd09833f86f095bd092,0x3fcfd9adbfd4afd1b33f82f42095ed9f,0xaa4d5bd7bdda73d28d86bd7ed13f08d0,0x6f098dfd0996f8ed8bda4d4b28d88bdd,0x8ffda6f063f09a6f9ed9bd4b098838d9,0xde6d6bd02b7bcfd12b38d1935d10f09,0x909aad73f49893fd9873f49f6d3b27b3,0xf0a3fa3f08cad0b83fbad3927bd30f0,0x9eadbbd528abd058da3f8d0d1d0d8bd4,0x5950f59b6f158d82d5959b3f19b6f591,0xf99f100df900d29fad00d2968d92d00,0x92d0abd158d82d60f0940f530f00d295,0x8f3fd0de3f09c9870fdfd70fb2f3b68d,0xebd41a88880fd0defdd3fc9d0dd0dced,0xbd007d90ffbdfbd0cd48fbd04f38d0bd,0x81b1cd14f048d14f1bd004014f881cdf,0x4fb0f017d53fb0fb0feed000d8bdbd00,0xd24f078d24ffed009094cd24f1b0b1b0,0x44a2bd219bbd0fd5ebd47dc2f50b0b2c,0x4fb3f198c6f990cd57d191fd3981d3bd,0x2cda9d59e9596cd34f1191cd34fe9e93,0x6f59591b6cdc0f0b1950fc0f48c0f87b,0x8cd59d6f01967d59398d]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := decSt W_tab 211 [0x1e7d1a2e70e,0x252a5d932,0x1e7ee2f3061,0xc33aa42dae,0x201a65273a7,0x26ea6dc7b,0x1eec31da31,0x7a12dda8,0x1250dc68206,0x12935113088,0xc7d4c88886,0x1e767cfa0a4,0x1e845012beb,0x1e8450677cd,0x1e844f8e1b0,0x1e84f9c5766,0x125135509d1,0x125146b910e,0x1e89090764f,0x1e844faf1f7,0x1e84b23af61,0x125146da150,0x1250db595dd,0x12a2149b43b,0x1e844ffcb27,0x128bf6f8f24,0x128bf68c41d,0x128c472d369,0x125134ce2f2,0x1e844faf1ff,0x1e84a05014b,0x1e7d3e0433b,0x1e7ce46ec76,0x1ebf591881a,0x12513680cec,0x163948318,0x125134ce32f,0x1251364a9c0,0x1250dcb4365,0x1293515f1e7,0xc7d4cd49e5,0x15583625c2e,0x163d1ce9523,0x3fb0f49d1a,0x28b430d1241a,0x125135a7919,0x125134ce2fc,0x12518e64966,0x1294030f7e8,0x1250db58cdd,0x12935003b5f,0xc7d4b7935d,0x16447f355b5,0x1c9e0c328f,0x125134ef34b,0x1638fa9f0,0x16899b93c,0xf274fb2c,0xc7d4b7a306,0x125567db020,0x163006277,0xecdba467,0x51426400b,0x1e8497472ab,0x1e84975aa40,0x1e844faf1f9,0x2277f31efb9,0x1e8446b97a2,0x1e759d58fd9,0x1e8a30aaeba,0x1ace7d214,0x217579eacaf,0x2037f72bfd3,0x271718c8f,0x1e7cffa4dea,0x1250f68fde9,0x1e8463166d9,0x1eed4e8524,0x250fd400e,0x164b3c3f1,0xee8f06b3,0xc338f8e104,0x1e87e158ff7,0x288f3c40a,0x201302baf28,0x1eec2fd3c3,0x786790fe]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelNA s23_T 6 s23_d_6_1 := levelStepA_fast (nl := 278) (nx := s23_x_5) (decHints s23_P 257 [0xde6fab118d79479e6f2983d98d79099d,0xf09095fd93d000db0f4cd77d14fd296c,0xe00d296fd09bb2979a8da9f12979e2,0xcdc9f0f9294bd2900d95d00d297cdb9f,0xf3f390393391960ff6f1468d30abd298,0x9cd0d0f80f0b98888d0f80dcbd1ede3f,0xbb407f660d9f606683acd78df0f00dbd,0x85d8bcd17f085deb8fbd98d488db8d39,0x7f30ccd08927f8b5d54f6054fbcd00b0,0x7f801f3cd398dcd37f4037f1cd0bb5d2,0xdcd57f4657f394bb8d3bb5d47f3695d4,0xf3008908c0f361bc8d67f43bb467f42b,0xd829a5df9f41a5d29ccd064f821f89e9,0x31f6cd2931f0af302e2910d292954fc8,0x195959ecd2af608929b5decd1af41989,0x42974f794af11b8b094bb8decd3af390,0x6af396484fd8da3d31f5af43a3da3d1e,0xecd]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := (s23_d_6_0 ++ s23_d_6_1)
theorem s23_l_6 : LevelNA s23_T 6 s23_d_6 := (LevelNA_append s23_l_6_0 s23_l_6_1)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 327 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := decSt W_tab 211 [0x1e8450a88d0,0x250672d8a,0x19270d92b85ff,0x1e844f8fa4b,0x19270d92b87a5,0x1e844f8fbf1,0x19270d923ffcc,0x1e7ce48eb75,0x1e844fd0091,0x24fdb34a4,0x19270dfd800da,0x19270deb952c4,0x125134cee67,0x192748ad533e9,0x19270d92b6d68,0x1e844f8e1b4,0x1e845046e12,0x1e844751703,0x1e7ce5058f3,0x1250dbf08f2,0x1e86ef80d3a,0x279d6414d,0x1ad77269e,0x207a6bb5e1a,0x1e84505197d,0x2506726f2,0x19270d9240cfc,0x1927f28223e5f,0x19270d9241048,0x1e844f8fd97,0x1e8450be986,0x1e7d4fce372,0x19270deb949b3,0x125134ce556,0x1eb7ffa1681,0x19270d923f454,0x1e844f8e1a3,0x1e844fcf50f,0x19270d923f446,0x1e8446d9e00,0x1250db78fef,0x24fe34d90,0x1e7ce48f8a5,0x1f61d472a08,0x1e7ce48fbf1,0x24fea1d99,0x1e7d3de355c,0xf272ed4d,0x1e7ce48dffd,0x24fd715b6,0x24fdb2922,0x1e7ce48dfef,0x24f4bd213,0xecdd97e6,0x19270dfd809eb,0x125134cf778,0x19270d932e64c,0x1e8447c9006,0x1e7ce57d1f6,0x19270dfd80e0a,0x19270dfe5890b,0x1e84506754c,0x19270dec16bad,0x12513550750,0x19270dfd7f558,0x1e845010885,0x1e844f8e1a4,0x1e84b219f0e,0x125146b90fd,0x19270deb9619a,0x19270dec6daf5,0x128bf6f8ca3,0x1e844ffacb3,0x1e844f8e1ac,0x1e84a02f0f8,0x1e7d3de32e8,0x125134cfd3d,0x155835b9114,0x125135a7698,0x125134ce2e5,0x1639464a4,0x125134ce2f8,0x1638d999d,0x16897a8e9,0xf272ead9,0x192748ad54465,0x192748ae2bc1a,0x1e8497447da,0x192748ad52863,0x1e8497399ed,0x1e844f8e1a6,0x19270d921f123,0x1e8446b9add,0x1e7ce46dccd,0x1e87ea594ef,0x271702a29,0x1e844faf1e8,0x250687d06,0x24fd925fc,0x1638fa9df,0x1e7ce46d981,0x1250db58980,0x1e863c494f2,0x1eed4c74d1,0x24f49cba5,0x163004f88,0xecdb924a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelNA s23_T 7 s23_d_7 := levelStepA_fast (nl := 327) (nx := s23_x_6) (decHints s23_P 2198 [0xd42d60d90d88b1d8b290d42d50dfaca,0x1d90d90d27a288841d290d290d88888c,0x8822d2fae2d42d812dfa61d42d02dfaf,0x5d41f6970d9aca832d42df2dfad3d71d,0xd9a88e5d41f52d9a3a7f0d9a41f41f8d,0x4d005f0d094f0816d94f6906d050d813,0x1353a59a24d41d0862d05dd94f0ab080,0x6d2034d101123d005db21226d9bb1d22,0xa70d553cb28a846d8a9bb0d5b044d183,0x4d9a8869d5b066d064d9a54d3cb04d59,0xd594d70d028a9b233d9b29bd1d8a9b28,0x988896d9b200882d08a4d0970d02b06,0x982d1780d7012d54d1559a61dc4d043d,0xf9b6b34d336452d780d3a4fdb60da4fb,0x6dc0d132366d75399be2d53d38879da4,0x9e8de8d76dd5d6d15b389e8d6969e8d9,0x1131312888e4de8d1f1f3b9b7b36d897,0x351f082be4d210d4d001903d2db01d22,0x7b44d662d4f3d51feb21d51f0a003131,0x1feb31d61fc1d0e9a580b1bf4d51f1ab,0x70b81b05d61f102f53d4e93972d61f6,0x4f1ab84d0003913db4f0ebe0db4fb91e,0x431200701e3501115322269825d089db,0x6d4331122002e31011511311e2331104,0xf6d40033112200333734e11e2331100e,0x5944e97af14f6d59445940b4c1d45454,0x9883da937d5a5a27da9246d5a498845d,0x293d3b25a5a26b24d25a77da988847d4,0x9d9da9498c9da9b9da94912f0e5a887d,0xdadd07dadd45d8f9d49a9a988889dd24,0xd0da0852ffcd6b017d8bdd5180ad556,0x7b27d0dd0da65d062ffcd0a7dda003f,0xddd0dd00b7dda2ad50004d7065750da2,0xad1313a1dd1dd21ddab37d1dd0da3ad0,0xc9d8888edd1dd4ad02b2ad54d413a330,0xabb83d7bb900ed51bb7d04d7a7d36f0d,0xadc91ed4064d72f331ad52d67adc90e1,0x771060c4f20bb55dc4fc98882edfbc94,0x5208f7d0e7dc4f0ed0975d0001066d70,0x199999782f1e935ed5199969699947d1,0x99ad19995192b2ed192bddd19199976d,0x5ad008903d22ab57d221551115126ed1,0xf3d97d050917ed301908d1925008ad19,0xb67d9b0aaadbb0988ed3d7df9c7d74d3,0xdf90b9ad4a5f9fb3ad47b665df94a4ac,0x84d613d30d81d0cb77d81db92e07ba,0x25a498888aed30dbad06ed81d530d6ad,0x281bd498ced4988a2f2fad3b2eb26d5a,0x18d3a3a8aed3a81fddb23bd498888eed,0x292fdad8888e2f3a84fd70d3fd092fd0,0xfd09afd150b5a4d0923d6b3fd092fd09,0xd833ffcd25bd0909823f92f0803f098b,0x43ffcd6bd0086d009fd0918d008eadfc,0xe06b4fd51e020dd2002fad0dd208bd08,0xa20ced00838d008dfd0dd209bd0014d1,0x9bd0082d114d63f007bbfd53f18d00e1,0x1a091e1a01a0bd1a1a0800f0ffd1a000,0x830f1a1a092d34d0893ff2f095fd873f,0x99050f09b3f5519992299bbd098858d0,0x8860f99bbdfdb4d595b8b6fd9981bd99,0xb6d49d591e2be9995988d3f519190e99,0x5988cbde99999599596bffde9efd59e9,0x58d0008b4bd1e2eed223e1511211dbd,0x90918090904f094a20082b4b60f2251,0xf0938d0943d0944d097fd094a4a0fd00,0x9a0f8b091cd094a091b1b80f4a098b10,0x8d2900d8bd0e4a794a2bd4a4a2cd00d0,0x81d7e088d00debd795bc3f4a4a509794,0x1d81d500c4d07b8fd81d81d0003bd81d,0xdd4fd4f00b92ad10f0d2b0cd005b70f8,0x98d00d4f9bdb7d00010a7d3080d13180,0xd2a29290a2a62933cd38d8362d760388,0xe6b52a4cd29298af762a48d3ad29465,0x59599af795d3920d59472d20d598bc1d,0xd75d1f0db3dc9e4fe4f6944c6f20d4cd,0x434b9578b5b3db3dc9885cde4f42b6b3,0x103d541438cd47cdaaf3347c94ad052d,0x4f57cd191905cd19f4ff4f219f6f15ad,0x5444fdd447434541477f699cd198d0ff,0x8dc7d4f3d44db3535387ff0f44d0f77f,0x30d05f05fb9b3db3d7acd44e0f87f54a,0x1f663f007f30d889cd05f53966ad013d,0x63938b56553c90ed0a7d0c971fb971f7,0xbcd00195cd00eaa21e01c9888bcd71f,0x698d00f6ba836567616ba6b088c8daa7,0x6cb60a7733732dd6d8d6c8dba76ccd1e,0xb621f601f2dd74b5d4a8d63cd10f662d,0xbb420d95de972d20d0ea0dc1dc948b52,0x6047ad0e80d864f80db920d8811fa0d7,0x7c7f06600ab68888ecd80d20f72f93f6,0x7f07adc90e81fb9d7f0660daf08baf03,0xac94003060aa6bc9888e7f81f6461edc,0xf0aa08818faa058d8ad00d4d074faa0a,0x97cd85de7f0eaa890eaa28f85d0890fa,0x677606bab945f85d35f89838faaaa708,0xbf6ba658f638fba6f7fabd697f66ba4,0xcdb8d68d3ed6c6d0eba60ebab8d672a6,0x71e32dd3368fb8d55f64b18fbaba7668,0xa73408f4bbdd7d6a7f4cb60a2dddb33,0xa0d44c94c9c94c9465f455f64b15f2dd,0x41b84b25fa0da0d74453d2bb7fa0d42e,0xf500bcd19895cd01978f20001390865f,0xf0a2a62bf3b5d83a8d76393019875f78,0x92af91b75f98f5642af7d7965d2af998,0x39dcd39394ed393950b739339139b8f6,0x8915d43790189e8d139390b88fb8f539,0xd679f94797910d0a297989f4d315f78d,0x9bbb52985f10d1792979ebd08d797910,0x959e963de9a2d9b0b4e9a2dc1d1e192b,0xbf089193bf0892221e15985fa2d125fe,0x10190028f019193e23e10c8f89892104,0x9008989198910d2e4d10019198d8f225,0x5f10d38935f01f8989e0f8910dd8f897,0xd7910d79f8f2989a5d8910d895bf8989,0xd10d37b1892975f290e10d2979e8fa5,0x8fe9a2d9b3e19cbd1919c5f29b5fa5d1,0xa2da2d58b1195945f11f590ea2d59e9c,0xdf8d701044f9cd1ef8dde0d5f592b95f,0xdbb440b491dc1d1e45d5f44f2ba5ff8,0x6ba6675b95f91d3465f21f4473d491d2,0x2d36acd0cd625d6b2d39606b2dab62a6,0x29486bf79a0f9ed79796b5b3334ba5fb,0xaad62a0a40a29db4e32909f79798bf16,0xa619f4f8f299bf0a7342a2a62a2a42cd,0x91d19fa3d409f491d4f94f9f94f94442,0xf66f5fa3d8b85f91d91d5434a3d4cd1e,0x2db2d29b2d84f6296b2d62a62a62a655,0x39f5f84fc5f29b2db2d78362988dbadb,0x930d30d3930d3920d20d3920d3920d0e,0x3dd3dd7395395935d3dd3dd593dd30d3,0x3b8d5f59]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 107 = s23_d_7.length := by decide +kernel
def s23_d_8 : List (List Nat) := decSt W_tab 211 [0x1e844f8ed1b,0x1e86b9c02f8,0x1e844f8e40a,0x24fd7181d,0x1e844f8f62c,0x1e845010604,0x1e844ffaa32,0x163946223,0x1e849744559,0x1e844f8e199,0x250671aa0,0x1e844f8e195,0x250666cb3,0x24fd715a9,0x1638d998c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelNA s23_T 8 s23_d_8 := levelStepA_fast (nl := 107) (nx := s23_x_7) (decHints s23_P 625 [0x8b1d0290d290d3290d128ca90d90dab2,0xd038e0d331d101888c0d311708d1d59a,0x331112d061d9a02d3f1d18e1d90d2051,0x2d011518d2d112e3101e13111e211691,0x12819d5a5aab20009d41133112200712,0xbc0d708e3d332db0df2d0255255a25a,0x3d5a255e5d508f0d5529d51d5d05551,0x804d025a25a1239d5a216d0558813d18,0x8834d1826d5a20872d162d010b01d08,0x70d03060d077706f206f201200ab244d,0x6f277759d7da46d7771dbd5d0001050,0x1d3a1da1d4690ea1d7764dda856d0100,0x3d46d529d5331d14b0d66da1da1d555a,0x3a4d4833da1da1d553874d55574869db,0xa7eab9ea3b9ea669b90b982db3d5586d,0x6d96d7759d70cbf0d3e0d1060d92d77e,0x943d3b6d6b4d0eab977a6d1e7374d567,0x6dc9cb52d341d879d0eea32eea77c4dc,0xfb90b905dc9f4d388853deaea384dc9c,0x5d51070d89d051d77755516f3969b916,0xd016fb95557a6d755533976d15d7775e,0x17111551e1311121691775535d398863,0x3d01933d110111bb13d1e1f1d13e2112,0x20117d8b107d1210045d198e6d220005,0x7d29f2691063d06bb4d1994d0219229f,0xa771e35333133340d369355d083d1982,0x656d4bbf5d3302d360a4db3340d340d0,0x47d43be6d40d0a473d337b43d1e386d3,0x9bb06d3e40d67d2a38b3a9d340d357d6,0x2a77df93bf6d40d40d693f925d2a54df,0x9520d7bc4d20d64d3b61d3ec3d6e593d,0x6fb90b96e787d20d2b0b3b45dc3dc3d6,0xd026fb969730d82d0bb16d012d26fb92,0x87d30d2b0b55]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_x_8 := toC16 s23_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_8 : 15 = s23_d_8.length := by decide +kernel
def s23_d_9 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_9 : LevelNA s23_T 9 s23_d_9 := levelStepA_fast (nl := 15) (nx := s23_x_8) (decHints s23_P 26 [0xd6969511d78c0d560d7d1d5888ca5e69,0xe1d751d588821]) s23_cfg s23_l_8 s23_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 10 := lowSearchA s23_B s23_l_9 (by decide +kernel)

def s24_T : Nat := 3233865870742716384
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (12297829382473034410,8,[2,3,1,4]) := mkSliceA (w := 1) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SlicePropA s24_R s24_T (6148914691236517205,8,[1,3,2,4]) := mkSliceA (w := 0) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SlicePropA s24_R s24_T (9838263505978427528,5,[2,3,4]) := mkSliceA (w := 3) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SlicePropA s24_R s24_T (12297641735351828480,5,[2,1,3]) := mkSliceA (w := 17) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SlicePropA s24_R s24_T (12249977906276641280,6,[1,2,4]) := mkSliceA (w := 9) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SlicePropA s24_R s24_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SlicePropA s24_R s24_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SlicePropA s24_R s24_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s24_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SlicePropA s24_R s24_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SlicePropA s24_R s24_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s24_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SlicePropA s24_R s24_T (4919131752989213764,5,[2,3,4]) := mkSliceA (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SlicePropA s24_R s24_T (6124988953138320640,4,[1,2,4]) := mkSliceA (w := 8) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SlicePropA s24_R s24_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_13 : SlicePropA s24_R s24_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_14 : SlicePropA s24_R s24_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceDA := [(12297829382473034410,8,[2,3,1,4]),(6148914691236517205,8,[1,3,2,4]),(9838263505978427528,5,[2,3,4]),(12297641735351828480,5,[2,1,3]),(12249977906276641280,6,[1,2,4]),(18374966859414961920,7,[0,1,2,4]),(17361641481138401520,7,[0,1,3,4]),(18446462603027742720,7,[0,1,2,3]),(18374686483949813760,5,[0,1,2]),(6148820867675914240,5,[1,2,3]),(4919131752989213764,5,[2,3,4]),(6124988953138320640,4,[1,2,4]),(5787213827046133840,4,[1,3,4]),(17294086455919964160,4,[0,1,4]),(17361376567555522560,4,[0,1,3])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_14
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(0,1,3),(2,4,0),(0,6,1)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,2,1),(0,4,3)]),(1,[(0,0,2),(0,0,1),(0,5,3)]),(6,[]),(1,[(0,0,2),(0,0,1),(2,4,0)]),(0,[(0,2,1),(2,4,0)]),(1,[(0,0,2),(0,0,1),(2,5,0)]),(7,[(0,1,2),(0,1,3)]),(0,[(0,2,1),(2,3,0)]),(1,[(0,0,2),(0,0,1),(2,3,0)]),(8,[]),(1,[(0,0,2),(0,0,3),(0,1,3)]),(7,[]),(1,[(0,0,2),(0,0,3),(2,4,0)]),(0,[(0,2,3),(2,4,0)]),(1,[(0,0,2),(0,0,3),(2,5,0)]),(0,[(0,2,3),(2,1,0)]),(1,[(0,0,2),(0,0,3),(2,1,0)]),(0,[(0,1,3),(0,2,4)]),(1,[(0,0,2),(0,1,3),(0,0,5)]),(9,[]),(1,[(0,0,2),(0,1,3),(2,4,0)]),(0,[(0,1,3),(2,2,0)]),(10,[(0,1,2)]),(5,[(2,1,0)]),(0,[(0,1,3),(2,4,0)]),(1,[(0,0,2),(0,1,3),(2,5,0)]),(11,[]),(1,[(0,0,2),(2,4,0),(2,1,0)]),(1,[(0,0,2),(2,4,0),(2,3,0)]),(0,[(2,2,0),(2,1,0)]),(10,[(2,1,0)]),(0,[(2,2,0),(2,3,0)]),(10,[(2,2,0)]),(0,[(2,1,0),(2,3,0)]),(1,[(0,0,2),(2,1,0),(2,3,0)]),(0,[(0,2,1),(0,4,3),(2,5,0)]),(0,[(2,0,0)]),(0,[(0,2,1),(0,4,3),(2,0,0)]),(0,[(0,2,1),(2,4,0),(0,5,3)]),(12,[]),(0,[(0,2,1),(2,4,0),(2,0,0)]),(7,[(0,1,3),(2,4,0)]),(0,[(0,2,1),(2,4,0),(2,3,0)]),(0,[(2,2,0),(2,0,0)]),(7,[(0,1,3),(2,1,0)]),(7,[(0,1,3),(2,2,0)]),(0,[(2,0,0),(2,3,0)]),(0,[(0,2,1),(2,0,0),(2,3,0)]),(0,[(0,2,3),(0,1,3),(2,4,0)]),(10,[]),(0,[(0,1,3),(2,0,0)]),(0,[(0,2,3),(0,1,3),(2,0,0)]),(13,[]),(0,[(0,2,3),(2,4,0),(0,5,1)]),(0,[(0,2,3),(2,4,0),(2,0,0)]),(0,[(0,2,3),(2,4,0),(2,1,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(0,2,3),(2,0,0),(2,1,0)]),(1,[(0,2,1),(2,0,0),(1,5,4)]),(6,[(2,1,0)]),(14,[]),(0,[(0,1,3),(0,2,4),(2,5,0)]),(0,[(0,1,3),(0,2,4),(2,0,0)]),(1,[(0,1,3),(2,2,0)]),(0,[(0,1,3),(2,2,0),(2,0,0)]),(1,[(0,1,3),(2,4,0)]),(0,[(0,1,3),(2,2,0),(2,4,0)]),(6,[(0,2,3),(2,1,0)]),(1,[(0,1,3),(2,0,0),(2,2,0)]),(5,[(2,1,0),(2,2,0)]),(8,[(2,1,0)]),(7,[(2,1,0)]),(1,[(0,1,3),(2,0,0),(2,4,0)]),(8,[(2,2,0)]),(6,[(0,2,3),(2,4,0)]),(0,[(0,1,3),(2,0,0),(2,4,0)]),(1,[(2,2,0),(2,1,0)]),(0,[(2,2,0),(2,0,0),(2,1,0)]),(1,[(2,2,0),(2,3,0)]),(0,[(2,2,0),(2,0,0),(2,3,0)]),(1,[(2,1,0),(2,3,0)]),(0,[(2,2,0),(2,1,0),(2,3,0)]),(6,[(2,1,0),(2,2,0)]),(1,[(2,0,0),(2,2,0),(2,1,0)]),(7,[(2,1,0),(2,2,0)]),(6,[(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,2,0),(2,3,0)]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(6,[(2,2,0),(2,3,0)]),(0,[(2,0,0),(2,1,0),(2,3,0)]),(0,[(0,2,0),(0,4,1)]),(1,[(0,0,2),(0,4,1)]),(5,[(0,1,2)]),(6,[(0,1,2)]),(0,[(0,2,0),(0,4,3)]),(1,[(0,0,2),(0,4,3)]),(7,[(0,1,2)]),(6,[(0,1,3)]),(0,[(0,2,0),(0,2,1)]),(1,[(0,0,2),(0,0,1)]),(0,[(0,2,0),(0,2,3)]),(1,[(0,0,2),(0,0,3)]),(1,[(0,0,2),(0,1,3)]),(0,[(0,2,0),(0,1,3)]),(6,[(0,2,3)]),(0,[(0,2,0),(2,4,0)]),(1,[(0,0,2),(2,4,0)]),(10,[(2,0,0)]),(0,[(0,2,0),(2,1,0)]),(6,[(2,2,0)]),(1,[(0,0,2),(2,1,0)]),(0,[(0,2,0),(2,3,0)]),(6,[(2,3,0)]),(1,[(0,0,2),(2,3,0)]),(0,[(0,2,1),(0,4,0)]),(1,[(0,0,1),(0,4,3)]),(0,[(0,2,1),(0,2,3)]),(0,[(0,2,1),(0,0,3)]),(1,[(0,0,1),(2,4,0)]),(0,[(0,2,1),(2,0,0)]),(5,[(2,2,0)]),(7,[(0,1,3)]),(1,[(0,0,1),(2,3,0)]),(0,[(0,2,3),(0,4,0)]),(0,[(0,2,3),(0,4,1)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,2,3),(0,1,3)]),(1,[(0,0,3),(0,1,3)]),(1,[(0,0,3),(2,4,0)]),(5,[(0,1,3),(2,4,0)]),(0,[(0,2,3),(2,0,0)]),(5,[(0,1,3),(2,2,0)]),(7,[(2,2,0)]),(1,[(0,0,3),(2,1,0)]),(0,[(0,0,1),(0,4,3)]),(1,[(0,2,1)]),(0,[(0,0,1),(2,2,0)]),(1,[(0,2,1),(2,0,0)]),(0,[(0,0,1),(2,4,0)]),(0,[(0,0,1),(2,3,0)]),(0,[(0,0,3),(0,1,3)]),(10,[(0,0,2)]),(0,[(0,0,3),(2,2,0)]),(1,[(0,2,3),(2,0,0)]),(0,[(0,0,3),(2,4,0)]),(0,[(0,0,3),(2,1,0)]),(1,[(0,1,3),(2,0,0)]),(1,[(0,1,3),(0,0,4)]),(0,[(0,1,3),(0,0,4)]),(1,[(0,1,3)]),(1,[(2,2,0)]),(1,[(2,1,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,0,0),(2,3,0)]),(0,[(0,2,0)]),(1,[(0,0,2)]),(1,[(0,0,1)]),(0,[(0,2,3)]),(1,[(0,0,3)]),(0,[(0,0,3)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(0,[(2,3,0)]),(1,[(2,3,0)])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[[]],[5,6,8,9,10,12,14,21,22,26,27,29],[0,1,2,3,4,18,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,64,256,512,1024,4096,16384,2097152,4194304,67108864,134217728,536870912]
def s24_QM : List Nat := [1,2,4,8,16,262144,1048576,16777216,33554432,268435456,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 172 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[16,56,6,9,5,18,30,59,66,2,67,78,3,26,1,29],[37,39,111,4,99,114,77,127,172,57,80,175,178,100,103,104],[116,119,139,7,28,157,174,43,176,72,87,11,20,173,177,179],[180,14,22,24,33,46,50,83,85,208,220,36,38,76,97,101],[181,183,184,189,191,199,201,202,126,209,212,217,137,219,226,230],[232,105,182,107,185,186,187,109,188,190,112,195,196,197,198,115],[118,205,207,133,210,211,215,216,218,224,225,227,229,231,153,234],[235,236,165,74,81,89,91,92,95,192,113,194,200,203,204,206],[221,222,223,233,237,156,238,240,243,244,245,246,247,248,249,162],[31,40,53,63,71,73,79,82,84,86,88,94,96,110,193,125],[135,213,214,141,143,145,146,147,148,149,228,151,152,155,239,241],[242,158,160,161,167,168,169,170,0,8,10,12,13,15,17,19],[21,23,25,27,32,34,35,41,42,44,45,47,48,49,51,52],[54,55,58,60,61,62,64,65,68,69,70,75,90,93,98,102],[106,108,117,120,121,122,123,124,128,129,130,131,132,134,136,138],[140,142,144,150,154,159,163,164,166,171]]
def s24_d_4 : List (List Nat) := decSt W_tab 211 [0xecdbdadd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelNA s24_T 4 s24_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelNA_nil s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 1 = s24_d_4.length := by decide +kernel
def s24_d_5 : List (List Nat) := decSt W_tab 211 [0x1250db5b6d5,0x49e8ecc56,0x1250db5a318,0x49e8ecc82,0x1ac587b09,0x164b3c3fc,0x1df508389]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelNA s24_T 5 s24_d_5 := levelStepA_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 3 [0x9d0a0a]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 7 = s24_d_5.length := by decide +kernel
def s24_d_6 : List (List Nat) := decSt W_tab 211 [0x1e844f90ee6,0x1e844f8e1cc,0x1e8450f4ca2,0x1250dc9e782,0x128bf68de62,0x1e844f8e1e3,0x1e84510a874,0x1e7ce5c9355,0x1e845120fc8,0x1e844fcf52a,0x1e845046e1c,0x125111b1334,0x128bf7bd508,0x1e8450be730,0x1e845046e55,0x1e7ddfdde27,0x128bf68f157,0x128bf81f239,0x128bf68c425,0x128bf745083,0x1250dbf08fd,0x1e844f8e1ee,0x1e844f8e1f7,0x1e7ce46f30e,0x1250db5a30d,0x1e7d7cba488,0x125173a5487,0xc340ccebfa,0x1e844f8e1e4,0x1e845120446,0x1e84482ad37,0x1e844f8e1c0,0x1e844f8e1d5,0x1e8446ba31b,0x1250db5950a,0x1e847c7a51f,0x1251111970e,0x1249aecd5b1,0x128bf68c44d,0x128bf7bc986,0x128beec7277,0x1e844f8e238,0x1e844f8e21a,0x1e8446bd216,0x1e7ce471406,0x1e854192011,0x1e7ddf46201,0x1e767cfa0a4,0x1e8450677cd,0x1e844f8e1b0,0x1e89090764f,0x1e844faf1f7,0x125146da150,0x1250db595dd,0x128bf6f8f24,0x128bf68c41d,0x1e891af2465,0x1e844faf1ff,0x1e7d3e0433b,0x1e7ce46ec76,0x1e84975aa40,0x128bf68c455,0x128bf81e6b7,0x128bef28fa8,0x128bf765a3e,0x128bf68c421,0x128bedb7d4e,0x1250db58cd7,0x1680a6231,0x1638fa9ea,0x163004f93,0x1e759d58fd9,0x12499443fd8,0xc338fb98a8,0x250fd400e,0x164b3c3f1,0xee8f06b3,0x786790fe]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelNA s24_T 6 s24_d_6 := levelStepA_fast (nl := 7) (nx := s24_x_5) (decHints s24_P 177 [0xbbb98888888880b48192840a8490a869,0x8888caeab9d50d8b008b0d4088881b08,0x198fa490ad198888887b598c0d50dea0,0x881ca9ad3a5988cb41d885ad598882ad,0xd188b6d31de0ddadc0ddbd0d3abad198,0x76888881b29ab1aca0bd3a598b180900,0x78cb291be960dd6d06e6d88851d60dab,0xd4a07d76098bb51d888881b2a60df6d0,0xa4a27d039637dfbe94a17d29ab0988e4,0x4a47d06b78db2]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_6 : 78 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := decSt W_tab 211 [0x19270d92b85ff,0x1e844f8fa4b,0x19270d92b87a5,0x1e844f8fbf1,0x19270d923ffcc,0x1e844fd0091,0x19270d932f1d2,0x1e8450bf297,0x192748ad533e9,0x128bf68cf8c,0x19270d92b6d68,0x1e844f8e1b4,0x1e845046e12,0x1e7ce5058f3,0x1250dbf08f2,0x19270d9240cfc,0x19270d9241048,0x1e844f8fd97,0x19270d932e8c1,0x19270deb949b3,0x19270d923f454,0x1e844f8e1a3,0x1e844fcf50f,0x1e8446d9e00,0x1250db78fef,0x19270d93300a8,0x19270d933024e,0x19270dfd809eb,0x128bf68d89d,0x19270d932e693,0x1e844f8e1dc,0x1e8450be715,0x1e8447c9006,0x1e7ce57d1f6,0x19270dfd80e0a,0x19270dfe5890b,0x1e84506754c,0x19270dfd7f558,0x1e845010885,0x1e844f8e1a4,0x125146b90fd,0x19270deb9619a,0x19270dec6daf5,0x128bf6f8ca3,0x19270deb94742,0x1e844ffacb3,0x1e844f8e1ac,0x1e7d3de32e8,0x192748ad52867,0x1e8497447da,0x1e8497399ed,0x128bf68e008,0x128bf7657bd,0x128bf68c40a,0x16808ffcb,0x1680851de,0x1638d9997,0x1e8446b9add,0x1e7ce46dccd,0x1250db58ccc,0x250687d06,0x24fd925fc,0x1638fa9df,0x24f49cba5,0x163004f88,0xecdb924a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelNA s24_T 7 s24_d_7 := levelStepA_fast (nl := 78) (nx := s24_x_6) (decHints s24_P 1099 [0x50d61dc950a1b61d6961d69198861d49,0xa20a1b71d6971d69198871d493ac95a8,0xd4323c9192d4946a70d7a860d71d00d6,0x81d4bc9c980d35a2c93234b5a192d492,0x1b2db9b2d493536a1b2d494991dc95a8,0xae2d7a8c2db2d2b80d37a56a03532b7a,0xbf2d57d457d4592b80d500d200af2d46,0x5da9813d8bc9b1d7a922c9c9003df2d0,0x35d267d1d930969191925d823d131c91,0xd090923d33b2b81d090925d0923d23d5,0x8b13c1d394a6ea11149491e131311833,0xa070d8873d73d473d4c0d0ec92853d09,0x983db9590e6a5d1d8a0b33d73d3e2d78,0x1d9a0b43d83d391d299a03a8883d83db,0xadbd0e4b694b69190ba0b45acbd61d4d,0xfbdb92520ebd449008845dba1e080d30,0x9355d2669191977d30d30d121253290a,0x175d693d63b21e6a2d77d0e30d565d18,0xd6a3d6126639e1d09ea1494911211214,0x7f929f1d0e02dfa02dfad0d5a5a35a11,0x98bb9590cd000512df90b93d02d2f9f9,0x71d49080b75d6b20091d293a1cd0e8bb,0x3db94b3d459170a4cd403cd2b497a2cd,0x88c3db3d001a1d2002210700d8b3db,0x1992a7d397d53969191987d40d40d151,0x398e3d390b5c3d39396cdd2d87d0e40d,0x2d3915d3d6e1d094a149491151015111,0xcd7f1d0e42dfa42dfad0d7a7a37a3983,0xfb4fb4fb0002aa0b0be3d42d522d2987,0x19b7d074080bf3d2b500e2d770d8cd0e,0x1eac7d719cd00a9821db7d1e010aa969,0x609a5dc7d3609093921d0949195d1acd,0x4d77a5dd7d31e7d7d57372717691914d,0xb909a814de7d300993a9ab959e7d0052,0x2df7d003200323007900da9459f7d029,0x9108d28d1bcd3914a808d9b18b00a986,0x69193972d0944d18d362d0e09621d094,0xd2944d38d334d2e2938d32922959b129,0x72d48d30008970d8a4c0d48d00022954,0x3979e9164d39d3d1e1d8b5bb018b08a8,0x96e982dca2663962d0921d397949164d,0xb7aa22dd9f1daacbfad0d1aa97a93a93,0x703dccd0eb0d4b0d459abf92a82d1a26,0xd1e07903da945958d0088b5d6b000b1d,0xca0e79260797794d5d59bb00a9894d58,0xb4d797964d7968e5d79687974d79c1d8,0xdca792666e994d66ca8ca64d7966e979,0x7f92e1a77a97a97a9a976678de9f5db4,0xd55e0f9788d2a0be5d1a1a277f92a84d,0xd10d10d22e0c4d15d000e10d86d10d10,0x9d97d9fadad0dd91e0930088dc4d0b68,0x1e62806dd91e5dd932dd9a3de0d0ed92,0x904d8953d831d0e89089789498dc0d5b,0xe990992999b95959991e3950b06d8918,0x9dcdd96e09816d9919911d9963d841d0,0x10951d6b82de0dd9e0dd9e4dd951dd9d,0x8989a8d5b6e646de4d36d51de0dd938b,0x31d892616e972de9831da8d89e989d4d,0x9e999f4d9999b8d996e3956de936dd4d,0x946df4d41d9953918e914de9841db8d9,0xdf0d8a78a78a8a7f9f97f97f977756de,0x2a1b06df0df0d27372a52d2af0db6df0,0xa299a299a9a29aaaa29aa29aa0e2966d,0x1d01d5293292a12d2a01da6d01d01d9,0x5dd1d0e20d96d20d20dce066d2a1b16d,0x66d05d1b26d20d20d50200]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_7 : 66 = s24_d_7.length := by decide +kernel
def s24_d_8 : List (List Nat) := decSt W_tab 211 [0x1e844f8ed1b,0x1e844f8e40a,0x1e844f8f62c,0x1e845010604,0x1e844ffaa32,0x1e849744559,0x16808fd4a,0x1e844f8e199,0x250671aa0,0x250666cb3,0x24fd715a9,0x1638d998c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelNA s24_T 8 s24_d_8 := levelStepA_fast (nl := 66) (nx := s24_x_7) (decHints s24_P 478 [0x80a4914913ecd31376d116976d698191,0xd1c9880d1e3184a1800d33356a8ea2c9,0x4694694194d2d6ac2dc933a1d18a2d76,0x221800d50803d35a50de2d44284fcd3e,0x2233d5a35d1815d441e20c1d22113d2,0x91490dd1a4da4db91169a4d69819143d,0xd5550113d184a20b1d63d37a3a53d554,0x593d065d7a55d18e1da4d1545d5550d1,0xd1d22331750d75d4422333694191e45,0x5922d02233d3d7812d442222e3508a3d,0x331293a97d55b9fb333690b1959c8db9,0x8f3dc8d6b5e3d53e32011da7d5550c1d,0x5545226941944d5d1e45552d03304d29,0x5e3d5223011d05545d52210b1d0a980d,0x28444d5d1e455220095da9821d442225,0x28d034da9824d4422014d220a5da981d,0x5e1d8d2e151112111311169119191122,0x3b21d09f3d0912d1155d11135d111a1d,0xd1391618b11e8d154d3972d644d8b116,0x8d119163b85d0932d09c3d49149149e8,0x933d1edafadada6e374d39b5d682d09d,0xaa84df91b44ddada193f93b95daa65df,0x4192052d093d8ac2d44498d1e46e294d,0xb91dd59f8db96b6e5c5d084d8a1b72d4,0x9a1b54df8d59195022d043d9ad2db959,0xc5d094d]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
def s24_x_8 := toC16 s24_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_8 : 12 = s24_d_8.length := by decide +kernel
def s24_d_9 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_9 : LevelNA s24_T 9 s24_d_9 := levelStepA_fast (nl := 12) (nx := s24_x_8) (decHints s24_P 28 [0x92860d300d33a5ea250d30a4e8691919,0x91d5a2d281d3870d191]) s24_cfg s24_l_8 s24_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 10 := lowSearchA s24_B s24_l_9 (by decide +kernel)

def s25_T : Nat := 4390161828344036588
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceDA := [(18446462603027742720,7,[0,1,2,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[2,3,5,12,14,15,21,22,23,26,28],[0,1,4,20,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,4096,16384,32768,2097152,4194304,8388608,67108864,268435456]
def s25_QM : List Nat := [1,2,16,1048576,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 1 63 11 6 64 (ofL [18300341342965825,1]) (ofL [1152921504606846975,63]) s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelNA s25_T 7 s25_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x13fe0]) s25_cfg (LevelNA_nil s25_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 8 := lowSearchA s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 7704232820334063342
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,23,31),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceDA := [(18374966859414961920,8,[0,1,2,4])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[1,2,15,19,22,23,27,29],[0,18,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,32768,524288,4194304,8388608,134217728,536870912]
def s26_QM : List Nat := [1,262144,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 15 8 4 16 286331153 4294967295 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_8 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelNA s26_T 8 s26_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x13fe0]) s26_cfg (LevelNA_nil s26_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 9 := lowSearchA s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 3237243703608016895
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,17,21),(3,22,30),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s27_B s20_B s20_L (by decide +kernel)
def s27_Z : List SliceDA := [(12297829382473034410,7,[1,2,3,4])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[],[0,1,14,18,21,22,23,26,29],[16,17,20,28,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [1,2,16384,262144,2097152,4194304,8388608,67108864,536870912]
def s27_QM : List Nat := [65536,131072,1048576,268435456,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 1 63 9 6 64 285942833483841 18014398509481983 s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := decSt W_tab 211 [0x25067181f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelNA s27_T 7 s27_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x14fe0]) s27_cfg (LevelNA_nil s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 8 := lowSearchA s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 4091801500094365576
def s28_R : List Nat := [0,1,2,3,4,5]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,8,24),(5,6,38)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (5787213825698693120,5,[1,3,4]) := mkSliceA (w := 36) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SlicePropA s28_R s28_T (14757395255531667456,7,[0,2,3,4]) := mkSliceA (w := 34) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SlicePropA s28_R s28_T (17361376567555522560,7,[0,3,1,5]) := mkSliceA (w := 20) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SlicePropA s28_R s28_T (12297829379609722880,8,[1,3,2,4]) := mkSliceA (w := 33) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SlicePropA s28_R s28_T (12249977903424471040,6,[1,2,4]) := mkSliceA (w := 41) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SlicePropA s28_R s28_T (4629771061636907072,5,[3,5,4]) := mkSliceA (w := 6) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SlicePropA s28_R s28_T (18374966855136706560,7,[0,2,1,4]) := mkSliceA (w := 40) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SlicePropA s28_R s28_T (6148914691236517205,9,[2,3,1,5,4]) := mkSliceA (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SlicePropA s28_R s28_T (5787125522518507520,5,[3,1,5]) := mkSliceA (w := 20) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SlicePropA s28_R s28_T (11574251045037015040,5,[1,3,5]) := mkSliceA (w := 21) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SlicePropA s28_R s28_T (18446462603027742720,9,[0,2,1,3,5]) := mkSliceA (w := 16) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SlicePropA s28_R s28_T (12249977906276641280,7,[1,2,5,4]) := mkSliceA (w := 9) s28_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SlicePropA s28_R s28_T (14757395258967641292,10,[0,2,3,5,4]) := mkSliceA (w := 2) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SlicePropA s28_R s28_T (12249790989299875840,5,[1,2,5]) := mkSliceA (w := 25) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SlicePropA s28_R s28_T (6148914689804861440,8,[2,3,1,4]) := mkSliceA (w := 32) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SlicePropA s28_R s28_T (18446744069414584320,10,[0,2,1,3,4]) := mkSliceA (w := 32) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SlicePropA s28_R s28_T (12297641732488560640,5,[1,2,3]) := mkSliceA (w := 49) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SlicePropA s28_R s28_T (17361641481138401520,8,[0,3,1,5,4]) := mkSliceA (w := 4) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_18 : SlicePropA s28_R s28_T (4919056694140731392,5,[2,3,5]) := mkSliceA (w := 18) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_19 : SlicePropA s28_R s28_T (18446462598732840960,7,[0,2,1,3]) := mkSliceA (w := 48) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_20 : SlicePropA s28_R s28_T (18374686479671623680,5,[0,2,1]) := mkSliceA (w := 56) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_21 : SlicePropA s28_R s28_T (11574427651397386240,5,[1,3,4]) := mkSliceA (w := 37) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_22 : SlicePropA s28_R s28_T (12297829382473034410,9,[1,3,2,5,4]) := mkSliceA (w := 1) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_23 : SlicePropA s28_R s28_T (18374966859414961920,8,[0,2,1,5,4]) := mkSliceA (w := 8) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_24 : SlicePropA s28_R s28_T (6148820866244280320,5,[2,1,3]) := mkSliceA (w := 48) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_25 : SlicePropA s28_R s28_T (13889101254044418048,5,[0,3,5]) := mkSliceA (w := 22) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_26 : SlicePropA s28_R s28_T (4919131752989213764,8,[2,3,5,4]) := mkSliceA (w := 2) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_27 : SlicePropA s28_R s28_T (14757170082422194176,7,[0,2,3,5]) := mkSliceA (w := 18) s28_B s16_B s16_L (by decide +kernel)
def s28_Z : List SliceDA := [(5787213825698693120,5,[1,3,4]),(14757395255531667456,7,[0,2,3,4]),(17361376567555522560,7,[0,3,1,5]),(12297829379609722880,8,[1,3,2,4]),(12249977903424471040,6,[1,2,4]),(4629771061636907072,5,[3,5,4]),(18374966855136706560,7,[0,2,1,4]),(6148914691236517205,9,[2,3,1,5,4]),(5787125522518507520,5,[3,1,5]),(11574251045037015040,5,[1,3,5]),(18446462603027742720,9,[0,2,1,3,5]),(12249977906276641280,7,[1,2,5,4]),(14757395258967641292,10,[0,2,3,5,4]),(12249790989299875840,5,[1,2,5]),(6148914689804861440,8,[2,3,1,4]),(18446744069414584320,10,[0,2,1,3,4]),(12297641732488560640,5,[1,2,3]),(17361641481138401520,8,[0,3,1,5,4]),(4919056694140731392,5,[2,3,5]),(18446462598732840960,7,[0,2,1,3]),(18374686479671623680,5,[0,2,1]),(11574427651397386240,5,[1,3,4]),(12297829382473034410,9,[1,3,2,5,4]),(18374966859414961920,8,[0,2,1,5,4]),(6148820866244280320,5,[2,1,3]),(13889101254044418048,5,[0,3,5]),(4919131752989213764,8,[2,3,5,4]),(14757170082422194176,7,[0,2,3,5])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_27
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(1,0,1),(0,1,2)]),(1,[(1,0,1),(0,1,3)]),(1,[(1,0,1),(2,4,0)]),(1,[(1,0,1),(2,3,0)]),(0,[(2,0,0)]),(2,[(1,0,3),(0,2,4),(2,5,0)]),(2,[(1,0,3),(0,2,4),(2,1,0)]),(2,[(1,0,3),(0,2,4),(2,3,0)]),(0,[(2,2,0)]),(0,[]),(0,[(2,1,0)]),(3,[]),(4,[]),(5,[]),(6,[(1,0,1),(0,2,4),(2,5,0)]),(7,[(0,0,3),(0,2,5),(2,6,0)]),(8,[(0,1,2),(2,3,0)]),(1,[(1,0,1),(0,2,3)]),(9,[]),(7,[(0,0,3),(0,2,5),(0,1,4),(2,6,0)]),(7,[(0,0,3),(0,2,5),(2,6,0),(2,1,0)]),(10,[(0,1,3),(1,0,5),(0,1,4),(2,5,0)]),(10,[(0,1,3),(1,0,5),(0,1,4),(2,7,0)]),(11,[(0,1,2),(0,4,3)]),(11,[(0,1,3),(0,1,2)]),(1,[(1,0,1)]),(12,[(0,1,2),(0,5,4),(0,1,3),(1,0,7)]),(13,[(0,1,2)]),(3,[(0,2,1),(0,4,3),(2,5,0)]),(2,[(2,3,0)]),(12,[(0,1,3),(1,0,5),(0,5,2)]),(12,[(0,1,2),(0,1,3),(1,0,6)]),(11,[(0,1,2),(2,0,0)]),(14,[]),(15,[(0,1,3),(1,0,1),(0,2,6),(0,7,5)]),(12,[(0,1,2),(0,1,3),(1,0,6),(1,7,5)]),(11,[(0,1,2),(1,0,1)]),(12,[(0,1,2),(0,1,3),(1,0,6),(0,6,4)]),(16,[]),(12,[(0,1,2),(0,1,3),(1,0,6),(2,7,0)]),(7,[(0,0,1),(0,0,3),(0,2,6),(2,7,0)]),(11,[(0,1,2),(2,1,0)]),(4,[(2,1,0)]),(12,[(0,1,2),(0,1,3),(1,0,6),(2,5,0)]),(11,[(0,1,2),(2,4,0)]),(12,[(0,1,2),(0,1,3),(1,0,6),(2,4,0)]),(7,[(0,0,1),(0,0,3),(2,5,0)]),(2,[(1,0,3),(2,1,0)]),(2,[(1,0,3),(2,3,0)]),(2,[(2,1,0)]),(15,[]),(2,[]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,3,0)]),(3,[(0,2,1),(2,4,0),(0,5,3)]),(10,[(0,1,3),(0,1,4),(2,5,0),(0,7,0)]),(3,[(0,2,1),(2,4,0),(2,3,0)]),(2,[(2,3,0),(2,1,0)]),(10,[(0,1,3),(0,1,4),(2,6,0),(0,7,0)]),(12,[(0,1,4),(0,1,3),(1,0,6),(0,6,2)]),(2,[(1,0,3),(0,2,4),(0,3,1)]),(12,[(0,1,4),(0,1,3),(1,0,6),(0,2,4)]),(12,[(0,1,4),(0,1,3),(1,0,6),(2,7,0)]),(10,[(0,1,4),(1,0,5),(0,2,6),(2,7,0)]),(7,[(0,0,4),(0,0,3),(0,2,6),(2,7,0)]),(10,[(0,1,4),(1,0,5),(0,2,6),(2,5,0)]),(12,[(0,1,4),(0,1,3),(1,0,6),(2,2,0)]),(12,[(0,1,3),(1,0,5),(0,2,4)]),(12,[(0,1,3),(1,0,5),(2,2,0)]),(7,[(0,0,3),(0,2,5),(0,6,1)]),(12,[(0,1,3),(1,0,5),(1,6,1),(0,7,2)]),(12,[(0,1,3),(1,0,5),(1,6,1),(0,2,4)]),(17,[(1,0,3),(0,2,5),(2,6,0)]),(12,[(0,1,3),(1,0,5),(1,6,1),(2,2,0)]),(12,[(0,1,3),(1,0,5),(0,5,2),(0,7,4)]),(12,[(0,1,3),(1,0,5),(0,5,2),(2,1,0)]),(12,[(0,1,3),(1,0,5),(0,5,2),(2,4,0)]),(7,[(0,0,3),(0,2,5),(0,6,4)]),(12,[(0,1,3),(1,0,5),(0,5,4),(0,2,4)]),(0,[(0,0,2)]),(12,[(0,1,3),(1,0,5),(0,5,4),(2,2,0)]),(12,[(0,1,3),(1,0,5),(0,5,2),(2,6,0)]),(18,[(0,0,2)]),(12,[(0,1,3),(1,0,5),(0,5,4),(2,6,0)]),(19,[(1,0,1),(0,2,4),(2,1,0)]),(12,[(0,1,3),(1,0,5),(0,2,4),(0,5,7)]),(12,[(0,1,3),(1,0,5),(0,2,4),(0,1,7)]),(12,[(0,1,3),(1,0,5),(0,2,4),(2,6,0)]),(12,[(0,1,3),(1,0,5),(0,2,4),(2,1,0)]),(12,[(0,1,3),(1,0,5),(0,2,4),(2,7,0)]),(7,[(0,0,3),(0,2,5),(2,6,0),(0,7,0)]),(12,[(0,1,3),(1,0,5),(2,5,0)]),(1,[(1,0,1),(2,1,0)]),(12,[(0,1,3),(1,0,5),(2,6,0),(2,1,0)]),(1,[(1,0,1),(2,2,0)]),(12,[(0,1,3),(1,0,5),(2,6,0),(2,2,0)]),(12,[(0,1,3),(1,0,5),(2,6,0),(2,4,0)]),(12,[(0,1,3),(1,0,5),(2,1,0),(2,2,0)]),(12,[(0,1,3),(1,0,5),(2,2,0),(2,4,0)]),(2,[(1,0,3),(0,3,1)]),(8,[]),(3,[(0,1,3),(0,2,4),(2,5,0)]),(20,[]),(12,[(0,1,3),(0,2,4),(2,6,0),(1,7,1),(0,8,2)]),(12,[(0,1,2),(1,0,5),(0,5,4),(0,1,3)]),(18,[]),(21,[]),(17,[(1,0,1),(2,1,0)]),(12,[(0,1,2),(1,0,5),(0,1,3),(2,5,0)]),(22,[(0,2,1),(0,2,3),(2,5,0)]),(12,[(0,1,2),(1,0,5),(0,1,3),(2,7,0)]),(12,[(0,1,2),(1,0,5),(0,1,3),(2,4,0)]),(10,[(0,1,3),(1,0,5),(2,5,0)]),(12,[]),(12,[(0,1,2),(0,5,4),(1,0,6),(0,1,3)]),(7,[]),(12,[(0,1,2),(0,5,4),(0,1,3),(2,0,0)]),(12,[(0,1,2),(0,5,4),(0,1,3),(2,6,0)]),(15,[(0,3,4),(0,1,5),(2,6,0)]),(12,[(0,1,2),(0,5,4),(0,1,3),(2,7,0)]),(15,[(0,3,4),(0,1,5),(2,1,0)]),(12,[(0,1,2),(0,5,4),(0,1,3),(2,2,0)]),(6,[]),(22,[]),(12,[(0,2,4),(0,1,5),(2,6,0)]),(12,[(0,1,2),(0,1,3),(1,0,6),(2,6,0)]),(23,[(0,1,3),(2,1,0)]),(12,[(0,1,2),(0,1,3),(1,6,2),(2,5,0)]),(12,[(0,1,2),(0,1,3),(1,6,2),(2,4,0)]),(19,[]),(19,[(2,1,0)]),(23,[(0,1,3),(2,5,0)]),(17,[]),(7,[(0,0,1),(0,0,3),(0,1,4)]),(12,[(0,1,2),(0,1,3),(0,2,4),(2,5,0)]),(6,[(2,1,0)]),(15,[(0,3,4),(2,1,0)]),(12,[(0,1,2),(0,1,3),(0,2,4),(2,6,0)]),(12,[(0,1,2),(0,1,3),(0,2,4),(2,7,0)]),(12,[(0,1,2),(0,1,3),(2,0,0),(2,5,0)]),(17,[(2,1,0)]),(12,[(0,1,2),(0,1,3),(2,0,0),(2,6,0)]),(12,[(0,1,2),(0,1,3),(2,0,0),(2,4,0)]),(24,[]),(15,[(0,1,3),(1,0,5),(2,5,0)]),(7,[(0,0,1),(0,0,3),(2,1,0)]),(12,[(0,1,2),(0,1,3),(2,5,0),(0,7,0)]),(12,[(0,1,2),(0,1,3),(2,5,0),(0,7,4)]),(12,[(0,1,2),(0,1,3),(2,5,0),(2,6,0)]),(12,[(0,1,2),(0,1,3),(2,5,0),(2,2,0)]),(12,[(0,1,2),(0,1,3),(2,5,0),(2,4,0)]),(15,[(2,1,0),(2,3,0)]),(15,[(2,1,0),(2,4,0)]),(12,[(0,1,2),(0,1,3),(2,6,0),(0,7,0)]),(12,[(0,1,2),(0,1,3),(2,6,0),(2,2,0)]),(12,[(0,1,2),(0,1,3),(2,6,0),(2,4,0)]),(12,[(0,1,2),(0,1,3),(2,2,0),(2,4,0)]),(10,[(0,1,3),(2,5,0)]),(7,[(0,1,4),(2,5,0)]),(13,[(2,1,0)]),(10,[(0,1,3),(2,5,0),(0,6,0)]),(12,[(0,1,4),(0,1,3),(1,0,6)]),(10,[(0,1,4),(1,0,5),(0,5,3)]),(12,[(0,1,4),(0,1,3),(1,0,6),(2,6,0)]),(10,[(0,1,4),(1,0,5),(2,5,0)]),(10,[(0,1,4),(2,5,0)]),(12,[(0,1,4),(0,1,3),(1,6,2),(0,7,4)]),(2,[(1,3,1)]),(12,[(0,1,4),(0,1,3),(0,2,4),(2,0,0)]),(12,[(0,1,4),(0,1,3),(0,2,4),(2,6,0)]),(12,[(0,1,4),(0,1,3),(0,2,4),(2,7,0)]),(12,[(0,1,4),(0,1,3),(0,2,4),(2,2,0)]),(12,[(0,1,4),(0,1,3),(2,0,0),(2,6,0)]),(10,[(0,1,4),(2,0,0),(2,5,0)]),(7,[(0,0,4),(0,0,3),(2,1,0)]),(12,[(0,1,4),(0,1,3),(2,0,0),(2,2,0)]),(12,[(0,1,4),(0,1,3),(2,6,0),(0,7,0)]),(2,[(2,3,0),(0,4,0)]),(10,[(0,1,4),(2,5,0),(0,6,0)]),(10,[(0,1,4),(2,5,0),(2,3,0)]),(12,[(0,1,4),(0,1,3),(2,6,0),(2,2,0)]),(12,[(0,1,3),(1,0,5),(0,6,1)]),(12,[(0,1,3),(1,0,5)]),(12,[(0,1,3),(1,0,5),(1,6,1)]),(12,[(0,1,3),(1,0,5),(0,6,2)]),(12,[(0,1,3),(1,0,5),(0,5,4)]),(12,[(0,1,3),(1,0,5),(0,6,4)]),(12,[(0,1,3),(1,0,5),(2,6,0)]),(12,[(0,1,3),(1,0,5),(2,1,0)]),(12,[(0,1,3),(1,0,5),(2,4,0)]),(12,[(0,1,3),(1,0,5),(0,5,2),(2,7,0)]),(12,[(0,1,3),(1,0,5),(0,5,4),(2,7,0)]),(19,[(1,0,1),(2,1,0)]),(22,[(0,2,3),(0,5,4),(2,6,0)]),(12,[(0,1,3),(1,0,5),(0,2,4),(2,5,0)]),(7,[(0,0,3),(2,1,0)]),(12,[(0,1,3),(1,0,5),(2,5,0),(2,2,0)]),(12,[(0,1,3),(1,0,5),(2,5,0),(2,4,0)]),(22,[(0,2,3),(2,5,0),(2,4,0)]),(12,[(0,1,3),(1,5,2),(0,6,4),(0,1,7)]),(12,[(0,1,3),(1,5,2),(0,6,4),(2,7,0)]),(12,[(0,1,3),(0,2,4),(0,5,6),(1,5,6)]),(2,[(0,3,1)]),(12,[(0,1,3),(0,2,4),(1,5,6),(0,1,6)]),(12,[(0,1,3),(0,2,4),(0,1,6),(1,0,7)]),(7,[(0,0,3),(0,1,4),(0,0,6)]),(12,[(0,1,3),(0,2,4),(0,1,6),(2,0,0)]),(12,[(0,1,3),(0,2,4),(0,1,6),(2,7,0)]),(12,[(0,1,3),(0,2,4),(0,1,6),(2,5,0)]),(12,[(0,1,3),(0,2,4),(0,1,6),(2,6,0)]),(12,[(0,1,3),(0,2,4),(0,1,6),(2,2,0)]),(12,[(0,1,3),(0,2,4),(2,0,0),(2,5,0)]),(12,[(0,1,3),(0,2,4),(2,0,0),(2,1,0)]),(7,[(0,0,3),(0,1,4),(2,6,0)]),(12,[(0,1,3),(0,2,4),(2,0,0),(2,6,0)]),(7,[(0,0,3),(0,1,4),(2,1,0)]),(12,[(0,1,3),(0,2,4),(2,5,0),(0,7,0)]),(12,[(0,1,3),(0,2,4),(2,5,0),(2,6,0)]),(15,[(0,3,4),(2,1,0),(2,5,0)]),(12,[(0,1,3),(0,2,4),(2,5,0),(2,2,0)]),(12,[(0,1,3),(0,2,4),(2,1,0),(2,6,0)]),(12,[(0,1,3),(0,2,4),(2,1,0),(2,2,0)]),(12,[(0,1,3),(0,2,4),(2,6,0),(1,7,1)]),(12,[(0,1,3),(0,2,4),(2,6,0),(2,2,0)]),(12,[(0,1,3),(2,0,0),(2,5,0),(2,2,0)]),(12,[(0,1,3),(2,0,0),(2,5,0),(2,4,0)]),(12,[(0,1,3),(2,0,0),(2,1,0),(2,2,0)]),(7,[(0,0,3),(2,1,0),(2,4,0)]),(12,[(0,1,3),(2,0,0),(2,2,0),(2,4,0)]),(7,[(0,0,3),(2,1,0),(1,6,4)]),(12,[(0,1,3),(2,5,0),(0,6,0),(2,2,0)]),(12,[(0,1,3),(2,5,0),(0,6,0),(2,4,0)]),(12,[(0,1,3),(2,5,0),(1,6,2),(0,7,4)]),(15,[(2,4,0),(2,1,0),(0,1,3)]),(12,[(0,1,3),(2,5,0),(2,2,0),(1,7,1)]),(12,[(0,1,3),(2,5,0),(2,2,0),(1,7,4)]),(12,[(0,1,3),(2,5,0),(2,2,0),(2,4,0)]),(15,[(2,1,0),(2,3,0),(2,4,0)]),(11,[]),(15,[(0,3,4),(2,0,0),(2,5,0)]),(15,[(0,3,4),(2,0,0),(2,1,0),(2,5,0)]),(12,[(0,2,4),(2,0,0),(2,1,0),(2,5,0)]),(13,[]),(7,[(0,1,4),(2,0,0),(2,5,0)]),(12,[(0,2,4),(2,1,0),(2,5,0),(2,2,0)]),(23,[(2,1,0)]),(15,[(0,3,4),(2,1,0),(2,5,0),(2,3,0)]),(12,[(0,2,4),(2,5,0),(1,6,1),(0,7,2)]),(12,[(0,2,4),(2,5,0),(1,6,1),(0,7,3)]),(12,[(2,0,0),(2,1,0),(2,2,0),(2,4,0)]),(15,[(2,0,0),(2,1,0),(2,3,0),(2,4,0)]),(12,[(2,1,0),(1,5,2),(0,6,4),(2,7,0)]),(15,[(2,1,0),(1,5,3),(0,6,4),(2,7,0)]),(2,[(2,1,0),(0,4,0)]),(12,[(2,2,0),(1,5,1),(0,6,3),(2,7,0)]),(12,[(0,1,2),(1,0,5),(0,5,4)]),(15,[(0,1,3),(1,0,5),(0,5,4)]),(12,[(0,1,2),(1,0,5),(0,1,3)]),(12,[(0,1,2),(1,0,5),(2,5,0)]),(7,[(0,0,1),(2,5,0)]),(22,[(0,2,1),(2,5,0)]),(11,[(2,1,0)]),(12,[(0,1,2),(1,0,5),(2,1,0)]),(12,[(0,1,2),(1,0,5),(2,4,0)]),(15,[(0,1,3),(1,0,5),(2,4,0)]),(12,[(0,1,2),(0,5,4),(0,1,3)]),(25,[]),(15,[(0,1,3),(0,5,4)]),(10,[]),(12,[(0,1,2),(0,5,4),(1,0,6)]),(15,[(0,1,3),(0,5,4),(1,0,6)]),(15,[(0,3,4),(0,1,5)]),(12,[(0,1,2),(0,5,4),(2,0,0)]),(26,[]),(15,[(0,1,3),(0,5,4),(2,0,0)]),(12,[(0,1,2),(0,5,4),(2,6,0)]),(15,[(0,1,3),(0,5,4),(2,6,0)]),(12,[(0,1,2),(0,5,4),(2,2,0)]),(12,[(2,2,0)]),(12,[(0,1,2),(0,1,3),(0,2,4)]),(12,[(0,1,2),(0,1,3),(2,5,0)]),(1,[]),(15,[(0,1,3),(2,5,0)]),(12,[(0,1,2),(0,1,3),(2,6,0)]),(12,[(0,1,3),(2,5,0)]),(12,[(0,1,2),(0,1,3),(2,2,0)]),(12,[(0,1,3),(2,2,0)]),(12,[(0,1,2),(0,1,3),(1,6,2)]),(12,[(0,1,2),(0,1,3),(0,6,4)]),(15,[(0,1,3),(0,1,4)]),(7,[(0,0,1),(0,0,3)]),(12,[(0,1,2),(0,1,3),(2,0,0)]),(15,[(0,1,3),(2,1,0)]),(12,[(0,1,2),(0,1,3),(2,4,0)]),(15,[(0,1,3),(2,4,0)]),(7,[(0,0,1),(0,1,4)]),(23,[]),(7,[(0,1,4)]),(12,[(0,1,2),(0,2,4),(2,5,0)]),(27,[]),(15,[(0,1,3),(0,3,4),(2,5,0)]),(12,[(0,1,2),(0,2,4),(2,1,0)]),(22,[(0,1,4),(2,2,0)]),(15,[(0,1,3),(0,3,4),(2,1,0)]),(12,[(0,1,2),(0,2,4),(2,6,0)]),(12,[(0,2,4),(2,5,0)]),(12,[(0,1,2),(2,0,0),(2,5,0)]),(15,[(0,1,3),(2,0,0),(2,5,0)]),(12,[(0,1,2),(2,5,0)]),(12,[(0,1,2),(2,0,0),(2,4,0)]),(15,[(0,1,3),(2,0,0),(2,4,0)]),(7,[(0,0,1),(2,1,0)]),(12,[(0,1,2),(2,5,0),(0,6,0)]),(15,[(0,1,3),(2,5,0),(0,6,0)]),(12,[(0,1,2),(2,5,0),(0,6,4)]),(15,[(0,1,3),(2,5,0),(0,6,4)]),(12,[(0,1,2),(2,5,0),(2,1,0)]),(15,[(0,1,3),(2,5,0),(2,1,0)]),(7,[(2,1,0)]),(12,[(0,1,2),(2,5,0),(2,2,0)]),(15,[(0,1,3),(2,5,0),(2,3,0)]),(12,[(0,1,2),(2,5,0),(2,4,0)]),(15,[(0,1,3),(2,5,0),(2,4,0)]),(12,[(0,1,2),(2,1,0),(2,2,0)]),(12,[(2,1,0),(2,2,0)]),(15,[(0,1,3),(2,1,0),(2,3,0)]),(12,[(0,1,2),(2,2,0),(2,4,0)]),(12,[(2,2,0),(2,4,0)]),(12,[(0,1,4),(0,1,3),(0,6,2)]),(10,[(0,1,4),(0,5,3)]),(12,[(0,1,4),(0,1,3),(1,6,2)]),(12,[(0,1,4),(0,1,3),(0,2,4)]),(12,[(0,1,4),(0,1,3),(2,0,0)]),(12,[(0,1,4),(0,1,3),(2,6,0)]),(12,[(0,1,4),(0,1,3),(2,2,0)]),(12,[(0,1,4),(0,2,4),(2,0,0)]),(15,[(0,1,4),(0,3,4),(2,0,0)]),(12,[(0,1,4),(0,2,4),(2,6,0)]),(12,[(0,1,4),(0,2,4),(2,2,0)]),(12,[(0,1,4),(2,0,0),(2,2,0)]),(12,[(2,0,0),(2,2,0)]),(15,[(0,1,4),(2,0,0),(2,3,0)]),(12,[(0,1,3),(0,5,2),(1,0,6)]),(12,[(0,1,3),(0,5,2),(0,6,4)]),(12,[(0,1,3),(0,5,2),(0,2,4)]),(12,[(0,1,3),(0,5,2),(2,0,0)]),(12,[(0,1,3),(0,5,2),(2,6,0)]),(12,[(0,1,3),(0,5,2),(2,5,0)]),(12,[(0,1,3),(0,5,2),(2,1,0)]),(12,[(0,1,3),(0,5,2),(2,2,0)]),(12,[(0,1,3),(0,5,2),(2,4,0)]),(12,[(0,1,3),(1,5,2),(0,5,4)]),(12,[(0,1,3),(1,5,2),(0,6,4)]),(12,[(0,1,3),(1,5,2),(2,4,0)]),(12,[(0,1,3),(0,5,4),(1,0,6)]),(12,[(0,1,3),(0,5,4),(0,2,4)]),(12,[(0,1,3),(0,5,4),(2,0,0)]),(12,[(0,1,3),(0,5,4),(2,6,0)]),(12,[(0,1,3),(0,5,4),(2,5,0)]),(12,[(0,1,3),(0,5,4),(2,2,0)]),(12,[(0,1,3),(0,2,4),(0,1,6)]),(12,[(0,1,3),(0,2,4),(2,0,0)]),(12,[(0,1,3),(0,2,4),(2,5,0)]),(12,[(0,1,3),(0,2,4),(2,6,0)]),(12,[(0,1,3),(0,2,4),(2,2,0)]),(12,[(0,1,3),(0,2,4),(0,5,6)]),(12,[(0,1,3),(0,2,4),(1,5,6)]),(7,[(0,0,3),(0,1,4)]),(12,[(0,1,3),(0,2,4),(2,1,0)]),(12,[(0,1,3),(2,0,0),(2,5,0)]),(12,[(0,1,3),(2,0,0),(2,2,0)]),(12,[(0,1,3),(2,0,0),(2,4,0)]),(12,[(0,1,3),(2,5,0),(2,2,0)]),(12,[(0,1,3),(2,5,0),(2,4,0)]),(12,[(0,1,3),(2,5,0),(0,6,0)]),(12,[(0,1,3),(2,5,0),(1,6,2)]),(12,[(0,1,3),(2,1,0),(2,2,0)]),(15,[(0,3,4),(2,5,0)]),(12,[(0,1,3),(2,2,0),(2,4,0)]),(12,[(0,1,3),(2,2,0),(1,6,5)]),(12,[(0,1,3),(2,2,0),(1,6,1)]),(12,[(0,1,3),(2,2,0),(1,6,4)]),(12,[(0,2,4),(2,0,0),(2,1,0)]),(15,[(0,3,4),(2,0,0),(2,1,0)]),(12,[(0,2,4),(2,1,0),(2,5,0)]),(12,[(0,2,4),(2,1,0),(2,2,0)]),(12,[(0,2,4),(0,1,5),(1,0,6)]),(15,[(0,3,4),(0,1,5),(1,0,6)]),(7,[(0,1,4),(0,0,5)]),(12,[(0,2,4),(0,1,5),(2,0,0)]),(15,[(0,3,4),(0,1,5),(2,0,0)]),(12,[(0,2,4),(0,1,5),(2,1,0)]),(12,[(0,2,4),(0,1,5),(2,5,0)]),(12,[(0,2,4),(0,1,5),(2,2,0)]),(12,[(0,2,4),(2,2,0)]),(12,[(0,2,4),(1,1,5),(0,6,3)]),(12,[(0,2,4),(2,0,0),(2,5,0)]),(12,[(0,2,4),(2,1,0),(1,6,5)]),(15,[(0,3,4),(2,1,0),(1,6,5)]),(12,[(0,2,4),(2,5,0),(1,6,1)]),(12,[(0,2,4),(2,5,0),(2,2,0)]),(12,[(2,0,0),(2,1,0),(2,2,0)]),(15,[(2,0,0),(2,1,0),(2,3,0)]),(12,[(2,0,0),(2,1,0),(2,4,0)]),(15,[(2,0,0),(2,1,0),(2,4,0)]),(12,[(2,0,0),(2,2,0),(2,4,0)]),(15,[(2,0,0),(2,3,0),(2,4,0)]),(12,[(2,1,0),(1,5,2),(0,6,4)]),(12,[(2,1,0),(2,2,0),(2,4,0)]),(7,[(2,0,0),(2,1,0)]),(12,[(2,1,0),(2,2,0),(1,6,5)]),(12,[(2,1,0),(2,2,0),(1,6,4)]),(12,[(2,2,0),(1,5,1),(0,6,3)]),(12,[(0,1,2),(1,0,5)]),(12,[(0,1,2),(0,5,4)]),(12,[(0,2,4),(0,5,1)]),(12,[(0,1,2),(0,1,3)]),(15,[(0,1,3)]),(12,[(0,1,2),(0,2,4)]),(7,[(0,0,1)]),(12,[(0,1,2),(2,0,0)]),(12,[(0,1,2),(2,1,0)]),(22,[(2,2,0)]),(12,[(0,1,2),(2,2,0)]),(12,[(0,1,2),(2,4,0)]),(22,[(2,4,0)]),(12,[(1,1,2),(0,5,4)]),(12,[(1,1,2),(0,5,3)]),(12,[(0,1,4),(0,1,3)]),(12,[(0,1,4),(0,2,4)]),(15,[(0,1,4),(0,3,4)]),(12,[(0,1,4),(2,0,0)]),(15,[(0,1,4),(2,0,0)]),(12,[(0,1,4),(2,2,0)]),(10,[(2,3,0)]),(15,[(0,1,4),(2,3,0)]),(12,[(0,1,3),(0,5,2)]),(12,[(0,1,3),(1,5,2)]),(12,[(0,1,3),(0,5,4)]),(12,[(0,1,3),(0,2,4)]),(12,[(0,1,3),(2,0,0)]),(15,[(2,1,0)]),(12,[(0,1,3),(2,1,0)]),(12,[(0,1,3),(2,4,0)]),(12,[(0,2,4),(2,0,0)]),(12,[(0,2,4),(2,1,0)]),(7,[(0,1,4),(2,0,0)]),(12,[(0,2,4),(1,1,5)]),(15,[(2,0,0),(2,1,0)]),(12,[(2,0,0),(2,1,0)]),(10,[(2,0,0)]),(12,[(2,0,0),(2,4,0)]),(15,[(2,0,0),(2,4,0)]),(12,[(2,1,0),(1,5,2)]),(15,[(2,1,0),(1,5,3)]),(12,[(2,1,0),(2,4,0)]),(12,[(2,2,0),(1,5,1)]),(12,[(2,2,0),(1,5,4)]),(7,[(2,1,0),(2,4,0)]),(15,[(2,3,0),(2,4,0)]),(12,[(0,1,2)]),(12,[(1,1,2)]),(12,[(0,1,4)]),(15,[(0,1,4)]),(12,[(0,1,3)]),(12,[(0,2,4)]),(15,[(0,3,4)]),(12,[(2,1,0)]),(7,[(2,0,0)]),(15,[(2,3,0)]),(12,[(2,4,0)]),(7,[(2,4,0)]),(15,[(2,4,0)])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[[]],[3,7,8,9,10,11,12,13,14,19,23,27,29,30,31,35,38,42,44,45,46,47,54,55,59,60],[1,2,6,22,25,26,34,36,37,50,52,56,58,62,63])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,524288,8388608,134217728,536870912,1073741824,2147483648,34359738368,274877906944,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,18014398509481984,36028797018963968,576460752303423488,1152921504606846976]
def s28_QM : List Nat := [2,4,64,4194304,33554432,67108864,17179869184,68719476736,137438953472,1125899906842624,4503599627370496,72057594037927936,288230376151711744,4611686018427387904,9223372036854775808]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 474 32767 26 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[52,13,10,243,19,123,101,103,50,14,239,133,28,297,11,246],[141,160,0,269,25,34,262,24,166,45,267,9,12,30,106,42],[132,130,51,107,152,116,137,136,300,325,309,114,43,279,306,446],[283,33,124,158,416,37,127,268,281,287,16,53,285,385,31,361],[466,272,476,26,64,68,163,186,280,417,440,219,274,364,435,468],[474,5,32,419,481,363,395,475,477,484,491,47,284,328,373,386],[434,479,480,488,503,144,258,286,330,415,418,442,3,6,7,478],[485,487,492,497,498,502,517,531,180,183,196,260,282,365,383,461],[490,493,496,61,501,509,511,516,523,530,532,535,544,551,557,558],[110,165,261,335,379,409,437,482,483,486,494,504,505,506,507,508],[510,512,515,522,524,526,529,534,539,540,541,543,545,559,564,121],[589,266,414,445,39,489,495,499,500,69,513,520,521,525,527,528],[533,536,538,542,546,547,550,552,554,555,556,562,565,593,623,190],[362,374,377,424,465,58,66,73,519,537,548,563,566,567,568,570],[153,162,595,618,641,203,298,334,402,514,518,549,553,92,560,100],[590,600,601,607,619,636,645,649,650,652,654,655,656,291,293,295],[319,341,353,425,430,48,75,561,569,125,576,580,586,591,592,596],[598,599,606,608,614,617,621,622,627,637,640,642,643,647,648,659],[206,671,238,397,422,439,463,467,471,179,571,572,575,578,579,581],[583,584,585,588,594,597,602,604,605,609,610,611,616,625,626,188],[628,629,630,632,638,639,644,651,653,657,658,662,665,667,672,677],[681,684,264,270,294,315,332,368,369,371,375,382,384,387,406,421],[432,447,457,8,38,60,76,77,79,81,86,119,573,577,582,587],[603,612,615,620,624,631,633,634,635,189,646,661,668,669,670,676],[679,683,685,686,240,256,259,276,278,288,292,299,303,305,320,322],[327,338,339,343,355,370,372,381,389,393,394,400,401,404,413,420],[429,438,441,443,444,448,449,452,454,456,458,469,17,27,44,46],[62,67,70,87,89,90,98,99,112,115,145,148,159,168,574,613],[205,666,673,674,675,214,678,680,687,248,689,263,273,289,302,307],[310,313,316,317,324,329,333,336,340,344,345,347,350,351,356,358],[360,366,367,727,738,741,744,745,390,392,398,774,777,408,411,412],[423,433,436,450,462,464,472,1,2,18,49,56,59,104,105,109],[111,118,120,122,131,135,138,139]]
def s28_d_4 : List (List Nat) := decSt W_tab 211 [0x1c118cb,0x2d59653,0x1b58c77,0x1b2a66c,0x20e7e16,0x2cf1637,0x20e7e1f,0x59ad087,0x1b22eb2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelNA s28_T 4 s28_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelNA_nil s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 9 = s28_d_4.length := by decide +kernel
def s28_d_5 : List (List Nat) := decSt W_tab 211 [0x25069e055,0x25069dd12,0x250740da5,0x25094a0a2,0x25094a07b,0x25094b268,0x250dbf4d7,0x25094a04f,0x25094a955,0x25069dd9e,0x18914d1b1,0x250dd50a9,0x25078cbc3,0x25078cf0c,0x2506e9e7a,0x2521ca3b9,0x2521cab24,0x25069e471,0x2506ea5c8,0x165d32ec6,0x25069dd1a,0x165d5e3f1,0x169c13ea6,0x16ff169b5,0x25c30b549,0x2506d4d4d,0x2506d42a6,0x1680bbd42,0x1680f27b6,0x165d1cbcc,0x165d1d337,0x2506d49f6,0x2521b4f11,0x254ec0cad,0x16fe5dd61,0x2508a8370,0x2508a78c9,0x250c6e5a9,0x25069dda0,0x1682c6e57,0x1688091a6,0x1682c54d3,0x180aeb817,0x26cf83b94,0x25069dda2,0x250678e12,0x2506a6359,0x25069dda4,0x250678ee5,0x2506735e1,0x250672596,0x250af1b79,0x24fead406,0x250af1b82,0x2507a3273,0x24feadb71,0x250672ce0,0x2507a323a,0x163a15f13,0x250672601,0x25067259b,0x16398976e,0x1680913a1,0x168090aa2,0x1639ffc19,0x25078d6a1,0x163a00384,0x250672ce2,0x24fe97f5e,0x25067258f,0x24fe21531,0x168091b0c,0x168090ac1,0x16820d159,0x16883f733,0x1680bc580,0x1680bc23d,0x16815f2d0,0x49e923c83,0x1680bc9c6,0x49e9243ee,0x1680911f0,0x1680bc98d,0x163911146,0x163988138,0x165d5d79f,0x250779ac2,0x252259fdd,0x165dc23c0,0x24fe81a7b,0x1639e9e5e,0x2522570e2,0xefb73787,0xf5d87bfd,0x4aae0f29b,0x165caf662,0x32c45bc673]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelNA s28_T 5 s28_d_5 := levelStepA_fast (nl := 9) (nx := s28_x_4) (decHints s28_P 52 [0xd28882d8864d82d892d882d880df88a9,0xa3d8f00c93d1974d884a03d4aa1d4b92,0xa9c2d4bf2d21d1b193ba1d21d93df00c,0xc2d48ff6d8410ca981df]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 97 = s28_d_5.length := by decide +kernel
def s28_d_6 : List (List Nat) := decSt W_tab 211 [0x1e85a433066,0x1e85a4d60f9,0x1e85a43306e,0x13699f475df,0x1369ddfd094,0x1e8473e72b9,0x126f17941b6,0x1e8618a9bf5,0x1e86194cc88,0x25069e04c,0x1e8514dbfb6,0x1e85157f049,0x1e847364b0c,0x1e84f9c649d,0x1e8473657a8,0x126e6489822,0x1e8446badd9,0x1e84f9c609d,0x1f09300fa89,0x1e844fc523e,0x1e86a7d590e,0x1e8473e6fae,0x1e844fc4e9f,0x1e844fc51e8,0x1e844fc4510,0x1e8473e6fc9,0x1e86a801677,0x25094a046,0x1e8473e6fa2,0x1e847489cc8,0x25078cbba,0x1e8473e6f76,0x25069d9bd,0x1e8473e6f73,0x25069dd06,0x2506e9e5d,0x165d3275b,0x1e8515cb1b0,0x1e85152811e,0x1e8473e629b,0x1e847364dd1,0x1e8514dbfbe,0x12f37a894cf,0x12f3b93ef84,0x1e9ad8fd9cb,0x1e9a6d9deab,0x16d55675f6cc,0x126f564a303,0x1e9ad8fd97d,0x2149505a890,0x128c1a62055,0x128c1a63005,0x126e6488e2c,0x128c5918ab6,0x12a2149ba0b,0x1e847364b14,0x126e6536cb1,0x12a21549890,0x1e847365e10,0x1e8447885cb,0x1e9a6e6dcae,0x126e6558cad,0x1e8446bb471,0x1e8447885c7,0x124994bbea0,0x1ece1e29c91,0x12a21514c90,0x4f25c1cda84,0x1e8473d13cc,0x1e8473d1e52,0x2506d4d44,0x1680bbd39,0x1e8473d13a4,0x25069d817,0x2506d428b,0x2521b47a6,0x1e85151254a,0x128cbc107a0,0x1f1fb06916f,0x126ebdfdb6d,0x128c472e0a0,0x128c472dca0,0x12935003de9,0x3d2d6fcd5ee,0x1ebf59c6c6f,0x1ebf599206f,0x260b04f94a1c,0x1e8450c9ffb,0x128bf6c3494,0x1e844fc528a,0x1e844fc877e,0x1e7d11c9e8b,0x1e8621a004f,0x2508a8367,0x250c6e5a0,0x1682c54ca,0x1e8621a0027,0x2508a6fa8,0x26cf83429,0x1e84503f3c7,0x1e8ac02e1fb,0x1e844fc5264,0x1e8450b4419,0x1e844fc528c,0x1e844fc7a4e,0x1e84503f346,0x1e847414f6b,0x125108b415a,0x1e84503f714,0x1e8450c9fef,0x128bf6c3488,0x1e844fc528d,0x1e844fc7d9a,0x1e84503f692,0x1e7d11c94a7,0x1e844fc625e,0x1e8450b4e9f,0x1e844fc5ca2,0x1e844fc51fb,0x1251093edcc,0x1e8450cb036,0x2506735d8,0x1e8450c9fc3,0x25067301c,0x1e8450c9fd3,0x250672575,0x2507a2acf,0x163a157a8,0x128bf6c3d64,0x1e844fc5afc,0x1e844fc51fd,0x1e7d123e1fb,0x1e8450b5464,0x168091398,0x1e8450b43f1,0x250672e76,0x1e8450b4403,0x250672577,0x24fe977f3,0x1e84974498e,0x1e849745294,0x128bf6c34d5,0x128bf6c44cf,0x168091b03,0x128bf6c379f,0x1680bc577,0x128bf6c345c,0x16809017f,0x168090a85,0x1680bc222,0x1639109db,0x1e847412eac,0x1e844fc521b,0x1e844fc5222,0x1e84503d24e,0x1e847412e73,0x1e7d11c7063,0x125108b2062,0x1e844fc597d,0x25069e49b,0x1e844fc5986,0x1e844fc598d,0x250672cc5,0x25069e462,0x24fda8d58,0x16391113b,0x24fe1fd4a,0x16398812d,0x2521f53b1,0xefb11a56,0x1e844fc4511,0x1e8514b083a,0x1e8450c92e9,0x1e844f9014f,0x1e8514b083f,0x12f356b484c,0x128cbbaea8c,0x1e8514b0833,0x1f1f5fc99f3,0x128cbbaeaab,0x128cbd2b143,0x128cbbda227,0x128cbc7d2ba,0x12f356b3216,0x12f37a8887d,0x921f3b2cb95,0x217a7ec4b76f,0x3ceb27cc7fb,0x3fb742ed314,0x21dbdcd002d4,0x21dbdf0d5ed8,0x128dbfa7e66,0x128dc04aef9,0x128c1a62d7d,0x128ca0c470e,0x128c1a63a19,0x128bedb904a,0x126e6489810,0x3d088453015,0x128ca0c430e,0x12dd26faa93,0x3d7746c4298,0x1250dc06de0,0x126e653605f,0x1250dbd21e0,0x3ceafb9b9e5,0x15847a3f8af,0xc338fdaf8e,0xc5efd10fe4,0x302748c6e,0xc341f31313,0x1f932471a2c0,0xc33f3b6f13,0x260b69c27dd8,0x1250db58ff7,0x1250db62206]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelNA s28_T 6 s28_d_6 := levelStepA_fast (nl := 97) (nx := s28_x_5) (decHints s28_P 846 [0xd4c98882d44b44bb4a7b4c988888610c,0xa5bbb1a2d1811b1db1d88d10ca1da9f2,0xd2d0d74d9b0ebb118420c03d03d8d94,0x4974d1c3f813dd0d88c2dd0da3d493dd,0x4f98817d40e3b44db3b4f9c3f93d4121,0xd90d85d920c44d90d820cc2dd8d195b,0x8195d90d823d190d90d17d90d90d82d9,0x7a7a94d697a7a68f27d1b694afbb1d7a,0x11a1aa1d1af6d1e21219e8d7a40d23d1,0xd149499b494978f13d2e4a5d0b40da4d,0x8dddd1b27d33d1b3d9b94db4d4980b95,0x88831d5a5b40d0f98b4d809a5d3a2dfe,0xb1491bc98d3f21414d3f44df888bb40d,0xb4ab14c94988f41bc9b5d8f8dc9c949d,0x8f30c54dc3d198c949d4d4c5ddb27b44,0x4c5dc1dc1df8d82dc1dc1d37d140c44d,0xf47d4d4da1deadb3f3e219c1d847d54d,0xd57d469db1494998f64d0ec9ead67db3,0xa1d1d185a867d69d4d209d77d4967d64,0xd0db5dd0db5dd0da8fd0d819d0b19cb4,0xe5d4d0d442d0d20ed0d8bb5dd0d28d5d,0xa9a7dd0d1cdd0d29dd0d840c4d0d97d2,0xe5d54dd5db1d44d21d21dab19d0df5d4,0xda40cd0d693b54de4dfad92d19a7d54d,0x44edd193ba8fa8f64d6969e4d5b64d64,0xfdb12edde40c48e3f39d21921d82cd19,0xf9fb6914f2050c1921d849d19db11404,0xf9b5d806df9492bf92bf9b5dedddb141,0x90d06d8869d90dd5d250cd7dfcf59d2b,0xf7d269140d89d2126d90d816d190df8d,0xf2212fcf36d0b40d16d11a09d1a1a87d,0x9b5df3f0e49b5d7a40df4d17ab5d7ae3,0x7b404f0b3ac8dc1d2149b5d1b26d1494,0x9d0df350cf97b4899d3b42bf9cb2f9f9,0x9dc1dc1d17d06d808d48fc1d54d450ca,0x3a38dc8d0b350c2c8dc1db9d54d28d49,0x9ead46db3f28d41bd3aeadb3deadb3f8,0xdbb06d4964d0bb9d469494964d14f0ef,0xf94929d24f497b424fd4da1da92c5d82,0xdb11bc949b8f2bdf9f9498848df9492b,0xc90da7d850cf9d1dfa9c949883cdc949,0xa9a990d881ad190d3cd90d48d84cd410,0x8f44181df1a76da91ad11a56d1a0ea91,0x49f5dd8f40e497a58da92ad17ad9d7ac,0xd8dd7deb244db50c21d21d498866d10e,0x9b44d7b92dd50c21d5cdc3da9deb2f9d,0xc1d8b54d160c400c3ae4d8f50c69e50c,0x4dcb9b79d92db50c0e44d21dbb44d92d,0x8d44d92d0ad85de7d44d92d886cdb1d4,0xbd92d221d1adbba4d6cd1e92d21d37d1,0x21d2ad54df4d92dfadfad92dfadfad83,0x21d57db9dfdd510c0e90d54d4ad92d19,0xd68d421d95d26d3ad48f0ec1d80b3bd1,0xbd693bd1267d6969169691a691a4bd54,0xbd3a68d42a5d3a3ac8d3a3aead3aead5,0x4d694ad15b64de8f69169f50c7a697a5,0xd36d77d8bc7d64d84bd4164df8f2e496,0xe9d6d9d7cdc9d6bd46d6bdc4d4b1bd6b,0xbd0e5a0e095a68660edf986b85b56da9,0x7bd095df4905df49498707497]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_6 : 216 = s28_d_6.length := by decide +kernel
def s28_d_7_0 : List (List Nat) := decSt W_tab 211 [0x192826568ff75,0x1e85a4340c0,0x5060e18682052,0x192826326d184,0x1928265732984,0x192826568ef0f,0x1e85a43305a,0x1e85a47f1b1,0x13699fc8aa9,0x5060e1868205a,0x5055c55dec143,0x192886546a652,0x1927b031d1e65,0x1a82128a5e9fa,0xf497a2b02472,0x19272b878815f,0x19272b86aedb3,0x19272bce5a5ff,0x19275f7e6d86e,0x1939a18c0d071,0x5054ad70df102,0x1e8618aac4f,0x5060e1faf8be1,0x1e8514dd010,0x1e84743d188,0x19272bce5a60b,0x1e847363ddc,0x19272bce5a5f7,0x1e84f9c576d,0x1e9b20a919a,0x5060e03209670,0x5060e0320a30c,0x5054acbdd476e,0x5054e7d906bb1,0x1e844fc4e96,0x1927b00daf074,0xf495c6243739,0xf495ca0f987e,0xf18ca05d50b4,0x19270dbeca146,0x19270dbeca3da,0x19270d921fa3b,0x192148c6d7655,0x25069d9b4,0x1927b03274874,0x1e8515cbb7e,0x1927b031d0dff,0x1e8514dbfaa,0x1e851528101,0x12f37b0a999,0x1a82128985652,0x20295648f99,0x16d55d2bf1ec,0x19296b3c3d470,0x1b7b99ca97cd2,0xf497ab10cecf,0x19272c0d92bbc,0x19272c0d1074c,0x19272b86aedbc,0x1927cdf934315,0x193a1006d3b18,0x192748d12849e,0x1927490fde5e3,0xf497a2bb0302,0xf497a2a290ca,0x128c1a62041,0xf497a2a290c2,0x128c5918186,0x126ecfe894c,0x19272b86afad7,0x1e847364b00,0x1e84b21ac45,0x126ecfe9671,0x19272b86afd6b,0x19272b86aedbb,0x19275ecb624f6,0x1939a0d901cf9,0xf31555cb280c,0x1e847364d94,0x19272b1b4f29b,0x1e847363de4,0x19272b1b4f27f,0x1e8446ba3f5,0x1e9a6d9de22,0x126e6488e21,0x1939a0d901661,0xf31555cb2174,0x1e84b21a845,0x1ece1db0a01,0x12a2149ba00,0x24e4223ad17,0x5054e7d906bb9,0x5054e7d907b69,0x5054acbdd3d78,0x5054fdf715bd6,0x5060e03209678,0x5054acbe81bfd,0x5060e0320a974,0x5060e02a02796,0x5060d8c7b8bfa,0x5054acbea3bf9,0x25069d80e,0x1927b031bc9fe,0x1e851513d08,0x128cbbdaa43,0x1e85151252f,0x1f1f8409dc8,0x192997894ca60,0xf497a197938d,0x19272b75ff07a,0x19272b74c3fa4,0x1927510a76baf,0x19399318163b2,0x217a7ecb7f57,0xf497a19c54ec,0x128c1ace8df,0xf497a183e2ac,0x128c472d370,0x126ebdfdb36,0x3d08ddc733b,0x1e84a02fe2f,0x1e9ac71385c,0x1939921469a3f,0x1e84a02fa2f,0x1bcaa145edea3,0x19275006ca236,0x1ebf5918ddf,0x1bd0cd715c0d3,0x1e844fc5223,0x2508a6f9f,0x1e844fc5213,0x1e844fc5217,0x1e844fc5c99,0x250673013,0x1e844fc5af3,0x250672e6d,0x1e849744985,0x168090176,0x1e844fc51eb,0x250671c54,0x25067255a,0x25069dcf7,0x24fda85ed,0x1639109d0,0x1927b00db0e0a,0x1927b00e9fa4b,0x1927b00daf087,0xf9e90a311846,0x1927b00eb5be2,0x1e8514b259c,0x1927b00eb3e5f,0x1e8514b0819,0x1e8515e0d73,0x12f357ed9e6,0xf49feb12a9c2,0x1927b00daf089,0x19a6dc1f4b161,0x1927b00ea0010,0x128cbbb00a2,0x1927b00e9e28f,0x1e8514b081b,0x1f1f60ece15,0x1927497274ecc,0xf49feb12b12d,0x128cbbb080d,0xf49feb12a3fd,0x128cbbdb281,0x128cbbaea6f,0x128cbbda20c,0x12f356e8c19,0x1f1f5fc820c,0x12f356b320b,0x1f1f839d873,0x921f675fc0e,0x1929976540e6c,0x192997653f0e9,0x11303dcec690c,0x192b43aa71e46,0x19270dc05065e,0x19270dbec944a,0x19270ed481e63,0x1921165926e9e,0xf497ac34ec2d,0xf495c624374c,0xf495d3946039,0xf497ac275876,0xf18ca9e2186f,0x19270dbeca159,0xf18ca9e22594,0x19270dbecb413,0x19270dbec944f,0x19270d92209e4,0x19272b1b50221,0x19211516c5a1f,0xf18c99a76532,0x1921c64de1576,0xf197ad192089,0x193a1e600afbd,0xa2dad259412a,0x1a81fc0015ebb,0x217a7f487ecf,0x12510803066,0x19296b1779a06,0xf4bb9baf35be,0x19296b1777c85,0x1b14052fc1215,0x1b7b7b7d55774,0x1fadfcf2e96e92,0xf497ab163e17,0xf495c6368c50,0xf495c624374e,0xf495d275b223,0xf18ca8c36a59,0x3235d2bf4c398,0x19270dbeca15b,0x1921160886c6b,0x19270dbecb5bc,0x19270dbec9443,0x19211516c5bc5,0x1921b78949954,0x1929d9d9e9f5c,0x1b6f4f72b9528,0x192748d1284aa,0x1927495789e3b,0x192748ad5359a,0x192748ad5319a,0x1c9fa3943c7a9,0x19270d921f3ad,0x1951a7b1e8bb2,0xf4d924dec169,0x21dbdce874d8,0xf495c63ca981,0xf495c624376d,0xf495d77fc186,0xf497b012b9c3,0xf18cadcd79bc,0x3235d30fed2fb,0x21dbdf1af274,0xf4ad4d3c2bea,0xf495c631caf1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_0 : LevelNA s28_T 7 s28_d_7_0 := levelStepA_fast (nl := 216) (nx := s28_x_6) (decHints s28_P 1979 [0xd982d6a44b4882d2b64b444a6df6df19,0x7df7dfa1d19c60c1933d4a0e19411ba1,0xd8df8df222ba03d7a86d40d7df10e7a8,0xc8d0e09f446474d1aba40d8df11a1af2,0xf993d403d6a170ca1d7b4803d09f17b4,0x100f2dba86da3d682d019619ab114ab1,0xda44b48c2dcb64b444a0e19fa3d30dab,0x813d58f64b444b44b4907d458f58fc2d,0xa3d066c9817d570c06c96d9eb66444b4,0x7d00934f099df13d9df09d8d009aa5b8,0xfa92adf23d5a284da9aa6090985d9df1,0xbdf007075a0b85dadf94d05a78df6dad,0x6a80b17da0d7a4d09bdfc9078bdfc9c9,0xd114411411444a1e14e8da2d895d1ed0,0xdb5a2240d4a4901a6b4dc4ddb41428a5,0xe142b93d4a1114d4d1112a2da2d88f8d,0x4121c3d87d411d5d288847d1e148c3d1,0x3b48e5dc3f60e3b444dbf937d4c3fc3f,0x8fa7d1b691cdd940d86d7a67d1929d14,0xa86d40d68f17a7ae5d697a77d86d68f6,0xc11a1a84d2d5d2e70c1e22b2122f5d7,0xb49b4987d478f78f44644e4d1a240de7,0x6969e0d0bd697a2cd27b48f5d78f1497,0x49549493a07039de0d69080c69509e0d,0x1212b2555b59b19b141ba173a39d180c,0xa8abacdf97db7d9a19e0de5d86d49d9a,0x7a0680c779b178d5ac7d39759b1006d8,0xe0dd7d8ddf7a0e0dddf7addf0090559d,0x1a078d1aedfa9eaedf69d8aea1aa955b,0xfdf49077fdf4949fdf00778a79dfaedf,0x80c33d86de7d1b69d986d33d8170bd7d,0xa94d2ba1e216d7a40dc80c8919b7a69c,0x1498f80c6641e6f4d0b40de80c211a1,0x98940d222ba1d01940d29f49816df80c,0x1b69d940d40d33d33d03d066b7a290c0,0xd098889d390c1933d3df59d69390c26d,0x7d0091b49d39f39fa7d39f091b9a0926,0x9590c1bd26940d26933d2090999d39fe,0x9dfa590c40d23bfafa590c99d26989d6,0x690c7a589690c7a690c095f7d0e0969a,0xd08939d790cf5d790c0099a36d2e09fa,0xd3a9a65aca1a5290c5a2509a9d790c16,0x1bda90c2b24df69d23d2221a83a8bde4,0x1a52a4d1a1bcab90c08d5a5a8a28280b,0x74dc90c3a8bdc90c18d1e5a28dfab90c,0x90c4949d90c3a077701ba9dc90cf4d02,0x990d7d8b0d8c7d30d28d09d90c49057d,0x9bd44436d1a0cf7d1a0c0b16d431de7d,0xd448d2e42838d407d44a3e4c9b9d29bd,0xdc9d3fd3f216138d443cdc92bd2448c9,0xe1dc9c97cde9dd3fc9c9e1de1d1e1d46,0xb456d488fdb2496c96ab1448d488f88f,0xdf4a0c656d84d2bd24a0c1e22b1e2c97,0xf669db1493cdc998f98f0ec996df9d22,0x4cd519612b2004b44b411bc9f9dddd98,0xa0c202392757a0c2275c9c90a0abae9d,0xad69a0c0269b19ab19a0c647b477287,0xd278daa0c2eaaa0c1ad20a56d256c949,0xc49ba0c07239782ad5aaa0c0ad05a78,0xa0cc9ca0c0700772ad09ba0c490777ba,0x2190ad94dba1e2766d09ca0cc907775c,0xc71b6918fa0c0ec9ea0c76d630cda0c,0xd23d1e269caf9d695fa0c31d76d31d0b,0xda4d0a5a6cd78d2210f58d81b0c2b21a,0x5b0c76d725b0c69ca5b0c58d05ddad66,0x426b0c44195d4a15d26b0c75c905ddad,0xd4bd28b0c244ad42883ad4e8d4fdd19,0xb2287bd40ed41944196bd1e425bd244d,0x40f41969f95d261d61d44f4430fd0d42,0x1d870f188854f1b9d12ed1114bd9b0c4,0x4d4d4480f447b4bb0c140f419442f1df,0x8cd11488d12261d15dab4b0f488890f4,0xf1115bd2fdd0e61d5ad12285ed138d12,0xcd28887ed111246db5d111498c0f4980,0x3d44428cd188d4421b15df1dacddb119,0xed444f92ed4440ef1d401f4288e0f44c,0x4494f3b44888bed4bcd3e437d4f9abda,0x4bcd4e0f12abd4988d490f14940f4d1d,0xd0ed1d417b4879f11448d4411907d7b4,0xf11148bbd11149841f11149a4f0ed43a,0xb1d51f19190b811c4f496ad4feda98b4,0xd5b20ffad4b68d1e71f40fd161f19b1d,0x1d71f8886bb4fc9d47dab7edc1d4ed90,0xf90d4b5edc1d05f90df4f21d8b1f21d2,0x90d6b79ffadd9d54dfad8ba5dc1d4b84,0x2b2d1fc1dc1f90d1fdfaddcd92d4a71f,0xced22bd22d5d2ead74f1a60f6e20b222,0x445b419cbdead2fd1a226b81f0b21a6b,0xad1e429cd2447a3ed215f24419440b4a,0xd6919d19d8e1443fd7a226b91f4a1946,0xa1f4a1693cd64d695b01f49eb30f694a,0x970f4440e7ad8e44fd493fd692fd696b,0xfd7b44cbd3a6bd4f4a4487d4496b5ad4,0xddedde1d886ede1f161e1d8cde1d88d4,0xe1df9f97cdecdeddf9e1de1df9abdf9e,0xafb0c6fd2691a5fd140dfb0c8ed225f1,0x3f2212fcd1a0b40dfb0c11ae9d1a9ed1,0xf0ee1d7cd7a240de3f17a7cd9cd2e3fe,0xd21e0f49497cdfcdf3f149acd49f3ff3,0xcb2f9bcd404f04faed6901f96df0f6d3,0x80c0c21f26d3df97b440dd04ff962bf9,0xd96d96d97d31f0b0c0c83af1f610fd3d,0xf914f14f0ef996d1dd2c0c2df0c0c60d,0x6d84dceda922bf9ddd1dd14f6694994f,0x9802f24ff97cd49dedf924f24f4941f5,0x9491bab149ccdc9b8fb8f1f9bbdf92bf,0xa93c0ca9a96a91a9a9c91bc983ddb8fc,0xc8fc8f44141a12fa9a93c0c11a4ddfed,0xd8fd8f60e497a22f4a9c8f17a2dd6ad4,0x169691a69fb4949812fd8f14949c4f49,0x7fd69695c0c12f9d2fd695c0c6925d69,0xc62e4dcbd3a6c0c3a63ad3d3a3a0e96d,0x3fd69e8fe8f691697a697a7fd3a3a6c0,0x14fd49f8ff8f2e49ddd6969e8f119ddd,0xd7d9d9e1de1d9bd91e1d49ddd7fdf8f6,0x684a49497a451a1a567050c989b1baec,0xafcd761a525d40d19fa24cd6fd540d1a,0xc29a2758c0c2ba2cdf49497a7a57c0c1,0x3a3a9c0c49579c0c493a07772492c8c0,0xa621679a9a1b8f9f996dd9d3d241e1d7,0x5dd3d4a759b132f4949021a3a0dd35f9,0x390f91a1dd725d35fb7df1f9ad3d96d2,0xd21ad23d0ad94dc7d08b557f932f006d,0x4977ac0c49a92bf966da4d0a2ad29b78,0x4dbd71a8b02f35f7649677a9792cac0c,0xc0c49074949a979b132f4949dbda92dd,0x677a9892cc]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7_1 : List (List Nat) := decSt W_tab 211 [0xf495c6243745,0xf495ce8a50d6,0xf18ca4d8090c,0x3235d2809624b,0x128dbfa8ec0,0x128c1b3b3f9,0xf497a71d492e,0x128c1a6204d,0xf497a71d491a,0x128ca0c39de,0x126f17941a4,0x3d09375d9a9,0x128bf68d13d,0x128c1a62d62,0x12510803ceb,0xf18c99a74efc,0x3235d1cd8a83b,0x128bf68cd3d,0x2eb7c83a3a0c7a,0xf495c35996d0,0x1250db58f50,0x3ceafb22755,0xf4979bec894f,0x126e64881cf,0x3d0884519d4,0x13c187b7f996f,0x1584a6e991a,0xc585ffe7bf,0x1e7ce51bdd6,0x1250dc06dd5,0x1e9a6e4b055,0xc5860ab924,0x1a0649506d94bc,0xa2cd71e53761,0x19270d929862d,0x1e7ce4e71d6,0x1250dbd21d5,0x1b756cb5b9f16,0x260affef3ab9,0x23beb1f8901927,0xf18a4ca511ce,0x1920f047c6340,0x21c6aa382d8,0x1f93246a1030,0xc338fda263,0x1dcfe938d3654,0x240e94ccbcdeef,0x5054e9a1f6e52,0x5054e9a2c5682,0x5054e7d9078e1,0x5054e8833ee97,0x5054e7d90857d,0x5054e7d0337d3,0x5054acbdd475c,0x507f46dd9df61,0x5055390974c5e,0x507fd3293e463,0x5054acbe80fab,0x6176795ae53,0x5054a577b8762,0x6167cf21e59,0x6172e6c145a,0x1806eadd4b5,0x61685e781de,0x617678ad073,0x5060d229e1834,0x1e7ce477967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7_1 : LevelNA s28_T 7 s28_d_7_1 := levelStepA_fast (nl := 216) (nx := s28_x_6) (decHints s28_P 526 [0x1bc9842f89f1bab10e89f10049001a06,0x8fdc949852ffc0c0db188fd8fdc9c9,0x52f0892c0d0c3dd0d0c000900952b42f,0x9ea1d0ca9fa9ea4dda958fd8865f0d0c,0xd0c007a90782b65f1d0c45f099f1d0ca,0xd0c00700771b9fd2d0c49072d0c49492,0xf1a10ea971b62f3d0cc90753d0cc9c93,0xc015d0c6466161a75fa94d0c0a11a45,0x75f7d0c71498d9f49631d497a72fa95d,0xa969da9fd3d0ea91a58d0c12f7d9f498,0x9f0a05d4bb9f0a5a78da98e9fa99d0c6,0x8a8a82f8ad0c75f70a79dad0c78ad0ce,0x2ffacd0c1a50ac9fcd0c5facd0c85f0a,0xf70dd0c22fdd0c097090099fd09034f8,0xed0c7aed0c09509009e0d0932ddd0c72,0xd0c49fd0c0777aa2c74909faed0c7a50,0xe0c490e0c77709f9ffd0c49095f709f,0xcca1276d1a10e691a690982f0e0c4957,0xa62f4d7c0cd3d0e3aea0c3a92f691e0,0xc891193e0c697a691699b7a92f3a2e0c,0x2f5e0c76184e0c4931d31d4931d693e0,0xf6985f08d10f27fd74e0c1a56e0c31d9,0xe3a10f3ab5f697e0c25d8258d1e69a5,0xa950ea96cd78db5f3a8e0c63a218dd3d,0x2dae0c3a0a0b2c8aa99e0ca950a0af8a,0xe0c6952dad6950e698afa6928d5a05d3,0xe05dce0c05d5face0ca5f8a8adad69b,0x78de0cb5fdad05d82f05dface0c1a50a,0x942f61b7495f9dadde0c92f7cbcade0c,0x62f8d0cb0d9fd098b0d0655f6652f62,0xf0c09362f0c991f0c69972fc5f990099,0x99379095f0c5f0c09094f0c091f0c992,0x3b3095f70931af3b333b3330330b5f0c,0xd9972af099f0c49079f0c9f0c0770909,0xcf0ccf0c090098af0c093699af0c9931,0x69ff0c6952695698a8df0c09cf0c9930,0xdad]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_d_7 : List (List Nat) := (s28_d_7_0 ++ s28_d_7_1)
theorem s28_l_7 : LevelNA s28_T 7 s28_d_7 := (LevelNA_append s28_l_7_0 s28_l_7_1)
def s28_x_7 := toC16 s28_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_7 : 307 = s28_d_7.length := by decide +kernel
def s28_d_8_0 : List (List Nat) := decSt W_tab 211 [0x423fd9e1ddabef9,0x5060e186830ac,0x192826326db52,0x1e85a433a28,0x423fd9e1ddaae93,0x5060e18682046,0x5060e186f993a,0x5055c55e6d60d,0x423fda41db865d6,0x19272b878814f,0x4235fb184cc47de,0x423fd8c9a94a4cb,0x423fd8c9a87111f,0x423fd8c9f01c96b,0x423fd30524d4c15,0x5060e1faf9c3b,0x1e84743d178,0x5060e032e1cec,0x423fd8c9f01c977,0x5060e03208940,0x5060d979f40e6,0x1927b00dafa42,0xf495c62c5b99,0x19270dbf4b886,0x14bb3054ab40959,0x19270dbec9416,0x19270dfd7f55b,0x1921158224596,0x1e8514dc978,0x202956cb3f9,0x19272c0d92bac,0x192748d1aa8fe,0x128c1ae44a1,0x1e8473e6240,0x19272b86aeda7,0x1e847363dd0,0x19272b86aed9f,0x1e84b219f15,0x1e9ad8fd942,0x126ecfe8941,0x423fd9045844422,0x4235fb184beb436,0x5054e7d906ba5,0x5054e83b9290f,0x5054ad2933898,0x423fd8c9a871e43,0x5060e03209664,0x5060e094953ce,0x5054ad29345bd,0x423fd8c9a8720d7,0x423fd8c9a871127,0x423fd91a765409f,0x423fd30471c989d,0x4235cab8f57a3b0,0x5060e032098f8,0x423fd8c93d11607,0x5060e03208948,0x5060e02934b7e,0x5060d8c6e8d6e,0x5054acbdd3d6d,0x50612a002abcc,0x504ee7f28b49b,0x1e8514dc7d2,0x19272b75ff06a,0x1a81fc2458360,0x128c1ace8cf,0x1e8473d066e,0x19272b74c3f89,0x1e84a02f0ff,0x19272b74c3f83,0x1e9ac712b2c,0x5054e7d973443,0x5054ad1748a82,0x507f473712287,0x5060d9205e7a8,0x250671c4b,0x1927b00db0845,0x1e8514b1fd7,0x1927b00db069f,0x1e8514b1e31,0x19274972752dd,0x128cbbaee80,0x1e8514b07fe,0x1e8514dbf9b,0x1f1f5ffdc0f,0x12f356e8c0e,0x19299765408a7,0x14bb3055451434c,0x19270dc05064e,0x14bb305532dd3d7,0x14bb60e708ea0b9,0xf495c637e812,0x19270dc0044ff,0x14bb3055438d127,0x19270dbec9429,0x19270e95cbd16,0x19272c1efb553,0x1921161a70d51,0xf18ca9e21864,0x1a81fc013b3ad,0x1b2c647f721fb,0x217a7c8abd9e,0x12d0b29994e40c,0x19296b177929b,0x14bb30553329536,0x16a6ccbfb438f24,0xf495c6368c40,0x19270dbfee92d,0x14bb305531a2313,0x19270dbec942b,0x19270e83e0f00,0x14bb305531a22f0,0x1921160885f3b,0x14bb60e70936218,0x192748d201846,0x192748ad88b83,0x14bb60e707aefd8,0x192748ad5286a,0x19270dbec9418,0x1951a7de92c1d,0xf495c63ca971,0x1be83ab128bb27,0xf495c631cae1,0x128c1b3b3e9,0x128bf6c2726,0xf495c6243731,0x128bf68c40d,0x128c1a62032,0xf495c624373b,0x12510802fbb,0x3ceb27cc7c0,0x1e844f8eecc,0x1e847364af1,0x1e7d1118ce1,0x12510803ce0,0x14bb30543fe0793,0x19211516c43de,0xf18c99a74ef1,0x1e844f8eacc,0x1bcaa0f54cf40,0x19270d921f39d,0x1e7ce46df46,0x1250db58f45,0x19272b1b4e61c,0x1e9a6d9d1c5,0xf18c99a749ff,0x1bd0afbb61558,0x21c6d6e2343,0x1f932734b09b,0xc585ffda94,0x423fd904584442e,0x5060e079b4ead,0x5060e02933f32,0x506113d947199,0x5054e9a1f7eac,0x5054e7d9dff5d,0x4235fb189396c9a,0x5054e7d906bb1,0x5054e8833e167,0x5054ad70df0f0,0x507f4790a88f5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_0 : LevelNA s28_T 8 s28_d_8_0 := levelStepA_fast (nl := 307) (nx := s28_x_7) (decHints s28_P 4306 [0xd5f63f2d101c1e44a80ed5f19d5f82d4,0x3e1644a1e3d4e3de3d198101c4344a1d,0x3d111e3d1ba2ee3d4114ba03de3d1144,0xa893de3de3d5e1474d3e14882d4a114e,0x35d299919e5f93d191929f6d41e1c2db,0x3d9980b0ee5f4a29f607d19c60cda19,0x9294429f13d8a6d1be5f29e9e9a3d29f,0x93af296e924b643af3af193af4429192,0xf6d901c4464c8d82ea2f44646ba4e94e,0x46184d11998d84d44901c34413da2f29,0x94d00f0df0d50b98d898d1998d9b882d,0x8d6619b3d00329088885d98dd8d0b3d0,0x90023da6d27d3b9685db0da1d03b919d,0xa5db2f63e8df01c1e44a82eb2f95d332,0xd898d0046b4d46e8d46498d6f01c4344,0x91d1e07f0daaf0df0d00898d898d98,0xf6db6daa0d400c3d7888f8d98d2ac4d6,0x37d4af063c4d311c666d90b4af4af84a,0x930df5f6bdada4b1b0b27d036311c636,0xd09f5ff5f09f5faa511cb0d57d00939,0x11cb0d0909f5f37d0b0d5b09d511c09b,0x935706f06f806f329329306f0033035,0x7d1bb4a2da2d19a2d73090906f30c3d7,0x42d5da2d11441e141164d9d911d91117,0xb3d50055002dbb2a02d03e102d411,0xd912e81119d919d94a1597d0887d02d1,0xcd03d8b519612b229d19391119611166,0xdd5d01d00939895e0daa5801d4ad9d91,0x390987d8909898980d698901d01d8933,0x843d22baba1e252e2098989a7d01d29d,0xaf5d2a7d43d2395ae5d25a220a5a243d,0x89f3df3d8f3d4e1f3d005398b5528b55,0x2d121ea2d0989f5d89f3d13970970955,0x2cd1e149b17d111d91114a2d111e4d1a,0x54e12106d41e1b7d2839da2da2d5e148,0xf11055522794d55716f552216f16f115,0xd4169d11974d5afd7d755228c7d16f16,0xdf0d009a9a221c55b5f0d5af195af82c,0x2e102d0888f4d5af16d0e7d00725579,0xd52f0d091d0b3d390005002d1902d02d,0x573e02d556e102d1057836d02d1000e7,0xd7888a9d02d02d1155571bd791db3d2e,0x11926f26f1926f1e15dd115dd2e155b9,0x6f19392e1616d11167bd8dd9111926f1,0x989551901d15dd198c9d61148d2838d2,0xd0b0e01d39d893d86d33d01d02bd393,0x6df9d33d883cd01d38d09cbc7d0923d8,0xe01d0984cd398989aa80de0d01d01d8,0xd80d093e01d1b33de0d33d49d86d33d,0xd01d46d33d3980d09092b36d094b59de,0x5aa522b215dd2b276d0966de0d81ad01,0x26ddc5d2226dd243db7d222ba2025222,0x3d43d22fdd282b1ad43d25a18d289d22,0x3dba2ba2c2dba2ba43d25a28a228a224,0xd43d48d23925a5a3b99d5a8ba4d5a2e4,0xd1005552558b3e53bd5a3ad8a5b3cd43,0xf3d118b57f7d78b95d55573ef3d6e1f3,0xd46f6d464c2f6be068d71b0b5be9df3d,0xdd9a7dd7dd2ac2f2ac2fc2f2ac2f4606,0x6a68d71b0b5b56dc2f2ac9d6390d7d77,0xbd6a4bda9de908821c36d89b94adb939,0x6f36f9936f5d21c009b905979836f29e,0xc795bd7936fe95908dd21c87d7979993,0xaf2a6af46fe9466af005903590029d21,0x1e3031c796bd796afe959ea031c006,0x6f359b9d797d337756f56f856f2e356f,0xafdaa0da0da6d38d35d1929297385bd5,0x7af35da6dd9431c6a0ed1b69299942d7,0x9e97af20d29e9e946d431c29d99e97af,0x96e922667e19291929191929431c7bde,0x8af6a8af63b63b641e66a26e9e919392,0x731c367bd8af029c9d731c666d3d88af,0xb89e93919792bd9b07d59b9d9d198a6d,0x9af0e35d56d13d036b0de9de959831cf,0xe9699af9afd9a31c6a20f1b69e9e942d,0x31c8830f9af1935d1a0ccbf9da31c1cd,0xd39b95930dd2f6bda4cdb0d9920f79a,0xd9b0adaaf0e090ed2f09d2faaaafb9b,0x89798989a6daafb0d0909d2f0ed0aafb,0xafbaf2e31c009398919baf4191930f89,0xb0d798979e31c0979bafe93920d7979b,0x5141c309597950d66f298dd8dd44fb0d,0x7966fe95920d66d141c8966f66f8966f,0x939900d76f46a6a69f1eb0db9141c09,0x20d76d341c0e0976f76f0976f9a341c0,0x98929007939793959341c090976f7bd0,0x41c0909caf8cafe9e999e9caf8989597,0xe386f0301e30641c0979cafe95939ca6,0x47090986f305968d7097786f86f886f2,0x64d9644649bd9bd440f49bd429bd9bd6,0xf2469bd9bd650f461e4644282ed6b4d4,0x19daf82ed4b470f419daf463ed4b4460,0x90fdaf864f272f0d50004d04d0058daf,0xa29a75719b41cb41c42b2204d8a0fdbd,0x4e2f6727259fb41c2074f727277209,0x1e02ae2f2ae2f2ae2fe2f00464650f46,0xe2f2a88d6764f27b0f0091d039091d,0x961961966196196194195ad76ed788cd,0xe6280f6c4d6d96619619eaf19eafeaf1,0x462b266abdc9c0f266eaf193919688d1,0x5d2220a2fbd60f1e20222728aa9a22b2,0xbd22d0f20a7ed5afbd28cd2220a2a0fc,0xaba2ba2ba2bafbd20a228ed20a22fbdf,0xf23920a5ed0a5ad4d5a0a0afbdfbd5a5,0x2700771974190a0a89ed5a5afbdfbdc0,0xe74ed7c3d70957b6db6d7c9c9b6d0077,0xacd709097b6d7c9779ed09b6dc975ad1,0x9097093edc9fa0c0909c9b6db6d0977,0xb6db6dabdc939709709509097090eb6d,0x193faffaf6afaf66a2940972b7ed0909,0x366fafb988d151c66681151c29632929,0x96f96f0996f33396fb933933933151c3,0x9330035973090996f3b96ed709377333,0x7093357595933a6fa6f09a6f3293a6fb,0xf0bf80bf33291e329730909a6f3b95ad,0x1c331d31d0bf319abd651c31d3310b0b,0x48bed18aed401f1884f4e0f215d15d65,0x41f1a4f4ced2894f1821f440f417b77d,0x2ed12ccd116abaed161d2fb1961dded4,0xd111bcd161d121e61deed1122b4f61d1,0xf61d61d4e1254f7cd2e1e1d8fed61d61,0xbed4f1d2f1d19f1d0fde1d1e161f28c4,0xd4a1f44291ff1d81f442cd4642ccd18b,0x4f96add4f64f1df1d411f4f1d4640ef1,0x44468e4ff1df1d6b1f461e464660bd46,0xd49bbd4d1d19d1d21f1d1dd1d4605f3b,0xe84a1450f44119b4d7b44b1f481f126a,0xdd1d131f1d1d141ed1d41db14dcdd1d1,0xcbda9d1dd1d4e148d1f2e14981fd11d1,0xced25cd6e2d922d92e2114fddb113fd4,0xdd9296d3bdcd2e260f22b7d2221e5cd2,0x19419db441919ecd96de1f1a1e25cd5c,0xf21941915f19a4f415f41915f2641944,0x5f7a442215f19d91963fd46444644261,0x919d141f119d16919d6919d19dae1462,0xf6919d19dd9111693edddd11693ba1f4,0xe7ad44646466446465fddb1125f69e1,0x44606d464494beed497ad4ded47ad464,0x46fd1eb6f5fd7b4446ecd3a7ad7add96,0x4dfed6fd10dd11babafcdb6f170f3e1,0xd04d71bf45d1bf3bbbdab4af1f4ad9cb,0x1404d3dddbd802f1bf1dd91d04d04df0,0x4e12bf64ff0d2091d0f0d11500f0dccd,0xa1588812f2bf154dd557091d2bf2a2bf,0x1c5180f11161dda51c19a51c21d92d94,0xf4ad9d9792cc4ffcd255232f12235fa5,0xbf3bb4f1a3bf0892c26955bb58a45d3b,0x5221288842f3bf35f512f90f80d8a693,0x22fa0f6dd0a2dd41dc51cbaba2225252,0x1f224ba42b22252552855f242fc51c25,0xfd299fd51c257fd220dbdd51c19d51c6,0x4ed73dd4bf11d4bf4e14bf552525dbd9,0xed7b40dd465bf0e04d080b0b52f4bf15,0xdbd0b45f5bf32f57dd73a5bf2a5bf4be,0x61c2027279a29a727061c061c4ba262f,0x2207add45daddadd184ad9127272a9f0,0xe12177522add15550274f721b9a75b52,0x52b9f255522557add55222add211553,0xc46493a7070777c9f7551e2addadd115,0x261c49509a79ad7d759f73a2a261c261,0xf72f4469d64ba444175f1ec6f7759f3a,0x9d2f9f9b1f9fd4f75f4485f44bae9fc6,0x1d6bf2a6bf2b81f4172f166bf282f9a7,0x92f6bf95fe7d0aa2c7272582f91d5529,0x6211dd561c19561c66d96d94a48b5f08,0xe9f29a0662af620b2c561c095f6616d6,0xb2c9a9acdf00a45d7bf4ad9d92b2ce4f,0xa26d0a0aa9f7bf3b91f2c0c7bf83a53,0x79a2022420a4b2c5a0a7bf0b2c092f0a,0x20a5f20a89d8a2dd41d761cbaba22202,0xf7d753dd9b10076b2c50a5b2c20a761c,0xf3ba1f9b185f125d8bf090977b2c50af,0x1090984b2c8bf2af009097098bf11d8b,0x71d2a71d71d07b46494971db0ff0d7db,0xd94a6107788b2c71d49000aa2c7f0d50,0x6119c4d496695f21dd68ad198ad8ad11,0xdddcd0a9725661496ab2c8ad011688d6,0xaa9cb2c25ead2dbb2c8cdc5d0aa5f22,0xd2d4d9b2c5a0ad2d41dd2d0aa9ba2d2d,0xd90a8db2c5ad2dab2c00e0a5ed0a5a99,0x52d52d7494952d57073939772745d74a,0x557709db2c52d4901e76ed70977b5f7,0x70970af73dd755d755d55d2e155d0055,0xb2c169bf7709eb2c55d1075ad7097c3d,0xbddbd91d70c2c7a99bf2a9bf81fd9b1f,0x7a92a0eabf1649a988882c2c9bf1c2c1,0xd777a9a9abf4950057577c2c7a970c2c,0x591d071d71d2a71d08fdd1f18c2c1671,0x71d71d8cc2c08ac2c71d9c2c0b3d00a9,0xd73e71d7c97492fdc98fdec2cc98fdc9,0xd71dfc2cc974dd7c2c791d591d91d771,0xd8ad3e1f2f2e15d2c74d2c78880d2c71,0xe164b9c2c11491c2c11498ad68ada98a,0xf2f6a9118d2c49bbf66d2ca98ad8ad01,0x93c2ca9d2dcbd1ea95a97a955ea2aa91,0x9bd2ca989d2cead2da918d2d2c8a22fa,0x91ad2da98aa9cd2ca95eaead2dd2da9a,0xd5a6bbc2c8a0ed2d5ad2d8aa91aa95aa,0xa8dd2cea5ad2dd2d6d2ca90ea5a28de5,0x3f03f46463fd46403f63e053e0fd2c8,0x2abbf600e0d7fda94c2c2a03f2a03f2a,0x70077a972a716cbfe0d80e2ceaea03f,0x774d2c7cc2c75c2c752d52d7494952d0,0x74e2c0973e2c752d749771bdd2c52d49,0x1e52d74909d9f4fd49d9f4952d52d009,0x52d52d8d2c49077b9d97d7492c752d09,0x1e55d5e155d108e5dbf71e2c093b9d2c,0xad2c55d55d110576bdc2c76c2c755d09,0xd6f1ad6f6e2ba2e2d95e2dbf7cbf093b,0xfd6f22d921a6d2cab2c2c0f2248d2d6f,0x2205fe19d93e197e2cea0c6e2c1a22d6,0xdee166ebf7a2219193919d9196bbf666,0x31d692af31d13f6913f6913f13f1e125,0xbf31debf696e2c6913f13f51d9169abd,0xc9d64932f49e6f663ae6fe6f5e64ae6f,0x28a80d5fbf49667e2c3ae6fe6f06d966,0x698a52f5ad2c58d6955f1a569525d0a2,0xf1e6976955ca11d69125d25d69ae2c69,0x2e0a0be2cca63d827ed695b2c6963de1,0xf3a9adecd1e3a73a9a9a8bd2a3a4663a,0x1e23f3e2d9be2be2c5a9ad3a26cd3a65,0x23f23fd922210fbd2cbb2c2d0f22fdd2,0xa28a41d871c5e25222ee2c10f8ce2c22,0xf2c8a8a2871c250a8fe2c8a8a8ed6dd8,0xdce2c0a0a8a8a228a8a41d8aba242f21,0xd693ad8af5d8a63d8a6963d8a695ca63,0x3f2c692f2cca63d1a58afd2ceb2c8a9e,0xde2c695f2c05d8a4f2c698a63d8a1a69,0xa0e691a63d6905d695caca63d63d6969,0x6e2c695ca2ca699cddad63d63d6963d1,0xd3a3aee2c3a9e0a6f2c05dcaca63d63d,0x3a5a5a9ad9ad3a1f2c3a9a8bd5a9ad9a,0xe2c3a00a20a5a3bd5a9ad9ad5a5a7c0c,0xd41980dcbe0d392b2f2c5a5a9ad9ad7,0xade0d697aaad2e895890009092e0d19e,0x9caaad7a509cbf09e0de0d9fde0daada,0x3e890e0969e0daade0d7ae0d66d89890,0x969aadaad090925f69697aaad690e895,0x7700909cacaaadaadebf6956b39891e0,0x6d74949c6d00773a72a746709777a71c,0x92e5092f2cc6d495768d709762f7c6dc,0xc71c1577f2cacd1e511dc71cc71c2e16,0x9898969f6ff6f5e1f6f16e58f2c0e69,0x9789894f2c69f6ff6f118b5709897097,0x9097090971e090e33f1094e133f17e50,0x97dbf7709709099bae2c33f33f110570,0xc6d090978f2c7c6d7497090970970970,0x9075709090ec6d09095fd494e0c49c6d,0x2c094ad0396a09099bbe2cc6dc6dfbf4,0x43f662865d665d1965d6619641e6198b,0x9990091999419093943f6999965d0296,0x32d09099951d0951d099951d0e092997,0xd1e098900797907932d090951d993009,0x59009fa99fa73d0973d9973d090e9973,0x2c481c8c2c3343182e53ffa090973d99,0xcf3ebd07f6a293481c33389f2c53fec,0xf2c0cf0fc2c781c9c2c336180cf0cf6a,0x9ebd6adf2c0d2c9f2c00307f781c338b,0x91ed1ed990b534f000900939900d1ed2,0x4f88ef2c1edbf2c01d2c34fac2c99990,0x8d1cf2a1cf46faf2c461cf0033030033,0x317f003030378d81bef2c1cfcf2c0eb7,0xc17f304d2c7cc2c37717f17f60d17f2e,0xf27f827f329329327f0033003730bff2,0x730b003c27f305d2c7dc2c335727]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8_1 : List (List Nat) := decSt W_tab 211 [0x4d38c1a637ab,0x5054e7d9078c6,0x6176c92df3e,0x617681826f7,0x4235fb17e08acbb,0x5054acbdd311b,0x507f46dd9c920,0x53967cdebdb12,0x5054e7d0321a3,0x617678acfc3,0x61aa28c022a,0x5057e0658e47e,0x616f1661fa5,0x5060d8c795fa1,0x61853df2a65,0x6176795ae48,0x616f170f10a,0x6742b80ac1a,0x5054a57693097,0x5060d1804b06c,0x63c53063503,0x6167cf2112e,0x2457df6db00]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_8_1 : LevelNA s28_T 8 s28_d_8_1 := levelStepA_fast (nl := 307) (nx := s28_x_7) (decHints s28_P 705 [0x300302ac81c71e300464646004c81c6,0x296363b66a29771e300c81c2a361e31e,0x5d06bbfa966e96cf2c65d665d6641166,0x646f443fa9699699665d666a9e9303c6,0x99e99943fa965d65d99e99965d646464,0x36a5e343fa9e999403c9965d65d06296,0x29333c5f8d2cc5f330ebfd33bfdbfd8e,0x30900991ed0c5fc5f338303cbfdbfd33,0x960d093090090999ff2c30e2c09103c7,0x9096bd51d0951d094f0c51d77090930,0x90901e795932d0951d303c0091e2c32d,0x3c73d0973d09e973d550909309e2d092,0xf462cf1e0fa0973de9009cbffa090920,0x2c0f81c0e992cf990eaf81c002cf2a2c,0x1d999951d32d9909ea9900092a9946ef,0xe99503c0932d9951d9939932d51d995,0xd32d09990951d09990932d990090951d,0x9932d0e51d9951d9932d0e9951d51d32,0xe7932d32d3cf9951d51d403c99309099,0x9973de9fafa09990973d099909797905,0x999597907999fafa73dfa9973d99e90e,0x7f37f33337f301e3fafa3cf9973d73de,0xf307803c709703c3094e2c709337f093,0x7dbf7747f70947f2e347fee373090937,0x29e9e999e929773cf0947f47f3359333,0xd0cd690cde999e91169693699dd698dd,0xe99e9996931d0cd791b69ebf69699931,0x1c696999690cd69e999e999e99999e90,0x9391c690cd0cd990cde90e99e9e99939,0xe6391c694cf990cd0cd799929e919999,0x3b619699591c3a57f57f9957f2e6403f,0x3f31d63f08fe3591c3a4cf9957f57f06,0x1c4cf31d63f63f336a329331dfbf80e6,0xffa2a5cf2a7946464645cf68e0791c79,0x9979795cf3be9659099fa79791e02a5c,0xd992a99460901e0951d99090faa9a03c,0xd9937999afdd6d99d6d9999d6d0e098b,0xf99a91ce9b03c0e899909090e6bafdd6,0xfa096cfeb0e796cf6cfebfa090910d6c,0xe0999e90e09997cfe97e093e79097979,0x9097cf7cfe99959790790e09fa7cffa0,0x4e09afd99d6d0e997e093cf0909fafa0,0xcf9930900979090ed6d99afd99d6dd6d,0x7f67f89894e167f18e5afdafdd6dd6d4,0x69898967f67f118b5709789555709696,0x97c03c]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
def s28_d_8 : List (List Nat) := (s28_d_8_0 ++ s28_d_8_1)
theorem s28_l_8 : LevelNA s28_T 8 s28_d_8 := (LevelNA_append s28_l_8_0 s28_l_8_1)
def s28_x_8 := toC16 s28_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_8 : 184 = s28_d_8.length := by decide +kernel
def s28_d_9 : List (List Nat) := decSt W_tab 211 [0x5060e18682a14,0x423fd8c9a94a4bb,0x5060e032e1cdc,0x19270dbf4b876,0x1e8473e6230,0x423fd90458c6882,0x5054e7d989005,0x5060e0328ada4,0x423fd8c9a871113,0x5060e03208934,0x5060e0949469e,0x5060d9324888e,0x5054ad293388d,0x67517cad3a8,0x2466ad05998,0x1e8473d065e,0x5054e7d973433,0x5060e032751d2,0x423fd8c996862ef,0x5060d9205da78,0x1e8514b0c0f,0x19270dc0044ef,0x1a81fc004c1a7,0x19270dbfee91d,0x192748ad88b73,0x128bf6c2716,0x1e844fc44b5,0x19270dbec940e,0x1e844f8e19c,0x1e847363dc1,0x19270dbec9408,0x1e7d1117fb1,0x12510802fb0,0x423fd904591d7ca,0x5060e079becf9,0x5060e079b417d,0x5060e03208936,0x506113e21bb9d,0x5054e7d9dff4d,0x553456139274a,0x6176c937d8a,0x5054e7d906b96,0x6176c92d20e,0x5054e7d906ba7,0x617681819c7,0x61aa3194c2e,0x5060e03209655,0x61854f0fa13,0x6185461a309,0x617681826ec,0x423fd8c93d10988,0x5060d8c6e8111,0x5066d1540d1de,0x5060e02933f22,0x61853d44bd5,0x617678acfb8,0x5054acbdd31e3,0x5064229586ea7,0x63c53937f07,0x616f166127a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_9 : LevelNA s28_T 9 s28_d_9 := levelStepA_fast (nl := 184) (nx := s28_x_8) (decHints s28_P 3113 [0x1144882d1a8d14a8d0e29a8d2943ea8d,0x4da8da8d119e29103d1a1d1443e294a1,0x2d4629f6d291914d11c2d41e29a3d487,0xe07f0d0005f0d14d14d2a14d1914d088,0x414d6f0d0b3d0817d14d84d0807df0d1,0xd2a14d14d460046000a0dd8da0d4db6,0xd5e8aa7f0d82a14d14d00314d014d03,0xd3008a4d14d2a23d6003700c0d0085df,0x9e8d10b4aa1d4a1d98112d19f0d70027,0x91912d12d45d1912d12d005139395dd3,0x2524d1e8aa224d24d00512d393912d3,0x9d28c4d12d19b4d100a5d0393901e390,0xd4d15dd03d15dd112d12d00c5d539390,0x4d05b07daa24d24d012d53e12d05dd51,0x7d588877d12d12d67d100847d08c3d52,0x2d0b2d19b2db2d00db2d6e29b2d29d09,0x5939039055b9b90c0d013db9b939000b,0x95059301cdb2d290559595547d500059,0xd0b2db2d00d0eb2d292959599e29b2d2,0xe593013d1e5b93c0d13d5b2d559593b2,0xd08a7db2db2d2929595955057d5a5d50,0x6e29da77fda29a0d1e295559592cd3e4,0x173f11973f29291973f1942d1973f73f,0xe29167d1b4d11960e29d91113b64b84d,0xd11b7d6292949d1980bd73f193929113,0xd0c7d3939895959791920d2977f1906,0xd80db0d94d1e20da6d874d835d20d58,0xd8859d20d0bdb0d5b77d80dc4d79898,0x959797930d0e20da0da6ddada79d35d8,0x6d8935d0e20daa0ecbb9b0d8e7d39898,0xd89097989798e20d80d80d8cb7935da,0xd80d7980db0d790b1cd89d5d80df8d8,0xdb0d26d79f4d8920d20d39d35d3920d8,0x193e39590e39592e3929393980d80d89,0x919cfdcfd419004198cfa3d440e19cfd,0xe4d0226dd6dd1e019cfdcfd0019cfd1,0xf7d794b59dcfd1949d1939390026dd0,0xbad295959000e59390e59393e2b6dd20,0xb3d5bad53bad89badbad50d0ebadbe29,0xbad2929395955597d5c5d53091e5334b,0x4bdd68e0b92e05536d3f7d894bd7dbad,0xd000d2abddbdd4646000aa1cc2d443b6,0x9d7dd2e09a77dd7dd2abddbdd3bdd0bd,0x97dd736d3004b69dbdd2ab7d63903702,0x1c500595939391e295959393929ba1c2,0x93939ba1c192929000e59b9594e8b5ba,0x939391e295959393929ca1c295500595,0x2e593903939aa39395939005ca1c5595,0x600487f6005559593939ca1c19292900,0x85d8aa1e02a87f2a87f87f1e04699d4,0xd60088828d0087f2a18d6008d1e081bd,0xd00dcdd09a64646000290ebd000dcd,0xc0d000dcddcdd00dcdd00dcdd00dcdd0,0xfa1c3e0391e0fa1c05900c0d03959390,0xad9d3c9d31e0cdd00d48d69a79a7008d,0x96196a19619619da19a0d619419fa1c9,0x83f83f196a1983f1983f1942d1983f61,0xd9cf666a19196196d969cf629623d619,0x36196683f19b9193b629cf6a48d61918,0x33393330035935900d34199cf266a2bd,0x83d383d83d50d83d33329383d9a3b9b9,0x373d9d3338d7092e309575959327d309,0x62d338933090959383d33373090983d3,0x983d093acf1e3092938dd09383d83d73,0x2d357acf09783d83d362d8983d0950d0,0x90983d83d2bd3b9337746dacf090936,0xcd4a15d4a415d215d15dacf762d30989,0x415be8d4a4a48f9d18e9d415d115d4a3,0x84a4a66d42ad215d15d180ad1e4a499d,0x128e9d1124a6cd4a1d921e6d258d476d,0x6de6d5e6d2e6d2e6de6d45d0ee6d1251,0x8d21bddbd524d24d23bd525004d8fdde,0x4d20f57bd20ed285bde6de6d4bd1586,0x597f55522297f2184a5d95553e12130f,0x28b5aa5aa55c3d525244f2525797f45d,0x62ed71e51e297f97f1105869f2e52a9d,0xddfd0046008f9d4464a54f4a4d964dfd,0xd5fb3ad50f002adfd002dfddfddb2adf,0x864fdfd2a70f603ed3e037d1e044f23b,0x584a1d96000ad16122d6008a0f0090f2,0xd0522ddb2a22d22d002a22d22d00f2f0,0x39085db0f1e03ed0568d273ad74f0022,0x6ed70088cd22d2a88d12e008d1e047d0,0x2d511f2f0f2f1ad1f2f122d22d005ad5,0xed108ba5d087ed54ad8c0f50e22d01e2,0xa7f7ed94ad9f0f588acd089ed22d22d8,0xd618bb4d670f14bd19a7f1a7f0e19a7f,0xbcd1aed1901f2a7f19fbd917b88d1918,0x2225222aaaa2245d2220b2d9d922bed6,0x290f2220ed21e41d1e241d4e22ad5e20,0x811f2241d41d220a7b8cd228d2287d22,0xd20a279f2aa34d241d41d2294f231f0a,0xb9d5a29b09d1e41d241dba2ba222ba41,0xf0a8ced34d241d41d01f2aa20a7b5ed2,0x7f0041966d41919b7f193e39aa3e3941,0xed19aa390acd00027bd0019b7f19b7fb,0x255545d5554a5d95008ded34d2b7f19a,0x891e11d1155153e111d1001e5398b1e5,0x95597d5c5d57a0f5520f5711d5511d5,0x7ded893b11f11d11d11559b5ad55738d,0x111d11dfed095eed895b4f511d515ccd,0x94ed0911d891e11d125d125d76d125d,0x9bbd893b21f11d11dbcd1aa58946d09,0x7f002ac7fc7f460058d464c7f69e06ad,0x3b31fc7f2abed6aa0029d02b30f2ac,0xc0dc0d00dc0d03460293296ac0d2bccd,0x30c4fc0d3070037b0f74e057c0d0c0d3,0x42d6ab8d36ab8d5e29da29a0d3e29703,0x48d6292919623d31b8d136ab8d6a2929,0x51f6b8d6ab9291e12e29d91e188d136a,0x4644196470d68e0392e01136a292933,0xd70d0070d02a70d192a70d70d460093f,0xd2a51f6b9000ea079ea00020eea2a70,0x3330d333a0d3da3eaea000fd7961f997,0xd3330960d8e360d3aa3335933b933393,0x3b933375e376ed733c9d333760d73360,0x9b9b91e59b95e59771e361f0960d60d3,0x2d533e2d333e2d309e2dae29e2d29595,0xe2d2929b9596e55ad533d9d33327d35e,0x81f293ebd07f3c0dc0d551e30fd09e2d,0x3c0d0c0dc0d00d0ec0d307f2e3007f29,0xed91d3013d3005791d91d7c0dc0d3c0d,0xf3b1f08a1fc0dc0d91f337370d0f91d7,0xf30046290304646004d7f691d7f4f3e4,0x903731e0303002ad7f700d0d7f0333d7,0x2977001e300d7f2a360005f70033590b,0x1118ed12929391f1b8d1292930eb8d8e,0x29000112929c1f38dcdb8db8db90e29,0x460093f0470d6551e059000300000d00,0xb1f02a70d70d2a70d2a70d0070d04646,0xf70d2adcd6790eea00acdea1e0e4d000,0xeaea07903fd070d046f0eaeacbd798d1,0xa0e70d790e70dea93f7993f46f80e70d,0xaeaecd7984fd70d70d1fd93fb90790ee,0xe360d35333b9b933033300d33329333e,0x37e0f71e3e4f3760d71e360d360d60d8,0x2d325f360d33377332bd1f60d60d3e37,0xd60d30e60d349f33349f360d60d73b96,0xfd60d60dc1f3b9337784fa71c32cd760,0xd4e29e2d295959b95e59a71c75fd32b2,0xe2d2929b959555f0f53f4f5e2d530ee2,0x1942d0e19da19a0d19555fd32bcbde2d,0x60e1949d07fe19d9d91e196a0e19290e,0xde91919391966226dcd61919aed21e19,0x6194198cf19e7f219619e92e2b22666f,0xf2e7f6ab51f198e7f19bcf19bcf19419,0xe29e7f20dd6fcde9bcf193919da196e7,0x929da29111bcd132bd19dd130e9dd02f,0xd6a33c1c3b62e6a11f1f386fd9dd9dd5,0xf7f6af7f6af7f6a46a43b66aaa1c6ad3,0x6ab96a8b6a35c1c6bed5c1c6b7d6af7f,0x920d89793939595c1cd3df1f30dd6f7f,0xd89298dd27900797939391e79197941,0x9e989e910d5589893895959798979895,0xb8989090e79f7d798910d7910d8910d7,0x5979ca0910deb79ca79cbd097989ded9,0xca790909798989797910d79eb7926d89,0xd10d551e8930e8950d0e8929898dd89,0x9898910d89e9ca09098989a91c89e91,0x397909098989bbd9b1e8909890e10d09,0x191908f19ae39caca090910d10d6fde9,0x8f08f00191908f791979419004419194,0x3900227c1c79001dd079027900790190,0x9f4d7939797c1c2001e7908f19e91939,0x10d89998920e79001e79190e79479197,0x979eb799910de9ca9b89098979798979,0x79790e10d0910d797910d7999e909997,0xd10de999597909ca7979ca0e79ecd0fd,0x3dd097910d79eb792dd79caca02f0910,0xce910d10dca9b89098910d89e989ca79,0x9596b397909ca0e10d0910de9ca09a91,0x646418f602fe0caca4dd0910d10dfcde,0x2a0dd6b903908bd8bd2a18f18f2a18f4,0x2e362d6e360d333b938bd8bd1b02f18f,0x30953d6e353d39a333033300d333436a,0x3d3359333737ccd73336d3753d73353d,0x989a3f899e29a3f299e597702f0953d5,0x9895eed58953895a3f530950d89a3f8,0x931e89a3fa3f292939591e512f589533,0xd62d0928f0e2962d1e2928f296e59550,0x929b959562d55fed5362d62d528f5362,0x2d362d3335fd335562d33dd0928f28f2,0xd3bc1c3bc1c353d53d7309353d333736,0x53df1f3b9359376adcc1c753d53d0953,0xcc1c74dd0953d]) s28_cfg s28_l_8 s28_n_8 rfl (by decide +kernel)
def s28_x_9 := toC16 s28_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_9 : 60 = s28_d_9.length := by decide +kernel
def s28_d_10 : List (List Nat) := decSt W_tab 211 [0x5060e0328ad94,0x5066d8b663b5b,0x5060e032751c2,0x1e844fc44a5,0x5060e079bece9,0x6176c937d7a,0x61854f1985f,0x5060e03208925,0x61854f0ece3,0x5060e03208926,0x618546195d9,0x617681819bc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_10 : LevelNA s28_T 10 s28_d_10 := levelStepA_fast (nl := 60) (nx := s28_x_9) (decHints s28_P 645 [0x9293977fa0d82da0d29da77f2975d75d,0x5975d3975d75d30d0e75d2912977f592,0x93939aa524d24db908f2d575d75d075d,0x24d595059893d3974d24d03d24d3905,0x4d517d084d5913d398f6d75d75dc2d29,0x9391e29a0dfbda395959393929ccf292,0x903959398b5ccf50030d39ccf3959593,0x8aa39b3d53939b93994d039392e591e3,0xdefd65500393959593939ccf1929290,0x30d00defd09a6b9b9460390a0d0da00,0x590a1d000defdefdb9b900defd39efd,0xfb985db939d8ddcf000eb90398aa0dcf,0xab9b98a4d03900efd00d23d6b9b99adc,0xad4ad94ad94ad927d4ad94acadd9dcf9,0xc4d39d8d039803d088e8d00ecad391ec,0xd81d57d088c3d398c5dcadcad09dd908,0x91b9b9ebdb95929a0d29da329ebd2981,0x9b981db95981d30d00d81d81d00d81d2,0x9b985db95993d390a1d67d00d81d81db,0x9b9b9ffdb95950eb9aa5ffd70c4dffdb,0xdffd5b9b9e5d5987d3d5d081d00d77d2,0xd592e81d291592929ebd29ebd2981d81,0xd295955ffd5f8dffd59a3d897d581d81,0xd6eda6bdaffd50bd59888a7d81d81d1c,0xd9294b77dd909dd93c1c23d29c2d6e42,0x9d906d3c1cb7d29839d42d42d30dda1e,0xe39b90e39590e3930d0e7ba0dfbda39d,0xd3941900419393938f391972d19aaaa1,0x900e3913d391972d72d001972d393972,0xd1939d1900234d0a7d03939c3d34d1e3,0x39039d7d3972d398cf3934d2008c7d72,0xd00e72d34d38f038f8cf80e72d34d34d,0x2d72d49d38f30d3900e34d05bd5d0e72,0x930d0e59a0d59da5934d34de7d0869d7,0x29590e2950d29aa0e59b9b91e59390e5,0x550d5350d595950d5950d50d1e295959,0x50e596be5d5959537d53a4d595984d59,0x929595516d31bc7d50d50d2929555959,0x98dd2950d50d55926d62d59f4d5950d5,0xd1c547d6d1c62d95d53e50d291298dd2,0x1c589d62d1b59d50d50db7d2930d5956,0xf9aecfaa1cecf0ecf00d00f00f8eb96d,0x57d9d1c017d00d00f00f00d00f00d00,0x9a1b8e7d000f00d06decf30db99a9d1c,0x9d1c]) s28_cfg s28_l_9 s28_n_9 rfl (by decide +kernel)
def s28_x_10 := toC16 s28_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_10 : 12 = s28_d_10.length := by decide +kernel
def s28_d_11 : List (List Nat) := decSt W_tab 211 [0x61854f1984f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_11 : LevelNA s28_T 11 s28_d_11 := levelStepA_fast (nl := 12) (nx := s28_x_10) (decHints s28_P 36 [0x98882d6e30daaaa6bda6bda6b0b0e30d,0xc2d30d30da3dda1eaab9874daa03daab,0xaaaa84db9888]) s28_cfg s28_l_10 s28_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 12 := lowSearchA s28_B s28_l_11 (by decide +kernel)

def T_raw : Nat := 4091801500094365576
def wit : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s28_B (by change LowNA s28_R s28_T 12; exact s28_L) h hlt

end PEqualNP.Outside.V_meta_130205__k12

theorem PEqualNP.Outside.V_meta_130205__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4091801500094365576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4091801500094365576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130205__k12.upper, PEqualNP.Outside.V_meta_130205__k12.lower⟩
