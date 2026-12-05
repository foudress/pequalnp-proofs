import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25231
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
def W_tab : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000,0x3333333333333333,0xc0c0c0c0c0c0c0c0,0xaaaa0000aaaa0000,0xffffffff,0xff00ff00,0xffff0000ffff,0x5555ffff5555ffff,0xff00ff00ff00ff,0x5555555555555555,0xcccc0000cccc0000],[0xcccccccc00000000,0x3f3f3f3f3f3f3f3f,0x2222222222222222,0xf0f0f0f0f0f0f0f,0x8888888888888888,0xeeeecccceeeecccc,0xaa00aa00aa00aa00,0xffffffffcccccccc,0x8888000088880000,0xffff000000000000,0xaaaaaaaa,0x5050f0f05050f0f0,0xeaeac0c0eaeac0c0,0xf0f00000f0f00000,0xccccccccffffffff,0xaaaa000000000000],[0x3333333300000000,0xbbbb3333bbbb3333,0xffff0000cccc0000,0xcc00cc00cc00cc00,0x3333000033330000,0xf000f000f000f000,0xaaaaaaaa00000000,0xff000000ff000000,0xffffffff33333333,0xe0e0c0c0e0e0c0c0,0xffffffffaaaa0000,0xf0f0f0f0c0c0c0c0,0x33333333ffffffff,0xcccccccceeeeeeee,0xffffffffc0c0c0c0,0xaaaa0000aaaaaa00],[0x3333ffff3333ffff,0x4444cccc4444cccc,0x7777777777777777,0xeeeeeeeeeeeeeeee,0xaa000000aa000000,0x88888888aaaaaaaa,0x55ff55ff55ff55ff,0xffffffffcccc0000,0xc0c00000c0c00000,0x1111333311113333,0x2222000022220000,0x8888888800000000,0xffffffff88888888,0xcccc000000000000,0xffff0000c0c00000,0xaaaa000088880000],[0xcc00cc00cc00cc,0xc0c0c0c0ffffffff,0xddddffffddddffff,0x5555ffff00000000,0xffff0000,0xccffccffccffccff,0xffff0000ffffff00,0xaaaa0000ffffffff,0xffffff00ffffff,0xeaeac0c0c0c0c0c0,0xffffcccccccccccc,0xffffffffffff,0xcccccccc,0xa0a0a0a0a0a0a0a0,0xfcfcfcfcfcfcfcfc,0x3300330033003300],[0x7777ffff7777ffff,0xeeeeccccaaaa0000,0xeac0eac0eac0eac0,0xc0c0ccccc0c0cccc,0x5555ffff555555ff,0xeeeecccc00000000,0xaaaaaaaa88888888,0xeeeecccccccccccc,0x15153f3f15153f3f,0xcccc0000ffff0000,0xc0c0c0c0f0f0f0f0,0x55ff000055ff0000,0xffc0ffc0ffc0ffc0,0x2222aaaa2222aaaa,0x22222222aaaaaaaa,0x33333333],[0xc000c000c000c000,0x4040c0c04040c0c0,0x33ff33ff33ff33ff,0xee00ee00ee00ee00,0xf0fffff0f0fffff,0xffff000088880000,0xffffffff22222222,0xaaaaaaaa22222222,0xeeeeeeeecccccccc,0xc0f0c0f0c0f0c0f0,0xffccffccffccffcc,0xfff0fff0fff0fff,0xaa00ffffaa00ffff,0xf0000000f0000000,0xffff3333ffff,0xcc00cc00ff00ff00],[0xcccccccc88880000,0x55555555ffffffff,0xfff0fff0fff0fff0,0x3f3f00003f3f0000,0xff000000ff0000,0x33333333cccccccc,0x33003300ff00ff00,0xccccccccffffcccc,0xffffff00ffffff00,0xcfcfcfcfcfcfcfcf,0x2a2a2a2a2a2a2a2a,0x3333333311111111,0x5555ffffffffffff,0x5555ffff4444cccc,0xccccccccffccffcc,0xf3f3f3f3f3f3f3f3],[0xf0f0fffff0f0ffff,0xcc000000cc000000,0xf000f000f000f0,0xddddffffcccccccc,0xeeee0000cccc0000,0xc0c0c0c0ffc0ffc0,0x3030303030303030,0xf3f0f3f0f3f0f3f0,0xeecceecceecceecc,0x3f3f33333f3f3333,0x88880000cccccccc,0xc0c0c0c0eaeaeaea,0x80808080aaaaaaaa,0xaaaa000080800000,0x55005500ff00ff00,0xff00ff00ff00],[0xc0c0c0c0f0c0f0c0,0x7777000077770000,0xffff000033330000,0xfc00fc00fc00fc00,0xffffaa00ffffaa00,0xaaff00ffaaff00ff,0xaa80aa80aa80aa80,0xc0ffc0ffc0ffc0ff,0xff00ffffff00ffff,0x8888aaaa8888aaaa,0xbbbb333333333333,0xaaaa2222aaaa2222,0xffffc0c0c0c0c0c0,0xffff333333333333,0x33330000ffff0000,0xaaaa888888888888],[0xffffffff33330000,0x5500550055005500,0xeeffeeffeeffeeff,0xc0c0c0c0c0c0c0c,0xeac0aa00eac0aa00,0xf0f0f000f0f0f000,0x5050f0f0ff50fff0,0xc0c0c0c0e0e0e0e0,0x7777777755555555,0x5050f0f0505050f0,0xeaea0000c0c00000,0x3333000000000000,0x88880000aaaa0000,0xcccccccc4444cccc,0xfafaf0f0eaeac0c0,0xc000c000ff00ff00],[0x33333333bbbbbbbb,0xbbbb3333aaaa0000,0x8888000000000000,0xeaeaeaeac0c0c0c0,0xbbbbbbbb33333333,0xaaaaaaaa80808080,0x33333333ff33ff33,0xf0f00000f0f0,0xccc0ccc0ccc0ccc0,0xa000a000a000a000,0xeeaaeeaaeeaaeeaa,0xaaffaaffaaffaaff,0x3f3fffff3f3fffff,0xcccc00cccccc00cc,0xf0f000f0f0f000f0,0xaa00aaaaaa00aaaa],[0xffff00ffffff00ff,0x3f003f003f003f00,0xeeeecccceeeeeecc,0x9999333399993333,0xe0e0c0c0c0c0c0c0,0x5555ffff7777ffff,0xaaaaaaaa0000aaaa,0x7373f3f37373f3f3,0xddddffff00000000,0xd0d0f0f0d0d0f0f0,0x1111ffff3333ffff,0xffff3f3fffff,0xc0c00000ffff0000,0xc0c0c0c0ffffc0c0,0x7777777700000000,0x88888888ffffffff],[0xeaeac0c000000000,0xd5d5ffffd5d5ffff,0xffffffffeeeecccc,0xffffffff5555ffff,0x3f3f3f3f,0xcccc0000ffffffff,0x33333333ffff3333,0xfcccfcccfcccfccc,0xf0fff0fff0fff0ff,0xfaaafaaafaaafaaa,0x5050505050505050,0x2200220022002200,0xfcfc0000fcfc0000,0x2a2affff2a2affff,0x2a2a22222a2a2222,0xeac0c0c0eac0c0c0],[0xf0f0a000f0f0a000,0xeac00000eac00000,0x153f153f153f153f,0x2a2a00002a2a0000,0xcccccc00cccccc,0xffc00000ffc00000,0xffc0c0c0ffc0c0c0,0xffc0ff00ffc0ff00,0xaaaaaa00aaaaaa00,0xaaaa00aaaaaa00aa,0x33333333ff00ff00,0xeaeac0c0eaeaeac0,0xe0e0c0c0e0e0e0c0,0x15153f3f3f3f3f3f,0xaaaa222222222222,0xeaeac0c0fafaf0f0],[0x2222000000000000,0xeaeac0c0c8c8c0c0,0xffffffff5050f0f0,0xf0f0f0f05050f0f0,0x3f3f3f3f0c0c0c0c,0x3f3f3f3f003f003f,0x8888000088888800,0x3333ffff0000ffff,0xc0c0c0c0f0f0c0c0,0x3333333300003333,0xffff888888888888,0x77777777ffffffff,0xffffffff77777777,0x1f1f3f3f1f1f3f3f,0x333333337777ffff,0xffffffffeaeac0c0],[0x111133335555ffff,0xaaaa000022220000,0x3333333322220000,0x2222222200000000,0xcccccccc33333333,0x3333333300330033,0xffffffff88880000,0x3333ffff00000000,0xe0e0e0e0e0e0e0e0,0xffccff00ffccff00,0xcccccc00cccccc00,0xa8a8a8a8a8a8a8a8,0xfafafafafafafafa,0x3ff03ff03ff03ff,0xff33ff33ff33ff33,0x5f5f5f5f5f5f5f5f],[0x11ff11ff11ff11ff,0xeee0eee0eee0eee0,0x1133113311331133,0x3330333033303330,0xcc0ccc0ccc0ccc0c,0xfcf0fcf0fcf0fcf0,0xf0c0f0c0f0c0f0c0,0xff0fff0fff0fff0f,0x303ffff0303ffff,0xecececececececec,0xeac0eecceac0eecc,0x3fff33ff3fff33ff,0xaa80aa88aa80aa88,0x2a002a002a002a00,0xea00c000ea00c000,0xaa80aa00aa80aa00],[0xffff0000ffff00,0xf0ffff00f0ffff,0xc000cc00c000cc00,0xffc0ffccffc0ffcc,0x33ffffff33ffffff,0xf0000000f00000,0x55ffffff55ffffff,0xffff00f0ffff00f0,0x7777ffff555555ff,0x6262c0c06262c0c0,0x9d9d3f3f9d9d3f3f,0x7777ffff777777ff,0x88880000aaaaaa00,0x7777777788888888,0x6666cccc6666cccc,0x5555ffff7f7fffff],[0x5555ffff4040c0c0,0x8080aaaa8080aaaa,0x5050f0f04040c0c0,0x7777555577775555,0xc0c0c0c04040c0c0,0x33333333bbbb3333,0x3333333311113333,0x7070f0f07070f0f0,0x5050f0f0f0f0f0f0,0x1515ffff3f3fffff,0xffff7777ffff,0xf0f0f0f0e0e0c0c0,0x1111333333333333,0x4444cccccccccccc,0x4444cccc00000000,0xdcdcfcfcdcdcfcfc],[0xbbbb333300000000,0xbbbb000033330000,0xcccc0000c0c00000,0xaaaa808080808080,0x5555777777777777,0xeeeeaaaacccc0000,0xaaaaaaaa88880000]]

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_2 : List (List Nat) := decSt W_tab 328 [0x1538b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 328 [0x6d3a3,0x69526,0x694e7,0x69397,0x4ef64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 9870352142957185274
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s1_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decSt W_tab 328 [0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 1) (nx := s1_x_3) (decHints s1_P 1 [0]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 9838386788719720616
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SlicePropA s2_R s2_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceDA := [(17361641481138401520,5,[0,1,3,4])]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[3,5,13,23],[1,2,4,9,10,21])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,8192,8388608]
def s2_QM : List Nat := [2,4,16,512,1024,2097152]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 1 63 4 6 64 266305 16777215 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelNA_nil s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 3399988123389603631
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,4,8,32]
def s3_QM : List Nat := [16,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 777445748555516618
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SlicePropA s6_R s6_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SlicePropA s6_R s6_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3]),(71777214294589695,4,[1,0,2])]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,512,2048]
def s6_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 3 1023 6 10 1024 1127000493261825 1152921504606846975 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,2,3,4]]
def s6_d_4 : List (List Nat) := decSt W_tab 328 [0x2210d42,0x21f6164]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 2 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 2) (nx := s6_x_4) (decHints s6_P 9 [0x248180031]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 646839366466537722
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceDA := [(12297829382473034410,4,[1,2,3]),(14757395258967641292,4,[0,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,2048]
def s7_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 2 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_4 : List (List Nat) := decSt W_tab 328 [0x2213122,0x21f6164,0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 3 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 8 [0x83808800]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 9845019008500271264
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [32,128,2048,32768]
def s8_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 776882790012029640
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceDA := [(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_4 : List (List Nat) := decSt W_tab 328 [0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 6 [0x888080]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 38545166827057312
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,6,[2,1,4,3]) := mkSliceA (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (71777214294589695,5,[0,1,2,4]) := mkSliceA (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (47851476196393130,4,[1,2,4]) := mkSliceA (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SlicePropA s10_R s10_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,6,[2,1,4,3]),(17361641481138401520,6,[0,1,3,4]),(71777214294589695,5,[0,1,2,4]),(47851476196393130,4,[1,2,4]),(14757395258967641292,6,[0,2,3,4])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[(0,1,3)]),(2,[]),(3,[]),(1,[(2,2,0)]),(0,[]),(4,[(2,2,0)]),(4,[]),(1,[(2,3,0)]),(4,[(2,3,0)]),(0,[(2,2,0)]),(1,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[5,7,12,19,23],[3,4,8,17,18,20,21,26,27,28])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,4096,524288,8388608]
def s10_QM : List Nat := [8,16,256,131072,262144,1048576,2097152,67108864,134217728,268435456]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 12 1023 5 10 1024 1100586419201 1125899906842623 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[5,7,11,12,1,2,0,14,15,9,10,13,16,3,4,17],[8,6,18,19]]
def s10_d_4 : List (List Nat) := decSt W_tab 328 [0x234b948]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 328 [0xfa8e66d62,0xd7b8b55c1,0xd81ee5e9e,0x2ba661e9c,0xd7b8ca91a,0xacddaf07c,0xd7b89b208,0x2b834be98]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 2 [0x33]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 8 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 328 [0xd7b8b6782,0x1a1d6ea4bd6da,0xd81d9075e,0x11464a87475c,0x2ba50c75c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 8) (nx := s10_x_5) (decHints s10_P 36 [0x99b1bb691b5986978558874bb6443866,0x7b89193b01929298b8890]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 5 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 5) (nx := s10_x_6) (decHints s10_P 20 [0x88752211009b52e2133e17e0]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 8 := lowSearchA s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 8029759185026510703
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[],[0]],[0,1,2,3,5,6],[4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32,64]
def s11_QM : List Nat := [16,128]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 3 6 2 4 1365 4095 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,4,5,8,2,15,7,10,11,12,16,19,9,24,18],[25,23,3,13,14,6]]
def s11_d_2 : List (List Nat) := decSt W_tab 328 [0x6477,0x9c9e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelNA s11_T 2 s11_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_2 : 2 = s11_d_2.length := by decide +kernel
def s11_d_3 : List (List Nat) := decSt W_tab 328 [0x6d3b5,0x69b8e,0x81b3e6,0x693a2,0x6f4f7,0x550c4,0x695e4,0x69417,0x694da,0x6a43f,0x3518c,0x72d52,0xc84924]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [0x8080]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 13 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 328 [0x86eb765,0x8bf28da,0x86eb79e,0x69526,0x235d05eda,0x86eb757,0x69397,0x86eb764,0x4ef64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 13) (nx := s11_x_3) (decHints s11_P 23 [0x9db4295bbb319cb884272b682cb8800]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 9 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 9) (nx := s11_x_4) (decHints s11_P 14 [0x888388885b88880]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3382817887813250802
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (12297829382473034410,6,[2,3,1]) := mkSliceA (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (1085102592571150095,4,[3,0,1]) := mkSliceA (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(12297829382473034410,6,[2,3,1]),(17361641481138401520,4,[0,1,3]),(18374966859414961920,4,[0,1,2]),(1085102592571150095,4,[3,0,1])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(1,[(2,2,0)]),(1,[(2,1,0)]),(1,[(1,2,0),(0,3,1)]),(2,[]),(0,[(1,0,1)]),(3,[]),(0,[]),(0,[(0,0,2)]),(1,[(2,0,0)]),(1,[]),(0,[(2,1,0)]),(1,[(2,2,0),(2,0,0)]),(0,[(2,2,0)]),(1,[(2,2,0),(2,1,0)]),(0,[(2,0,0)]),(4,[]),(1,[(2,0,0),(2,1,0)]),(1,[(0,2,0)]),(1,[(1,2,0)]),(1,[(0,2,1)]),(1,[(1,2,1)]),(1,[(0,0,1)]),(1,[(1,0,1)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[1,4,5,6,7,9,10,11,13],[0,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,16,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,4,8,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 24 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[16,4,10,6,1,2,7,9,24,31,26,27,28,20,25,15],[29,32,3,30,18,19,33,34,12,14,17,35,36,37,38,21],[39,40,22,42,43,23,45,48,49,55,56,57,58,59,60,61],[0,5,8,11,13,41,44,46,47,50,51,52,53,54,62,63],[64]]
def s12_d_3 : List (List Nat) := decSt W_tab 328 [0x25293]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 328 [0x137507b97,0x86eb85e,0x2ec9733,0x2216993,0x226082c,0x8755e26,0x2f9b697,0x4407b6e,0x6fd5b1e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 3 [0x90980d]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 9 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 328 [0x358103502,0x135eaac9902,0x2ba58fc97,0xacde4ba9e,0x35811fd22,0x3e9328cda,0x137507cda,0x35811d197,0xd4ed31a75e,0x12061eb92e2,0xb177a46e2,0x2ba50c7b3,0x2ba86f397,0x2b86c81a4,0xace12b19e,0x1205b9db597,0x1205b9c1164,0x47838d4da,0x2ba8a3c17,0xb177a1b5e,0x2ba51b1ca,0x135eaae3597,0x2ba50cdcb,0x2ba50c7a0,0x2b834b78c,0xacddae786,0x2210c0b,0x2ba4f29ff,0x3bf21a397,0x2ba4f29c8,0x2da506ff597,0x2ba4f298c,0x21dc38c,0x2ba4f2986,0x86d1986,0xacddaf82e,0x2b834c82e,0x652b82e,0x2babec55a,0xb5ac85b5e,0x248d10e475e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 9) (nx := s12_x_4) (decHints s12_P 56 [0x8885b1421574861130990d691090e884,0x489190a04bb7939db79298496489b798,0x3eb0cb9b302afb6b3]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 41 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 328 [0x2ba50cf02,0x35811d2da,0x2ba50f2e2,0x1205b9db6da,0x2ba8a3d5a,0x135eaae36da,0x2ba50c757,0x2210597,0x2ba50c764,0x21f6164,0x2ba50c75e,0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 41) (nx := s12_x_5) (decHints s12_P 191 [0xcb26d9d99b08b0c97b00930c96b2026,0x933b49100e8b28b269911abdb18891ab,0xd0d026eb3388afb103e9267a888db59f,0xd131eafb301e0ddb26daca00baeb30f9,0xd411d48fa41b3b3b291e4301d10266f0,0x10701012688810d44241bba1e488821,0x2b6bfa77201b5a2e70101012b10d7101,0xd371d3531b30d53ca36a3551061d3268,0xb87b00d55233b392e581]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 12 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := levelStepA_fast (nl := 12) (nx := s12_x_6) (decHints s12_P 16 [0x88888b92288888cb4e2]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 8 := lowSearchA s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 778824544727003340
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,8,[1,3,4,2]) := mkSliceA (w := 1) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,8,[1,3,4,2])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[2,12,14,17,23,27],[0,1,4,10,16,21,26,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,4096,16384,131072,8388608,134217728]
def s13_QM : List Nat := [1,2,16,1024,65536,2097152,67108864,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 511 6 9 512 35253226045953 18014398509481983 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_8 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelNA s13_T 8 s13_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xffe0]) s13_cfg (LevelNA_nil s13_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 9 := lowSearchA s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 16918030148870662856
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelNA s14_T 3 s14_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 4 := lowSearchA s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12460524401540771052
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceDA := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,16,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12306273760625339080
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceDA := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 5 := lowSearchA s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 12306344129369533128
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (281470681808895,4,[0,1,2,3]) := mkSliceA (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SlicePropA s17_R s17_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SlicePropA s17_R s17_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceDA := [(281470681808895,4,[0,1,2,3]),(17361641481138401520,5,[0,1,3,4]),(18446462603027742720,5,[0,1,2,3])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[3,9,14,22,31],[1,2,8,10,12,18,20,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,512,16384,4194304,2147483648]
def s17_QM : List Nat := [2,4,256,1024,4096,262144,1048576,1073741824]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 3 255 5 8 256 4311810305 1099511627775 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,2,0,3,4,5,6,7,8]]
def s17_d_5 : List (List Nat) := decSt W_tab 328 [0xd7b89b902,0x2ba50d942,0x3060a74da,0xd7b8b56e7,0xd7b8b5597,0xd81d9075e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 1 [2]) s17_cfg (LevelNA_nil s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 6 = s17_d_5.length := by decide +kernel
def s17_d_6 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelNA s17_T 6 s17_d_6 := levelStepA_fast (nl := 6) (nx := s17_x_5) (decHints s17_P 11 [0x15b088508880]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 7 := lowSearchA s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 7668058320836127338
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceDA := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,8,32,64]
def s18_QM : List Nat := [1,4,16,128]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,4,2,7,3]]
def s18_d_2 : List (List Nat) := decSt W_tab 328 [0xa4f,0x2a2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelNA s18_T 2 s18_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelNA_nil s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_2 : 2 = s18_d_2.length := by decide +kernel
def s18_d_3 : List (List Nat) := decSt W_tab 328 [0x4f702,0xa42,0x694e7,0x4ef64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelNA s18_T 3 s18_d_3 := levelStepA_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 3 [0x80]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 4 = s18_d_3.length := by decide +kernel
def s18_d_4 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelNA s18_T 4 s18_d_4 := levelStepA_fast (nl := 4) (nx := s18_x_3) (decHints s18_P 6 [0x548120]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 5 := lowSearchA s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 3458535811912249343
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[],[0,1,2,3,4,5,6,7,8,9,10,11,13],[12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,8192]
def s19_QM : List Nat := [4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 1 7 13 3 8 78536544841 549755813887 s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelNA_nil s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 5 := lowSearchA s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 768654208196595438
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (12297829382473034410,5,[1,4,2,3]) := mkSliceA (w := 1) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceDA := [(12297829382473034410,5,[1,4,2,3])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[2,19,23,27],[0,18,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,524288,8388608,134217728]
def s20_QM : List Nat := [1,262144,2147483648]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 7 4 3 8 585 4095 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelNA s20_T 5 s20_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelNA_nil s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 6 := lowSearchA s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 7957419012188434030
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceDA := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64]
def s21_QM : List Nat := [1,16,128]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,4,1,2]]
def s21_d_3 : List (List Nat) := decSt W_tab 328 [0x4ef9e,0x69397,0x4ef64]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelNA s21_T 3 s21_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelNA_nil s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 3 = s21_d_3.length := by decide +kernel
def s21_d_4 : List (List Nat) := decSt W_tab 328 [0x694da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelNA s21_T 4 s21_d_4 := levelStepA_fast (nl := 3) (nx := s21_x_3) (decHints s21_P 5 [0x83810]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 5 := lowSearchA s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 7705213584706267886
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SlicePropA s22_R s22_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SlicePropA s22_R s22_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SlicePropA s22_R s22_T (14757395258967641292,6,[0,2,3]) := mkSliceA (w := 2) s22_B s11_B s11_L (by decide +kernel)
def s22_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(17361641481138401520,5,[0,1,3]),(14757395258967641292,6,[0,2,3])]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(0,[(2,0,0)]),(2,[(0,1,2),(2,0,0)]),(1,[]),(2,[(0,1,2),(2,3,0)]),(1,[(2,2,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(0,0,1)]),(2,[]),(2,[(0,0,2)]),(2,[(0,1,2)]),(2,[(2,1,0)]),(2,[(2,2,0)])]
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[[]],[1,2,3,5,6,7,9,11,13,14],[0,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384]
def s22_QM : List Nat := [1,16,256,1024,4096,32768]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 19 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,4,10,14,16,2,17,18,19,7,8,22,20,15,21,6],[13,3,5,23,25,26,9,11,24,28,32,33,38,39,42,43],[44,1,12,27,29,30,31,34,35,36,37,40,41]]
def s22_d_4 : List (List Nat) := decSt W_tab 328 [0x4ff1dbf2,0x4ff1ec9a,0x21f7264,0x6680f6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelNA_nil s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 4 = s22_d_4.length := by decide +kernel
def s22_d_5 : List (List Nat) := decSt W_tab 328 [0x2ba50c80a,0x301d3eb9e,0x2ba50c860,0x2ba5128bf,0xacddb427e,0x2ba50c787,0x2ba50e247,0x2b834cc0c,0x47c6db8da,0x2ba8a3d67,0x2ba50c7bc,0x301d3ec0a,0x47ca5895a,0x301d3eb5f,0x258d767,0x301d3ebbc,0x21f61bc,0x2ba50c82b,0x2ba50c7f2,0x2b834c1cc,0xacddaf1c6,0x2ba50d8d3,0x2ba50d89a,0x21f720c,0x86ec806,0x652b82e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelNA s22_T 5 s22_d_5 := levelStepA_fast (nl := 4) (nx := s22_x_4) (decHints s22_P 49 [0x9fb1a91b188156999899994950900800,0x199b9b027b55bb3b18829294950900ba,0xaa39017919]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 26 = s22_d_5.length := by decide +kernel
def s22_d_6 : List (List Nat) := decSt W_tab 328 [0x2ba50c79e,0x2ba50c767,0x2ba8a3d5a,0x258d75a,0x2ba50c75f,0x22106e7,0x21f6164,0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelNA s22_T 6 s22_d_6 := levelStepA_fast (nl := 26) (nx := s22_x_5) (decHints s22_P 139 [0xb009b13b359b9189885b897b1103b889,0xb41a114143401496b0909b5980a0059d,0x10d32008fa4482a0404440008cb4401b,0x40d2930d2284a22a225fb29ab22020d1,0x66197b665e17a56a292232293b1a3e25,0x72b5a30777793b775e08a19662b4a316,0x8a797]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 8 = s22_d_6.length := by decide +kernel
def s22_d_7 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelNA s22_T 7 s22_d_7 := levelStepA_fast (nl := 8) (nx := s22_x_6) (decHints s22_P 19 [0xd90c91338b9185b3e30eb13b33]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 8 := lowSearchA s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 3382254929269763824
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SlicePropA s23_R s23_T (12297829382473034410,5,[2,3,1]) := mkSliceA (w := 1) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SlicePropA s23_R s23_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SlicePropA s23_R s23_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SlicePropA s23_R s23_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(12297829382473034410,5,[2,3,1]),(6148914691236517205,5,[1,2,3]),(18374966859414961920,4,[0,1,2]),(17361641481138401520,4,[0,1,3])]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,2,0)]),(1,[(0,2,1)]),(2,[]),(1,[(2,2,0)]),(1,[(2,0,0)]),(1,[]),(1,[(2,1,0)]),(2,[(0,0,2)]),(3,[]),(2,[(2,0,0)]),(2,[(2,1,0)]),(2,[(2,2,0)]),(2,[(1,0,1)]),(4,[])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s23_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 15 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,9,6,14,7,10,15,16,19,11,17,18,20,21,4],[5,12,22,2,53,23,24,26,29,30,31,32,35,46,8,48],[52,57,59,61,66,67,79,25,27,28,33,34,36,37,38,39],[40,42,45,47,49,50,51,55,56,58,60,62,63,68,69,70],[71,72,73,78,80,41,43,44,13,54,64,65,74,75,76,77],[82,83,84,85,86,87,88,90,1,81,89,93,94,91,92,95],[96,97,98,99,100]]
def s23_d_2 : List (List Nat) := decSt W_tab 328 [0x808a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelNA s23_T 2 s23_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_2 : 1 = s23_d_2.length := by decide +kernel
def s23_d_3 : List (List Nat) := decSt W_tab 328 [0x71170,0x71166,0x1e74a,0x55e4de,0x25293,0x2535c,0x27582,0x10c1c9e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelNA s23_T 3 s23_d_3 := levelStepA_fast (nl := 1) (nx := s23_x_2) (decHints s23_P 3 [0x777]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 8 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := decSt W_tab 328 [0x2218328,0xf1e31ce8,0x26fd954,0x8bf2f4e,0x2218344,0x26ffd34,0x8bf532e,0xe114b723,0x8a8a9a3,0x2218327,0x22107e9,0x2be9eec,0x90df4e6,0x2226213,0x2214627,0x22145f0,0x26fd80c,0x8bf2e06,0x221461a,0x2706b64,0x6d642e6e,0x22145e6,0x8bf7ebe,0x221b290,0x221b2ac,0x221b28f,0x22107eb,0x2fb5c2c,0x94ab226,0x2216d5b,0x137507cef,0x8a857b7,0x22120db,0x255a88c,0x22120c8,0x2403ccc,0x88f92c6,0x675316e,0x8dcdfa2,0x34d9af4,0x99cf0ee,0x221169b,0x2559e4c,0x8a4f446,0x22105e0,0x21e396c,0x86d8f66,0x4bbb6a2e,0x221f017,0x22106a4,0x2211688,0x2331acc,0x88270c6,0x6680f6e,0x2215cbf,0x8dcc4c6,0x2216993,0x226082c,0x8755e26,0x2f9b697,0x2216a5c,0x2f9b6e0,0x21e2114,0x86d770e,0x4407b6e,0x99e7006,0x3e12de4,0x28d5e24,0x7840eae,0x933e8e2e,0x21fe692,0x221d41e,0x28de352,0x6fd5b1e,0x975b67e,0x93e9311e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 17 [0xa92b493b092b395981980b090b787]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 76 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := decSt W_tab 328 [0x22145a8,0x3581211a3,0x22145c4,0x1205b9df5a3,0x2218323,0x2ba8a7c23,0x135eaae75a3,0x22145a7,0x2baa138ec,0x26fd2ec,0x2baa138e6,0x8bf28e6,0x221b28b,0x2ba50cf17,0x35811d2ef,0x2ba50f2f7,0x2213137,0x2ba8a3d6f,0x2ba50e23f,0x221207f,0x2ba50e24c,0x21f7c4c,0x86ed246,0x135eaac9902,0x2ba50cf0f,0x2b83e8aa4,0xacde4ba9e,0x35811fd22,0x3e9328cda,0x35811d2e7,0x35811d197,0xd4ed31a75e,0x2ba50f2ef,0x2b86c81a4,0xace12b19e,0x221f2bc,0x4faa09b22,0x2ba8a67a2,0x221312f,0x22105f3,0x2ba86f3a4,0x2558da4,0x8a4e39e,0x2bc15dd9a,0x1205b9db6e7,0x1205b9db597,0x1205b9c1164,0x47838d4da,0x2ba8a3d67,0x2ba8a3c17,0x2ba50c7bc,0x301d3eb64,0xb177a1b5e,0x221f00a,0x135eaae36e7,0x135eaae3597,0x2ba50d7ff,0x221163f,0x2ba50d80c,0x21f720c,0x2ba50d806,0x86ec806,0x2ba50c7d7,0x2ba50c7a0,0x2b834b78c,0xacddae786,0x2210c0b,0x2ba4f29ff,0x2ba4f29c8,0x22105e0,0x2ba4f298c,0x21dc38c,0x2ba4f2986,0x86d1986,0x2bb14225a,0xacddaf82e,0x3b2815364,0x2f29160e164,0x2b834c82e,0x652b82e,0x2babec55a,0x2215cb2,0x86fa5ae,0xb5ac85b5e,0x8dcb41e,0x248d10e475e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := levelStepA_fast (nl := 76) (nx := s23_x_4) (decHints s23_P 282 [0x888881b2b71eb188590b01908eb80870,0xa14b59fb39882a81e980a1010d009d90,0x88880d381b4a53a19b58b4bdb384a892,0x1c0d680d15a28b0d6a5a1970d35b60d8,0x98e0d7b1e1d2320bd0d6b14b90d8d0d6,0x90cb5c9db893b102dbb0a0d9b5ab0b10,0xb01d0b0daa008801d0b96a5a812d0b01,0x86aa381b11d00bc9220b1b9a07a12d82,0x9298ca017932d79636841d324041d020,0x10a8da219971d9911d561d10bca419a8,0x2b81d42d6891d1681d063a992a9b0eb4,0xdb1d2b0bbca40d0d3b91d8ab32d2c0d8,0x8a82d8913d29820dabda20a1dc1d8be0,0xc9d2d28b2dc9340d9b51d244a892d8b,0xd2823d2e2d550d1bc1d8352282daa61d,0x4b6b71]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 86 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := decSt W_tab 328 [0x22145a3,0x22106ef,0x2ba50cf02,0x35811d2da,0x2ba50f2e2,0x2213122,0x1205b9db6da,0x2ba8a3d5a,0x135eaae36da,0x22106e7,0x2ba50c757,0x2210597,0x2ba50c764,0x21f6164,0x2ba50c75e,0x86eb75e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelNA s23_T 6 s23_d_6 := levelStepA_fast (nl := 86) (nx := s23_x_5) (decHints s23_P 313 [0x100d11888fb33a908cb3bb3338fb0870,0x7003d303150d288820d1123a288810d1,0x890d400a311b02d880d00860d04020bb,0xb0d2090d040bbfb00b030315a448f1d4,0xd0c9b928e0d022a4bb96ad0d0b087a00,0x3a319b2288aa411d2031212499a28812,0x451d40260d3141269888841d248a31d0,0xd114b2b4b4b1b3b70d133e1424861d24,0xa0d09ba902b00b1d072d31108888881,0xd7930d67960892d082d013d686b9b21d,0x3b4a429cb2423d031888bb91d8104b22,0x9e9892963d453d48943baba1d49bf0d4,0x20332185b5b3b42d6b143b6b7a8940d2,0x4bab52d2da29a2c0d250d2999b42873d,0xd7b123bd1d599f9599c3d28a3d293d52,0x2b0b6b2b62]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 16 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelNA s23_T 7 s23_d_7 := levelStepA_fast (nl := 16) (nx := s23_x_6) (decHints s23_P 23 [0x888888e918888889b3bb131731]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 8 := lowSearchA s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 3228004288354331852
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s24_B s18_B s18_L (by decide +kernel)
def s24_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,64,128,1024,2048,8192]
def s24_QM : List Nat := [1,2,16,32,256,512,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelNA s24_T 5 s24_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelNA_nil s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 6 := lowSearchA s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 3382470433548858096
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (12297829382473034410,8,[2,3,4,1]) := mkSliceA (w := 1) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SlicePropA s25_R s25_T (4919131752989213764,5,[2,3,4]) := mkSliceA (w := 2) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SlicePropA s25_R s25_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SlicePropA s25_R s25_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SlicePropA s25_R s25_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SlicePropA s25_R s25_T (3689348814741910323,5,[0,2,3,4]) := mkSliceA (w := 0) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SlicePropA s25_R s25_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SlicePropA s25_R s25_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SlicePropA s25_R s25_T (3689292520605548544,4,[0,2,3]) := mkSliceA (w := 16) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SlicePropA s25_R s25_T (9838263505978427528,5,[2,3,4]) := mkSliceA (w := 3) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SlicePropA s25_R s25_T (1085102592571150095,5,[3,4,0,1]) := mkSliceA (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SlicePropA s25_R s25_T (1080880403494997760,4,[4,0,1]) := mkSliceA (w := 8) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SlicePropA s25_R s25_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SlicePropA s25_R s25_T (6124988953138320640,5,[1,2,4]) := mkSliceA (w := 8) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SlicePropA s25_R s25_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceDA := [(12297829382473034410,8,[2,3,4,1]),(4919131752989213764,5,[2,3,4]),(17294086455919964160,4,[0,1,4]),(17361376567555522560,4,[0,1,3]),(18374966859414961920,8,[0,1,2,4]),(3689348814741910323,5,[0,2,3,4]),(18446462603027742720,8,[0,1,2,3]),(6148914691236517205,6,[1,2,3,4]),(3689292520605548544,4,[0,2,3]),(9838263505978427528,5,[2,3,4]),(1085102592571150095,5,[3,4,0,1]),(1080880403494997760,4,[4,0,1]),(17361641481138401520,5,[0,1,3,4]),(6124988953138320640,5,[1,2,4]),(6148820867675914240,5,[1,2,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,3,0),(2,0,0)]),(1,[(2,0,0)]),(2,[]),(1,[]),(3,[]),(0,[(1,3,0),(0,4,2),(2,5,0)]),(4,[(1,1,2),(0,4,3),(2,5,0)]),(1,[(2,2,0)]),(5,[]),(0,[(2,0,0)]),(4,[(2,1,0),(0,4,0),(2,2,0)]),(6,[(2,1,0),(0,4,0),(2,2,0)]),(7,[]),(4,[(2,1,0),(0,4,0),(1,4,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[]),(4,[]),(6,[]),(0,[(0,3,0),(2,4,0)]),(4,[(2,1,0)]),(4,[(0,1,2),(2,1,0)]),(0,[(0,3,0),(2,0,0)]),(6,[(0,1,2),(2,2,0)]),(4,[(1,1,2),(0,4,3)]),(12,[]),(0,[(1,3,0),(2,0,0)]),(13,[]),(14,[]),(4,[(2,1,0),(2,2,0)]),(6,[(2,1,0),(2,2,0)]),(4,[(2,1,0),(0,4,0)]),(6,[(2,1,0),(0,4,0)]),(4,[(2,1,0),(1,4,2)]),(4,[(2,2,0)]),(0,[(2,0,0),(0,4,3)]),(6,[(2,2,0),(1,4,1)]),(0,[(0,3,0)]),(4,[(0,1,2)]),(6,[(0,1,2)]),(4,[(1,1,2)]),(6,[(1,1,2)]),(0,[(2,3,0)]),(6,[(2,1,0)]),(6,[(2,2,0)])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[[]],[5,7,9,12,15,20,23,26,27,29],[1,3,8,11,16,19,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [32,128,512,4096,32768,1048576,8388608,67108864,134217728,536870912]
def s25_QM : List Nat := [2,8,256,2048,65536,524288,16777216,268435456,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 47 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[3,1,8,16,27,17,2,36,18,12,14,9,31,4,22,19],[46,20,0,15,32,47,29,45,48,33,40,10,30,50,52,42],[26,49,28,51,55,56,37,5,6,11,13,53,54,35,39,43],[23,24,34,57,38,41,44,59,60,7,21,25,58,61,62,63]]
def s25_d_5 : List (List Nat) := decSt W_tab 328 [0xd7ba40d04,0xd7c56fa6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelNA s25_T 5 s25_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelNA_nil s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 2 = s25_d_5.length := by decide +kernel
def s25_d_6 : List (List Nat) := decSt W_tab 328 [0x114652ef718c,0x482bb6964,0x2ba50c869,0x11464a875d2c,0xd7b89c72c,0x114646590c04,0xd7c56e733,0x11464a8dee2c,0xd7b90582c,0x11474f54e18c,0x1146466b098c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelNA s25_T 6 s25_d_6 := levelStepA_fast (nl := 2) (nx := s25_x_5) (decHints s25_P 61 [0x20b590b0b000d8fa80b61b11866818a9,0xd88b00d9a987b1390b3a87b116b1d91,0x110a87b1107b2e10a083b20a02]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6 : 11 = s25_d_6.length := by decide +kernel
def s25_d_7 : List (List Nat) := decSt W_tab 328 [0x1146e8485942,0x11464a874762,0x11464a8f7c97,0x114648750aa4,0x482bd0eda,0x1146e846ad64,0xd7b8b56eb,0x11474f5824da,0x16220f7d53678c,0x1146486b378c,0xd7b8b5c0b,0x11474f582397,0x11464a85a98c,0xd7b88138c,0x11464a8747f4,0x1146486b48c4,0x114742b7d364]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelNA s25_T 7 s25_d_7 := levelStepA_fast (nl := 11) (nx := s25_x_6) (decHints s25_P 368 [0x290b502224b192b25950330508330ab0,0xb20b9ab000202002983221d05232524b,0x3835db39339303032980dd92007b4b2c,0x1e868a8a464808ade06b5d9390d05559,0x640a594460b6640eaa24328a69a590a4,0xe9e904a00e91e05e194b196b0b641aa8,0x4b7b07b004a8e9e985a004b190ee94a8,0xa9435a0220ab6240864b29fb62220020,0x91c91498a91111b15139ba1116a341d9,0xb000291a1a2981a1a3e030d7e0849104,0x50d24b250d6e030d00a0d291a1a840d7,0x149da140d298b69ebab0202950d2da00,0x1c984949a91b0d1849a9349c980e49a9,0x9a91710a90e49a98a9491c91494911ca,0x2ea861e2622ab29b202098b219c98494,0xdbea2460b66eaea1359454393944ab64,0xc0d8311083c0d3558311130b6]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_7 : 17 = s25_d_7.length := by decide +kernel
def s25_d_8 : List (List Nat) := decSt W_tab 328 [0x11464a874f02,0x1146e84852da,0x11464a874757,0xd7b8b5597,0x11464a874764,0xd7b89b164]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelNA s25_T 8 s25_d_8 := levelStepA_fast (nl := 17) (nx := s25_x_7) (decHints s25_P 260 [0x52a2ab0b92a0ab060d000960d1b1b7b0,0x292a2a293830202a2d9004b29d0d20b,0x94e0db07b4e0d0d292a55a39a00a260d,0xafb06b70d00eb07a045946070d007a0d,0xdb030d7b0070d597a6006a41e867a7,0x690009a5e0e0d2e0fb000eb00040d0,0xf92969698ca0029696b29f9696900f90,0x695bab0b9690ab0f906969041d00b0d0,0xb3194f9f969698dbe0d0db00e69f9f9,0x895773943930e392b38941b3740351d4,0x3939577894893747359895776a45a359,0xb7770e39898b77861d39398959752bca,0x898b772bda3939091e7898b777898]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
def s25_x_8 := toC16 s25_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_8 : 6 = s25_d_8.length := by decide +kernel
def s25_d_9 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_9 : LevelNA s25_T 9 s25_d_9 := levelStepA_fast (nl := 6) (nx := s25_x_8) (decHints s25_P 27 [0x90e7999879799980e798d90e0983e09,0x99879798889a09]) s25_cfg s25_l_8 s25_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 10 := lowSearchA s25_B s25_l_9 (by decide +kernel)

def s26_T : Nat := 778824493187395776
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (12297829382473034410,8,[1,3,4,2]) := mkSliceA (w := 1) s26_B s23_B s23_L (by decide +kernel)
def s26_Z : List SliceDA := [(12297829382473034410,8,[1,3,4,2])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[6,12,15,17,18,23,27],[2,4,8,16,21,26,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,4096,32768,131072,262144,8388608,134217728]
def s26_QM : List Nat := [4,16,256,65536,2097152,67108864,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 255 7 8 256 282578800148737 72057594037927935 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_8 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelNA s26_T 8 s26_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0xffe0]) s26_cfg (LevelNA_nil s26_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 9 := lowSearchA s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 3242359731213249791
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s27_B s11_B s11_L (by decide +kernel)
def s27_Z : List SliceDA := [(12297829382473034410,6,[1,2,3])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[],[0,1,2,3,4,5,6,7,10,11,13],[8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [1,2,4,8,16,32,64,128,1024,2048,8192]
def s27_QM : List Nat := [256,512,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 1 31 11 5 32 1162219258676257 36028797018963967 s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelNA s27_T 6 s27_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x7fe0]) s27_cfg (LevelNA_nil s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 7 := lowSearchA s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 3241515293398019324
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SlicePropA s28_R s28_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SlicePropA s28_R s28_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SlicePropA s28_R s28_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(17361641481138401520,4,[0,1,3]),(18374966859414961920,5,[0,1,2]),(12297829382473034410,5,[1,2,3])]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(3,[]),(3,[(0,1,2)]),(3,[(2,0,0)]),(2,[(2,1,0)]),(3,[(2,1,0)]),(2,[(2,2,0)]),(2,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s28_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 10 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,1,9,0,11,13,10,4,12,14,5,15,6,16,7,8],[2]]
def s28_d_4 : List (List Nat) := decSt W_tab 328 [0x2226c53,0x22166f7,0x8a82e12,0x8a82c17,0x86eb7bc,0x2210c0b,0x21dc38c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelNA s28_T 4 s28_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelNA_nil s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_4 : 7 = s28_d_4.length := by decide +kernel
def s28_d_5 : List (List Nat) := decSt W_tab 328 [0x2210726,0x2ba50cf02,0x8a82d5a,0x2ba50c757,0x2210597,0x21f6164]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelNA s28_T 5 s28_d_5 := levelStepA_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 34 [0x99b0b054948b3b31857116b888143836,0x797b2b084b114]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 6 = s28_d_5.length := by decide +kernel
def s28_d_6 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelNA s28_T 6 s28_d_6 := levelStepA_fast (nl := 6) (nx := s28_x_5) (decHints s28_P 22 [0x22cb1850021b22214020061e0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 7 := lowSearchA s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 3098242344080583423
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SlicePropA s29_R s29_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[],[0,1,2,3,4,5,6,7,9,11,13],[8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,8192]
def s29_QM : List Nat := [256,1024,4096,16384,32768]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 1 31 11 5 32 1162219258676257 36028797018963967 s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelNA s29_T 4 s29_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelNA_nil s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 5 := lowSearchA s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 3080509149960743616
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SlicePropA s30_R s30_T (12297829382473034410,5,[3,1,2]) := mkSliceA (w := 1) s30_B s18_B s18_L (by decide +kernel)
def s30_Z : List SliceDA := [(12297829382473034410,5,[3,1,2])]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,512,2048,8192]
def s30_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 1 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := decSt W_tab 328 [0x22106da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelNA s30_T 5 s30_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x5e0]) s30_cfg (LevelNA_nil s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 6 := lowSearchA s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 3080743397477121996
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (14757395258967641292,7,[0,2,3,4]) := mkSliceA (w := 2) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SlicePropA s31_R s31_T (12297641735351828480,5,[3,1,2]) := mkSliceA (w := 17) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SlicePropA s31_R s31_T (12297829382473034410,8,[3,1,2,4]) := mkSliceA (w := 1) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SlicePropA s31_R s31_T (14757170082422194176,5,[0,2,3]) := mkSliceA (w := 18) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SlicePropA s31_R s31_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SlicePropA s31_R s31_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SlicePropA s31_R s31_T (11574427654092267680,5,[1,3,4]) := mkSliceA (w := 5) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SlicePropA s31_R s31_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SlicePropA s31_R s31_T (17294086455919964160,4,[0,1,4]) := mkSliceA (w := 12) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SlicePropA s31_R s31_T (4919131752989213764,4,[2,3,4]) := mkSliceA (w := 2) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SlicePropA s31_R s31_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SlicePropA s31_R s31_T (9838263505978427528,6,[2,3,4]) := mkSliceA (w := 3) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SlicePropA s31_R s31_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SlicePropA s31_R s31_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SlicePropA s31_R s31_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SlicePropA s31_R s31_T (1085102592571150095,5,[3,0,1,4]) := mkSliceA (w := 0) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceDA := [(14757395258967641292,7,[0,2,3,4]),(12297641735351828480,5,[3,1,2]),(12297829382473034410,8,[3,1,2,4]),(14757170082422194176,5,[0,2,3]),(6148914691236517205,6,[1,2,3,4]),(17361376567555522560,5,[0,1,3]),(11574427654092267680,5,[1,3,4]),(17361641481138401520,7,[0,1,3,4]),(17294086455919964160,4,[0,1,4]),(4919131752989213764,4,[2,3,4]),(5787213827046133840,4,[1,3,4]),(9838263505978427528,6,[2,3,4]),(14699973487531969536,4,[0,2,4]),(18374966859414961920,5,[0,1,2,4]),(18446462603027742720,6,[0,1,2,3]),(1085102592571150095,5,[3,0,1,4])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(1,4,1),(0,1,2)]),(1,[]),(2,[(0,2,3),(2,0,0),(0,5,3)]),(3,[(0,0,2)]),(4,[(0,1,3)]),(5,[(0,0,2)]),(6,[]),(0,[(0,0,3),(1,4,1),(0,5,2)]),(1,[(0,1,2)]),(1,[(0,1,2),(2,0,0)]),(3,[(2,1,0)]),(7,[(0,2,3),(2,4,0)]),(3,[(2,2,0)]),(8,[]),(3,[]),(2,[(2,3,0),(1,4,2),(0,1,5),(2,6,0)]),(7,[(2,1,0)]),(9,[]),(4,[]),(10,[]),(1,[(2,0,0)]),(4,[(2,2,0)]),(4,[(2,3,0)]),(11,[]),(2,[(0,1,2),(1,4,0)]),(0,[(0,0,2),(1,4,1)]),(2,[]),(7,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(0,1,2)]),(2,[(0,1,2),(2,0,0)]),(7,[(0,0,2),(2,1,0)]),(0,[(0,0,2),(2,1,0)]),(12,[]),(2,[(0,2,3),(2,0,0)]),(13,[]),(2,[(2,0,0),(0,4,3)]),(2,[(2,1,0),(2,0,0)]),(2,[(2,2,0),(2,0,0)]),(2,[(2,0,0),(2,3,0)]),(0,[(0,0,3),(1,4,1)]),(7,[(0,0,3),(2,1,0)]),(0,[(0,0,3),(2,1,0)]),(0,[(0,0,3),(2,2,0)]),(14,[]),(5,[(2,2,0)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(2,[(2,0,0)]),(7,[(0,0,3),(2,2,0)]),(15,[(2,3,0)]),(0,[]),(15,[]),(7,[]),(0,[(2,1,0)]),(2,[(0,1,2),(0,4,3),(2,0,0)]),(5,[]),(2,[(0,1,2),(0,4,3),(2,5,0)]),(2,[(0,1,2),(2,4,0),(0,5,3)]),(2,[(0,1,2),(2,4,0),(2,0,0)]),(2,[(0,1,2),(2,4,0),(2,3,0)]),(0,[(2,1,0),(0,4,0)]),(2,[(0,1,2),(2,4,0)]),(0,[(2,1,0),(2,2,0)]),(7,[(2,1,0),(2,2,0)]),(5,[(2,1,0)]),(2,[(0,1,2),(2,0,0),(0,5,1)]),(7,[(2,2,0)]),(2,[(0,1,2),(2,0,0),(2,3,0)]),(2,[(0,2,3),(2,1,0),(2,4,0)]),(2,[(0,2,3),(2,1,0),(2,0,0)]),(2,[(0,2,3),(2,4,0),(2,0,0)]),(7,[(0,2,3),(0,0,4)]),(7,[(0,2,3),(2,1,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(2,1,0),(2,2,0),(2,0,0)]),(2,[(2,1,0),(2,2,0),(2,3,0)]),(2,[(2,1,0),(2,0,0),(2,3,0)]),(2,[(2,2,0),(2,0,0),(2,3,0)]),(2,[(0,0,3)]),(7,[(0,0,2)]),(2,[(0,1,2),(0,4,0)]),(0,[(0,1,2)]),(2,[(0,1,2),(0,4,3)]),(2,[(0,1,2),(0,2,0)]),(2,[(0,1,2),(0,2,3)]),(0,[(2,2,0)]),(2,[(0,1,2),(2,3,0)]),(2,[(0,1,2),(0,0,3)]),(2,[(0,1,0),(0,4,3)]),(2,[(0,1,0),(0,2,3)]),(2,[(0,1,0),(2,4,0)]),(7,[(0,1,2)]),(2,[(0,1,0),(2,2,0)]),(2,[(0,1,0),(2,0,0)]),(2,[(0,1,0),(2,3,0)]),(2,[(0,1,3),(0,0,3)]),(2,[(0,1,3),(2,2,0)]),(2,[(0,1,3),(2,0,0)]),(2,[(0,2,0),(0,4,3)]),(2,[(0,2,0),(0,2,3)]),(2,[(0,2,0),(2,1,0)]),(2,[(0,2,0),(2,4,0)]),(2,[(0,2,0),(2,0,0)]),(2,[(0,2,0),(2,3,0)]),(2,[(0,2,3),(2,1,0)]),(2,[(0,2,3),(0,1,4)]),(2,[(0,2,3),(0,4,0)]),(2,[(0,2,3),(2,4,0)]),(2,[(0,0,3),(2,1,0)]),(7,[(0,2,3)]),(2,[(0,0,3),(2,2,0)]),(2,[(0,0,3),(2,4,0)]),(2,[(0,0,3),(2,0,0)]),(2,[(2,1,0),(2,3,0)]),(2,[(2,2,0),(2,3,0)]),(2,[(2,0,0),(0,4,1)]),(2,[(2,0,0),(0,4,2)]),(2,[(0,2,0)]),(2,[(0,2,3)]),(2,[(2,2,0)]),(2,[(2,3,0)])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[[]],[2,3,7,8,10,12,13,14,15,22,23,25,27,29],[0,1,4,5,17,18,19,21,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,128,256,1024,4096,8192,16384,32768,4194304,8388608,33554432,134217728,536870912]
def s31_QM : List Nat := [1,2,16,32,131072,262144,524288,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 121 8191 14 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,3]) s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[14,1,43,55,23,32,51,20,50,34,13,52,18,3,26,17],[12,6,47,10,5,44,53,8,16,19,21,66,29,85,22,79],[124,4,126,121,125,128,129,33,123,127,38,45,61,130,46,122],[150,36,37,78,24,157,166,170,184,185,42,131,133,134,139,148],[151,154,156,158,165,169,174,178,180,181,183,186,188,197,41,200],[203,204,215,216,231,234,81,118,25,138,140,144,155,31,160,164],[167,168,173,176,182,187,196,198,199,201,212,214,225,228,64,229],[232,86,11,136,137,141,142,145,149,153,159,161,162,171,172,175],[177,179,189,190,191,194,195,202,205,206,209,210,217,219,220,221],[222,223,224,226,62,73,235,237,238,82,132,135,143,152,163,192],[193,40,48,211,227,230,233,236,239,104,120,9,146,147,30,35],[207,208,54,213,218,63,65,240,241,242,243,257,258,264,287,288],[313,314,330,331,115,117,119,58,60,67,71,244,245,246,251,256],[265,266,267,275,293,308,311,317,91,320,321,322,324,326,327,332],[333,335,336,338,339,347,349,350,107,355,359,370,372,109,374,111],[377,378,112,379,382,383,384,385,386,113,387,388,114,116,391,15],[39,49,57,59,69,70,74,76,77,248,249,250,253,254,255,80],[260,261,263,271,272,276,277,279,280,282,283,284,87,289,291,292],[297,298,303,304,305,307,310,315,316,318,319,323,325,328,97,329],[334,337,340,342,343,344,345,346,348,351,352,353,354,356,358,360],[361,362,364,365,366,367,368,369,371,373,380,381,389,390,395,396],[397,399,400,405,0,2,7,27,28,56,68,72,75,247,252,259],[262,83,84,268,269,270,273,274,278,281,285,286,290,294,295,296],[299,300,301,302,306,309,88,312,89,90,92,93,94,95,96,98],[99,100,101,102,103,341,105,106,357,363,108,110,375,376,392,393],[394,398,401,402,403,404,406,407,408]]
def s31_d_3 : List (List Nat) := decSt W_tab 328 [0x210be,0x255ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelNA s31_T 3 s31_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelNA_nil s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_3 : 2 = s31_d_3.length := by decide +kernel
def s31_d_4 : List (List Nat) := decSt W_tab 328 [0x21fa824,0x24c2767,0x21fd505,0x3f1ed476,0x2a49d84,0xb0d33bbc,0x3eb706c,0x240e49c,0xb0b10e16,0x517807c,0x362942c6c,0x2a5c434,0x2a574c4,0x2fe1a44]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelNA s31_T 4 s31_d_4 := levelStepA_fast (nl := 2) (nx := s31_x_3) (decHints s31_P 2 [0x8ba]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 14 = s31_d_4.length := by decide +kernel
def s31_d_5 : List (List Nat) := decSt W_tab 328 [0xd7b8c7203,0xd7cf47de0,0xd7b89f2ba,0xd7fc70bf6,0xdb888dcb6,0xd7bdbcc4c,0xd822b2246,0xd8010c0ee,0xace2ea93c,0x191c7b1b646,0xf52ad8c46,0xd7b8c7493,0xd7bc38ddb,0xd7bb66bdb,0xd7b8b57bb,0xd825c5ca6,0x2bad41ca4,0xd7b8c266b,0xd7c0d06f9,0xd7c0d06d1,0xd7cf7c660,0xd7c0d06aa,0xd7b89b9e3,0xe28023d0e,0x36079fd0c,0xd7c93a320,0xd7c93a351,0xd7b89f7ff,0xd7b89ccf5,0xd801755c6,0xd7b89b95c,0xd7b89f54a,0x2b83ece84,0xd7b89c6ee,0xd7b89ccac,0xd7fdf7ede,0x2b8573edc,0x8269f93bc,0x2ba50d99c,0x2ba7d1bb4,0xd7bb6d4eb,0xd7bb605b4,0x24bb5b4,0xd7bb647ff,0xd7b89f59d,0x2f1009f44,0xd7baa8d1d,0xdb8a976c6,0xd7fdfe936,0x50def309bc,0x2f100e47f,0x24bb5c5,0x3060a7534,0x3060a7545,0xd7c95478f,0xd7b8bc8e7,0xd7b8a24b4,0x2ba513aac,0xd7bdf14cc,0x2baa62ac4,0x2b88bc96c,0x3c13ab544,0xda9d6256e,0x2e24de56c,0xaf7f40dbc,0x8462754fc,0xd830c1d06,0xf0b2a6846,0xd81d99076,0xace8a973c,0x15ba95f39bc,0x2a47484,0xd7d5be9a0,0xd7bb4612a,0xdb66e310e,0xd7b89bf7a,0xd7fc6d8b6,0xd7b89c6b4,0xd7fc8835e,0xd7b91efc9,0xd7fc7883e,0xd8a4cb871,0xd7b9a224c,0xd81e97846,0xd7fcf16ee,0xd8c63e96e,0xd82ca5e86,0xd80affd2e,0xd7b89f85f,0xd7b8a704a,0x2b83f4984,0xe3d076293,0xd7b89f8e8,0xd7fbde0b6,0xd7be25711,0xdf1510cb1,0x30608cfc4,0xd7b91e775,0xd7fc765a6,0x2b83f25a4,0xd7b8a43db,0xd7fd7d026,0x2b84f9024,0xd7b8a4444,0xd7fbd832e,0xd7b8821d1,0xd7dbcd2b1,0x819f8b27c,0x2c2b93bd4,0xeb92b24d1,0x15935cb2d4,0xd7dab3336,0x2ba50c871,0x5729e24fc,0x36292d27c,0xacf12d7fc,0xacddaf192,0x15ba93d0c16,0xb0b0c27c,0x3646d2f5c,0x312e87e999c,0x36293715c,0x21e6b5c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelNA s31_T 5 s31_d_5 := levelStepA_fast (nl := 14) (nx := s31_x_4) (decHints s31_P 57 [0x70d8a0b598598870dd2f870d11ebac2f,0xaf988888e2faa1bca9910d59590b8a1b,0x827d031df950d38d82b38d38d89ea1ba,0x50d800ada51db9b97dd]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 123 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := decSt W_tab 328 [0x11464a874f35,0xd7b89b935,0x11464a877315,0x11464ac0bd8d,0xd7bb6058d,0xd7b8b96ef,0xd7b89f2bc,0x11464a8788b6,0xd81d948b6,0x2ba5108b4,0x1918adf056f,0xd7cf6222f,0x2027a02c8f4ef,0x202847e97a246,0x11464b0a9caf,0x11464b0a9ca0,0xd7b8bbd5b,0x11464a87c11f,0x11464a878ddf,0x1146920a7317,0x11468136e317,0x11464a874f37,0x11464a87624a,0x114e5e1b5586,0x37eb7895584,0x1146f0b07d17,0xd7c0d06a0,0x11464875845f,0x11464875511f,0xd7b89f7df,0x1146963f5717,0xd7b89b937,0x11464875258a,0xd7b89cc4a,0xd7fc6e586,0x2b83ea584,0x11464a87eb67,0x1146813706f7,0x11464a877317,0x114648a31c8c,0x37eb7b74c84,0x3dfbd65c957,0x11464a875977,0x11464882478c,0x114e5e287786,0x11464b36ef6f,0x11468170516f,0x11464ac0bd8f,0x11464ac0d6ff,0x37f011eb644,0x11464ab39b8f,0x11464ab3b4ff,0x114e96dd2646,0x1146813721df,0x114681e6836f,0x1146966ba36f,0xd7bb6058f,0xd7bb61eff,0xd7b89cc9d,0x11468136f646,0xdb888b646,0x2f1007644,0x11469640f50f,0x114696410e7f,0x1146963f6a4c,0x11464a876281,0x11af63f7d246,0x3dfbd65d244,0xd7c95476f,0x1a1d6ea4bd70f,0xd7b8b5734,0xd7b8b997f,0xd7b89f54c,0x11464a878b44,0x2ba510b44,0xd7baa8ccc,0xd81f9e2c6,0x2ba71a2c4,0xd7fdf816e,0x2b857416c,0x37eb7a1e9bc,0x29a70a6dda246,0x114e5e33e9bc,0xacdfd69bc,0x11464a87d07f,0xd7b8b5745,0x37eb82f22c4,0x2ba515074,0x3c13a8c44,0x210495da16244,0x11464ab1f720,0x11464a87c111,0x123e317756e1,0x1146920a7309,0x11464a874f0d,0x11464a87505a,0x114e5e1b4396,0xd7bb46120,0x114648758451,0x123e3175b909,0xd7b89b90d,0x11464875139a,0xd7b89ba5a,0x114648751396,0xd7fc6d396,0x11464a8772ed,0x11464a8750ab,0x114648a30a9c,0x114e5e493a96,0x11464ac0bd65,0x11464ac0c50f,0x11464a8750b4,0x114ea7b0a456,0x11468136e456,0xdb888a456,0x11464a875091,0x11af63f7c056,0xd7b8b63af,0xd7b89bf7c,0x11464a875576,0xd81d91576,0xd7b93914c,0x11464a912746,0xd81e2e746,0x11464876c5ee,0xd7fc885ee,0x11464a8804fe,0x11464a875089,0x11464a8750cb,0x11464a8750bd,0x37eb78aee3c,0xd81d9c4fe,0x114e5e1cee71,0x114e5e1ceeb3,0x114e5e1ceea5,0xacde66e3c,0x114e5ead54de,0x37eb81b54dc,0x11464a874f97,0x123e31a2055a,0x123e837eb4da,0x13af6371e6da,0x1411e9b13475c,0x114e5e6baade,0x11a9fe215a9e,0x3da578f5a9c,0x11946f10da9e,0x13b21553f6da,0x11464a874812,0x11464a8747c4,0x114e5e11759e,0x37eb77f759c,0x11464a880782,0x114e5f079e9e,0xdd7cd0f1a7c,0x114bb74f7ede,0x37c10bd7edc,0xd7b89b997,0x123e3175f7ca,0x123e837d1702,0x13af63704902,0x123e3175b162,0x1411e99010a9c,0x114bb70dd4de,0x13b4c734a7ca,0xd7b89b20d,0x114648c57ade,0xd80173ade,0x1146963f5735,0x13b215525902,0x1146963f4f62,0x114648750ad9,0x11af61e57a9e,0xd7b89b97b,0x114648750b52,0x114648750b04,0x114bb6b39f9e,0x37c10219f9c,0xd7b89c64b,0x1146486b4652,0x1146486b4604,0xd7b89b1c4,0x1146486b459e,0xd7fbd059e,0x2b834c59c,0x114649617642,0xd7b91e6d1,0x37c10219a7c,0x114ce59d849e,0xd8a413ab1,0x8267d1a7c,0x11464a874875,0x1146493d5124,0x114e5ee3811e,0x11468136dbb3,0x114648a301f5,0x11946f3ed19e,0x1146486bad6c,0x37eb77fdd64,0x114bf1981a2e,0x37c4b061a2c,0xdd807f3927c,0x3dfbd65c975,0x3dfbb609ca4,0x37eb7965cd9,0x8a274fa5dc9e,0x114bc787322e,0x11464a9c9ed1,0x114e79693ab1,0x11464b36ee17,0x114f3f20ab5e,0x114681705017,0x1194b8a63b5e,0x11464a85a9e4,0x114ea7aefd86,0x37f011cfd84,0x37eb77fe8ec,0xe361473107c,0x114e96db6d86,0x11946f0710f3,0x13b4c760b55a,0x11946f614ade,0x114681e68217,0x119550164b5e,0x1146966ba38d,0x11468136db99,0x11af9aa74b5e,0xd7b8813dd,0x114681353d86,0xdb886fd86,0x1146486baff6,0xd7fbd6ff6,0x11468136db91,0x11468136dbc5,0x3c4c875107c,0x11946f0710b1,0x11946f071196,0x11946f0710e5,0x50ded0907c,0x11464a87eb85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelNA s31_T 6 s31_d_6_0 := levelStepA_fast (nl := 123) (nx := s31_x_5) (decHints s31_P 872 [0xeb1ca0b59859598a7900d0ecb59798ba,0x4988a171c90baa8491aeb598aa79db59,0xd0b59859ea0b592bdb0b16a18810d1b,0x3d8827d8884850d131d0b591b10b115,0x949445951d294441d13d698b4df2f37d,0x48847d03d8d4d40e03d861d403d8b4d4,0x4cb5980d59871d2e595b23d48d03f61d,0x997915dab7957d4797971d81d40ecb59,0x53d57d453d53d00d53d43d9968dabe4d,0xd0e59b1d5a1d4b4580d8a533d5458a1d,0x180d9971d25d594b1d592b15d45959f4,0x59e0dfa873d171d845d9a0b1b159863d,0x78c90b0bc1d1c9c98c90b5981b73d10e,0x9e0d1593b1855d18893dfa180d3bca99,0x5d151129e1d2a5b4b2979a3d69f0d0b5,0xd8b3d18b80b86b81d6975d78d1192957,0xe1a02d90d95d44973db3d47979f1d78,0xc3d6ae0df1d84912da0d95d994985d99,0x2b95d994aa68d53d20d802d14915d16a,0x82b02d140e590b22d0b9b493d10d5458,0x1b12d180ec91b22d1b1999da295b9929,0x20d119b1d178b5df0dea2988d3d2a10b,0xb59490b65d10b5959496a6955d6a811d,0x8c977d0b0b11b5d0b59f1d10b3e1a5d0,0x7df98ddf9f974949444fb1c5d0b59c3d,0xbf947bf9797947bf9f9e5df98ddd5d48,0x2d2b9997d2bd5d997bf952d79e3d4797,0x21d8a72df9b904d62de3d462d62d00d6,0x897ca18921d0b52d421d8921de5d814d,0xd882d44930d47930d792a14b7d98972,0xa92a874960d0b82d99ab991a60d1a1a3,0xdb91b82d994aa97d62d7892da949752d,0xd98dda60d890b92da948921d88d10d30,0x9777ea1692172d12ad9806da999a7da7,0x72a98977a977a977f5d77888d71714da,0x89700519a906b02b09ac0d9dd11bd989,0xdf97b7529db509392b82a64949094955,0xb0026db7d57936d0e7926d79479c0d9d,0xdb963660b8da8ddb0b7de936d24d0901,0x2da8d8980da2df9b934db913f00eb905,0xd46d09cb593b898934da8d08989a8db,0x9647979624d797947958a89c8d4b9e90,0x1d2b366df9d2956d65b09790979856d7,0xd6e991d886d7b680ad0ad76d61a6f3d9,0x44db9add046d1eb943db9391b76de9f3,0xd44d29d8d86dc7df9dc6da1db6d40db9,0x6b9d0d364d96d0eb954d2bf9d56c6d04,0x9a2d572d5e8d009539539454db9bdd0,0x893a53a4ad7d589b1d74df974d5b6ddb,0xc2d1ad0e892bc7de8d55cbf5de8dd7d5,0x2d22919894b9293593b8954d1ad051ad,0xb983d0a64db9ca9989709a77190b2d7a,0x8984d1b3a08989cdd93d30db984dbb30,0xa2d99d984d2b9b3d929d9d9dddd1d60d,0xd989723a897291e7b2d7f0d199]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := decSt W_tab 328 [0x11464b36ef8d,0x1a1cc74caf50d,0x11469640f5ff,0x1146964134ef,0x1146963f90bc,0x11464a8788f1,0x11af63f7f8b6,0x3dfbd65f8b4,0x1a1cc29114799,0x1146963db18c,0x11464a85a9c1,0x11af63f61986,0x1146486b4869,0x11af61dbb82e,0x11464a874835,0x37eb77fbc7d,0x114e5e11bc16,0x37eb77fbc14,0x8a274f8ef07c,0xd81da2f56,0xed6952b5e,0x114646590b6e,0xd7daacb6e,0x2b6228b6c,0x37eb56d33bc,0xacbc8b3bc,0x37c03a07afc,0x819fbfafc,0x37eb77fb1d4,0x37eb7800664,0x37eb77ff474,0x11464a88709e,0x11464bba421e,0x1147d3d88d5e,0x4cf92e1407c,0x21051712b707c,0xdd7c08462d4,0x31db5d1375e,0xdd7c084b764,0xdd7c084a574,0xd81da309e,0xd830c021e,0xf0b2a4d5e,0xdd7c0e4fc3c,0x15ba93cc07c,0x2a4599c,0x210495da23acc,0x2ba51bacc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelNA s31_T 6 s31_d_6_1 := levelStepA_fast (nl := 123) (nx := s31_x_5) (decHints s31_P 180 [0x9910d4aa33fe7d2ade1d1692ada3d169,0x51b4975bb19eaab1a4da9c8d69da0b3b,0xa16d8c6dedd22dd6d7295723a57cb729,0x1d30dd2d43f300a01d0eb9d2dedd2950,0xedd9d932d60dd2dfdd70589fdd89891,0x42d1d3d12a111a4d74d1d2d0ed7329d9,0x77f6d72957275719c2d78e6dc5d17a4d,0xa89777d98972789777d9891b49789a97,0x989722908dd9897707d707d7d9897273,0xbe6d819df9f93908f8df977d1ef95e0d,0xf7d0b592bdb0b1112]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := (LevelNA_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 288 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := decSt W_tab 328 [0xd7b8b570d,0x202847849d6ef,0x11464a874f17,0xd7b89b917,0x11464a8772f7,0x11464a875957,0x11464ac0bd6f,0x11464ab39b6f,0xd7bb6056f,0x11469640f4ef,0x1a1d6ea4bd6ef,0xd7b8b570f,0xd7b8b707f,0xd7b89cc4c,0x11464a876246,0xd81d92246,0x11464a876244,0x2ba50e244,0x11464a874f09,0xd7b89b909,0x11464a8772e9,0x11464ac0bd61,0xd7bb60561,0x11469640f4e1,0xd7b8b56e5,0xd7b8b5e8f,0xd7b89ba5c,0x11464a875056,0xd81d91056,0x2ba50d054,0x11464a87c10a,0x175faf60e74f02,0x123e317756da,0x11464a878dca,0x1146920a7302,0x11468136e302,0x1622708339bf02,0x11464a874762,0x16220f7d5d3a9e,0x114e5e1b3a9e,0x37eb7893a9c,0x11464875844a,0x123e3175b902,0x11464875510a,0xd7b89f7ca,0x1146963f5702,0x114648750aa2,0xd7b89b162,0x114648750a9e,0xd7fc6ca9e,0x2b83e8a9c,0x16220f7d8bab4a,0x16220f7d8bd592,0x11464a87eb52,0x16220fc6f2c6e2,0x16220fb61f36e2,0x1146813706e2,0x1622708339e2e2,0x11464a8747b3,0x114648a301a4,0x114e5e49319e,0x37eb7b7319c,0x16220fc6f2ad42,0x3dfbd65c942,0x114648822ca4,0x16220f7d6a5c9e,0x114e5e285c9e,0x11464b36ef5a,0x11468170515a,0x16227083732d5a,0x11464ac0bc17,0x11464a8747bc,0x114ea7b09b5e,0x37f011e9b5c,0x11464ab39a17,0x16220fb61f0b5e,0x114e96dd0b5e,0x1146813721ca,0x114681e6835a,0x1146966ba35a,0xd7bb60417,0xd7b89b1b5,0x11468136db5e,0xdb8889b5e,0x2f1005b5c,0x11469640f50d,0x162270833a5b52,0x16227083e95f5a,0x1a1cc74caf4da,0x11469640f397,0x1146963f4f64,0x1622708339b799,0x11464a874799,0x1622708339b75e,0x11af63f7b75e,0x3dfbd65b75c,0xd7b8b57c1,0xd7c95475a,0x1a1d6f099875e,0xd7b88138c,0x11464a85a986,0xd81d76986,0x2ba4f2984,0x1146486b482e,0xd7fbd082e,0x2b834c82c,0x11464a874791,0x11464a8747d3,0x11464a8747c5,0x355e04db84b475e,0x16220f7d53707c,0x37eb77f707c,0x114e5e1170b1,0x114e5e1170f3,0x114e5e1170e5,0x29a70a6dd875e,0x114e5e11707c,0xacddaf07c,0x12dfe27316da,0x3c13a715c,0x210495da1475c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelNA s31_T 7 s31_d_7 := levelStepA_fast (nl := 288) (nx := s31_x_6) (decHints s31_P 2564 [0xfb1b0d1cac91a8a1597900d798ba1e49,0x31d1c940e59494950d18810d1aaa7949,0x8837dfb1151d0b59fb16941d9927d1c9,0x48e4d7ad4d523d1e4161d19fbba7a794,0x59805d571d5970d79444848d79833d7a,0xd41b4a1d5943d5448857d79581d3e4,0x4594935d563d4525d5b1d4441d0d99db,0x873d459845d591e419d0d999b61d0e59,0xd2983d193b1e0d2923d4cb8a296bdb59,0xd7ad4d461dc9c97a9ac949f0d0e29893,0xa88599ac9a3d7ac9855d1997a83d19e0,0x1b3dc975d15959b1d5980de1d31d1ca9,0xd6b49b0d49c3d18895dc9f1d5985d1b,0x8822d11929b3d992b45d5944b81d41db,0x1119295b5d11999a5d1ab12945551888,0x3d7967d7925d798be4d49c5d496b3efb,0x9a987d1a77d796b495b22d1a4b55d1a9,0x1d594b65d5d1d59aa79bb796e48d5da,0x7a99bb99f3d5952d5e3d68d77d791b45,0x973d2963dc910d1aab1a7a7a995b997a,0x972dc904d29e3d53d87d1a69992911dc,0x195b02d19290b55da119999b46b69691,0x92a52af5d19290b56b69a9a914d295bb,0x5a9a96919296ba3d5c1d59b8b3bea6b2,0x16a1917a3b1141806d14982b04d2952d,0xd182d0b59d5d142d1c3d12b1590b150d,0xd599bf4dc96a596a36d126d2b10b1888,0x491b872dc9f3d59e5d6a691c9f0d5935,0x348a2d00334d1e420824dba37941b7d1,0x3e4000856df970d79444c8df91b046d,0x444209924d00d12b008a6d448876d1b0,0xd7d33992334d424d8a12b0854d48b6d0,0x8d2d3300112233222e01ca2e13e7d388,0xf7d3011e2993004001b0d6b49b0d4922,0x1ad7d1179b6d794ba2d6b0efb12e4928,0xa7997d796e4118808d1a07d796bfb2e1,0x9008819d97d07d791b42e097dc2d30da,0x62d54d60d10d1a62d1a3399399339939,0xed1153f493381b19d62d08d1a69991e3,0xda7de7d21d3ba6d78da2a23ed992ed41,0xeda7d5ed21d863f72a4b0b1bf8d71bd2,0x9d2a69a97e6dd978921d6b46d787876,0xe0150d2e14e269227ad75ada7d3ad21d,0x2624d13d6966b493b6ad330011692332,0xd0b09809673fc0d839d6e2d67ed65296,0xbeb19eb198093955b8d6b49eb498bc0,0x61d366966b49aed1919295c0d2888ed,0x9634d23d466059d30617d00361e0196,0x9688ad6e2d693f063290980966198098,0x6000900902008ed85b2091e0d4d46169,0x949608605b29edb3f6ba10aad306a3f3,0x90b60a6b2d47d0a62d3f6c3f096866b4,0x33da98629e3f648bed60a9b090a60a6e,0xaa94aa92a3a529f3f3b4a58ad291939d,0xd3a5abed4a093aaad5a295759d46d3a4,0x9ad0003b49df4d394d194d16b1e020ba,0x2d6560656d71d64646bad30ced94d093,0x6d404f5795c0dc0d8dede2d667ede2de,0x2fd5551fd8b080fd5095093955fed566,0xfd06617d1e0fed656005d17d6f964646,0x7df95e024f6000f980d17d0017df9603,0x4f6081d470d5fd794fd00869d0034f61,0x4f796087fd06fd4fd4e0090090000fd4,0x961fd686d15d8b68b6074f664f398645,0x4f694f390a0a684f40d88fde96be9e9b,0x96fd3ee940d96d40d40d91d6be90b68a,0x5c4f644579cfdb98afde9e940d9b096b,0x5a55569d5deda6d543d54adb0509dfd5,0xb8955efd5d4f54a4a5dad5afd4a5cad5,0x4a4a0955a55a892b3fd8944d4a55a0ef,0xa1d94d0094df994d8e0ead895a55b8fd,0x541bdad005b9fd94df9091e04beedf9,0x90b0960889d0f4fe4f1e0860d0d6b2b,0xd0800f0ffd05f00020360b1d0b9a8638,0xfd555c7d525095860b56b2b05b209000,0x4d63d991a0bd0bd63920f510f515f09f,0xaeb19095581bde910f25f0929e9389d5,0x200b1bd5535f09fad5599d539d74d52,0x960682bd020f45f09000349d35d16b0,0x884bd0055f1e009000090090045d430f,0xf094bd33e92989d3373d991a33339339,0xd5a1999d69dc1d250f09b436bde9b965,0x5a2979d59d0e89a97b8970f891960f5b,0x380963e0d6b4b896bd5a8960f09895a5,0x32332233606383d9963b9d36a9d75f33,0x479e2de2d097b23938a38bd367bd85f3,0x4989bd0a80f95f397bd50b0a9dc2dd1d,0x9680fa5f86296684d29229866809296b,0x9b9d8ad539de7d292a391939292990f2,0x49df0d16a3323bbd29299bdb5f398bd2,0xa18d41b00009bbd38abdc5f39339ad0,0x6990cbd0a64d18d39000a7bd5a9d065d,0xfaa92a3aa0f8b8fa3a8bd19b9da3d863,0x96d93ad9cbdfa393a293aaad559dd93a,0xd9960b0f306e5f362e0d5f60e1d36169,0x2b3d99cae0f13d0f36c0ff5f33606375,0xf1d18d30d18d6e028f0f3012233932e0,0x8801f64d18d30d3900064dc0f00030d,0x2e3b900f33360d95d0cd60d0cd396e30,0xf36031f199fa9a3381b01fb90cd60d39,0xbb7dbdd9d0f89fad69dd2d7802dfa241,0x7bb7bb761fd906f8951fbb7fa2b0bebd,0x1fd9fbd89bb739bb7898979db0f7e6d7,0x300117b2332e01c3d2e1227b4e22cd72,0x1f2ade0f1a81f30f597971f5fd2b1cd3,0x301220021991f381f0071f8888816f19,0x1e00aa9d001d4aaa1f1b000090219f1f,0x11d9910db1f1a5cd3333930883cd26f2,0x9c1f1921381b3cd36f2334bdb9e989d3,0x97fdf7d32d1956f27880946f69697cd4,0xda192182b0b02f7cd27f1fa4df0f40f8,0x99dcadf6da9ead1f2a219270acd19d3d,0xcd32220b1b0b4cdacd229dbd293b5bd5,0x989cd3012331e042d150de1f11921925,0x9330049492e233222e0496b49496b2e4,0x112227b233222e02221a5d2e12222f1,0x192970b551922fbb872e192232f19330,0x3dd6d3ee94e0ae90a0acb7295721932f,0xdd6dd6d390a094bb93cdb919dd6dd6de,0xd552d52b555050a544579509ecdb98cc,0xd590d2b5551bccd0b0b54cdebd59bd29,0x99bcbd893ad0e90d5a55a5a55a5895d8,0xd1ddee00dd89dcdd8d90d90ddb50958,0xecd64d1dd0b2009064dabd30df3d1dd3,0x4d29a0d1e29329e95b9999291a63988,0xda0d0e293bccd1b19296cd291bd4ad29,0xea0d3a3a293a3a293a29d929c6d29a0,0xd9dcdc6da0da0da9293929d96bdd95ad,0xb23393b92bd60d72d4dd60d4ddee33dd,0xc9d219eb19866969eb4981becdb94dd1,0xf19295c9d0931f50f1919dfd2951ed19,0x55dd81e62ed196226688096696964942,0xf0b53ed1921988eb6b6969eb4952f196,0xd198866ff5d1916dd1929578d2191941,0x27bcd1cd6ad82d26dd1cb729a97cd2ac,0x4d20d352f042f11eb6a72f762f20d9cd,0x9bb19190bfcd2b19d9bbd89cbdad71b1,0x951f70fefd2954edc9d519cb7192919a,0x996f7190b519a9bb191982f295c9d191,0xb191992f2955dd619a0f55ed5dd29191,0xf2958191961f56ed70b519290b519a9b,0xc6f7d92975b6f70e89a9a6f7877cb7a2,0xf73a297757a9a972a8cdcb77d9897229,0x7d6f7d9897272cd7d97898977ad777a2,0xdd992f8982f20d720db2fd9789720d7,0xd90dd8920d7220da9789eadbad720d72,0x30121921923930900026b49eb49193dd,0x117b233000e6f300126d2e16e21919,0xd72f3012331e018f6f136d1e28b62f33,0x6d]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 121 = s31_d_7.length := by decide +kernel
def s31_d_8 : List (List Nat) := decSt W_tab 328 [0xd7b8b56ef,0xd7b8b56e1,0x11464a874f02,0xd7b89b902,0x11464a8772e2,0x11464a875942,0x11464ac0bd5a,0x11464ab39b5a,0xd7bb6055a,0x11469640f4da,0x1a1d6ea4bd6da,0xd7b8b5597,0xd7b89b164,0x11464a87475e,0xd81d9075e,0x11464a87475c,0x2ba50c75c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelNA s31_T 8 s31_d_8 := levelStepA_fast (nl := 121) (nx := s31_x_7) (decHints s31_P 684 [0xd7a8da7a10d4aa4ca4888ba497a49449,0x1bafb149449888851d7a41d427d49850,0x8d4f4d49233d247d33e4d404d4d4861d,0xd4393940b09091b41b44480d28858d34,0xe3943d0b6e5b2091d68881d6461d4400,0xd0825d390b0909b1d6440d0d3939a1d0,0xe0d3e09088845d423d448a4090944435,0xa44409091b44455d08d1d0909883d440,0x3d575d5e5b208a3d39581d65d4d4d44c,0x4c3d012d502d0bd090995d5440f1d08b,0xe1d03909b91d0044044aa44409091b44,0x8811d309090044201d0200322d6e0900,0x9e4dd9d998bd9d3939699949699d9d02,0xb2342d6322d2975d3943d0b092981d69,0x9393977d6c5de2dd9d993b5d39a5d1e7,0xf2d3939f2d39699949399f2dd5d387d2,0x2d3200b3d3939a1d0b09091d3231998b,0xe3d393933e5d0f2d99232e39a5d39334,0x85d0c1df3d247d119bf2d1f2d1f2d328,0xb0d06d288f5d314d0f2d1272d304d200,0xd233d1150db0d691ba16d49b0d1b0d1,0x39342d98d201d000f1d090e1d88d07bd,0x888b7d336d0b0d1226d25cd272d33b5d,0x202222e069246d2491e2131d2e1b2d28,0x256d19330011226d27b2c8d231e2335b,0x36d04be5d0ac5d448d4441d4446e5b1e,0xdbe9d99e9d7e3996d08866d0a4469090,0xe9d9969393b7d311de902d9958de9d99,0x95c7d6b6969a9a94919b6d382b66de9,0x9837da9a929db52b2874d19392954d19,0x7d29532d5a1912d558b25da971da9bb1,0xd2976d5a9a956d19834d295be3d3a198,0xa905d2ea98e6d3ad2d5ae7d0ea985ba6,0x86d5aa9a969a93a5b52d5ad3d5a8b63d,0x222397b1e25b2226969224928ab44d3a,0x6d2323322022e02280d2121c4d2e108d,0xf8d320228d124bc2d33001122b2d2220,0xd5d0c3d08b35d113d28d128d128d09d2,0x4b4bb6d396d028d16923]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_x_8 := toC16 s31_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_8 : 17 = s31_d_8.length := by decide +kernel
def s31_d_9 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9 : LevelNA s31_T 9 s31_d_9 := levelStepA_fast (nl := 17) (nx := s31_x_8) (decHints s31_P 31 [0x10d09aa09ca09800d6970d6969ba2e69,0x888841d3927d096969850d398da39]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 10 := lowSearchA s31_B s31_l_9 (by decide +kernel)

def s32_T : Nat := 768637792831586304
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOKA s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SlicePropA s32_R s32_T (12297829382473034410,6,[1,4,2,3]) := mkSliceA (w := 1) s32_B s24_B s24_L (by decide +kernel)
def s32_Z : List SliceDA := [(12297829382473034410,6,[1,4,2,3])]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SlicePropA s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : TabsA := (s32_C.map (mkCutA s32_Z),[],[14,15,17,21,23,25],[1,6,10,12,13,16,22,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsPA s32_R s32_T s32_t := mkTabsPA (cutsGoodA s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16384,32768,131072,2097152,8388608,33554432]
def s32_QM : List Nat := [2,64,1024,4096,8192,65536,4194304,16777216,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfgA s32_R s32_T s32_E s32_t 1 2047 6 11 2048 36046397799139329 (ofL [1152921504606846975,63]) s32_PM s32_QM s32_C16 := mkDagCfgA s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := decSt W_tab 328 [0xd7b8b56da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelNA s32_T 6 s32_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x9e0]) s32_cfg (LevelNA_nil s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowNA s32_R s32_T 7 := lowSearchA s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 7089440698298068672
def s33_R : List Nat := [0,1,2,3,4,5]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,7,23),(5,9,41)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOKA s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SlicePropA s33_R s33_T (47851476185251840,5,[2,4,1]) := mkSliceA (w := 33) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SlicePropA s33_R s33_T (281470681808895,6,[1,2,3,0,5]) := mkSliceA (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SlicePropA s33_R s33_T (1085102592571150095,8,[0,4,3,1,5]) := mkSliceA (w := 0) s33_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SlicePropA s33_R s33_T (12297829382473034410,9,[2,3,4,5,1]) := mkSliceA (w := 1) s33_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SlicePropA s33_R s33_T (4294967295,7,[3,1,2,0,4]) := mkSliceA (w := 0) s33_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SlicePropA s33_R s33_T (67555025202708480,5,[1,0,4]) := mkSliceA (w := 36) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SlicePropA s33_R s33_T (14757395258967641292,6,[2,3,0,4,5]) := mkSliceA (w := 2) s33_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SlicePropA s33_R s33_T (17361641481138401520,10,[3,5,1,0,4]) := mkSliceA (w := 4) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SlicePropA s33_R s33_T (18446462603027742720,9,[2,3,0,5,1]) := mkSliceA (w := 16) s33_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SlicePropA s33_R s33_T (11574427654092267680,8,[3,5,1,4]) := mkSliceA (w := 5) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SlicePropA s33_R s33_T (45036683478958240,5,[5,1,4]) := mkSliceA (w := 5) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SlicePropA s33_R s33_T (18374966859414961920,10,[2,0,4,1,5]) := mkSliceA (w := 8) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_12 : SlicePropA s33_R s33_T (71776119061217280,5,[2,0,1]) := mkSliceA (w := 48) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_13 : SlicePropA s33_R s33_T (17293822573129236480,5,[0,1,5]) := mkSliceA (w := 28) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_14 : SlicePropA s33_R s33_T (11529390970613309440,6,[1,4,5]) := mkSliceA (w := 13) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_15 : SlicePropA s33_R s33_T (17361376567555522560,8,[3,5,1,0]) := mkSliceA (w := 20) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_16 : SlicePropA s33_R s33_T (18374686483949813760,7,[2,0,1,5]) := mkSliceA (w := 24) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_17 : SlicePropA s33_R s33_T (67553994426286080,5,[5,1,0]) := mkSliceA (w := 20) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_18 : SlicePropA s33_R s33_T (12249977903424471040,5,[2,4,1]) := mkSliceA (w := 41) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_19 : SlicePropA s33_R s33_T (17294086455919964160,8,[1,0,4,5]) := mkSliceA (w := 12) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_20 : SlicePropA s33_R s33_T (71777214294589695,7,[2,5,0,4,1]) := mkSliceA (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_21 : SlicePropA s33_R s33_T (17294086451893370880,5,[1,0,4]) := mkSliceA (w := 44) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_22 : SlicePropA s33_R s33_T (12249977906276641280,7,[2,4,1,5]) := mkSliceA (w := 9) s33_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_23 : SlicePropA s33_R s33_T (18374686479671623680,5,[2,0,1]) := mkSliceA (w := 56) s33_B s0_B s0_L (by decide +kernel)
def s33_Z : List SliceDA := [(47851476185251840,5,[2,4,1]),(281470681808895,6,[1,2,3,0,5]),(1085102592571150095,8,[0,4,3,1,5]),(12297829382473034410,9,[2,3,4,5,1]),(4294967295,7,[3,1,2,0,4]),(67555025202708480,5,[1,0,4]),(14757395258967641292,6,[2,3,0,4,5]),(17361641481138401520,10,[3,5,1,0,4]),(18446462603027742720,9,[2,3,0,5,1]),(11574427654092267680,8,[3,5,1,4]),(45036683478958240,5,[5,1,4]),(18374966859414961920,10,[2,0,4,1,5]),(71776119061217280,5,[2,0,1]),(17293822573129236480,5,[0,1,5]),(11529390970613309440,6,[1,4,5]),(17361376567555522560,8,[3,5,1,0]),(18374686483949813760,7,[2,0,1,5]),(67553994426286080,5,[5,1,0]),(12249977903424471040,5,[2,4,1]),(17294086455919964160,8,[1,0,4,5]),(71777214294589695,7,[2,5,0,4,1]),(17294086451893370880,5,[1,0,4]),(12249977906276641280,7,[2,4,1,5]),(18374686479671623680,5,[2,0,1])]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SlicePropA s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_23
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,0)]),(0,[]),(1,[(2,4,0),(0,5,2)]),(2,[(0,1,4),(2,4,0),(0,6,2)]),(3,[(0,2,4),(0,2,3),(0,4,0),(1,6,7)]),(4,[(0,3,4)]),(5,[(0,1,2)]),(6,[(0,2,3)]),(7,[(0,3,4),(2,5,0)]),(8,[(0,4,0),(1,2,5)]),(9,[]),(8,[(0,4,0),(1,2,5),(2,4,0)]),(9,[(2,2,0)]),(3,[(0,4,0),(2,2,0),(0,6,5),(1,6,4)]),(8,[(0,4,0),(2,2,0)]),(9,[(2,3,0)]),(9,[(2,2,0),(2,3,0)]),(9,[(2,1,0)]),(9,[(2,2,0),(2,1,0)]),(10,[]),(8,[(2,2,0),(0,5,0)]),(8,[(2,2,0),(0,5,0),(2,3,0)]),(0,[(2,1,0)]),(7,[(0,3,4),(2,5,0),(2,1,0),(0,7,3),(0,7,0)]),(11,[(0,1,2),(2,5,0),(0,6,3),(1,6,3),(0,8,4)]),(4,[(0,3,4),(2,5,0),(0,6,1)]),(11,[(0,1,2),(2,5,0),(1,6,3),(0,6,0),(0,7,4)]),(4,[(0,3,4),(2,5,0),(0,6,2)]),(7,[(0,3,4),(2,5,0),(2,2,0)]),(12,[(2,1,0)]),(0,[(2,2,0)]),(7,[(0,3,4),(2,2,0),(2,1,0),(0,7,3),(0,7,0)]),(7,[(0,3,4),(2,1,0),(1,6,2),(0,6,0),(0,3,7)]),(5,[]),(12,[(0,2,0)]),(7,[(2,2,0),(0,5,1),(2,1,0),(0,7,0)]),(5,[(2,0,0)]),(7,[(2,2,0),(2,1,0),(1,6,2),(0,6,0)]),(13,[]),(12,[(2,2,0)]),(4,[(1,0,4),(0,3,5)]),(7,[(2,2,0),(2,1,0),(0,6,0),(1,7,4),(0,3,8)]),(7,[(2,1,0),(0,5,0),(1,6,4),(0,3,7),(2,8,0)]),(7,[]),(8,[]),(2,[]),(7,[(2,2,0)]),(1,[(2,4,0)]),(2,[(2,3,0)]),(11,[(0,1,3),(0,5,2),(2,6,0),(2,4,0)]),(2,[(2,4,0)]),(8,[(2,4,0)]),(3,[(2,4,0)]),(8,[(2,4,0),(1,5,2)]),(7,[(2,2,0),(2,1,0)]),(4,[]),(11,[(0,3,0),(2,5,0)]),(11,[(0,3,0),(2,3,0)]),(11,[(2,3,0),(2,2,0)]),(3,[(0,4,0),(2,4,0),(0,6,3)]),(4,[(0,1,2)]),(12,[]),(4,[(2,1,0)]),(6,[]),(4,[(2,4,0)]),(7,[(0,3,4),(1,5,2)]),(11,[(0,1,2),(1,5,3),(0,6,0)]),(3,[(1,2,4),(0,5,0)]),(3,[(0,4,0),(0,4,2)]),(7,[(0,3,4),(1,5,2),(0,2,4)]),(8,[(1,2,4),(0,5,0)]),(7,[(0,3,4),(1,5,2),(2,2,0)]),(7,[(0,3,4),(1,5,2),(2,1,0)]),(3,[(2,2,0),(0,5,0)]),(1,[]),(7,[(0,3,4),(2,2,0),(0,6,5)]),(3,[(0,4,0),(2,5,0)]),(8,[(2,4,0),(0,5,2)]),(3,[(1,2,4),(0,5,0),(2,6,0)]),(3,[(1,2,4),(0,5,0),(2,3,0)]),(2,[(2,3,0),(2,4,0)]),(2,[(2,4,0),(0,5,2)]),(11,[(0,1,2),(0,3,0),(1,5,6)]),(7,[(0,3,4),(0,5,1),(2,1,0),(0,7,0)]),(7,[(0,3,4),(0,5,1),(1,6,2)]),(3,[(0,4,0),(0,2,3),(1,5,6)]),(11,[(0,1,2),(0,5,4),(0,3,0),(1,6,7)]),(8,[(0,2,3),(0,4,0),(1,5,6)]),(3,[(0,4,0),(1,2,5)]),(3,[(0,4,0),(2,4,0)]),(7,[(0,3,4),(0,5,2),(1,5,2)]),(3,[(0,4,0),(1,2,5),(0,4,2)]),(11,[(0,1,2),(0,3,0),(1,5,6),(0,3,2)]),(3,[(0,4,0),(1,2,5),(2,4,0)]),(11,[(0,1,2),(0,3,0),(1,5,6),(2,3,0)]),(2,[(0,0,1)]),(3,[(0,4,0),(1,2,5),(2,6,0)]),(2,[(0,0,1),(2,5,0)]),(7,[(0,3,4),(1,5,2),(2,6,0)]),(11,[(0,1,2),(0,3,0),(1,5,6),(2,7,0)]),(8,[(0,4,0),(1,2,5),(2,6,0)]),(11,[(0,1,2),(0,3,0),(1,5,6),(2,4,0)]),(3,[(0,4,0),(1,2,5),(2,3,0)]),(8,[(0,4,0),(1,2,5),(2,3,0)]),(3,[(0,4,0),(0,4,2),(0,6,3)]),(14,[]),(3,[(0,4,0),(2,2,0)]),(3,[(0,4,0),(0,4,2),(2,2,0)]),(3,[(0,4,0),(0,4,2),(2,5,0)]),(3,[(0,4,0),(0,4,2),(2,6,0)]),(3,[(0,4,0),(0,4,2),(2,3,0)]),(2,[(0,1,4)]),(11,[(0,1,2),(0,3,0),(2,5,0)]),(11,[(0,1,2),(0,3,0),(2,6,0)]),(11,[(0,1,2),(0,3,0),(2,3,0)]),(11,[(0,1,2),(0,3,0),(2,4,0)]),(15,[]),(8,[(0,4,0),(2,4,0)]),(15,[(2,2,0)]),(11,[(0,1,2),(2,3,0)]),(3,[(2,4,0),(2,2,0)]),(3,[]),(11,[(0,1,2),(0,3,2),(2,6,0),(0,7,1)]),(3,[(0,4,2)]),(7,[(0,3,4),(0,2,4),(2,6,0),(0,7,3)]),(8,[(1,2,4)]),(3,[(2,4,0),(1,5,2)]),(4,[(0,1,4)]),(7,[(2,2,0),(1,1,2),(0,6,4)]),(2,[(0,1,4),(1,3,5)]),(3,[(2,2,0)]),(2,[(0,0,1),(2,3,0)]),(2,[(0,1,4),(2,3,0)]),(11,[(0,1,2),(2,5,0),(2,3,0)]),(2,[(0,1,4),(2,4,0)]),(11,[(0,1,2),(2,5,0),(2,4,0)]),(11,[(0,1,2),(2,3,0),(0,6,1)]),(7,[(0,3,4),(2,2,0)]),(11,[(0,1,2),(2,3,0),(2,4,0)]),(16,[]),(17,[]),(3,[(2,2,0),(0,5,4),(0,6,0)]),(8,[(2,2,0),(0,5,4),(0,6,0)]),(11,[(0,1,2),(2,5,0),(0,6,0)]),(2,[(2,3,0),(0,5,0)]),(2,[(2,3,0),(0,5,1)]),(7,[(0,3,4),(2,1,0)]),(3,[(2,4,0),(1,5,2),(0,5,2)]),(7,[(0,3,4),(2,2,0),(1,6,5),(0,6,4)]),(11,[(0,1,2),(2,3,0),(1,6,5),(0,6,2)]),(7,[(0,3,4),(2,2,0),(2,1,0)]),(3,[(0,2,4),(1,2,4),(0,6,0)]),(2,[(0,0,1),(1,5,3)]),(3,[(0,4,0),(0,4,2),(0,2,3)]),(11,[(0,1,2),(0,5,3),(0,3,0),(1,5,7)]),(7,[(0,3,4),(1,2,1)]),(11,[(0,1,2),(0,5,3),(2,6,0),(2,4,0)]),(2,[(0,0,1),(2,4,0)]),(7,[(0,3,4),(2,5,0),(2,1,0)]),(8,[(0,2,4)]),(7,[(0,3,4),(2,1,0),(0,6,3)]),(8,[(0,2,4),(2,3,0)]),(7,[(0,3,4),(2,1,0),(0,6,0)]),(7,[(0,3,4),(2,5,0),(1,6,2)]),(3,[(1,2,4),(0,4,3),(0,5,0)]),(3,[(1,2,4),(0,5,0),(2,2,0)]),(7,[(0,3,4),(1,5,2),(2,5,0)]),(8,[(1,2,4),(0,5,0),(2,2,0)]),(11,[(0,1,2),(1,5,3),(0,6,0),(2,5,0)]),(11,[(0,1,2),(1,5,3),(0,6,0),(2,3,0)]),(3,[(1,2,4),(0,5,0),(2,4,0)]),(11,[(0,1,2),(1,5,3),(0,6,0),(2,4,0)]),(11,[(0,1,2),(2,5,0)]),(8,[(1,2,4),(2,2,0),(0,6,0)]),(3,[(1,2,4),(2,2,0),(0,6,0)]),(11,[(0,1,2),(1,5,3),(2,5,0),(0,7,0)]),(8,[(2,2,0)]),(8,[(1,2,4),(2,4,0)]),(7,[(0,3,4),(1,5,2),(2,2,0),(0,7,3)]),(11,[(0,1,2),(1,5,3),(2,3,0),(0,7,1)]),(3,[(1,2,4)]),(8,[(1,2,4),(2,5,0)]),(8,[(1,2,4),(2,3,0)]),(11,[(0,1,2),(0,5,4),(1,6,3),(0,7,0)]),(2,[(0,0,1),(0,5,4)]),(3,[(0,2,3),(2,2,0),(0,6,0)]),(11,[(0,1,2),(0,5,4),(2,5,0),(0,7,0)]),(7,[(0,3,4),(0,5,1)]),(8,[(0,2,3),(2,4,0)]),(7,[(0,3,4),(2,5,0),(0,6,1)]),(3,[(0,4,0),(1,2,5),(2,2,0)]),(3,[(0,4,0),(1,2,5),(0,4,3)]),(8,[(0,4,0),(1,2,5),(2,2,0)]),(11,[(0,1,2),(0,3,0),(1,5,6),(2,5,0)]),(3,[(0,4,0),(0,4,3),(2,2,0)]),(3,[(0,4,0),(0,4,3),(2,5,0)]),(3,[(0,4,0),(0,4,3),(2,6,0)]),(7,[(0,3,4),(2,2,0),(0,6,1)]),(15,[(0,2,3)]),(8,[(0,2,4),(0,4,0)]),(8,[(0,4,0),(2,5,0)]),(11,[(0,1,2),(0,3,0),(2,5,0),(0,7,6)]),(3,[(0,4,0),(2,2,0),(1,6,4)]),(8,[(0,4,0),(2,2,0),(2,5,0)]),(3,[(0,4,0),(2,5,0),(2,2,0)]),(11,[(0,1,2),(0,3,0),(2,5,0),(2,6,0)]),(3,[(0,4,0),(2,4,0),(2,2,0)]),(8,[(0,4,0),(2,2,0),(2,4,0)]),(11,[(0,1,2),(0,3,0),(2,5,0),(2,3,0)]),(3,[(0,4,0),(2,2,0),(2,3,0)]),(11,[(0,1,2),(0,3,0),(2,5,0),(2,4,0)]),(8,[(0,4,0),(2,2,0),(2,3,0)]),(3,[(0,4,0),(2,5,0),(2,3,0)]),(11,[(0,1,2),(0,3,0),(2,6,0),(2,4,0)]),(11,[(0,1,2),(0,3,0),(2,3,0),(0,7,1)]),(3,[(0,4,0),(2,4,0),(2,3,0)]),(7,[(0,3,4),(1,2,1),(2,2,0)]),(11,[(0,1,2),(0,3,0),(2,3,0),(2,4,0)]),(8,[(0,4,0),(2,3,0)]),(7,[(0,3,4),(0,2,1),(2,6,0),(0,7,3)]),(11,[(0,1,2),(0,3,4),(2,6,0),(0,7,1)]),(7,[(0,3,4),(0,2,1),(2,1,0),(0,7,3)]),(18,[]),(7,[(0,3,4),(1,2,1),(0,5,6),(2,2,0)]),(7,[(0,3,4),(1,2,1),(0,5,6),(2,7,0)]),(7,[(0,3,4),(1,2,1),(0,5,6)]),(3,[(1,4,3),(0,0,5),(1,2,6)]),(11,[(0,1,2),(1,3,4),(0,0,6),(1,5,7)]),(7,[(0,3,4),(1,2,1),(2,5,0),(0,7,6)]),(8,[(0,2,4),(2,4,0)]),(8,[(2,2,0),(0,5,0),(2,4,0)]),(7,[(0,3,4),(0,5,2),(2,6,0)]),(3,[(2,2,0),(0,5,0),(2,4,0)]),(11,[(0,1,2),(2,5,0),(0,6,0),(2,3,0)]),(3,[(2,2,0),(0,5,0),(2,3,0)]),(11,[(0,1,2),(2,5,0),(0,6,0),(2,4,0)]),(7,[(0,3,4),(2,5,0),(2,2,0),(0,7,3)]),(8,[(2,2,0),(2,4,0)]),(7,[(0,3,4),(2,5,0),(2,2,0),(2,1,0)]),(7,[(0,3,4),(2,5,0),(2,1,0),(0,7,3)]),(7,[(0,3,4),(2,5,0),(2,1,0),(0,7,0)]),(8,[(2,2,0),(2,3,0)]),(3,[(2,2,0),(0,5,4),(1,5,4)]),(11,[(0,1,2),(2,5,0),(0,6,3),(1,6,3)]),(7,[(0,3,4),(2,5,0),(0,6,2),(1,6,2)]),(3,[(2,2,0),(1,5,4),(0,5,0)]),(11,[(0,1,2),(2,5,0),(1,6,3),(0,6,0)]),(11,[(0,1,2),(2,5,0),(1,6,3),(0,1,7)]),(7,[(0,3,4),(2,5,0),(1,6,2),(0,3,7)]),(3,[(2,2,0),(1,5,4),(0,6,0)]),(11,[(0,1,2),(2,5,0),(1,6,3),(0,7,0)]),(11,[(0,1,2),(2,5,0),(1,6,3),(0,7,4)]),(4,[(0,3,4),(2,5,0)]),(3,[(2,2,0),(0,5,0),(0,5,3)]),(11,[(0,1,2),(2,5,0),(0,6,0),(0,6,4)]),(7,[(0,3,4),(2,5,0),(1,6,1),(0,3,7)]),(7,[(0,3,4),(2,5,0),(1,6,1),(0,2,7)]),(11,[(0,1,2),(2,5,0),(2,3,0),(0,7,1)]),(3,[(2,4,0),(2,2,0),(2,3,0)]),(11,[(0,1,2),(2,5,0),(2,3,0),(2,4,0)]),(8,[(2,2,0),(2,4,0),(2,3,0)]),(7,[(0,3,4),(2,2,0),(0,6,3),(2,1,0)]),(11,[(0,1,2),(2,3,0),(0,6,1),(2,4,0)]),(3,[(2,4,0),(2,3,0)]),(7,[(0,3,4),(2,2,0),(0,6,5),(1,6,5)]),(11,[(0,1,2),(2,3,0),(0,6,5),(1,6,5)]),(7,[(0,3,4),(2,2,0),(1,6,5),(0,6,3)]),(11,[(0,1,2),(2,3,0),(1,6,5),(0,6,1)]),(8,[(2,4,0),(2,3,0)]),(7,[(0,3,4),(2,2,0),(0,6,3),(1,7,1)]),(7,[(0,3,4),(2,2,0),(1,6,1),(0,3,7)]),(7,[(0,3,4),(2,2,0),(2,1,0),(0,7,3)]),(7,[(0,3,4),(2,2,0),(2,1,0),(0,7,0)]),(3,[(2,4,0),(0,5,3)]),(7,[(0,3,4),(2,1,0),(1,6,2),(0,3,7)]),(7,[(0,3,4),(2,1,0),(1,6,2),(0,6,0)]),(7,[(0,3,1),(2,2,0),(0,6,5)]),(7,[(0,3,1),(1,5,2),(0,6,4),(2,2,0)]),(7,[(0,3,1),(1,5,2),(0,6,4),(2,7,0)]),(2,[(2,3,0),(2,1,0)]),(19,[]),(11,[(0,3,0),(2,5,0),(2,2,0)]),(11,[(0,3,0),(2,5,0),(2,4,0)]),(11,[(0,3,0),(2,3,0),(2,2,0)]),(11,[(0,3,0),(2,3,0),(2,4,0)]),(11,[(0,3,0),(2,2,0),(2,4,0)]),(11,[(2,3,0)]),(20,[]),(7,[(2,2,0),(2,4,0)]),(11,[(2,3,0),(2,2,0),(2,4,0)]),(7,[(0,3,1),(2,2,0),(2,1,0),(0,7,0)]),(7,[(0,3,1),(2,4,0),(2,1,0),(0,7,0)]),(21,[]),(2,[(0,1,4),(2,0,0)]),(11,[(0,3,0),(1,5,4),(0,2,6),(2,3,0)]),(2,[(0,1,4),(2,5,0)]),(2,[(1,3,4),(0,1,5)]),(7,[(0,2,1),(2,2,0),(0,6,1)]),(11,[(0,3,0),(2,1,0),(2,5,0)]),(11,[(0,3,0),(2,1,0),(2,3,0)]),(11,[(0,3,0),(2,1,0),(2,2,0)]),(11,[(0,3,0),(2,1,0),(2,4,0)]),(11,[(0,3,0),(1,3,4),(0,2,6),(2,5,0)]),(11,[(0,3,0),(1,3,4),(0,2,6),(2,3,0)]),(7,[(2,3,0),(2,2,0),(0,6,1)]),(7,[(2,2,0),(0,5,1),(2,4,0)]),(7,[(2,2,0),(0,5,1),(2,1,0)]),(7,[(0,4,1),(2,2,0),(0,6,5)]),(2,[(2,0,0),(2,1,0)]),(7,[(2,3,0),(2,4,0)]),(11,[(0,3,0),(2,1,0),(2,5,0),(2,2,0)]),(2,[(2,0,0)]),(7,[(2,3,0),(2,2,0),(2,4,0)]),(11,[(0,3,0),(2,1,0),(2,5,0),(2,4,0)]),(2,[(2,0,0),(2,4,0)]),(7,[(2,3,0),(2,1,0)]),(7,[(2,3,0),(2,2,0),(2,1,0)]),(15,[(2,3,0)]),(7,[(1,2,1),(2,3,0)]),(15,[(2,3,0),(2,2,0)]),(7,[(1,2,1),(2,3,0),(2,2,0)]),(11,[(0,3,0),(2,1,0),(2,3,0),(2,2,0)]),(11,[(0,3,0),(2,1,0),(2,3,0),(2,4,0)]),(11,[(0,3,0),(2,1,0),(2,2,0),(2,4,0)]),(11,[(0,3,0),(2,5,0),(2,2,0),(2,4,0)]),(8,[(0,4,0),(2,5,0),(2,3,0)]),(2,[(2,1,0),(2,4,0)]),(7,[(2,4,0),(2,1,0)]),(7,[(2,2,0),(2,4,0),(2,1,0)]),(7,[(2,2,0),(2,1,0),(0,6,0)]),(15,[(2,1,0)]),(7,[(1,2,1),(2,4,0)]),(11,[(0,3,0),(2,3,0),(0,6,2),(1,7,4)]),(15,[(2,2,0),(2,1,0)]),(7,[(1,2,1),(2,2,0),(2,4,0)]),(11,[(0,3,0),(2,3,0),(2,2,0),(2,4,0)]),(8,[(0,4,0),(2,4,0),(2,3,0)]),(7,[(2,2,0),(2,1,0),(1,6,2)]),(11,[(0,3,0),(2,4,0),(1,6,5)]),(11,[(0,3,0),(2,4,0),(1,6,3)]),(11,[(2,1,0),(2,3,0)]),(8,[(2,4,0),(0,5,3)]),(4,[(2,3,0)]),(11,[(1,3,4),(0,0,5),(2,3,0)]),(11,[(1,3,4),(0,2,5),(2,3,0)]),(7,[(0,2,1),(1,2,1),(2,5,0),(0,7,6)]),(11,[(0,3,4),(1,3,4),(2,5,0),(0,7,6)]),(11,[(2,1,0),(2,3,0),(2,2,0)]),(11,[(2,1,0),(2,3,0),(2,4,0)]),(11,[(2,1,0),(2,2,0),(2,4,0)]),(7,[(2,3,0),(2,2,0)]),(2,[(2,0,0),(2,3,0)]),(7,[(1,2,1),(0,4,5),(2,3,0)]),(7,[(1,2,1),(0,4,5),(2,3,0),(2,2,0)]),(7,[(1,2,1),(0,4,5),(2,3,0),(2,6,0)]),(7,[(1,2,1),(0,4,5),(2,6,0)]),(7,[(1,2,1),(0,4,5),(2,2,0),(2,6,0)]),(7,[(0,4,1),(2,3,0),(2,1,0),(0,7,0)]),(7,[(0,4,1),(2,2,0),(2,1,0),(0,7,0)]),(11,[(2,1,0),(2,2,0)]),(7,[(2,3,0),(2,4,0),(2,1,0)]),(7,[(2,3,0),(2,1,0),(0,6,0)]),(11,[(2,1,0),(2,3,0),(2,2,0),(2,4,0)]),(7,[(2,3,0),(2,2,0),(2,4,0),(2,1,0)]),(7,[(2,3,0),(2,2,0),(2,1,0),(0,7,0)]),(7,[(2,3,0),(2,4,0),(2,1,0),(0,7,0)]),(7,[(2,3,0),(2,1,0),(1,6,2),(0,6,0)]),(7,[(2,4,0),(2,1,0),(0,6,0)]),(4,[(1,0,4)]),(11,[(2,3,0),(2,4,0),(1,6,3)]),(11,[(2,3,0),(2,4,0),(1,6,3),(0,7,0)]),(11,[(2,3,0),(2,4,0),(1,6,5)]),(11,[(2,3,0),(0,5,4)]),(7,[(2,2,0),(2,4,0),(2,1,0),(0,7,0)]),(7,[(2,4,0),(2,1,0),(1,6,2),(0,6,0)]),(7,[(2,1,0),(1,5,2),(0,5,0),(0,3,6)]),(7,[(2,1,0),(1,5,2),(0,5,0),(0,6,4)]),(11,[(2,4,0),(1,5,3),(0,6,0)]),(22,[]),(7,[(0,3,2),(0,5,1)]),(11,[(0,1,3),(0,5,2)]),(3,[(2,2,0),(0,5,4)]),(2,[(0,0,3)]),(8,[(0,2,4),(2,5,0)]),(7,[(0,3,2),(2,5,0)]),(7,[(0,3,2),(2,2,0)]),(7,[(0,3,2),(2,1,0)]),(7,[(0,3,2),(0,5,4)]),(7,[(0,3,4),(0,5,2)]),(11,[(0,1,3),(0,5,2),(0,3,0)]),(3,[(0,4,2),(0,2,3)]),(11,[(0,1,3),(0,5,2),(0,2,4)]),(7,[(0,3,2),(0,5,4),(0,4,1)]),(3,[(0,4,2),(2,5,0)]),(11,[]),(11,[(0,1,3),(0,5,2),(2,6,0)]),(7,[(0,3,2),(0,5,4),(2,6,0)]),(3,[(0,4,2),(2,4,0)]),(7,[(0,3,2),(0,5,4),(2,2,0)]),(11,[(0,1,3),(0,5,2),(2,3,0)]),(11,[(0,1,3),(0,5,2),(2,4,0)]),(7,[(0,3,2),(0,5,4),(2,1,0)]),(3,[(0,4,2),(2,3,0)]),(7,[(0,3,2),(0,5,1),(1,5,1)]),(11,[(0,1,3),(2,5,0)]),(11,[(0,1,3),(2,3,0)]),(11,[(0,1,3),(2,2,0)]),(3,[(0,4,0),(0,4,3)]),(11,[(0,1,3),(0,5,4),(0,3,0)]),(7,[(0,3,2),(0,5,1),(2,2,0)]),(3,[(0,4,3),(2,4,0)]),(11,[(0,1,3),(0,5,4),(2,3,0)]),(8,[(0,2,4),(0,5,3)]),(3,[(0,4,3),(2,2,0)]),(7,[(0,3,2),(0,5,1),(2,4,0)]),(11,[(0,1,3),(0,5,4),(2,2,0)]),(7,[(0,3,2),(1,2,1)]),(7,[(0,3,2),(1,5,1),(0,4,6)]),(7,[(0,3,2),(1,5,1),(2,2,0)]),(11,[(0,1,3),(0,3,0),(2,5,0)]),(11,[(0,1,3),(0,3,0),(2,6,0)]),(11,[(0,1,3),(0,3,0),(2,3,0)]),(7,[(0,3,2),(2,4,0)]),(11,[(0,1,3),(0,3,0),(2,2,0)]),(11,[(0,1,3),(0,3,0),(2,4,0)]),(7,[(2,1,0)]),(3,[(0,4,0),(2,3,0)]),(7,[(0,3,2),(1,2,1),(0,4,6)]),(11,[(0,1,3),(2,5,0),(0,6,1)]),(3,[(2,4,0),(0,5,2)]),(11,[(0,1,3),(2,5,0),(0,6,2)]),(7,[(0,3,2),(2,5,0),(0,6,4)]),(2,[(2,1,0)]),(11,[(0,1,3),(2,5,0),(2,2,0)]),(7,[(0,3,2),(2,5,0),(2,4,0)]),(11,[(0,1,3),(2,5,0),(2,4,0)]),(7,[(0,3,2),(2,5,0),(2,1,0)]),(11,[(0,1,3),(2,3,0),(0,6,1)]),(3,[(2,4,0),(1,2,4)]),(7,[(0,3,2),(2,2,0),(2,4,0)]),(11,[(0,1,3),(2,3,0),(2,2,0)]),(11,[(0,1,3),(2,3,0),(2,4,0)]),(7,[(0,3,2),(2,2,0),(2,1,0)]),(11,[(2,3,0),(2,4,0)]),(11,[(0,1,3),(2,2,0),(2,4,0)]),(7,[(0,3,2),(2,4,0),(2,1,0)]),(23,[]),(3,[(2,2,0),(2,3,0)]),(7,[(0,3,2),(2,1,0),(0,6,0)]),(11,[(0,1,2),(0,5,3),(1,5,3)]),(3,[(0,2,4),(1,2,4)]),(11,[(0,1,2),(1,5,3)]),(3,[(0,3,4),(1,5,2)]),(11,[(0,1,2),(1,5,3),(0,3,2)]),(7,[(0,3,4),(1,5,2),(0,2,1)]),(7,[(0,3,4),(1,5,2),(0,6,1)]),(8,[(1,2,4),(0,5,3)]),(3,[(1,2,4),(0,4,0)]),(8,[(1,2,4),(0,4,0)]),(11,[(0,1,2),(1,5,3),(0,3,0)]),(2,[(0,3,4)]),(3,[(1,2,4),(0,4,3)]),(11,[(0,1,2),(1,5,3),(0,3,4)]),(8,[(1,2,4),(0,4,3)]),(3,[(1,2,4),(0,5,3)]),(11,[(0,1,2),(1,5,3),(2,3,0)]),(3,[(1,2,4),(2,5,0)]),(11,[(0,1,2),(1,5,3),(2,6,0)]),(11,[(0,1,2),(1,5,3),(2,4,0)]),(3,[(1,2,4),(2,3,0)]),(7,[(0,3,4),(0,5,1),(1,5,1)]),(7,[(0,3,4),(0,5,1),(2,2,0)]),(7,[(0,3,4),(0,5,1),(2,1,0)]),(3,[(0,2,3),(1,4,5)]),(11,[(0,1,2),(0,5,4),(1,6,3)]),(8,[(0,2,3),(1,5,4)]),(8,[(0,2,3),(0,4,0)]),(3,[(0,4,0),(0,2,3)]),(11,[(0,1,2),(0,5,4),(0,3,0)]),(7,[(0,3,4),(0,5,1),(0,2,4)]),(11,[(0,1,2),(0,5,4),(0,3,2)]),(3,[(0,2,3),(2,4,0)]),(11,[(0,1,2),(0,5,4),(2,3,0)]),(7,[(0,3,4),(1,5,1),(0,4,1)]),(7,[(0,3,4),(1,5,1),(2,2,0)]),(7,[(0,3,4),(1,5,1)]),(11,[(0,1,2),(0,3,0),(0,3,2)]),(11,[(0,1,2),(0,3,0),(0,2,4)]),(3,[(0,4,2),(0,5,3)]),(7,[(0,3,4),(0,2,4),(0,6,1)]),(11,[(0,1,2),(0,3,2),(0,6,4)]),(3,[(0,4,2),(2,2,0)]),(11,[(0,1,2),(0,3,2),(2,5,0)]),(7,[(0,3,4),(0,2,4),(2,5,0)]),(11,[(0,1,2),(0,3,2),(2,6,0)]),(7,[(0,3,4),(0,2,4),(2,6,0)]),(7,[(0,3,4),(0,2,4),(2,2,0)]),(11,[(0,1,2),(0,3,2),(2,3,0)]),(11,[(0,1,2),(0,3,2),(2,4,0)]),(7,[(0,3,4),(0,2,4),(2,1,0)]),(7,[(0,3,4),(0,2,1),(1,5,6)]),(11,[(0,1,2),(0,3,4),(1,5,6)]),(8,[(0,4,3),(1,2,5)]),(7,[(0,2,1),(2,5,0)]),(7,[(0,2,1),(2,2,0)]),(7,[(0,3,4),(1,2,1),(0,4,6)]),(2,[(1,3,4)]),(7,[(1,2,1),(2,2,0)]),(7,[(0,3,4),(0,4,1),(1,2,6)]),(3,[(0,2,3),(2,2,0)]),(11,[(0,1,2),(0,2,4),(2,5,0)]),(7,[(0,3,4),(0,4,1),(2,5,0)]),(7,[(0,3,4),(0,4,1),(2,2,0)]),(11,[(0,2,4),(2,3,0)]),(11,[(0,1,2),(0,2,4),(2,3,0)]),(3,[(0,2,3),(2,5,0)]),(7,[(0,3,4),(0,4,1),(2,6,0)]),(7,[(0,3,4),(0,4,1),(2,1,0)]),(7,[(0,3,4),(2,5,0),(0,6,2)]),(8,[(2,2,0),(0,5,4)]),(11,[(0,1,2),(2,5,0),(0,6,3)]),(11,[(0,1,2),(2,5,0),(1,6,3)]),(3,[(2,2,0),(1,5,4)]),(11,[(0,1,2),(2,3,0),(0,6,5)]),(7,[(0,3,4),(2,2,0),(1,6,5)]),(11,[(0,1,2),(2,3,0),(1,6,5)]),(7,[(0,3,4),(2,2,0),(0,6,4)]),(11,[(0,1,2),(2,3,0),(0,6,2)]),(7,[(2,2,0),(0,5,1)]),(7,[(2,2,0),(1,5,1)]),(7,[(0,3,4),(2,1,0),(1,6,5)]),(11,[(0,1,2),(0,5,3),(0,6,4)]),(7,[(0,3,4),(0,5,2),(0,6,1)]),(7,[(0,3,4),(0,5,2),(1,6,1)]),(11,[(0,1,2),(0,5,3),(0,5,4)]),(7,[(0,3,4),(0,5,2),(0,5,1)]),(11,[(0,1,2),(0,5,3),(0,3,0)]),(7,[(0,3,4),(0,2,1)]),(11,[(0,1,2),(0,5,3)]),(11,[(0,1,2),(0,5,3),(2,6,0)]),(11,[(0,1,2),(0,5,3),(2,5,0)]),(7,[(0,3,4),(0,5,2),(2,5,0)]),(7,[(0,3,4),(0,5,2),(2,2,0)]),(11,[(0,1,2),(0,5,3),(2,3,0)]),(11,[(0,1,2),(0,5,3),(2,4,0)]),(7,[(0,3,4),(0,5,2),(2,1,0)]),(8,[(0,2,3)]),(11,[(0,1,2),(1,5,3),(0,6,4)]),(8,[(1,2,4),(2,2,0)]),(3,[(1,2,4),(2,2,0)]),(11,[(0,1,2),(1,5,3),(2,5,0)]),(8,[(2,3,0)]),(11,[(0,1,2),(0,5,4),(2,6,0)]),(7,[(0,3,4),(0,5,1),(2,6,0)]),(11,[(0,1,2),(0,5,4),(2,5,0)]),(7,[(0,3,4),(0,5,1),(2,5,0)]),(7,[(0,3,4),(1,5,1),(0,2,6)]),(7,[(0,3,4),(1,5,1),(2,5,0)]),(11,[(0,1,2),(0,3,0),(0,3,4)]),(7,[(0,3,4),(0,2,1),(1,2,1)]),(7,[(0,3,4),(0,2,1),(2,5,0)]),(8,[(0,4,3),(2,2,0)]),(11,[(0,1,2),(0,3,4),(2,5,0)]),(3,[(0,4,3),(2,5,0)]),(7,[(0,3,4),(0,2,1),(2,6,0)]),(11,[(0,1,2),(0,3,4),(2,6,0)]),(7,[(0,3,4),(0,2,1),(2,2,0)]),(11,[(0,1,2),(0,3,4),(2,3,0)]),(7,[(0,3,4),(0,2,1),(2,1,0)]),(7,[(0,3,4),(1,2,1),(2,5,0)]),(8,[(1,4,3),(2,2,0)]),(8,[(2,2,0),(0,5,3)]),(11,[(0,1,2),(2,5,0),(0,6,4)]),(3,[(2,2,0),(0,5,3)]),(7,[(0,3,4),(2,5,0),(1,6,1)]),(11,[(0,1,2),(2,3,0),(0,6,4)]),(7,[(0,3,4),(2,2,0),(1,6,1)]),(7,[(0,3,4),(2,1,0),(1,6,2)]),(2,[(0,3,1)]),(7,[(0,3,1),(1,5,2),(0,2,1)]),(7,[(0,3,1),(1,5,2),(0,6,4)]),(7,[(0,3,1),(1,5,2),(2,2,0)]),(7,[(0,3,1),(1,5,2),(2,4,0)]),(2,[(0,0,4)]),(11,[(0,3,0),(0,3,2)]),(11,[(0,1,4),(0,3,0),(0,3,4)]),(11,[(0,1,4),(0,3,0),(2,6,0)]),(7,[(0,3,1),(2,2,0)]),(11,[(0,1,4),(0,3,0),(2,3,0)]),(11,[(0,1,4),(0,3,0),(2,2,0)]),(11,[(0,3,0),(2,2,0)]),(11,[(0,3,0),(2,4,0)]),(11,[(0,3,2),(2,5,0)]),(11,[(0,3,2),(2,3,0)]),(7,[(0,3,1),(0,2,1)]),(7,[(0,3,1),(0,2,1),(2,2,0)]),(11,[(0,1,4),(0,3,4),(2,3,0)]),(8,[(0,2,3),(0,4,3)]),(7,[(0,3,1),(2,4,0)]),(7,[(0,3,1),(0,2,1),(2,4,0)]),(11,[(0,1,4),(0,3,4),(2,2,0)]),(7,[(0,3,1),(2,5,0)]),(7,[(0,3,1),(2,5,0),(2,2,0)]),(8,[(0,2,3),(2,5,0)]),(7,[(0,3,1),(2,5,0),(2,4,0)]),(7,[(0,3,1),(2,2,0),(1,6,5)]),(11,[(2,3,0),(0,5,2)]),(11,[(0,1,4),(2,3,0),(0,6,5)]),(7,[(0,3,1),(2,2,0),(1,6,1)]),(7,[(0,3,1),(2,2,0),(2,4,0)]),(11,[(0,1,4),(2,3,0),(2,2,0)]),(7,[(0,3,1),(2,2,0),(2,1,0)]),(7,[(0,3,1),(2,4,0),(2,1,0)]),(7,[(0,3,1),(1,5,2)]),(11,[(0,3,0),(1,5,4),(0,3,4)]),(8,[(0,4,0),(1,5,3)]),(7,[(1,1,2),(0,5,4)]),(11,[(0,3,0),(1,5,4),(0,2,6)]),(11,[(0,3,0),(1,5,4),(2,3,0)]),(11,[(0,3,0),(0,3,2),(0,6,4)]),(8,[(0,4,0),(0,4,3)]),(11,[(0,3,0),(0,3,2),(0,2,4)]),(11,[(0,3,0),(0,3,2),(2,1,0)]),(11,[(0,3,0),(0,3,2),(2,5,0)]),(7,[(0,2,4),(2,2,0)]),(11,[(0,3,0),(0,3,2),(2,6,0)]),(11,[(0,3,0),(0,3,2),(2,3,0)]),(11,[(0,3,0),(0,3,2),(2,4,0)]),(11,[(0,3,0),(0,3,4),(1,3,4)]),(11,[(0,3,0),(0,3,4),(2,1,0)]),(7,[(0,2,1)]),(11,[(0,3,0),(0,3,4),(2,5,0)]),(11,[(0,3,0),(0,3,4),(2,6,0)]),(11,[(0,3,0),(0,3,4),(2,3,0)]),(11,[(0,3,0),(0,3,4),(2,2,0)]),(11,[(0,3,0),(0,3,4),(2,4,0)]),(11,[(0,3,0),(1,3,4),(0,2,6)]),(11,[(0,3,0),(1,3,4),(2,5,0)]),(11,[(0,3,0),(1,3,4),(2,3,0)]),(7,[(2,1,0),(1,5,2)]),(11,[(0,3,0),(0,2,4),(2,1,0)]),(11,[(0,3,0),(0,2,4),(2,5,0)]),(7,[(0,4,1),(2,2,0)]),(11,[(0,3,0),(0,2,4),(2,3,0)]),(11,[(0,3,0),(2,3,0),(0,6,1)]),(7,[(2,2,0),(0,5,3)]),(11,[(0,3,0),(2,3,0),(0,6,2)]),(7,[(2,2,0),(0,5,4)]),(11,[(0,3,0),(2,3,0),(0,6,4)]),(3,[(0,4,0),(2,4,0),(0,6,2)]),(11,[(0,3,0),(2,3,0),(1,6,4)]),(7,[(0,2,4),(2,1,0)]),(7,[(0,2,4),(0,5,1),(1,5,1)]),(11,[(0,3,2),(2,1,0)]),(7,[(0,2,4),(0,5,1),(2,3,0)]),(11,[(0,3,2),(0,5,4),(2,1,0)]),(7,[(0,2,4),(0,5,1)]),(7,[(0,2,4),(0,5,1),(2,2,0)]),(11,[(0,3,2),(0,5,4),(2,3,0)]),(8,[(0,4,3),(2,4,0)]),(7,[(0,2,4),(1,5,1),(0,4,1)]),(7,[(0,2,4),(1,5,1),(0,4,6)]),(7,[(0,2,4),(1,5,1),(2,2,0)]),(8,[(1,4,3),(2,4,0)]),(7,[(0,2,4),(0,4,1),(1,2,6)]),(11,[(0,3,2),(0,2,4),(2,1,0)]),(7,[(0,2,4),(0,4,1),(2,3,0)]),(11,[(0,3,2),(0,2,4),(2,5,0)]),(11,[(0,3,2),(0,2,4),(2,3,0)]),(7,[(0,2,4),(0,4,1),(2,6,0)]),(7,[(0,2,4),(0,4,1),(2,1,0)]),(11,[(0,3,2),(2,1,0),(2,5,0)]),(7,[(0,2,4),(2,3,0),(2,5,0)]),(7,[(0,2,4),(2,3,0)]),(7,[(0,2,4),(2,3,0),(2,2,0)]),(11,[(0,3,2),(2,1,0),(2,3,0)]),(11,[(0,3,2),(2,1,0),(2,4,0)]),(7,[(0,2,4),(2,3,0),(2,1,0)]),(11,[(0,3,2),(2,5,0),(0,6,2)]),(7,[(0,2,4),(2,5,0),(0,6,3)]),(11,[(0,3,2),(2,5,0),(0,6,1)]),(11,[(0,3,2),(2,5,0),(2,4,0)]),(7,[(0,2,4),(2,5,0),(2,1,0)]),(11,[(0,3,2),(2,3,0),(0,6,2)]),(11,[(0,3,2),(2,3,0),(2,4,0)]),(7,[(0,2,4),(2,2,0),(2,1,0)]),(7,[(0,2,4),(2,1,0),(0,6,0)]),(11,[(1,3,4),(2,3,0)]),(11,[(0,3,4),(1,3,4),(2,3,0)]),(7,[(0,2,1),(1,2,1),(0,3,6)]),(7,[(0,2,1),(1,2,1),(2,3,0)]),(7,[(0,2,1),(1,2,1),(2,5,0)]),(11,[(0,3,4),(1,3,4),(2,5,0)]),(7,[(0,2,1),(1,2,1),(2,2,0)]),(7,[(0,2,1),(1,2,1),(2,4,0)]),(7,[(0,2,1),(2,3,0),(2,5,0)]),(11,[(0,3,4),(2,1,0),(2,5,0)]),(7,[(0,2,1),(2,3,0)]),(7,[(0,2,1),(2,3,0),(2,2,0)]),(11,[(0,3,4),(2,1,0),(2,3,0)]),(11,[(0,3,4),(2,1,0),(2,2,0)]),(7,[(0,2,1),(2,3,0),(2,4,0)]),(7,[(0,2,1),(2,3,0),(2,1,0)]),(7,[(0,2,1),(2,5,0),(0,6,3)]),(11,[(0,3,4),(2,5,0),(0,6,1)]),(7,[(0,2,1),(2,5,0),(0,6,4)]),(11,[(0,3,4),(2,5,0),(0,6,2)]),(7,[(0,2,1),(2,5,0),(2,2,0)]),(11,[(0,3,4),(2,5,0),(2,3,0)]),(8,[(0,4,3),(2,5,0)]),(7,[(0,2,1),(2,5,0),(2,4,0)]),(11,[(0,3,4),(2,5,0),(2,2,0)]),(11,[(2,3,0),(0,5,1)]),(7,[(0,2,1),(2,4,0)]),(11,[(2,3,0),(1,5,4)]),(11,[(0,3,4),(2,3,0),(0,6,4)]),(7,[(0,2,1),(2,2,0),(2,4,0)]),(11,[(0,3,4),(2,3,0),(2,2,0)]),(7,[(0,2,1),(2,2,0),(2,1,0)]),(11,[(0,3,4),(2,3,0),(2,4,0)]),(7,[(0,2,1),(2,4,0),(2,1,0)]),(7,[(1,2,1),(0,3,5),(2,2,0)]),(7,[(1,2,1),(0,3,5),(2,4,0)]),(7,[(1,2,1),(0,4,5),(0,3,6)]),(7,[(1,2,1),(2,3,0),(2,4,0)]),(7,[(0,4,1),(1,2,5),(0,3,6)]),(7,[(0,4,1),(1,2,5),(2,3,0)]),(7,[(0,4,1),(1,2,5),(2,2,0)]),(7,[(0,4,1),(2,3,0)]),(7,[(0,4,1),(2,3,0),(2,2,0)]),(11,[(0,2,4),(2,1,0),(2,3,0)]),(7,[(0,4,1),(2,3,0),(2,5,0)]),(7,[(0,4,1),(2,3,0),(2,1,0)]),(7,[(0,4,1),(2,2,0),(1,6,5)]),(7,[(0,4,1),(2,5,0)]),(11,[(0,2,4),(2,3,0),(0,6,5)]),(7,[(0,4,1),(2,2,0),(2,5,0)]),(7,[(0,4,1),(2,2,0),(2,1,0)]),(7,[(2,3,0),(2,2,0),(0,6,4)]),(11,[(2,1,0),(2,3,0),(0,6,2)]),(11,[(2,1,0),(2,3,0),(0,6,4)]),(7,[(2,3,0),(2,2,0),(1,6,1)]),(7,[(2,3,0),(2,1,0),(1,6,2)]),(7,[(2,2,0),(0,5,3),(2,4,0)]),(7,[(2,2,0),(0,5,3),(2,1,0)]),(11,[(2,3,0),(0,5,1),(2,2,0)]),(11,[(2,3,0),(0,5,1),(2,4,0)]),(11,[(2,3,0),(0,5,2),(1,6,4)]),(7,[(2,2,0),(0,5,4),(2,1,0)]),(11,[(2,3,0),(0,5,2),(2,4,0)]),(11,[(2,3,0),(0,5,4),(1,5,4)]),(7,[(2,2,0),(0,5,1),(1,5,1)]),(11,[(2,3,0),(0,5,4),(2,2,0)]),(7,[(2,2,0),(1,5,1),(2,4,0)]),(7,[(2,2,0),(2,1,0),(1,6,5)]),(11,[(2,3,0),(0,5,4),(2,4,0)]),(7,[(2,2,0),(1,5,1),(0,3,6)]),(7,[(2,2,0),(1,5,1),(0,4,6)]),(7,[(2,4,0),(2,1,0),(1,6,2)]),(7,[(2,1,0),(1,5,2),(0,3,6)]),(7,[(2,1,0),(1,5,2),(0,6,4)]),(11,[(2,4,0),(1,5,3)]),(7,[(2,1,0),(1,5,2),(0,5,0)]),(11,[(0,1,3),(0,5,4)]),(3,[(0,4,3)]),(7,[(0,3,2),(1,5,1)]),(11,[(0,1,3),(0,3,0)]),(7,[(0,3,2),(0,2,4)]),(11,[(0,1,3),(0,3,2)]),(7,[(0,3,2),(0,2,1)]),(11,[(0,1,3),(0,3,4)]),(7,[(0,3,2),(0,4,1)]),(3,[(0,2,3)]),(11,[(0,1,3),(0,2,4)]),(11,[(0,1,3),(2,4,0)]),(3,[(2,3,0)]),(11,[(0,1,2),(0,5,4)]),(11,[(0,1,2),(0,3,0)]),(11,[(0,1,2),(0,3,2)]),(11,[(0,1,2),(0,3,4)]),(8,[(0,4,3)]),(11,[(0,1,2),(0,2,4)]),(11,[(0,1,2),(2,4,0)]),(11,[(0,1,4),(0,3,0)]),(7,[(0,3,1),(0,2,4)]),(11,[(0,1,4),(0,3,2)]),(11,[(0,1,4),(0,3,4)]),(11,[(0,1,4),(2,3,0)]),(11,[(0,1,4),(2,2,0)]),(11,[(2,4,0)]),(7,[(0,3,1),(2,1,0)]),(7,[(1,2,1)]),(11,[(0,3,0),(1,5,4)]),(11,[(0,3,0),(0,3,4)]),(11,[(0,3,0),(1,3,4)]),(11,[(0,3,0),(0,2,4)]),(11,[(0,3,0),(2,1,0)]),(11,[(0,3,2),(0,1,5)]),(7,[(0,2,4),(0,3,5)]),(11,[(0,3,2),(0,5,4)]),(7,[(0,2,4),(1,5,1)]),(11,[(0,3,2),(0,3,4)]),(7,[(0,2,4),(0,2,1)]),(7,[(0,2,4),(1,2,1)]),(11,[(0,3,2),(0,2,4)]),(7,[(0,2,4),(2,5,0)]),(11,[(0,3,2),(2,4,0)]),(11,[(0,3,4),(1,3,4)]),(7,[(0,2,1),(1,2,1)]),(11,[(0,3,4),(2,1,0)]),(11,[(0,3,4),(2,5,0)]),(11,[(0,3,4),(2,3,0)]),(11,[(0,3,4),(2,2,0)]),(7,[(0,2,1),(2,1,0)]),(11,[(0,3,4),(2,4,0)]),(7,[(1,2,1),(0,3,5)]),(11,[(1,3,4),(0,0,5)]),(11,[(1,3,4),(0,2,5)]),(7,[(0,4,1),(1,2,5)]),(11,[(0,2,4),(2,1,0)]),(7,[(0,4,1),(2,1,0)]),(11,[(2,1,0),(2,4,0)]),(11,[(2,2,0),(2,4,0)]),(7,[(2,1,0),(0,5,0)]),(11,[(0,1,3)]),(11,[(0,1,2)]),(11,[(0,1,4)]),(11,[(0,3,0)]),(11,[(0,3,2)]),(11,[(0,3,4)]),(11,[(1,3,4)]),(11,[(0,2,4)]),(11,[(2,1,0)]),(11,[(2,2,0)])]
def s33_t : TabsA := (s33_C.map (mkCutA s33_Z),[[]],[7,9,10,11,13,14,15,22,25,26,27,31,38,39,46,47,49,53,54,57,61,62],[3,5,8,12,17,18,19,20,21,23,24,28,33,35,36,40,41,42,43,45,48,50,51,55,58,59,60,63])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsPA s33_R s33_T s33_t := mkTabsPA (cutsGoodA s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [128,512,1024,2048,8192,16384,32768,4194304,33554432,67108864,134217728,2147483648,274877906944,549755813888,70368744177664,140737488355328,562949953421312,9007199254740992,18014398509481984,144115188075855872,2305843009213693952,4611686018427387904]
def s33_QM : List Nat := [8,32,256,4096,131072,262144,524288,1048576,2097152,8388608,16777216,268435456,8589934592,34359738368,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,281474976710656,1125899906842624,2251799813685248,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,9223372036854775808]
def s33_C16 := toC16 s33_t.cuts
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfgA s33_R s33_T s33_E s33_t 834 268435455 22 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s33_PM s33_QM s33_C16 := mkDagCfgA s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[1,61,30,55,33,63,74,0,19,10,52,22,116,121,62,39],[44,51,34,140,60,45,5,222,95,130,46,287,378,43,137,176],[89,65,286,123,120,139,64,54,7,8,36,12,394,119,443,237],[105,117,48,159,342,50,146,280,29,172,88,106,76,263,57,764],[97,14,268,350,73,292,77,82,288,311,143,180,67,28,6,451],[200,429,126,68,136,340,528,58,645,150,432,66,273,284,425,647],[446,529,789,111,133,131,587,772,381,504,712,56,81,114,385,591],[112,158,187,407,606,630,157,282,329,372,128,397,410,426,624,775],[315,327,551,127,387,393,405,837,160,218,241,316,328,593,780,838],[402,404,447,473,507,861,863,113,125,155,299,388,642,811,840,845],[847,862,865,80,118,283,312,583,663,834,836,842,9,846,850,864],[84,138,309,380,384,386,452,485,524,537,538,584,616,835,841,844],[851,852,135,152,382,413,481,592,843,849,853,854,856,859,880,881],[890,902,161,341,450,477,513,546,578,615,777,793,825,857,858,860],[866,876,38,887,892,893,898,903,75,162,229,347,379,422,563,651],[787,855,20,867,873,874,879,882,883,885,886,889,891,894,896,897],[53,71,98,917,199,969,215,970,351,805,829,848,870,875,878,888],[895,901,72,115,189,947,949,206,972,973,225,1015,289,298,348,359],[390,406,454,460,461,488,503,590,653,673,687,839,872,884,899,906],[184,913,915,916,188,937,940,944,948,950,960,971,977,978,1010,1024],[1040,1043,279,281,300,1143,1144,1153,1213,1217,1218,449,471,523,525,570],[639,697,714,868,869,871,877,900,904,908,70,90,91,914,919,920],[921,922,924,934,938,939,942,943,945,957,959,209,966,212,985,988],[1011,1016,1018,1022,1023,1031,1032,1041,1069,1076,1077,1080,1084,1098,1114,296],[1130,1138,1139,1145,1148,1149,1151,1154,1161,360,1219,1222,1223,383,438,522],[659,766,776,40,905,907,85,909,910,912,918,927,928,930,932,933],[935,941,197,952,953,204,958,961,962,963,965,968,976,979,982,986],[987,1006,1007,1013,1014,1021,236,1047,258,1066,261,1079,1083,1086,1095,1096],[1102,1113,1115,1117,1123,1129,1135,1137,1141,1142,308,314,318,1147,1150,1152],[1160,1164,1169,336,1180,1181,1187,1201,1203,344,1209,352,1214,1216,1221,1224],[1229,1232,1233,1243,457,469,506,520,521,530,572,598,620,656,738,743],[744,748,823,93,96,102,141,147,911,923,925,926,929,931,936,946],[954,956,964,967,974,975,980,981]]
def s33_d_4 : List (List Nat) := decSt W_tab 328 [0x58a24313,0x3d4a7913,0x60cdaeb3,0x60cf595b,0x10e2f52b,0x9baa1e4b,0x8b9c11f,0xca3d6e7,0xca4064f,0xace27de93,0x69ef802,0x6dbb542]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelNA s33_T 4 s33_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelNA_nil s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_4 : 12 = s33_d_4.length := by decide +kernel
def s33_d_5 : List (List Nat) := decSt W_tab 328 [0x102d6bc27a,0x102d6bc27b,0x30a845312,0x713574ca73,0x102d8b1373,0xaf6199b13,0xaf5dd177b,0xc771ab4a13,0x81a0fbfeb,0x102d9698e3,0x102d96a839,0x2ef2c8912,0x4e2cf9fa73,0x102e3f85f2,0x102db25fcd,0x312afbeb2,0x8268f2573,0x102db2611a,0x312b1695a,0x828b1ccb3,0x15a20a0df3,0x2c2c51873,0x93c29b593,0x7bfcfb6393,0x60cda993,0x2c2c5052a,0x826893af3,0x82688cb7b,0x828c23733,0x102d94e192,0x81aa86b2b,0x8312bff33,0xae2eb95f3,0xb284db973,0xace304c33,0xb28578b43,0xadacef083,0x7bfe020b93,0xacde6fb2b,0xacde734d3,0xa9d778d183,0x5e583ae59b,0x5e62bf1183,0x1031ea991b,0xdda2e2b9b,0x87ab9295b,0x103c6ec503,0x15f4116a9b,0x121bb2a24b,0x826c8b50b,0x1031a944f3,0xd8a41c76b,0x8a084f38b,0x5390bca58b,0x27c0304eedb,0x82705561b,0xb090ae303,0xbf5e20ad9f,0xb2c894813,0xb2cb23103,0x103441ba43,0xb7a5ba49b,0x14c24802e26b,0x121dcd144b,0xb80a49a4b,0xace0c8af3,0x1031eb5bdb,0x103228191b,0xc61e0374b,0xace27e3b3,0xb08c167b3,0x27eb4e6fedb,0x87bb2af5b,0xacea53633,0x8c985295b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelNA s33_T 5 s33_d_5 := levelStepA_fast (nl := 12) (nx := s33_x_4) (decHints s33_P 33 [0x76d8828d759d1e7f5d828d859d80e18d,0x880ad008867d0b76d0bf5d76d728d77]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 75 = s33_d_5.length := by decide +kernel
def s33_d_6_0 : List (List Nat) := decSt W_tab 328 [0x59d0888ffe93,0x1a9c627ea9c653,0x11464a87487e,0x15ca5c0cc162,0x15ca5c14f697,0x14c4f5665654,0x114e8637725b,0x14bac7670542,0x14bac87abe9a,0x14c4f5d93f17,0x14c4f564b23e,0x52ee150281c2,0x14ba68c0e981,0x14ba68d64097,0x14ba3226ace9,0x3c216a9ec9a,0x1515ce0d411a,0x14c4f56313d1,0x11467f1acb82,0x1146486ba092,0x14c53049295b,0x1191bd24fb5b,0x14ba321993e6,0x59cde1321413,0x14ba3cc87335,0x37eb78b54ba,0x59d0888fef33,0x14ba345eabbc,0x14ba35af3b4f,0x59d08680f343,0x37ef8b35bf2,0x114e5e123c33,0x114e5e1d217b,0xdd879879813,0x11483ae85f5a,0x14ba342a2ccc,0x14ba342bc87f,0x14ba342bc814,0x14bac766f369,0xdd7c0a1bc13,0x52ee15026fe9,0x14ba68c0e9a1,0x14ba68bf628f,0x14ba320fcee1,0x3c216930e92,0x1a98ebe1144213,0xdd7cf4f4a73,0x14ba5a1ec6ec,0x14ba344b0167,0x37edf8e7fe3,0x14ba8418b390,0x14ba84171d2f,0x3e51f0dcf32,0x3e51cfed342,0x14ba8418bc63,0x1528af444a13,0x3e51f19492b,0x910c6ee6e71b,0x14bae0a44b6c,0x14ba5a064867,0x14ba320fd29a,0x3af3964a26a,0x14ba344b063b,0x37edf816aa2,0x14ba34950052,0x14ba343663ca,0x14ba344b013e,0x37edfbe1b12,0xe0af65d8a73,0xe0b31368213,0x37edf81977a,0x14bbca1bb990,0x14bae4d92f6c,0xebcd29a2a13,0x14bac766f3de,0x14bac766f35d,0x14bac765580f,0x14ba320fbaf6,0x43b5b4fca12,0xa715041d34b,0x14ba30269fe7,0x37c03b43fea,0xdd7c0a1acb3,0x14ba345eac01,0x14ba3525565b,0xdd51d78b303,0x14ba68c0e990,0x14ba68c0e982,0x14ba68bf532f,0x14ba320fbf81,0x3c21692ff32,0x14ba68c11252,0x14ba68c0f25b,0x14ba68f3cd17,0x14ba68cac94b,0x14ba3000c391,0x3c214840342,0x37c038ecc52,0x14ba68c0f263,0x1505a6c97a13,0x3c2169e792b,0x6429918c671b,0x14ba32198bc0,0x14ba3c949e77,0x14ba32198bc1,0x14ba321993e7,0x37c23196fa3,0x14bc28c1c390,0x14ba32198b56,0x14ba32100092,0x14ba3c943a87,0x14ba32198b0e,0x14bb416cfc99,0x14bab8add5b2,0x14ba32100602,0x14ba3007c8d7,0x37c039568da,0x14ba321b101d,0x14bab8b60ac2,0x14ba321a4d5d,0x14bb416cfc9d,0x14ba321a8705,0x14bb99c3b09d,0x37c0395025a,0x14ba321998bb,0x14ba3ca6004b,0x3897cff4442,0x14ba321998c3,0x14bfa0581933,0x37c1033a42b,0xa715048481b,0x14ba321b436b,0x14bf93c4f15b,0x37c12564b6b,0xa6133bd3b5b,0x37c102d1ea2,0x14ba3cc8734b,0x14ba3cc87c1b,0x163b32ea37f8f,0x8da098cc7f9b,0x3898bae9822,0x14ba3d3b658f,0x14ba3c9f6f53,0x14cd0d2f3343,0x3898bae8cab,0x1ba4c3e1ac9b,0x14ba3c93f493,0x14ba32f24349,0x102db25fc9,0x14ba32199415,0x14ba321993be,0x37c10947da3,0x3897cf95c62,0x37d25ce3592,0x3efe69fe392,0x312afb992,0x37c8a2941a3,0x826889473,0xb0daa0c8413,0x37c102dbaf2,0x6b1171689413,0x37c102d4b7a,0x14bad83a836c,0x37f5daa3c63,0x37eb77f6a7e,0x14ba342bd5c7,0x37eb7980f03,0x14ba3435a797,0x37ed4fd2153,0x14ba342b1e37,0x14bb9bd5ed5d,0x14bb9bd4520f,0x14ba884c012f,0x14ba3210500c,0x14ba32105123,0x14ba342ac1f7,0x14ba3435de63,0x14ba321b5033,0x14ba3001ba87,0x14ba301ff433,0x14ba3ed9120b,0x3796084a202,0x14ba32100adc,0x14ba321b503b,0x14bf93c4fe2b,0x37c03f5e9ea,0x37c1266b5eb,0xa6133cda5db,0x14ba345eb93b,0x37eb7f258c3,0xdd7cf3b9773,0x14bab8ac6ef2,0x14ba3570d102,0x37f3e1c1e9a,0x14ba34ff8bc2,0x14ba343c6f63,0x14bbd285816c,0x14bab8ac5267,0x4287e21726a,0x14ba342d4f6d,0x14ba3523b72f,0x37eb878f532,0x14bbd49e5d2f,0x5944c57cf32,0x347097f5a85bc,0x14bb4164c76c,0x14ba3061b8e7,0x37c03ef58ea,0x14ba3210aecd,0x14ba3221e133,0x14ba313a56af,0x14ba301ff432,0x14ba4742da0b,0x37968ee6a02,0x14ba3221e13b,0x14bf93cb8f2b,0x37c044ceb2a,0x37c1ad07deb,0xa613c376ddb,0x37eb791c47b,0x14ba356d966f,0x14bb9bb1cfdd,0x14ba342a325e,0x14bc2cf5112f,0x14ba342a325f,0x37eb79185a2,0x14ba343c47d2,0x14ba343c3896,0x14ba31f232af,0x163b32e9cf3af,0x37ecc902022,0x14ba34d1a2af,0x14ba343c3853,0x14c245ad8443,0x37ecc9014ab,0xdd525b9749b,0x14ba34725f65,0x14ba342c09fd,0xdd7c13a57f3,0x37c03967c52]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelNA s33_T 6 s33_d_6_0 := levelStepA_fast (nl := 75) (nx := s33_x_5) (decHints s33_P 149 [0xd828d881b200c818d800b800b0200c80,0x869d69d067d01bf5d1b28d876d10d8f5,0xd58d8880ad8b00cb00c0ad848d48d38d,0x88868d883ed8f00c87d91d91d87d4b00,0x3ed775b779d73ad3ad210c0ad110c2ad,0x7777d6bd1e75bd7789cd79cd1e700d1b,0xb81b68d70958d7785bd74ad775b1b1ad,0x10c510c38dacdacd76d7d6dd6d777bd4,0xd8a10c87d89bd00c710c97d3997d97d5,0xd8bd1be6d878d88e6de6d52d52d10d87,0x1d78d393e]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6_1 : List (List Nat) := decSt W_tab 328 [0x37f11f23972,0xacdecfb73,0xe2337449f33,0x37eb7d4cc32,0x37cbeb48f32,0x14c247c174a3,0xdd7cf456f9b,0x14ba3435e377,0x37f11fc0b42,0xdd7cf31bdf3,0xe233535a343,0x37ec4737082,0x4692943e342,0x14ba345f709b,0x37ef8b37822,0x37ef8bec2a2,0x14c2545cd823,0xde7f65ceb9b,0xdd51d4fca13,0x37ec464aa53,0x37ec426b982,0x37f48ab9f53,0xada81cdf3,0x37eb78b8e73,0xb284db453,0x3efe7a68b92,0x37eb78b7b2a,0xdd7c07cb7f3,0xacde6a17b,0x37eb78bb4d2,0x5fab3e62a12,0x14bb437f3962,0x14ba32198b5b,0x14ba342a2a43,0x14bb93745a97,0x14ba32198bca,0x14c4f998a5ca,0x14c5041cdfbf,0x114baa51b0db,0x115923bbf2c3,0xa715072f92b,0xdd55c690b2b,0x15614310e05a,0x156142a4973f,0x14ba32199c04,0x14ba3c93f244,0xd98942347182,0xa9ccfe6a9b,0xa2556f74b183,0x59cdf20f749b,0x114648750b06,0x14c4f9980607,0x14c5041c31ef,0x1515cde29245,0x1515cf6aea5a,0x1515cde2a20a,0x1515cdead73f,0x14ba32199ba7,0x14ba320fc5ff,0x78dba9b2459a,0x14ba3c93f1e7,0x78dbb4367182,0x5e5844aa9b,0x52eb6729059b,0x52eb71ad3183,0x1189a788ab43,0x14c4f9980620,0x1189a77ed59b,0x14c5041c3208,0x1189b2030183,0x37c1ef4f9ea,0x14c4f9ad5cdb,0x114bc586f75b,0x389984d3b2a,0x14c5043188c3,0x11593edf389b,0x14bfa06d6f2b,0xa716b9e6ddb,0x114c30bb4943,0x119720f2fb43,0x14bf93d3afeb,0xa6146a163db,0x14c4f5ab4822,0x14c4fa4c84a2,0x1576d5e0259b,0x1146a2dc6b9a,0x114baa2f2eb3,0x119720e9259b,0x114c9171ef9a,0xf52de6982d5b,0x114baa2f78f3,0x11972b6d5183,0x127173f46182,0x115923878c13,0x14cd0d2bf12b,0x1ba4bfb4fddb,0x14c50539ce97,0x14c60d204d83,0x1576e0645183,0x115923877038,0x11592387fa42,0x114652f04b52,0x115923876ff3,0x11f57d558183,0x115a9178b182,0x12acb0cb4e9b,0xf53b5ff06e9b,0x11592387ba33,0xb0daa0c87eb,0x6b11716897eb,0x14c4f99929bb,0x1031a9158b,0x114ccc602c9b,0x11bf8d31da9b,0xdda37f09b,0x114652f0076a,0xf52e6d24389b,0x114bb6b43d33,0x114bb800c9db,0x119721c1c21b,0xf5795d5bea9b,0x114bb6b3cdbb,0x114c6335e89b,0x114baba5765b,0x826c898db,0x114d5731909b,0x1286f88a7a9b,0x59d088a6ed43,0x59d088901d53,0x59d0a3e7b183,0x11469ea917c6,0x78dbabce47c6,0x11464a87586e,0x11464a8637b7,0x37eb77ff5bc,0x14ba886150c4,0x14ba343f8127,0x78e3bf586783,0x5e5a554983,0x1189a9ae90c3,0x114e990b36c3,0x11470197bec2,0x114e77571613,0x14c260fb7b2b,0xdf8219dcddb,0xe233759f52b,0x37cbec9e52a,0x114e5ea1e7c3,0xe233532612b,0x4692940a12a,0x14c624433383,0x14c248016b03,0x114eb8828d83,0xf530d55edf83,0x114e5c4c5283,0x114f150e2583,0x12ca5581fe9b,0xdd821391a9b,0x114f54278183,0xdd5194579ab,0xf53098684c13,0x103404fd03,0xb2c892a9b,0xdd7c0c5c8eb,0x14c248029e83,0x14c3db8d404b,0xace268b0b,0x14c24801cef3,0x1033bb81b3,0x11bf8e38829b,0x114e5e11fd6b,0xb08c1384b,0x114e5e123713,0x114e5e129c4b,0xdd822c3169b,0xfdd2c625edb,0xdd821b9261b,0xace632c1b,0x1286fa161adb,0x114e5e129edb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelNA s33_T 6 s33_d_6_1 := levelStepA_fast (nl := 75) (nx := s33_x_5) (decHints s33_P 265 [0xc8bd0393968da7d3939bcd391adbcd39,0xe24edeb3ad62dc2f02c2f20b2fb2f710,0xd5bd62d30f1e09cdf10c8bd022f10c83,0x805ad40f77d2f762d1b0bbcd0bb6bd62,0x448ccd020c0bb2fccd0d6d020c67d000,0xed8a985ed7474485ed4dcda9dcd1b747,0x520c6ad20decd42ad6ed99d8e2f89d85,0xad71be2f50f09778fcdabd09097ad3ad,0x2dd5ad1dda95b6ed746bda971e45bd44,0x200becd3dd097882dd77d6d4bbd47bd4,0xd8adc2f26adb6f091b4b20224b229bd4,0x92dbd920ccbd9b22288b7ad62d8ad04e,0xdd009920c8ed022920c9b1e2920c5dd0,0xfb6f00dd62d62debd0b6f0b6f7dd096,0x3950f399ed0e3960fa20c0f2f62ddbd6,0xbd62d89ad0bb40f4d2f39a20c5dd0939,0xf09ad062db6fccd62db6f8ad03f0b6fb,0x39393dd2b03fd6f39a20c70f39b6fc6,0xa20c8ed]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_d_6 : List (List Nat) := (s33_d_6_0 ++ s33_d_6_1)
theorem s33_l_6 : LevelNA s33_T 6 s33_d_6 := (LevelNA_append s33_l_6_0 s33_l_6_1)
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 420 = s33_d_6.length := by decide +kernel
def s33_d_7_0 : List (List Nat) := decSt W_tab 328 [0x1dedbcef324769,0x1a9c5a6b1f6006,0x1a9c5a6b1f64db,0x6a411577cce6a9,0x1ae4dc938b8aa9,0x1a9c5a690d0ae1,0x1a9c5a69034e9a,0x1a9c5a7387888f,0x16220cd5f5a892,0x1a9c5abf411769,0x1b8e0c4e1a4769,0x1ae4dc959c408f,0x7308d5ef677e92,0x1a9c5a6b1e084f,0x221853d94013c652,0x16220f7d53c652,0x1a9c5a6b522b29,0x1a9c5a6b436b4b,0x1a8e92d622b75d,0x16220f7b5eb742,0x1a9c627ea97e93,0x162c68866a2b1b,0x10dec92e9290acc,0x10dec92eb3b484c,0x10dec92eb39ed67,0x10ddecb5833ab6c,0x1a9c5a6b1f6007,0xcffd63f2710acc,0x1a9c5a69037b72,0x1a9c5a7387b567,0x1a8e9030b9d56c,0x1a8e92d65c2c04,0x1beb45f0618aa5,0x1beb45f273c783,0x1beb45f2723b6f,0x1a8e92d8177aa3,0x10dec92e937d882,0x15ca5c0cc902,0x10df0119618b162,0x10df0119620e697,0x10dec92eb3b477d,0x10dec92eb5242d7,0x1beb45f273c757,0x15ca5c0e6597,0x1b649d58520aa5,0x1b03efca540aa5,0x6a411577cce6c3,0x6a411577c3257a,0x6a410abef40374,0x1b8e170f5b66a5,0x1a9c5a690d496b,0x1a9c5a690d0b22,0x1a8e9030b9c9e4,0x16220cd5f5c9e2,0x1a8e90243a245c,0x16220cc976245a,0x1a8e9d9da46644,0x16221a42e06642,0x476f4ab196caa,0x1a9c5fd74ba373,0x16290216296a1b,0x1a9c5abf411783,0x1a9c5abf3f8b6f,0x1a8efea369f974,0x1b03efcc664783,0x1b03efcc64bb6f,0x1a8e92d81779d7,0x1678614e63f973,0x1a8e92d836a7a4,0x16220f7d72a7a2,0x1a9c5a6b1fffe3,0x1a8e92d867e724,0x16220f7da3e722,0x16220f7d54199a,0x45f4f16fe3b481f,0x1a9c5a6b1fca33,0x47a5b1b84dc2a,0x1a9c627ea99fe3,0x162c688694d99b,0x1a8e92fdfbb024,0x16220fa337b022,0x1a9c5a6bc52cef,0x47a589151072a,0x1a9c627cae2643,0x162c65fc61049b,0x1a98ebe1279cab,0x11bc6eb800b9db,0x162c688796a2f3,0x162cb3fd18a973,0x16220d84889972,0x1a9c5a910380a9,0x1a9c5abb0c3369,0x1a9c5a913b5129,0x1a9c5a6b1dc0c2,0x16220fa549f492,0x1a9c5a9fb46969,0x1a9c5abb0c3370,0x1a9c5a6b3f064a,0xbe4ed53490b85a,0xbe4b5689fb895a,0x1a8ec3755e2499,0x1a8ef93fbcbc99,0x1a8ec3ac1ada99,0x1a8e92f36f3442,0x47a8e6c6dd412,0x1ae4dce58ab359,0x1a9c5abb0c335d,0x1a9c5abb0a980f,0x162275e4e1ca12,0x1a9c5a90fb4b6c,0x1a9c5a6b3e811b,0x1a9c5a91124e82,0x1a9c5a90fb4b62,0x16223fff425a9a,0x1a8e93000f7b81,0x47a8e512cfc9a,0x1a9c5a913b644a,0x1a9c5a6b3e783d,0x1a9c5a6b36430a,0x16220fa56276da,0x1a9c5b17d7d25a,0x1a9c5a90fb4c4e,0x1622405141835a,0x16220fa549dd82,0x16220f7d53a8da,0x1a9c62a6a17b5b,0x16220fa579725a,0x162c9bbc260b5b,0xbe4b5687610ab0,0xbe4b568971c987,0x1a9c5afe5a7359,0x1a9c5a9fb46970,0x162c688650034b,0x1a9c5afe5a7b02,0x14c4f5d9405a,0xcffd63f2710ab0,0x1a8e904196f4b0,0x1a9c5a69035792,0x1a9c5a73879187,0x1a8e92f36f5187,0x1a9c5a6b200b5a,0x1a9c5a6c18cd57,0xbe4ed5347b611a,0xbe93d8b1df8a99,0xbe93d8b3f02c0f,0xbe4ed53450b16c,0x1a9c5a69b97082,0xbe4ed53450b162,0xbe4ed53458e697,0x1a9c5a6b1f484f,0x1a9c5a6bd3dad7,0x1a8ed63741ec99,0x1ae4dcca32e959,0x1a9c5a9fb4695d,0x1a9c5a9fb2ce0f,0x1a9c5a69033a61,0x162252dc66fa12,0xd000e29f8b611a,0x1a8ed63741f442,0x1a9c5a9fbc9e97,0x1a9c5a690d0ae9,0x162252dc70ca9a,0x14ba68c0fb42,0x1a9c5a9fb47c8a,0x6a411577ef611a,0x1a9c5aa106961a,0x46c981fb98f611a,0x1a9c5a9fb46957,0x14c4f58f5fd7,0x1a9c5a9fb469a9,0x14c4f564b1a9,0x1a9c5a9fb4695a,0x11467f1c695a,0x1a9c5a690d0b1e,0xd045e61cef8a99,0x1b649d58520a99,0x1a8e90a2577099,0x6a410acfd15499,0x1a8e904196f49d,0x1a8e90418d241a,0x1a8e9030b99439,0x1a8eb33934640f,0x4770a46a96412,0x1a9c5b0f2e0b02,0x1a9c5a690d0ad0,0x1b03efca540a99,0x1ca92d22b90a99,0x1b8e0c4c080a99,0x1ae4dc938b8a9d,0x1ae4dc9381ba1a,0x1ae4dc9e05f40f,0x1a8e9030b99454,0x7308d348099412,0x1a9c5a69033f8a,0x1a9c5c1c670b02,0x1a9c5a690d0ac2,0x1a9c5a69033f3a,0x1a9c5a7387792f,0x16220cd5f59932,0x16220cc962715a,0x1a9c5a690d3392,0x1a9c5a690d139b,0x1a8e9030b9942d,0x1a9c5a73bbf317,0x1a9c5a7392ef4b,0x1a8e9d9d90b35d,0x16221a42ccb342,0x1a9c5fd74b9413,0x1629021615b71b,0x1a8e93542fb00f,0x1a8e937e424542,0x1a8efea380dc99,0x1a8e92f36f392f,0x47a5b38a6a932,0x14ba342bd0a6,0x47a5b1b401912,0x1a8e92d82e659b,0x1a8e92f3a3b319,0x1a8e92f37aaf4b,0x47a7e23bab342,0x1a98ebfe7aa413,0x11bc944a62371b,0x1a9c5a6ba0f717,0x1a9c5a6b1f4851,0x162210237e335a,0x1a9c5a6b364302,0x1a9c5a6b1f50a7,0x1a9c5a6b366bd2,0x1a9c5a6b1df287,0x1a9c5bd2c96d59,0x1a9c5abf41175d,0x1a9c5abf3f7c0f,0x1b03efcc64ac0f,0x1a9c5a6b1f47ce,0x1b8e0c4e1a475d,0x1b8e0c4e18ac0f,0x1ae4dc959dc782,0x1ae4dc959c312f,0x7308d5ef676f32,0x1ae4dc959df052]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_0 : LevelNA s33_T 7 s33_d_7_0 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 359 [0x20c130c59d8f20c018d2448d9ab4485a,0x7f2dabd8bb5a28d043818d00988881bf,0x7b24b2022220d76d408f5d4848f5d744,0x1b169289b990338918d8c97430db30c2,0x933d42d42d23f1b42d4b58889a30f9a8,0x8e40c5a33de1d780cdacd8c1dd989ddd,0x5a88d78fb9a044d067d067d30944d428,0xad9bd9569dc98650c80ade6fc9c9869d,0x21d21d1b21d21d8bb0b621d1b5a561d0,0x58d43fc50c77d540c33f78adbd9d9f1d,0x48d5a4bf1d68d88d77d4f1d1adc50c88,0xce50c89dbcf9a8bcf9ddb00c2a87d2a,0x60c89dccf9a360c3ed881d5a80a99db0,0x899ddcf9adcf1ad4aed9cd560c82ad83,0x1d41d831da977d8860c1e8b7c90b560c,0x19e60c771ad8a587dd60c58d4adc60c4,0xdb3d4b31db3d8b719e6f7198b768d88d,0xaddd9bed745bd09a954d8a8af6d41d41,0xa90d6bd00d49191949195a49d0d0ba0d,0xcd7845bdc90b99d6bdc7d8a30d90d8a2,0x68a70c4ad66009595939ca0050d29299,0x91009b5d0922807d5ad5ada70cc70c1b,0x1d8180cd9295225d20dd90b89002900e,0x89a9d39680c7bdbbca480cb3dd3d2928]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_1 : List (List Nat) := decSt W_tab 328 [0x1ae4dc959dd05b,0x1ae4dc95d0ab17,0x1ae4dc95a7a74b,0x1a8e92d60873e4,0x1caca10e6e2c0f,0x1a8e92d6087384,0x7308d5ed587342,0x59d0888fea13,0x1a9c5a66f45e27,0x16220cc9627e2a,0x1a9c5a69035292,0x1a9c5a69036ef2,0x1a9c5a6b1de097,0x16220f7d539e9a,0x16221003f1855a,0x1a9c5a690385bc,0x1a9c5a66faef27,0x16220cc9690f2a,0x1a9c5a6b1f557b,0x1a9c5a6b2fb84b,0x1a8e92d60f045d,0x16220f7b4b0442,0x1a9c627ea96f33,0x162c688656781b,0x16220f7d53aa22,0x1a9c5a6b1f7063,0x1a8e92d84be935,0x16220f7d87e91a,0x16220f7d5ef4a2,0x47a5b1b4009b2,0x1a9c5a6b2028d2,0x1a9c5a6b522b4b,0x16220f7b416d62,0x1a9c5a6b52341b,0x1a8e93194b382d,0x1a9c5a6b52318b,0x1a8e93194b359d,0x14ba345eab35,0x1a9c5a6b522b31,0x16220fbe873582,0x16220f89fa5822,0x47a587813cf32,0x1a9c5a6c3e8f17,0x1a9c5a6b1eeb17,0x1a9c5a6bc51d8f,0x1c86a6045cac0f,0x1a9c627c9a7343,0x162c65e323ac9b,0x1a9c5a6b1f507e,0x162cb3fd189a13,0x16220f7d543c32,0x16220f7d5f217a,0x16220d84888a12,0x47a5bd44b9812,0x1a8e9030b994bb,0x1a8e92d6094f9f,0x1a8ec36480c421,0x1a8ef93fa5ca21,0x1a8ec3ac03e821,0x1a8e92d6088a82,0x47a8e4f072a52,0x1a8ec35a065aa9,0x1a8ec3ac058369,0x1a8e9386abfb69,0x1a8e93000f7ba1,0x1a8e93000df48f,0x1a8e92d8177ec2,0x47a8e51161e92,0x1a8e938ae0df69,0x1a8e9030b9b199,0x1a8e92d62e4c0f,0x47a5b1b65bc12,0x1a8ed6372afa21,0x1a8ed63734caa9,0x14ba68c0e969,0x6a410abef3f421,0x1a8e9030b99459,0x1a8e9030b9a895,0x1a8e9024267a5a,0x1a8e9d9d90ca4f,0x476f4ab05ca52,0x1a8e937e423369,0x1a8efea369ea21,0x1a8e92d608d20f,0x2206ac24de004212,0x47a5b1b404212,0x1a8e92d8177ecc,0x1a8e92d622beef,0x47a5b1b5a2ef2,0x1a8e92d822fc5b,0x1a8e93194b3821,0x1a8e92d622b773,0x1a8e92e4dbd54b,0x47a5878313542,0x1a8e92d817bad9,0x1a8e92d822fc63,0x1a98ebe113fa53,0x47a5b1ba76612,0x47a5b2a13492b,0x11bc6e9ed8b91b,0x1a8ef93fa5ca28,0x1a8e9300c40ed9,0xbe4ecac304b359,0xbe3d8fa4fffb59,0x1a8ec377789699,0x1a8f6fd28a5a99,0x1a8ec35a065a9d,0x1a8ec359fc8a1a,0x1a8ec36480c40f,0x1a8e9030b99442,0x4b88195641412,0x1a8ef93fbe60d9,0x1a8ec3ac1c7ed9,0x1a8e93002676dd,0x1a8e93000de035,0x1a8e92f589a642,0x47a8e6e884612,0x1a8e93000f7b90,0x6a410b0678b359,0x6a2fcfe873fb59,0x1a8efecb61fb59,0x1a8f7024898359,0x3a584fe53a4b359,0x1a8ec3ac05835d,0x1a8ec3ac03e80f,0x1a8ec359fc8b06,0x1a8ef93fa5ca42,0x4b8eaa4504a12,0x1a8ef93fa5ca15,0x14ba8418b35d,0x1a8ef93fa5ca0f,0x14ba8417180f,0x1a8ef93fa5ca12,0x3e51f0dca12,0x3a573c3359ffb59,0x1a8e9386abfb5d,0x1a8e9386aa600f,0x1a91dbcb92fb59,0x1a8ec359fc8a24,0x1a8e93000f7b82,0x1a8ec359fc8f44,0x14ba5a07cb6c,0x1a8e93000de52f,0x1a8e92d8176f62,0x47a8e51160f32,0x1a8e93000fa452,0x1a8e9300425f17,0x14ba344b011b,0x1a8e93000de029,0x1a8e92d6087372,0x47a8e4f071342,0x1a8e92d84be94a,0x1a8e935eb3ea42,0x47a5b1b40249a,0x1a8e93000f8463,0x1a8e93003d7259,0x1a991f16ea0a13,0x47a8e5121892b,0x47a8e8bfa8212,0x11fe0b991ce71b,0x1a909af3857a28,0x1a8e938ae0df90,0x1a8f75364e7a99,0x1a8f76ce50a959,0x1a8e938ae0df5d,0x1a8e938adf440f,0x1a8e92d8176b45,0x47b402d5e2a12,0xbe3d8c4f0d9428,0xbe3d8ef45c9347,0x1a8f4f7be7ca28,0x1a8f4f7bf19a99,0x14bac766f359,0x1a8ed6372afa28,0xcfef99ba1d9428,0x1a8e9030b99485,0x1a8e9030b9b18d,0x1a8e9024268352,0x1a8e9d9d90d347,0x476f4ab05d34a,0x1a8e92d8176b46,0x1a8e92d6090a6f,0x1a8e92d81787b2,0x14ba320fd79c,0x1a8e92d62e3caf,0x47a5b1b65acb2,0x1a8e92d9128b59,0x1a8e92d84be930,0x1a8e92d8230553,0x1a8e92d6087429,0x1a8e9417cb1a0f,0x1a8e93194b5587,0x1a8e92e4e7530b,0x47a58783cb302,0xdd7c07c034b,0xbe4ecaa7ace959,0x1a8e910d9c2699,0xbe4eca71058a9d,0xbe4eca70fbba1a,0xbe4eca7b7ff40f,0x1a8e92d8cd98dd,0x1a8e92d8176b07,0x1a8e93bf74660f,0xbe4eca70fbba24,0xbe4eca70fbbf44,0xbe4eca7316312f,0xbe4eca7317d05b,0x1a8e92d8176b0b,0xbe4eca7321a74b,0x1a8e92d608743b,0xd000d812bce959,0x1a90bb4a280a99,0x1a8ed63734ca9d,0x1a8ed641af340f,0x1a8e9030b99461,0x4d0acf8e39412,0x1a8ed6374390d9,0x6a410aeb20e959,0x1a8ed7e8745159,0x46c98152cc0e959,0x1a8ed6372afa15,0x14ba68c0e95d,0x1a8ed6372afa0f,0x14ba68bf4e0f,0x1a8ed6372afa61,0x14ba320fba61,0x1a8ed6372afa12,0x3c21692fa12,0x1a8e9030b99496,0x14ba32198b1e,0xcfef99cd156699,0xd000d7dc158a9d,0xd000d7e68ff40f,0x1a8f650b021a99,0x6a2fcca5796699,0x1a8e9043b1669d,0x1a8e9043a7961a,0x1a8e9030b99435,0x1a8eb5eb16740f,0x4770cf88b7412]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_1 : LevelNA s33_T 7 s33_d_7_1 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 682 [0x98d6d50d6a2929c2d799999d6dc2d189,0xdda15bd2e0b9b918dda1e098d22e6d27,0xd0ba0d68ecfacdc1dab42a1b9e6d07b,0x1d37bd08b7d190c52d090c090c622dd,0xcffa595ae0d010416bd00d9929444d39,0x6fcf8dd8490c8ddd6d8fcf99490c298f,0xa4b2a78d13d27b2db791bd6d78d8490c,0xd88bd4a7d67d6b4b27b2e6d6920d83b2,0xa50d6a860c80d193bcdb2f38bdcb40a7,0xf7d2f00db9d8c2f790c790c33f9a1b9,0x90cdcd43fa90c2e43ff20c0ccd2990c4,0xa4adb2ddcd17d6eda90c89bd43f5eda,0x60c6ede0d9bd6abb0ab60c10dd60c5ed,0x4d52de4d5adc90cf20cecdd3de1d17de,0xb0de97b13d30da2d99fcf2900d30d899,0xd6ade906d6ade9aade9aad4bccd00908,0x498a00d80cdb9d31db9d80d8b7889a1c,0xd50f50f0887ad4a0c33d4a0c42d73a0c,0xc19b9d00d00dbbb9d833d42d0a00a42,0xd5a0c81d23f86a0c0a23ff40c1923fe4,0xa0c81d1dd5a0c9a8a0c10d5a0c8a0c81,0xc89a0cd3d9dd6a00d6a00d1b00d2dd8,0xdba0cf40c88bbd9a0cd3daa0c1dd9a9a,0xbe4dbbdf40c2dd9ae0dcbe4d5baed88a,0xda0c81db9dc1d0a9a050d2911d1acbdc,0xea0c8ea0cacdea0cea0c10d0eb9dc1d6,0xcadbd88edfa0c8dbdea0c9afa0c9b7ad,0x1b0cfcf00d5907d2dd3985dd10d7a1dd,0xd6dd83b0c00d2b0c2b0c00d2900d29,0x8ebd5b0c9bbbd27dd00d6a997dd82b0c,0xc9ede93dd090f2fe93b0dd07d00de0d1,0xf07b0c88d4dd0089ad08bb8ad9ad06b0,0xf191d3d29200d81d1a70f00dc6f8b7c6,0x8e6fe6f9a13f40f19e6f7650ce4d00d6,0x1d17f650c807fe6ff6f650c650c19e6f,0xf54d07ff6d80f0a84df6f80f090aa9f,0xc670f80f680f80f2d3d790a4bbed17f9,0x53fa0fab0c53f9b0c68ab0c89b0c89b0,0xc2d3b00d111191a9d94da0fb0fc3d52d,0xd30d27fc0f97dc0fbdd6a97d8bdd50d8,0x50c350cccde9d6f0002b098d13d63fc2,0xbb41d31d7193b350c63f0b0f2b090f03,0xd21d6a29219590cac1dcedc1d29e1d1a,0x74bccf498abcf31deb0c0a80d88d1988,0x4bf1d9b88d17d21d73fdcdf1dfb0c21d,0xc1beb0ceb0c0a81d83f48d0c0c0a48d,0xbd1988a3f1c0c893feb0c9a1c0c10deb,0xc4dfbcf93f9a8bcf8bcf6a837f6abcf9,0xccf1bccfe2f193b0a8ccf48d0a57fe50,0xb3f560cdcf885df360c4dfccf1df9a1b,0x60c857fdcfa3f9ae0d560cdcfdcf6ed8,0xd0f31dc3f777d0f80f76df3e713f88d5,0xc0c09d3ff6d3c0c41d84d2c0c31d198a,0xbed77e0f54d8a4]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_2 : List (List Nat) := decSt W_tab 328 [0x1a8e9030b99448,0x14ba32198ad0,0x6a410ab4798a9d,0x6a410ab46fba1a,0x6a410abef3f40f,0x1a8e9024266b4a,0x1a90bdfc0a1a99,0x1a8e9030b9943a,0x1a8f3c9ec32a99,0x1a8e9030b9944c,0x1a8e9024266afa,0x1a8e9d9d90baef,0x476f4ab05baf2,0x14ba320fbf8a,0x1a90bdfc0a1a9d,0x1a8e9030b9995a,0x1a8f3c9ec32a9d,0x1a8e9030b9996c,0x3a9f1815c698a9d,0x14ba320fbf3a,0x1a8e9030b9992f,0x14ba3c93f92f,0x1a8e9030b99932,0x37c10219932,0x1a8e902426715a,0x37c038e715a,0x1a8e9030b99443,0x1a8e9030ee1319,0x14ba3219939b,0x1a8e9030b99429,0x476f4ab05b342,0x1a8e9d9d90b373,0x1a8e9de0d3780f,0x14ba3c9f6f4b,0x1a8e9d9d90b359,0xb575c3c5f7f40f,0x1a8e9d9d90b342,0x3897cf8b342,0x1a8e9030b9e4c9,0x14ba321993a3,0x1a8e90aac13899,0x1a8edb9af8ea99,0x14bfa0581413,0x476f4ab6d2192,0x37c102d132b,0x4779104d08412,0x4d794cc2c9412,0xa715041b71b,0x1a8e937e42335d,0x1a8e937e40980f,0x1a8e92d8176b09,0x47b300211ca12,0x6a2fcf39f800dd,0x6a2fcf39df6a35,0x6a2fcf5751a60f,0x1a8e92f589a63a,0x1a8e9043a79624,0x1a8e92d8177067,0x1a8e92f589ab5a,0x1a8e9043a79b44,0x1a8e92d8176f55,0x1a8e92f589ab2f,0x47a5b3ac11b32,0x14ba342bd0a7,0x1a8e92d608a3ef,0x1a8e92d83009db,0x1a8e92f5be2519,0x1a8e92f595214b,0x47a80d59cc359,0x47a80d59cc342,0x37eb79809e3,0x1a8e92d608bc47,0x14ba342bc816,0x1a8e92d817b087,0x14ba342a7287,0x14bb9bd5ed59,0x1a8efea369ea15,0x14ba884d975d,0x1a8efea369ea0f,0x14ba884bfc0f,0x6a410ab46fba24,0x1a8e92d8176a86,0x6a410ab46fbf44,0x1a8e92d8176fa6,0x14ba342bc7ce,0x6a410ab68a312f,0x1a8e9024267e52,0x1a8e9024269ab2,0x1a8e92d608aa57,0x47a5b1b401a5a,0x1a8e935eb3ea0f,0x47b0795d2da12,0x1a8e902426b17c,0x1a8e8d81041d27,0x476e48e791d2a,0x1a8e9024267e27,0x14ba3000de27,0x1a8e9024267e2a,0x37c038e7e2a,0x1a8e93e76c7759,0x1a8e92d608c167,0x1a8e92d84be91d,0x1a8e92d822ecfb,0x1a8e92d60f0473,0x1a8e93194b3d2f,0x1a8e92e4c8224b,0x47a58781d8242,0x1a8e92d817bacd,0x1a8e92d822ed03,0x1a98ebe113eaf3,0x47a5b1ba756b2,0x47a5b29ff962b,0x11bc6e9ec5061b,0x1a8e90242d2bb2,0x1a8e935eb58582,0x14ba3494d782,0x1a8e90242d0f52,0x1a8e92d817b5d2,0x1a8e92d60f3b57,0x47a5b1b46ab5a,0x14bab8add56c,0x14ba342c8a1d,0x14bbd49ff35d,0x1a8e94788d315d,0x1a8e935eb3ef2f,0x47b0795d2df32,0x1a91e66b232f44,0x43315695a1bbf44,0x1a8e90242d427c,0x14ba321005bc,0x1a8e90242d0f27,0x14ba30076f27,0x1a8e90242d0f2a,0x37c03950f2a,0x1a8e93e76c775d,0x1a8e92d60f5267,0x47a5b1b46c26a,0x14ba342cc3c5,0x1a8e92d931bc1d,0x14ba35447e1d,0x14bc2cf6a75d,0x3a9f1815e7a312f,0x1a8e92d829764b,0x14ba342bd57b,0x1a8e92d8176f49,0x47a5b1b467442,0x1a8e92d60f0472,0x1a8e92d67eacef,0x14ba343c384b,0x1a8e92d60f0459,0xb575c3bd8e312f,0x1a8e92d60f0442,0x37eb5770442,0x14ba342bd583,0x1a8e9312fd7d5d,0x14c247b5ef33,0x47a5b1bfe57f2,0x37eb7917a2b,0x47aa692089f32,0xdd7c082781b,0x1a8e92d84be94b,0x47a5b1b4025e2,0x1a8e92d84bf21b,0x1a8e92d84cae69,0x47a5b5e82a812,0x1c7bd93b907d04f,0xb575c3bd8fd05b,0x47a5b29f5c822,0x1a8e92d914389b,0x1c7bd93b907d05b,0x1a8e92d822f4a2,0x37eb78af4a2,0xb5648840e36a29,0x1a8e92d9384d19,0x1a8e92d8bedb8f,0x1a8e92d822e553,0x1a8e9312fbe20f,0x1a98ebe113e343,0x47a5b29f5bcab,0x47aa68ff9a342,0x11bc6e9ebb2c9b,0x1a8e93194b35b3,0x1a8e93194b3843,0x14ba345eab4b,0x47a587813eb62,0x1a8e931956b34b,0x14ba345eb41b,0x1a8e93194b3829,0x1a8e931a48068f,0x1a8e9574f1060f,0x47aaea59fd342,0x1a8e9419f1074b,0x1c7bd93b911a74b,0x163b32e9cee8f,0xb575c3bd99a74b,0x1a8e92e4be5822,0x37ec4265822,0x1a8e94482b580f,0xb564883ed47359,0x47a587813ca12,0x1a8e92d609b4d7,0x14ba34d19d8f,0x1a8e92d66fe18f,0x14ba3435a753,0x14c245a6f343,0x47a5878520a42,0x47a58fc98ff42,0x37ec4264cab,0xdd51d4fac9b,0x1a8e92d8176a93,0x14ba34725f61,0x14ba342bd07e,0x37eb7f253a3,0x47a5b1b408c62,0x37f11f23452,0xacde66a73,0xe2337449a13,0x47a5b1b40b7f2,0x37eb78b217a,0x37cbeb48a12,0x1a9c5b3fa3a042,0x1a9c5b7a72c102,0x14bb437f4102,0x1a9c5b3f8e4162,0x1a8fa306518a9c,0x47b6dfd79d0dc,0x1a9c5a6bf4afd7,0x14ba35012fd7,0x14ba342bc81b,0x1a8e93aea0d384,0x1623e9c8d70882,0x1a9c5bca5fad02,0x14bb936c2d02,0x1a9c5bdd55dc97,0x1a906d238c3a9c,0xcffd63fceb9a7f,0xcfef99ba1dba84,0x16220ce8e3bc8a,0x16223290529a7f,0x4770cf88b9a84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_2 : LevelNA s33_T 7 s33_d_7_2 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 1398 [0xfa7f31d04f778f3f7e3f3e797f73f88d,0x83f0a196c0ce80c6a0c8af0f00d41df3,0x993fcb90d82d81dadd80d7df19cdd00d,0xcf9c0cecf8dedecfe80c0e81da3fe4da,0x1d7b3c81d11f9c0ceedecf0a81d9c0ce,0xb01f84d8df31dc7fac0c3bdedb7f81d3,0xd7f82b82dbc0c10d81d81d1df9df81d5,0x52d24ffed10d814fdc0c52dd7f0a10d8,0xdfed6a10d0bfed0bfedeed90dfc0c10d,0xf34f11fa93d0c818f834f8821f0d0c52,0xbdf854f828f2d0c1b14f34fe0d10d834,0xa5d0c13d54f14fe0d0a854fe0d0ee4d8,0xd3df77b198a191930d4919492df00d9,0xd19ddd6d0c8a30de7f196d0c00d6d0c0,0xd37f8fddfdd9ddedde0dddd00d80d17,0x1fd00d30d30d31f0fd00d0e30d90d6a9,0x4d8d0c8acdf6d0c30d24f8a8a6d0c47f,0xedd57fe0d13dcdf851f0bedd880b1fd5,0x7fdf4909edf499d0c13dedd21f7b6a0b,0xc779b2bf7f8b77e0f7767f8b70968f5b,0x80d771e0990f77f80d2e098d3c7097d3,0x874f788f16d778f16d64f79b44f0908f,0xbed3c79b2b18f77b3ffd3c7773b64f7,0xadf0977787f0b8fd3c4e73e3c72e3c78,0x7ad4e3c06e3c005e3c89291afb9b38f7,0x3cbbca397e3c22dc1d66611d1a22dc1d,0x7e3c0e9d3fbd0cfcd59095989a9d398e,0x98d2ae3c29c2d2c2d029e3ce98bd0c0b,0xe98e3c0e0ff9006ddd0c0dd5e3c0b2b0,0x3903939e3f0e39616fd0c6a0dd0cae3c,0xd0cfd0c00df0f22fd00d39390e0cbe3c,0x192e0c3e0c0a2e0c22fd0c2be3c01e2f,0xe3c0a162d3e0c62dde3c2e0cce3c3e0c,0xd393981d98f390cb10d1e3981d101dc,0xd60a22d3d298f01e2de3c6a00d6a21b0,0xc3989a8f81d1ac1da8f81d4e0c0a59c1,0xf3c39394e0c1f3c390393904f0e390f3,0xd3d2961f6ecfb9d83fc1db9d0a98fca1,0xe0c52d622dc1de4daadd3d2cdebde4d0,0x884f3c8e0cdbdd3d84f67e0c510c94d6,0x83fd88e0c52d6a688e0c9e0c53f4bd3d,0x8ae0c8ed9be0de4d88bf3c8ae0ca0f88,0xebd50d290a7df59be0c3fdae0cabe0d6,0x2d70d7bb8f52de8f6dd861f7a8910d7a,0x7a94fee0c3fd79e8fc8fb4f00d70d995,0xfb0f0f0c0a4fb939fe0ce99f3c7a8939,0xfbe9fe0ccf3c8c4f026d03926dbf3cc4,0x2f0cb7f2f0cded104cecf0f0cd8f171f,0xf0cebd3f0c204c62f0c3f0c62f0c104c,0xa8404c01f398c1d81d304c3f0c4f0c62,0xf0c6f0c65f0c5f0cded304c11f39eedc,0xa666e4f6f0c6d4f5f0c3a0c6f0c604c5,0xc6b04c7f0c8f0c8904c67f0cc7f39397,0x81dc04c9f0c6af0c10d9f0c89f0c69f0,0xc0b1bd4f8bf0c11d1a2b204cd04caf0c,0x4c01f10d22dc1d10de04c60b1b3b304,0xed8df0cdf0c8df0cef0cf04cdf0cacde,0xcd4feed91f5dd8f4fef0c81fdf0c94fc,0x2d688e0c9e0c81f6e0c6e0c88414c8e0,0x88a14c8ae0cf4f8814c6f8f88e0cd3d5,0x8fae0ce4d94d68ae0ce4f510c510c11f,0xbb81fbbca81d8df1af04c39404cbe0cf,0xe14c3903939bb3c7a3939666f4fa9d39,0x39f14c1e396169df81d391a3939ff0c,0x24c3903981d1e396163939001c024c39,0x8bca7a24fe8fca1be14c224c393981d1,0x1ce8fca291a101ce7fcb504c3939e8f,0x52d70d21f09f94d324c11d10d1a324c1,0xe8f424c724c101ce8f70d8eb514c424c,0x3d52dca824c101ce8f29caca101c614c,0x8f79401cee0c824c8c24c809f88924cc,0x3939e24c7a301cee0c09f23970d301cf,0x939fe0c19f01a0e398e3cf7f3b814c1a,0x908f1e39914cb901d11d2e3981df24c3,0x34c01da14c034c390f0cb24c1b0911d3,0x18fb14c334c3939fe0c0e39234c39391,0x3939034c1e398815f39fe0cc24c03939,0xf0c05f3903939adf39c14c101d8334c,0x29862de0d14931f3b00de0dfdd00de1d,0x62d30d2900d49e1dcdf29f21fd2920fd,0x29ddd29f7dd029f02135f0601c039f0,0x6d4b0ddf2962d291959829f51d324c,0xa34c0241f2e90939f2d3d934cae3c48f,0x8f21cd35f849f028845f51f06d49f2e9,0x1cfcf901cf34cbdd801c801ce1d801c5,0xda01c044c13d044c8801c6fcfebd880,0x34cbdd144c8a01c61fb4fa2d80ea01c3,0xbc7de1d13da1d8044c50d6a29c7da2df,0x1c724c0222d01c2900dd01cd01c30d6,0x29f144c229fa1d344c2601c2244c1e2d,0xd13d2444c6a29829f824c51d51d2929f,0x922e01c2924c0222e01c99e01c296a98,0x2f01c19f0291e2f01c2f01c292299229,0xc0950d2263f011c444c011c244c50d3e,0xb544c2a1d22a1d69f28544c2011c2b24,0x5e2f01cc24c022f01cf01c79f22f01c0,0xdedf59011c205f022011c011c344c79f,0x5900d090904b04b068f62d862d07d00,0x3c211cf2f59090890062d43d00de24c0,0xe9944c3b00211c8bf24c43d00e98d,0xed55f4e078f0944c062d69fe9c4f064f,0x6b234c1e0b44c0dd3c62d74f62d6b0c9,0xdfd3c1e62d9ad6ad7e055f4e062dc44c,0x4cfbd00062d62dbb6b334c71f0009062,0x11ce945f015f0e92e3c89f2b00311cd4,0xe3c211c03f00189f1e0f20ce0d0d44c3,0xc0ae0d77054ce92b0211c6b25ff44c03,0x154c411c77254c5154c2e759fe4d7634,0x939254c122511c354c20222531d4941d,0x77738d7c9caa1f993939611c354c3903,0x31d541d49454c778454c80f]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_3 : List (List Nat) := decSt W_tab 328 [0x14c4f9a1cb1f,0x1a9c5a6903c0a2,0x1a9c5a7387fa97,0x1a8e9030ba1a9c,0x1a8e902457b0dc,0x16220cc993b0da,0x1a9c5a74ad43d7,0xb5724fdc539a7f,0x1a8e9d9dc1f2c4,0x16221a42fdf2c2,0x476f4ab36f92a,0x114bb6b3ba83,0x162c68a3b6ca83,0x47a80d5ce02c4,0x1a9c627eaa15bf,0x14c4fbb317bf,0x1a8e92d6b4d184,0x162c68868122c3,0x1a8e92d6066eec,0x1a9c5a6d2af317,0x1a8e944e7aab84,0xb564883f05b2c4,0x47a58b72d0b2a,0x114e5c33b2c3,0xdd7c0ad292b,0x16220ce8ed6746,0x1a9c5a738851b7,0x1a8e9030ba71bc,0xcffd63f2c9b7c2,0xd045e61cfcb442,0x1b649d585f3442,0x1b649d5860d882,0xd0c5a6e1c4d882,0xcffd63f27fd88f,0xcffd63f2710abd,0xcffd640fe34697,0xcfef99cd15669c,0x16220ce8ed6765,0xcffda74d47890f,0xcffda74d4fb697,0x1a9d01798fd90f,0x1a9d0179980697,0xd0017eeca08697,0x1b649d58520b1e,0x1b649d5a572d02,0x1561429c590f,0x1b649d58520a97,0x156142a48697,0x14ba32198b5c,0xd98937ba0a9a,0xd000e29f68f73f,0xd000d7dc159b44,0xd079bb90e66697,0xd000d7e68ff184,0xcffd63fceb7182,0x1a9c5a7387724d,0xa25564fa4a9b,0xf7ce0223adb7c2,0x1a9c5a6965b7cf,0x1a9c5a6965b022,0x1a9c5ae5255097,0xf816844de0b442,0x1b03efca613442,0xf7ce022363d882,0xf7d180d044b162,0xf7d180d04ce697,0x6a411577da104f,0x6a411577da08a2,0x6a411577cce6c1,0x1ca92d22c63442,0x1ae4dc9398b44f,0x1ae4dc9398aca2,0x1ae4dc938b8ac1,0x1ae4dcaee35497,0x1a8e904196f4dc,0x7308d358e6f49a,0x1a9c5a691a3d4a,0x1a9c5a690d1b69,0x1a9c5a8464e53f,0x16220ce6d30542,0x16220ce6c92f9a,0x1a9c5a690d0aee,0x1a8e9030b9c76d,0x16220cd5f5c752,0x16222fde706182,0x1a9c5fe828f49b,0x162917b1b9655b,0x1b03efca62d882,0x16220ce8ed66e7,0x6a3d96cae3d88f,0x6a3d96cae3d0e2,0x6a3d96cad50abd,0x6a2fcca579669c,0x6a411577dbace2,0x1a9c5a691be18a,0x1a9c5a690d1b65,0x1a9c5a867f573f,0x1a8e9043b17744,0x16220ce8ed7742,0x1a9c5a690345bd,0x1a8e9043a7a19c,0x16220ce8e3a19a,0x1a9c5a690d0aef,0x14c4f9a1cb07,0x1a9c5a690d0b2f,0x1a9c5a7387a22f,0x1a8e9030b9c234,0x1a8eb5eb167184,0x16223290527182,0x4770cf88b77ea,0x16220ce8ed66ab,0x1a9c5a69039e0a,0x1a9c5a7387d7ff,0x1a8e9030b9f804,0x1a9cb604d6190f,0x1a9cb604d61162,0x1a9cb604de4697,0x6a416650429162,0x1b03efca540ad0,0x1515cde2990f,0x1515cde29162,0x1515cdeac697,0x14ba32198aff,0x78dba9bc0a9a,0x6a411577c4c20a,0x6a411577ccf73f,0x6a410ab4799b44,0x6a411577c4b245,0x6a410ab46fc59c,0x6a3d96cacb459a,0x1a9c5a690345f0,0x6a410abef3f184,0x6a3d96d54f7182,0x52eb6732ca9b,0x1a9c5a690d0bd4,0x1ca937e604390f,0x1ca937e60c6697,0x1a9c5a690d0b30,0x1b8e170f53390f,0x1b8e170f533162,0x1a9c9dc3e3920a,0x1a9c9dc3ebc73f,0x1a9c5a690d1b84,0x16785938c79b42,0x1a9c5a690345dc,0x16785938bdc59a,0x1cacabcfb0e697,0x1a9c5a738771c4,0x1678594341f182,0x14c4f9a1cb20,0x1189a7889a9b,0x14ba32251cdc,0x1a9c5a69189cda,0x114648809cda,0x1a9c5a690d1b5d,0x1a9c5a690d1b59,0x1a8e9030cee8c4,0x16220cd60ae8c2,0x1a9c5a739cc8dd,0x1a9c5a739cc8d9,0xb575ce7ed0f73f,0x14ba3ca948c4,0x1a9c5a739cc8c2,0x11465304c8c2,0x1a8e9030ceef2a,0x37c1036ef2a,0x1a9c5a696c48cf,0x1a9c5aa3e9550f,0x14c4f9a1db43,0x16220d4ffd4942,0x1622584034fb42,0x114bb6c8ec9b,0x1a8e9024352fea,0x37c039d2fea,0x1a9c5a690345ab,0x1a9c5a690345dd,0x1a9c5aa3e94d62,0x1a9c5fcac72d5b,0x14c4f998059b,0x1a9c5a690345d5,0x16220cc9712d6b,0x16220cc9712d9d,0x162258402b259a,0x114baa2f2d5b,0x16220cc9712d95,0x1a8e9030b9a0e4,0x16220cd5f5a0e2,0x16220cd5f5b7f2,0x1a8e9030b9b2d4,0x476f4ab02712a,0x1a9c5a738771c5,0x1a9c5fd74b9183,0x16221a42c96edd,0x1622584aaf5182,0x16290216126e9b,0x1c7bd9e7a48e697,0xb575ce7ed0e6a3,0x1a8e9d9d8d7a24,0x16221a42c97a22,0x2c853610ab0e697,0xb575ce7ed0e6b5,0x16221a42c99132,0xb575ce7ed0e6b1,0x1a8e9d9d8d8c14,0x16221a42c98c12,0x1a9c5a7387edc7,0x1a9de3d7c54697,0xb575c3c5f7f184,0xb5724fdc537182,0x1a8e9d9d8d712a,0x3897cf5712a,0x1a9c5a73877193,0x1a9c5aed8f1897,0x1a9c6d441f6e9b,0x14c5041c3183,0x1a9c5a738771bd,0x16221a42c96ef0,0x16221a4307cc42,0x16221a42c96eab,0x1622b69c978182,0x115923876e9b,0x16221a42c96ed5,0x1a8e90aac1389c,0x1a8edb9af8ea9c,0x14bfa05817eb,0x4779104d087ea,0x4d794cc2c97ea,0xa715046a3db,0x1a9c5a69e5c342,0x14c4f5ab4fc2,0x1a9c5a690d0b1d,0x14c4f9a2a982,0x1a9c5a690e0eaa,0x1a9c5a690d0ac6,0x14c4fa4c8c42,0x1a9c5a6993aec2,0x1a9c60e059809b,0x14c4fa70a21b,0x1a9dadf650ea9b,0x1576d5e9ea9b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_3 : LevelNA s33_T 7 s33_d_7_3 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 663 [0xcb1fb98654c4b98654c0980d409f0d09,0x977090980d09d11c65f53d99f8f4d854,0xa220d754c09cab5d088854c09780d09c,0xa9f2af2d02d99f209379691b4b223a2a,0xb11a9f221c25b32269221c69226924fd,0xd1d449d0f7321ca9f397b3165f391111,0x1cd0f425d47e54c7b9f521c41e7c54c4,0xe54c40ea98f54c621c480cb9f4621c62,0xf84064c680c747164c44a9a9f54c721c,0x164c4847744490d064c264c90d591db9,0x4c9f575f7575f834d80d4a9264c44d74,0x827d095fd464c43bd1dc9c9f84c7d4ad,0x8564c0909440909f0d09d3f8b1f564c8,0x41e78764c4981be0f588d7db9664c4b9,0x25dd9f4e21ce21cf3f475f7b64c78d9f,0x21c25d85f4f21cf21cf0f458c64ce21c,0xc747074c44a9a90b8b64c40ea98e64cf,0xf9f131c82d764c91d8d9f031c840bd64,0xc4a9a97771e4e9f95f90d82dd64c231c,0x80b75f331c77480c77c94a98f9f74074,0x409f0d0953d81aff4d8474cd21ca5f09,0xca95bdc9b9abdb9b94b90b474c0909,0xd91d8882afd7fb9c90b0ba5fb9c9fa93,0x712d54f83afa74c931c8e1f631ce7d82,0x27d82b4ba8d80d8d31ce1f931c36dd0d,0x241c85af7be7d90d91d8aaba8de7dfed,0xf341c1b5af4b36dfa78aedd85d36dd5f,0x7090980d2e09341c1be1fa9791d34fe5,0x787af1e7f1f77af70b1bb5f0980da5f7,0x82d88541c384c441c1b0b1ba74c40977,0x4df4d584c428f484c441c46de1fa9d0d,0xd2bf9f854c44f44d0944d34df4d684c4,0xa84c406fbdf8784cf4df5f05db5f0934,0x4c4f4df4d38f444d1b88af44db84c44d,0x995dabd8a41cddd0bf00c7b384c05da7,0x1ccdf0b010c80fd4d84c48d84c95fc90,0xfaaff41c094cddf53d20df84cd7d88c4,0x4c48f4c0c5b46d5afa9fa90d95d46dba,0xb99f41ff84c0920d61d53d8394c53d29,0x94cbaf151c53d094c05dc5f0961dd1f7,0x3d58f420d2b81b594c888994c51f8885,0xa965fb9b9abd2eb9abaaf05dd5f453d5,0x94c2ea9f94ca9e94ca9cb2b6af09b9a9,0xc7445468fa974fdfcb2be5f4b9a9a98e,0x294c44d0909b9f0d0e097d3c44845484,0x42e09444b9509584c09f0d098d3c44b9,0xabd0909444b9394c0a4c0909b9440e09,0x4b9cb684c0909b94b94091a4cb909]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_4 : List (List Nat) := decSt W_tab 328 [0x1a9c5a6a521bc2,0x16220deba22c9a,0x162280ac73da9a,0x1146a2e6309a,0x16220d4ffd38ab,0x114bb6b396b3,0x16220d4ffd38dd,0x114c30bb389b,0x16220d4ffd38d5,0x16220cd5f63d32,0x114bb7d12e9a,0x16220cd742c9da,0x1622584034eadd,0x119720f2ea9b,0x16220cd5f5cdba,0x114c917bb49a,0x16220d8277e89a,0x162a55afecc55b,0x114cbfb7b15b,0x17d519d4ec955b,0xf52df31c955b,0x114bb6b3e0f3,0x16220e7673909a,0x16234817cc7a9a,0xf7ce022567943f,0xf7ce0225c82217,0x1a9c5a6b8032bf,0xf816844fe5d94f,0xf816844ffb1e97,0x1b03efcc66594f,0x1b03efcc7b9e97,0xf7ce022567477d,0xf7ce02257e42d7,0x1a9c5abf41294f,0x1a9c5abf411781,0x1a9c5abf566e97,0x1a8e92d82e5d30,0x1b8e0c4e1a594f,0x1b8e0c4e1a4781,0x1ae4dc959dd829,0x1ae4dc95b32f3f,0x1a8e92d82e6d84,0x7308d5ef7e6d42,0x1ae4dc959dc7ae,0x7308d5ef679d52,0x1a8e92f36f31c4,0x7308d60abf3182,0x59d088a6dc9b,0x1a8e92d82e6d5d,0x1a8e92d82cf4ad,0x16220f7d68f492,0x1a8e92f38488dd,0x16220f98c088c2,0x1a9c627ec06d43,0x162c68a3cbfc9b,0x47a5b38a6c7f2,0x1a8e92d8178e46,0x1a8e92d817d72b,0x16220f7d53d6fa,0x47a5b1b81b3b2,0x1a9c627ea99d53,0x162c688691911b,0x47a7e23b79132,0x1c86a604739e97,0x1a9c629a013183,0x162c8b8ec76e9b,0x162c6a4441c29b,0x162cb3fd2f8c9b,0x16220ce75b355a,0x1a9c5abf5812d7,0x1b03efcc7d42d7,0x16220f7d53ce25,0x16220f9ac609ff,0x47a5b3ac17a04,0x6a3d972109177d,0x6aa52c2e2e477d,0x6a3d96cce75825,0x6a3d96ccfe537f,0x6a2fcf39f81184,0x6a3d96cce747c6,0x11464a8747c6,0x6a3d96cce5da2f,0x6a2fcf39df9834,0x16220f7d539888,0x6a2fcf5751a384,0x16220f7efca10a,0x11464a88932a,0x1a9c5a6b1f5897,0x1a9c5a6b33316f,0x1a8e92d82cef74,0x16220f9adafad9,0x1a8e92f59efac4,0x16220f9adafac2,0x47a5b3ad6712a,0x1a9c5a6b1da9d7,0x1a8e92d817d844,0x1a9c627ea967ef,0x14c4fbb269ef,0x1a9c5a6b1daa17,0x1a8e92d6438c44,0x47a80d5999c14,0x47a80d599812a,0x16220f9ac5a393,0x1a8e92d6887ec4,0x1515ce25df97,0x1a9c5abf4127ff,0x14c4f5a8103f,0x14ba884da804,0x1a8efea369e784,0x16227b48a5e782,0x14ba884bf984,0x11469ea77982,0x1a9cb604d7c63f,0x1b03efcc64f287,0x1b03efcc6657ff,0x1515cde4463f,0x14ba342bd867,0x1a8e92d81767e7,0x9ad974204b6782,0x14ba342a29e7,0x78dbabcca982,0x5e5a56e75b,0x6a410ab69f80c4,0x6a3d9ee0716783,0x52eb69436983,0x1a8e92d8182bc0,0x1a9c5a6b1f4895,0x1a9c5a6b1e6d87,0x1b8e170f54e63f,0x1a9c5a6b330164,0x1cacabcfaa663f,0x1a9c5a6b330104,0x1678593aed80c2,0x1189a99ae803,0x1a9c627ea96808,0x1678614e63e783,0x1a9c5a6b1ed2bf,0x14c4fbb26a08,0x1189a9993983,0x16220f7d68e532,0xb5724fd3eb5819,0x1a8e92d82ce014,0x47a5b36946b2a,0x1a9c5a6b4d4eff,0x1a9c627ebebec3,0x16220fb84d36c2,0x162c68a1a4689b,0x16220f96991b32,0xb5724fd3ff00d9,0x1a8e92f15d1614,0x16220f96991612,0x1a9de3d7bec63f,0xb575c3bda380c4,0x1a8e92f15cfb2a,0x37ed0c4fb2a,0x14c4fbc7c0c3,0x16220f96d75642,0x114e7756f89b,0x1a8e9312fd8e04,0x14c247cb452b,0x47aa6921df52a,0xdd7dbd89ddb,0x1a9c5a6b1fb81f,0x114e98f78e03,0x114648fd5c02,0x16220f7de3e7c2,0x47a5b1b50542a,0x1a9c627ea976e3,0x162c688660519b,0x1a9c627ea98df3,0x162c68867dde1b,0xb5648840e388d4,0x16220f7b414c55,0x162c68864cbc13,0x1a8e9312fbdf84,0x1a98ebe110a12b,0x47aa68ff6612a,0x11bc6e9a8e7ddb,0x1a9c5a6b1de5b7,0x14c4fc66f697,0x1a9c5a6bae1917,0x1a9c627eaa4903,0x1a9c6383789f83,0x1b8044bb126783,0x162c68864ca038,0x162c68864d2a42,0x16220f7d544152,0x16220fd7c48d82,0x162c68864c9ff3,0x16220fb837dfc5,0x162cb3fd189783,0x16220d84888782,0x162c696da16182,0x114e98f5df83,0x16220f7b8e5282,0x114701826782,0x114f4353f182,0x16221034502582,0x162c68876d8a9b,0x162db6afcc5e9b,0x13a2645ecd49e9b,0x162c68864cea33,0x16220f7d547202,0x16221073698182,0x47a5873f27e2a,0x1a9c627c973a23,0x162c65df027b9b,0x1a9c627c975133,0x162c65df20081b,0xb564883ed14c14,0x47a58740979aa,0x114e5bff4c13,0x1a8e92d6a46704,0x14c245a3b12b,0x47a58c3cbb72a,0xdd51922fddb,0x1a9c5a6b1e834f,0x1a9c627db816c3,0x1576d7fa8983,0x1a9c5a6b1eb3ff,0x16220f7b7f8c98,0x114e5bff3038,0x16220f7b7f8c53,0x16220f7b419b82,0x114e5bffba42,0x16220f7b41ed82,0x16220f7c583d42,0x114e5bff2ff3,0x162c67511d289b,0xf53098682e9b,0x114e5bff7a33,0x16220f7c969ec2,0x1a8e92d817a3bc,0xe2337449deb,0x47a5b1b89c8ea,0x37cbeb48dea,0x1a9dadf731d0db,0x14c4fa82b0db,0x1a9c627eaaae3b,0x1033bb524b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_4 : LevelNA s33_T 7 s33_d_7_4 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 859 [0x744dd3ca974a4c1e474feaf4488f2a4c,0xca971e48eaf42a4c44ed3c845a4c784c,0xa4cc90e3c86a4c251ca9eb8af7409fd3,0x4441e3c47a4c43b994cc944d7af251c8,0x3cba4c7aa4c488a4ca9a94c44d470947,0x743e3c4abf94cc92b6bf1f351cca4c2e,0xc251c2e4c9251cca4ca9e84c4a84c709,0x742b6a4c44c9a9b94cda4c70944749a4,0xb9478fa4c1e4a9fbb84c7094a9ea4ca9,0x9282b4c0faf2bad0d2d8fa4ca9fb9af7,0x91b988fafda11c9f001bbb5d18dda0eb,0x51c690bf286902b4c35ad3c0dfaf0295,0x464c6e3c84b4c6b4c05b4c04b4c0087,0x53050f908b4c17b4c28b4c8951c86b4c,0x920daa22664c3099e3c883cd29392104,0x222599ae3c4fdab79691b4b23a26926,0xb91d3922bf20ed5022b1d8a1927b24b2,0xf2bf157902d79fa484939392af2bf106,0x61c85f3bf225d7b2b7d2052fa27979a1,0xab4c103939b64c392ab4c2161c502221,0x79461c79e9f4bb4ce64c361c3939261c,0x24b205220dcb4c227979461cab4c1579,0xbf70d11448bb4c1e044114074c4ee07b,0xb232cb4c27b2223694b1e2bb4c95f342,0x5f000c0d006fd02f2d2db1d20ed221b4,0x91af0901dc0d561c02f30561cfaf01da,0x1b4b23a2220daa297d2a0bf79d1fb93b,0x2f379661ce6d697969661c7969797969,0xfc0d0920ed5af87fda8d85d7969661c0,0xd5bf3cde7d36dd5f961c4bf0284bf2c5,0x1cfb39270db61c09f22fa61c12f6fd36,0x2fc61c6909202f225bfc61c1e2a61cb6,0x96af5e392af22fc61c690222c61c4e21,0x926f395b0e39826f39d61c12fb909393,0xf306bfc0df1f1e0d61c22f103939e5f3,0x95d84c4c7fb4c3af31e726fe61cc0d4b,0x79a1ff84c3b27b4c4030935f4039f309,0x5934caaff61c36f179836f79094ceab9,0x4c9c4c071c0927bf2309691b4b228aa2,0x2b7da34cac4c28694c4690594c469249,0xc520ce84c4fa4d84c40894c49f4ac4c0,0xc694bf3171c8bf6945fcc4c520c02bc4,0x271cb7dfb4c3559ffa69d34c4b36f520,0x4c0ec4c690408bf1b4b2235220d6946f,0x6920d46db7d9bfdaf49bf0caffc4c4bc,0x371c4fd46dabf4b26920d344c4b2244c,0xc5bf36915d444c320c0e692d4c320c69,0x71c12fb96979a9fabf571c3e79abf320,0xb2226920d571c22f1697979571c5e795,0x2224b7e21b4b23a27b23d4c7b22d4c4,0xb3e21b4b2326924b222698544c21b4b2,0x24d4c7b24b1e24b221b4b232279f7b24,0xf94c5d4c1e11b4b232224b2e21b4b202,0x4c4c3eaa9a9ea5d4c671cea1b26f31ea,0xf44d0909b9440e0940e0944a946f641c,0x908d4c00e0986d4cda6e0923094b97b,0x9098b9c4c89d4cda0e09000091a4c]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7_5 : List (List Nat) := decSt W_tab 328 [0x114eb8842b5b,0x162280ad7a829a,0x16220f7d53fd6a,0xf530d5607d5b,0x114e5e11a3bb,0x114e5ea1d71b,0x16220f7d543712,0x16220f7d549c4a,0x17d51af513975b,0x114cd6da975b,0x162c6887ef3a5b,0xace266edb,0x114f54291f5b,0x16234819581ada,0x16220f7d549eda]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7_5 : LevelNA s33_T 7 s33_d_7_5 := levelStepA_fast (nl := 420) (nx := s33_x_6) (decHints s33_P 126 [0xcd4cac4c001bbf14a4c4eaf55f1034e0,0xc10005a4cc44cf94cd4c44b44cbbf414,0xa7d2e014071cbc4c001071caa4cdd4,0xd1115d4c771ccc4c0ed4c0ba4c89f8bd,0x4ced4c1871c8bffd4c6bf11ca4c00ba7,0x4c44d7094474971c44d444971cfd4cf4,0x62dea4c1e62d80e4c00dd4c9e040a9ec,0x4c10b4c3e062d62d3bfc4c82e4c09000,0x484e4c145e4c9bf0034e]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_d_7 : List (List Nat) := ((s33_d_7_0 ++ (s33_d_7_1 ++ s33_d_7_2)) ++ (s33_d_7_3 ++ (s33_d_7_4 ++ s33_d_7_5)))
theorem s33_l_7 : LevelNA s33_T 7 s33_d_7 := (LevelNA_append (LevelNA_append s33_l_7_0 (LevelNA_append s33_l_7_1 s33_l_7_2)) (LevelNA_append s33_l_7_3 (LevelNA_append s33_l_7_4 s33_l_7_5)))
def s33_x_7 := toC16 s33_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_7 : 1215 = s33_d_7.length := by decide +kernel
def s33_d_8_0 : List (List Nat) := decSt W_tab 328 [0x221853d940137a1b,0x221853d94013ab79,0x159db968851bf4769,0x221853d698b5a381,0x22753a9fb2277981,0x221853d9401379b9,0x221853d940137ebb,0x221853d93e183d4f,0x1c5ba3d892f3ad52,0x5d2d022bb98ff4769,0x1a9c5a690d0aa9,0x221853d9402c00e9,0x88236381761f4769,0x1ae4dc959dc769,0x1a9c5a6b1f47a1,0x221853d940137e8f,0x1a9c5a6b1dc08f,0x221853d940137e92,0x16220f7d537e92,0x159d71c3d63f379a4,0x10dec92eb3b478c,0x221853d698b5a3a4,0x221853d940137a64,0x221853d94013ab93,0x221853d93e186a27,0x2206ac24de13da2c,0x1c5ba3d892f3da2a,0x1a9c5a690d0acc,0x221853d9402a5ccc,0x221853d94013ab67,0x1a9c5a6b1ded67,0x1a8e92d817ab6c,0x159db96884fad0aa5,0x159d71c3d640c00e5,0x2219b08c5a6fc765,0x1beb45f273c765,0x159db968851bf4783,0x159db968851bdbb6f,0x159db88c0beb77974,0x10df0119618b902,0x10dec92eb3b5a8a,0x15ca5c0e66da,0x159db968851bf4757,0x10df011961a5597,0x10a81225c33ed0aa5,0x221853d6a992f4a5,0x221853d6abad66a5,0x88236381740d0aa5,0x6a411577cce6a5,0x2218aa22fb878aa5,0x221853d698b5a39b,0x1a9c5a690d0ac3,0x1a9c5a6903497a,0x221853d698b5a36f,0x1a9c5a7387836f,0x1a8e9030b9a374,0x221853d698b5a372,0x16220cd5f5a372,0x221853d94075e025,0x22753a9fb23e5ca5,0x221853d9402a5cc3,0x221853d940137999,0x221853d95b6b436f,0x1c5ba3d8b046b372,0x881ee936886c00e5,0x221853d9402c0103,0x221853d940137995,0x221853d95d85b56f,0x2206ac24fd812574,0x1c5ba3d8b2612572,0x1a9c5abf411765,0x2218c93634624765,0x1b03efcc664765,0x88236381761f4783,0x88236381761dbb6f,0x882355b9e3177974,0x2658a7da0b734765,0x234e0d8ba4b34765,0x2218aa22fd99c783,0x2218aa22fd983b6f,0x221853d9401379b4,0x1cca325367077972,0x221853d94032d0ab,0x1a9c5a6b1f5fbb,0x221853d9401379fa,0x221853d940137a37,0x2206ac24de13cea4,0x1c5ba3d892f3cea2,0x1a9c5a6b1f862b,0x221853d94013a06a,0x1a9c5a6b1f47e2,0x221853d94013a0a7,0x59a21cfc0a9bf4783,0x1a8e92d8179fe4,0x221853d940139fe2,0x16220f7d539fe2,0x221853d94013798d,0x221853d940137989,0x2206ac24de139644,0x1c5ba3d892f39642,0x1a9c5a6b3cda4b,0x221853d93e18265d,0x221853d93e182659,0xe87ef092733dbb6f,0x1a8e92d61c2644,0x221853d93e182642,0x16220f7b582642,0x2206ac24de139caa,0x47a5b1b539caa,0x221853d940146915,0x221853d97af97d65,0x1a9c627ea97973,0x1c5ba3d89426a2f2,0x1c5ba42409a8a972,0x162c6886639a1b,0x221853d9680b7b69,0x1a9c5a6b3e7829,0xf3d5012b097f4769,0x221853d698b59421,0x221853d93e048a4f,0x1c5ba3d892dffa52,0x221853d9680b7b70,0xf3d5012b099e795a,0x22185409c2025a99,0x2206ac5813ecfc99,0x1a8e930024d299,0x221853d9682276d9,0x2218540a14018359,0x1a9c5abb0c3359,0x221853d9eea7fb59,0x22753a9fda1f7b59,0x221853d9680b7b5d,0x221853d96809e00f,0x221853d940136a42,0x1c5ba40bc8b60a12,0x1a9c5a90fb5302,0x1a8e93000f8d42,0x221853d9680b8e8a,0x1a9c5a6b3e8b4a,0x1a9c5a913b525a,0x221853d96893bd5a,0x1a9c5a6b3e7817,0x1a9c5a6b1f478a,0x221853d9680b7b5a,0x16220fa54b7b5a,0x221853d9f2dcdf59,0xbe4b5689734770,0x221853d698b59428,0x221853d93e049347,0x1c5ba3d892e0034a,0x1a9c5a6baad1da,0x1a9c5a690d0ab0,0x1a8e92d82e5cb0,0x221853d940138787,0x1a9c5a6b1dc987,0xf3d5012b076d0a99,0xf3d4f363768e5c99,0x221853d940c998d9,0xbe93d8b3f1c759,0xf3d5012b097f475d,0xf3d5012b097dac0f,0xbe4ed53450b902,0x1a9c5a6b1fd58a,0xf3d5012b097f4757,0xbe4ed534525597,0x2218541c9f30ca99,0x1a9c5a9fb46959,0x1a9c5a9fb47102,0x14c4f58f611a,0x10a81225c33ed0a99,0x1a8e904196f499,0x221853d6abad6699,0x88236381740d0a99,0x1ae4dc938b8a99,0x221853d698b59415,0x1a9c5a690d0a9d,0x1a9c5a69033a1a,0x221853d698b5940f,0x1a9c5a7387740f,0x221853d698b59412,0x16220cd5f59412,0x1a8e92d879e019,0x13d845f43472e5c99,0x2206ac24fd980899,0x882355b9e32e5c99,0x1a8e92d82e5c9d,0x1a8e92d8176a39,0x2206ac24fb66a40f,0x1a8e92f36f340f,0x2206ac24fb66a412,0x47a5b38a6a412,0x221853d9e63e3359,0x221853d9e63e468a,0x1a9c5a6ba0f85a,0x881ee936886c00d9,0x221853d9402c00dd,0x221853d940136a35,0x221853d95d85a60f,0x1c5ba3d8b2611612,0x1a9c5a6b1f4790,0x1a9c5abf411759,0x1b03efcc664759,0x88236381761f475d,0x88236381761dac0f,0x1b8e0c4e1a4759,0x1ae4dc959dc75d,0x22753a9fb2276a0f,0x1ae4dc959c2c0f,0x1a8e92d8176a54,0x7308d5ef676a12,0x221853d940136a3a,0x1a9c5a69033a24,0x221853d940136a4c,0x221853d93e047aef,0x1c5ba3d892dfeaf2,0x221853d940136f5a,0x1a9c5a6b1f4782,0x1a9c5a6b88589a,0x1a9c5a69033f44,0x221853d940136f6c,0x221853d940136f2f,0x1a9c5a6b1db12f,0x221853d940136f32,0x16220f7d536f32,0x1a9c5a6b1f478b,0x221853d94047e917,0x221853d94047e919,0x1a9c5a6b1f7052,0x221853d9401ee54b,0x1a9c5a6b1f505b,0x2206ac24ddffe35d,0x1a8e92d8176a2d,0x221853d940136a29,0x1c5ba3d892dfe342,0x221853d93e047373,0x1a9c5a6b1da9b3,0x221853d98147380f,0x1a9c5a6b522b17,0x1a9c5a6b29274b,0x1a8e92d608735d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8_0 : LevelNA s33_T 8 s33_d_8_0 := levelStepA_fast (nl := 1215) (nx := s33_x_7) (decHints s33_P 3064 [0x59d8918d0cdd1964b0db8d04cd034a19,0x664aadd8d2cd64da2dc8d628d898804d,0x81ccdd37d0eb2d4c9f0d095a5ac5dd96,0x38dcdd581c867db2d876d581cf5dcdd5,0x68fd06006da6664bf5d4b0db8dba0403,0x8d6781c881c77d8fd6781c781c64b76d,0x30f6d5d036640d3a5ad9d9604d6d5d65,0x28da2d83ed6b81cc81c87dd5d66ab56f,0xa0d99de81c868da2d2cd69d35d2a6c5d,0xd8835d87d677d0b35d269aa22a2ae81c,0xad9cd300b58d091c034b0d3ad302ad2c,0x86d1ad6aad38d86d86df9044191cd0da,0x91c6bd05bd04ad0f90aad091c191c2ad,0xde5d096d305bd0907bd04ad80d05ad03,0x4d749c9f0df0dc9095ad9f935ad9fd6b,0x9da893c978d891c897db4dc9c977d6db,0x9969aaaa69eb2a69991c02e6daa4cd08,0x9eac91c68969a7d0b991c45d5b36945d,0xadea8e91ca7dd9d7b3ea78ddadaeab94,0xcd008bd2e0160041a1c161608bd0a1c4,0x775adb0d8b6bdbcd300c2f01a1cb2f0b,0x840f749d2f4a9f0d09444194ed4198b7,0x4d2f49e01048dcd0034edf91e04484,0xbccd593040011004489bd9e0441e011,0x279aa2222aa0d2922229522a1c9bd529,0xc5d6ed0a1c419d6d227b22a1c2099e2f,0xf5d4ecd80db4d194ed194cdb2d194919,0xdd76da9c977fcd77ad76ad709778b777,0x4c9491ddf0d7b198a5a19550f19580d0,0x82dd3a1c8a30d8a193a1c6ad3a1c1e8a,0x1d8b97d82d67d34d4a1c19c9dc9dd92a,0x87ed4a1c64d41d0b194a1c7ad4a1c0e4,0x1d5a1c2a64d77b1964d195198a519519,0xa1c64d8a8a195a1c8a8a8be6d90d69d6,0xe31da978dabdb9495cdcddcdd4988ad5,0xcbd7a1c0b7ed31d2dd197a1cfcd7a1c0,0xd1d463dd8d5dd7c948a1c74c9dbd7c94,0xa1c0b3dd55dbbd8b755d55d755da938d,0xcd9959d598929689590164a59593cbd8,0xdcd097bd59096d293059010aad899292,0x4d9f900339fd1a115be5d295ed2969,0xa1c161607dd0c9d6dd08ed07b2e010ad,0x3d0f2f0ba1c60f0ebd00ecd2e016004b,0xd0dd79d018ddbfcdb0d1b6dd1bdb6ad4,0x8d139ed60931e5d77d796996d89130c9,0x52959ca1c528d30d55955a5952929f95,0xd29290fbd1a9ad34a068989adca1c30d,0xfca1c30d29529ca1c50f03f30d292930,0xdd692d0340d3a5a8895959556f03f8c6,0x3f13f96dd6f6ea1c0b92d92d6ea1c661,0xeadab94923d8bcae1dc6f56f68945d81,0x7f1b1c2b1ccacab0d291b1c2ddcaca1,0xff904d0d0251d70f17f303b1c030df30,0x7f3b1c4b1c51d51d029bbd51d51d21d6,0xd8dfbd08adca5cd9ad1a4a7b061932d0,0xd29555b1c89d30d52955292954dd51d,0xf29692e5d64d299d64d66f890f5b1c3,0xd7902d7b1c7b1c1a90f8bca2cd2cd99a,0xd692b0f87b1ccacab0d298b1c79a7df2,0x2faab1cab1c053f0227f6929b1c269bd,0x1b0f9b1cab1c51d51d02951d792ad60d,0x95ddb1caadaad173f1b1cb1c1ea63f1b,0xb1cdb1cb0fa6d07f0b0dcbda6d3983d1,0x90003b93ad09094a1e093a09c9d093c,0x3f083f0063f09bdd090df4a9ed0dbd1e,0x905dd00019cd40c1c093f0383f33e089,0xdf666b0d68a3fba9a73f0c1c27f017f0,0xa3f4df196447f632f33f37fcad632f63,0x57f72d9a6191c47fe0de81c6a68db2d,0x32f4919b3f19a3f9a32d0e8d77f085df,0x6df6cad5c1c07d2e68b3fba07d32d4b5,0xa3df6afd6c3f5c1c540cd0f6cad65c1c,0xd0b57f33d80e9ad952df42d42d6df0b9,0x3fd3f0e33d0a0a42d87f190e833d0a42,0xa5977f1be8d3e3f2b33d0a97f42de0f2,0xaf3f04d572d10d3f632d032d8c1c8904,0x1989a2d992997f299dd6f0f57a6e0f61,0x49cbf102bc3f0aed47fd0fadd37f8959,0x1c4c94919195f0d0904fac1c5b9d9a19,0x5540c89832fdedac1cbc1c557dfcbfbc,0xd04f72deed5c1c4b5501fcad5c1cb5d5,0x7b3ccfd6bafd0cfd11f685bafdcfd0bf,0x33db9d11f5b550b542d42dc7f86bafd8,0xdafd9df2b1b5bb3c581b58df542d2b55,0x9295525a0da0d566f5995e50d1c8df72,0x98914f1b0c1d1c6b566f51d1c6b86952,0xc55add2d1c038955940d3a5a5a5d9555,0x7f5b0c3d1cadd52d1c53d1caddb7f5b0,0x1dbff7f3021f4d1c030d0dc7f24f305e,0x100dbff904d0dd0d9df6b0c0bdedaed0,0xa65988d5066b0c4d1caed814fdbf59b,0x8f80dadf0106d1c18f060008f0f96890,0x59188d1cf9e0d44f318f42f50d6a08f2,0xd3388d338900540d3a5ad9d953655b6d,0xdf0dc9095c98bdfdbd938ad1c88d55b6,0x831fdadc97c9c9cd1c8ddd80fc9a4df0,0xb5db5dfdd0f96166656060c9cd1ced1c,0xfdaa2a881a4dcdf3b5d8fd1c1fd68fd6,0x9e9daaaa69eb2a2a6969c0f42fddf580,0x8f48f69c0f9b42fe9d5b30e69c0f42f6,0x4e068965945dfe8d606100491941f190,0xe1c7a661a3058f0103e1c51f060f941f,0xd0944edf4d919497f8d992951f2918f4,0x3a5ad90059044848fdf749194194a9f0,0x50b68f054010487d3c1e0edf0389140d,0x9929229279aa222aa0d89922254e1c29,0x9a4df491921d0a1921d0a227b24e1c20,0xd48d64f190e4bf1d21d21d9b28ff1dfb,0x48df1d874f21d88f48d78f0ef1d21d21,0xd3c5b21d0abbf1d0a9a194921d0aed3c,0xc5b4bf1d4c94919190af0d090e3c55af,0x5a9a0e21d9a9a3e21d3e3c48df1d81e3,0xe4bf1df1d85e3c48d4e3c48df1dfb9a,0xf1d8889e3c21d21d48d48d2ef1d87e3c,0x80f3c194a8fdddfd3c8de3c48d48df1d,0x37db2dfdd5b3f19b2d1937d2b5b64f49,0x761f80d7b1949b2d6e1c0eb2d19b2d19,0x3c94f6e1c88b8fb2d4f3c6e1c84f6e1c,0xff5d6e3c4961f80db4d1904f9f3cc95e,0x9a919a4dd1d76d78fb3d496b84f194a4,0x3ccf3c0aa919a919a4da9daddad441f1,0xdadb4f7e1c7e1c80d7e1c80d099b0b0f,0x9304c4991d88f190a498104c7e1c8c4f,0xd4b31d31d4c91931df0d0958404cd9d,0xf84d91d84d91d4f3c91d81d31d91d4b1,0xad90ad90ae4f91d84d8604c2b1991db4,0xf6d41d8b31f34df6d7df67d0a0a190a0,0x604c1982dc4ff6d82df6d82db8f0e41d,0xe3c49c04c198a04c5904c82df6d6a41d,0xd90df04c196a8d04c590d3fd8a569d9,0xdd3d0e8a54d8a8b0fd61d54d7b3b74fa,0x1f1b54d6a8ad4f1990d71f54d1b54d90,0x9c947204cbed84c9de3c497f4fa9c948,0x5dd1d4ded38d9b3bed3cd0d16d7214ca,0x5de4f1916d716d94f16de4da97a955d5,0x11dfd5965966659659616dbed5b904c5,0x60e989e1c91f6dfd6e961f4a4a67b196,0x66896514c84f1060da0896ba0414c010,0x9611d610d6be1c8be1c1a61a6b5d6565,0x966f8fce1cde1c614c67a89ce1c4f3c3,0xd6601f60e94a7b190a89659814cd5d65,0xee1cfe1c99d5d689ee1cc8fd5dee1cd5,0x9998b14c53fd35d29554989a14c5914c,0x2935d2935d1fd0f1c2935d2935d0f1c8,0x5d614c891f1c291f50d24bd3d35d1f1c,0xe910b5d0e14c2b01b5dd14c80f1c993,0x3f1c9bc3f086d086df14c2b01b5d2f1c,0x86df8f8994ff90e0de4d186d086d086d,0xafde95f1c8959590b2f1c3f1c2b914c,0xe8d40d3a5ad9414c9f3c50e8de8d5989,0x24c884f1c8024ce8de984f1c03895959,0x3c89609424c367a611d1abfd324c6342,0x4c319991f50d2914d024c69524cefd7b,0x4f3e0340d3a5a5a6d9361e9f904c7f22,0x44724cd950ad0102fd624c063e01616a,0x560100a924c0824c2e010a1514c7b7e0,0xb196189bf3c0590592e0590592e04466,0x4c1a0b24cebf0109f1c19f06089004a7,0xf1ccf1c79d998924c295624cc6d7a682,0xa7b190a10a1d8f159159b6d1b6d1010c,0xd6e24c896111cf1c05fb6dc24c089114,0x6b4f01d1a61a601ddf1c06066dab3db3,0xf24c7a89ef1cef1c11d611d610d6c24c,0x71f29e9d2977d164988034c6ef1cff1c,0xd8002c002c825f002c8334c50d05f91f,0xd24bd3d79bb7929e9d7b251fbb7929e9,0xb002ce9df24c89202c202c50d202c50,0x16668914a0909119161591115901839f,0xb011402c39f302c68911104c11302c11,0x1e9204c8e0502c502c58d890934c0002,0x590a59510502c35f0034c89f9f9001e9,0xd58f622d6f3f60a60a5a190a6602c689,0x1d619acd622d22d6acd8c1d8c1d22dc1,0xa34c9963ced89594a59049f622da34cc,0x4d89645f67a6304c1a94d049f152d29,0xe04d0389702c5940d3a5ad9d9d34c59,0x2c59f04da2de24cfbf324c702c6504c,0x36540d3a5ad9d955565b0df34c04d0b6,0xc1d610d6304c044c60cf3a0c5580cf60,0xcd8c1d8c1d622dc1d6144c66622d645f,0xa344c622d244cc1d610dacd622d22d6a,0xa0d559f7a610d444c6566144c7a611d1,0x970d70d644c52d544c87d570ddbd4fca,0xd70dcac3d28b29caaa22aa0da0d244c9,0x70d29670df24cc3d70dc3d70d52dca70,0xd01d03d0d7a679f01d3069f70dc3d52d,0xb8f34c101d26d39944c01d3039034ca9,0xdbe4f5b39a6d01da6d039f904d0dd0d1,0x526da9d94d69f26d0626d3926d94d26d,0x52fab592d552f65560340d3a5a5a5d95,0xd8ddd04c4b2a2cda2d99c44c09d855f6,0x68d0e3b59897b89b14c8959198909d68,0xdda04c03895959a2d40d3a5a5a09dd96,0xc8dd809da2d04da2d134c62f524c8dd8,0xde1dcbe04c89de1d00d30db44c899d44,0xdf0f28d089e1d00d5b30d596b8989e1,0x234cc2de1dc2de1d30de1ddbb04c30d3,0x44c6a992989fe1dc2d30d29444c59e1d,0x68965966595966f04c92d99de02c00dc,0xf02cc04c92df02c92d1e6064a7b19196,0x58964a1959054c3f44c8e02c9992d689,0xb81f51dfa14f2ad1f44ce0d81b55fe2d,0xcd92d5525aa52a2a550cd154c6aa1db,0x909d80b154c254ce1d52f0cd92d5552f,0xb998754c8dd654c09da2d554c99296a9,0x29b992929a2daa22a2a09da0da2d8990,0x999e1d99f8dd809d59fa2da2d334c62f,0x1d00d30d354c554c7999e1d00d7930d9,0x544c2929e1d15fc2de1dc2de1d0e30de,0x3d2992d92d292992d92d65fe1dc2d30d,0x2c00d1b454c654c225f50d26a6ae02cd,0xa9f8e02c92d644c699f02c92d80ee0]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_d_8_1 : List (List Nat) := decSt W_tab 328 [0x221853d93e047359,0xe87ef092733dac0f,0x221853d93e047342,0x16220f7b447342,0x221853d94013bac9,0x221853d97af97d59,0x1a9c627ea96a13,0x1c5ba3d893475192,0x1c5ba42409a89a12,0x162c68864fe71b,0x1a8e92d8176abb,0x5d2d014f405f76a21,0x2206ac5813d60a21,0x1a8e93000de021,0x1a8e93000f7b69,0x1a8e92d8178799,0xf3d4f36376776a21,0x1a8e9030b99421,0x2206ac24fd811621,0x882355b9e3176a21,0x1a8e92d8176a59,0x1a8e92d8177e95,0x2206ac24ddfffa4f,0x1a8e92d6088a4f,0x2206ac24ddfffa52,0x47a5b1b3ffa52,0x2206ac5813d60a28,0xf3d4f3639e6f7b59,0x1a8ec35a065a99,0x2206ac5813eea0d9,0x1a8e93002676d9,0x882355ba0b0f7b59,0x1a8ec3ac058359,0x14ba8418b359,0x2206ac58c26a9b59,0x1a8e9386abfb59,0x4ac126574eb6f7b59,0x2206ac5813d60a15,0x1a8e93000f7b5d,0x2206ac5813d60a0f,0x1a8e93000de00f,0x2206ac5813d60a42,0x1a8e92d8176a42,0x2206ac5813d60a12,0x47a8e51160a12,0x2206ad09f01e2a28,0x1a8e938ae0df59,0xbe3d8ef66b6a28,0x1a8e9030b99428,0x1a8e92d8176a85,0x1a8e92d817878d,0x2206ac24de000347,0x1a8e92d6089347,0x47a5b1b40034a,0xbe4eca71058a99,0x1a8e92d8cd98d9,0xf3d4f36376776a15,0xbe4eca7317c75d,0xf3d4f36376776a0f,0xbe4eca73162c0f,0x1a8ed63734ca99,0x14ba68c0e959,0xd000d7dc158a99,0x1a8e9043b16699,0x6a410ab4798a99,0x1a8e9030b99415,0x14ba32198a9d,0x14ba320fba1a,0x1a8e9030b9940f,0x14ba3c93f40f,0x1a8e9030b99412,0x37c10219412,0x2206acf9c4ea60d9,0x1a8e937e423359,0x6a2fcf39f800d9,0x2206ac24fd811615,0x1a8e92d83000dd,0x1a8e92d8176a35,0x2206ac24fd81160f,0x1a8e92f589a60f,0x47a5b3ac11612,0x1a8e92d8176a48,0x14ba342bc790,0x14ba884d9759,0x882355b9e3176a15,0x6a410ab68bc75d,0x882355b9e3176a0f,0x6a410ab68a2c0f,0x2206ac24ddffeb1a,0x1a8e92d8176a3a,0x1a8e935eb58559,0x1a8e9024266b04,0x14ba320fba24,0x2206ac24ddffeb2c,0x1a8e92d8176a4c,0x2206ac24ddffeaef,0x1a8e92d6087aef,0x2206ac24ddffeaf2,0x47a5b1b3feaf2,0x1a8e92d8176f5a,0x1a8e935eb5855d,0x14ba320fbf44,0x1a8e92d8176f6c,0x3a9f1815e7bc75d,0x1a8e92d8176f2f,0x14ba342a312f,0x1a8e92d8176f32,0x37eb77f6f32,0x2206ac24ddffe373,0x1a8e92d8176a43,0x2206ac252142a80f,0x1a8e92d84be919,0x1a8e92d822e54b,0x14ba342bd05b,0x2206ac24ddffe359,0x1a8e92d8176a29,0xe87ee2cae0376a0f,0x2206ac24ddffe342,0x47a5b1b3fe342,0x1a8e92d6087373,0x1a8e93194b380f,0x14ba3435a74b,0x1a8e92d6087359,0xb575c3bd8e2c0f,0x1a8e92d6087342,0x37eb5707342,0x1a8e92d817bac9,0x14ba342bd063,0x1a8e9312fd7d59,0x14c247b5ea13,0x47a5b1ba75192,0x37eb78ae92b,0x47aa692089a12,0xdd7c07be71b,0x1a9c5b3f8e4902,0x221853da169e8342,0x16221053de848a,0x1a9c5a6bf4b11a,0x14ba3501311a,0x1a9c5a6bc6b8d7,0x1a8e93aea2715c,0x1a9c5bdd4daf02,0xcffd63f2710ab7,0x221853d6a992f4b7,0x16220ce8ed66b7,0x1a9c5a690d0b02,0x1a9c5a6903608a,0x221853d698b5ba7f,0x1a9c5a73879a7f,0x1a8e9030b9ba84,0x16220cd5f5ba82,0x221853dbe772ed42,0x1c5ba3d8b27808b7,0x221853d9402a5d02,0x221853d9401390a9,0x221853d95b6b5a7f,0x1c5ba3d8b046ca82,0x1c5ba3d8b2613c7f,0x16220f9ac5cc7f,0x47a5b3ac13c84,0x14c4fbb407df,0x221853d94013f097,0x1a9c5a6b1e3297,0x1a8e92d817f09c,0x221853d9413939d7,0x221853d94013909d,0xe87a76478573907f,0x2206ac24de3122c4,0x1c5ba3d8931122c2,0x1a9c5a6b1daa7c,0x1a9c5a6c437bd7,0x221853d93e35b2dd,0xb5724fd3e9d27f,0x1a8e92d639b2c4,0x16220f7b75b2c2,0x47a5b1b71292a,0x114e5e119083,0x1a9c5a690d0b46,0x10a81225c33fa3442,0x10a81225c33fbd882,0xcffd63f27fd882,0xcffda74d478902,0x1a9d01798fd902,0xd0017eec985902,0x1561429c5902,0xd000e29f60b90f,0x10a81225c33ed0a97,0xd000e29f68e697,0xd000d7dc158a9c,0xcffd63f2710a9a,0x1a9c5a690d0b65,0x221853d6a992f4a9,0x221853d6a9eba1c2,0x1a9c5a6965b7c2,0x13d846d0ad81a3442,0xf7d180d044b902,0x221853d6abba9042,0x88236381741a3442,0x6a411577da1042,0x1ae4dc9398b442,0x1a9c5a691a344f,0x1a9c5a691a2ca2,0x221853d6a992f4c1,0x1a9c5a690d0ac1,0x221853d6a992f497]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8_1 : LevelNA s33_T 8 s33_d_8_1 := levelStepA_fast (nl := 1215) (nx := s33_x_7) (decHints s33_P 4375 [0x54c2b9f8e2d854c9925f50d6a29c54c5,0x92235f98d7b26b1b992064c79692998e,0x3d13da1da9f13d85b254ca1d2164c796,0x1d69f029a1d2a1d13d7b27960d2fafa1,0x264c4365e98959098931cfa1d98d13d5,0x903344f1e0924f3ad4a3e093a896090a,0x4c0979f4a0934c0b909090b9bbf4f2e0,0x64c43464c21fc9f00011cf0100b90906,0xcd1cdf7f9cd1e0c9f10036e01764c085,0x1cd164c0944c09011cd1bb214c000441,0x6e9864ce9312cdfd664a4a67b1919661,0xd33f9aba666512ce9312c412cd9fdfd6,0x4ccad6632fc64c832fcad666885fbaca,0x2fcadb0dcadcad33f33fe64c32f33fd6,0x60af32f33f8a5fcad95f32f88e9f83,0x12c612cd1f8fd612c8fd661af606f966,0x937d37dbaf8db5f612c712ce1f8fd666,0xc1eb2d6b3b85f88a74c7864c80d7b191,0x812c87afb2d86af812cd5f812cb2d812,0x6665bd5fba617d29dba384c019d06f5f,0xd6695f60e94a7b190a0a604d6814cd5d,0x12c7e0c584cd5d66b12c6afd5db12cd5,0x9611d610d10d668af666b0d6668684cb,0x12c06fbe1c66c12ce5fbe1cc12cbe1c3,0xdf1f35da5f6a37db84c6a2da84cc12cd,0x9f50d26a6ae12cd3de12c0b9af89afa2,0x2c35d2b584c6f12c35df12ce1fe12c2d,0x22c86db5f0e9e0d88094c2b0f84c8e1,0x64cf90e0de0d122ce4d88394c2b0684c,0xcf84c86d1b784c6f5f022c86d122c5be,0xe8d88794c32d0694c072d9a6022c122,0xccbfbc1c19cbf19490ecbf3b85f9ab9d,0xbc1c88dafcbfcafbc1c7b94c80d09a94,0x80e5bafdafd65ba94c72d0cfd32d0a4c,0x6bafd84a4ccfdeafec1c02a4c8cfdcfd,0x9a9a2bc64caa4c0b6d88a4c32d086a4c,0xda4c33d8ba4c33d33d2a4c9a833d4e0b,0xb694c33d81e9ab64cfaf33d88ea4c42d,0xa4c33d89a199a1e833d42d0e0a0e42d0,0xa0a84b4c42d42d82b4c0e33d1e0a5b1,0x9fbbba4c72dafd0d1c32d86b4c33d33d,0x322c59e959fad0d1c994c7c1c1be8d0f,0xbfe9e94a4ae97b190acbb94cb6d0e9e9,0xbabca4c32d0e9322c7c1ce9ab4c0d1c2,0x2f07d422c2b4c1a6a0c6cb4c04d607d1,0x522c1a7a522c522cfb4cb9d802f04d60,0xf11dcb10d0bf81d8b5bcaf522c622c1a,0xd822f622c6a0c85bf522c9a622c392b,0xf66f00d4c4c64b4ce94c2966fa5f9a60,0x6f1d1c2966f8999dd9dd36f9dd692d6b,0x5bf9a1d1c2ab4c50d26a5b4c9ddea4c6,0xb4c2d1c9a607d26f7bf1d1c9dd46f66f,0xb19191b0a6ac4c5989895b0ca2d9c4c0,0xc2d1c82d1c2d1caddadd5bd64c0e94a7,0xbc4c3d1cadd46f2d1c12f9a3d1c4bf94,0x8fc4c4d1c0e9eb6a4cdbf0ec4c2b088,0xc0dbf0a5ddbfdbfaedaed5be64cabf2b,0xbfdbf22f9af90e0d7b4caedfb0a4c4d1,0xd4c01af62d4c006ad1c8b64d1caed1b7,0xd4cb6dad1c59b6d590eb6d88d88d9a03,0x6d4cad1cad1c0e94a7b190a0a5d4ce94,0x60ad4c0006f969d4cad1c88d87d4cb6d,0xd1c094d4c864c88cd4c0a006d1cbbf06,0xdaddad7ad4ced1cd1ffd4c80f80d80de,0xd1c83e4cdad81e4ced1ced1c0e4cdad8,0xe964a09096190a0a666e4c116065e4ce,0x2c60e9e91e4ce9822c302ce96822c666,0x9e4c80f68e4c1606e9822c922c7e4c30,0x22cdf1c11d11d6610d10d666d4c606f9,0xcb22cae4cdf1c60a22ca22c2e4cdf1ca,0xe1f50d6a7d4cd9fa4d88ce4c6be4ca22,0x50d50d2e1c26a6a0e42f8889b4e4ce9d,0xd1b7e4c02e1c8e9d2e1c2bbf9b42f42f,0xe99d4ce94f4c0002b02b03f4c9b42fe9,0x5e4c0008d1c8d1cb5ff90f90e0de0de9,0x19493e7ad4c5f4c08d1c3f4c0be4c2b0,0xd677788f4c77f4c80d09776f4c70a8b7,0x4c004a7b190a1e05905900c22c794ce8,0xd22c2b0df4c100c22c8bf4c0af4c006f,0xc1a391a7a1efbe9ced6e9ef4c101d1a6,0x9d22cff4c39011d39cb10d81d391b7f4,0xe1c205c21b9f4c2920105cf8d005c0e3,0xd226a4e1c2928991e2bbf4e1c2305c4,0xd21d5b21d0a5af0a0a2224e1c2ff4c05,0x99a19405cbbf1d5b4bf1d190a194921,0x905cf1d8705c5b21d605cf1d7505c80d,0xe4bf1d4e21d5f4cfd4cf1dfb9a0ba74c,0xef1d8c05cf1df1d8a05cf1dfb9a199a1,0x5c8415cf1df1d888015c21d21d8e05c0,0x5c0a0a8b78b2e70a7715c7615c0e4c40,0xa05c777a15c0a7915c80d097717d1981,0xb4db4d719b4d19b4db4da94cb15c864c,0xc780d80de22c09815c190ab4db4de22c,0x5c125ce22c88e15cb4dd15ce22c7c15,0xd09777c15c8b78b4e7325c7225cd5fb,0x825c0a0a725c4949cb7778525c7425c8,0xdcafe5f7b605ce05c81d7b25c80d0988,0x25c31d4b31d4b31d31d7f4c2e4c84d84,0x4d84d888f25c81d4991d91de25c84d8c,0x4d915c81d84d4b1e31d4b4e31d8335c8,0x35c81d31d31d0b10d0e84d5bd15c84d8,0x6ddaf7af1e0a195e0a8835c84d84d885,0xcf6df6d1e41df6d1e41d8f4c3e4cf6df,0x6d6a6a41d41d7bc25c190a0ef6d5be15,0xd7b19196a19e35c8a00d888a35cf6df,0x54d54d8a54d2e8ae94cf1f015c7f35c8,0x345c8a88045c54d6a8a635c54d4b025c,0xd54d8b705cd3d8445c54d54d196a6a8a,0x15cfb54d54d1e8a54d1e8a9f4c4e4c54,0x5c54d54d6a6a8a8a8bd25c196a0e54da,0x5c097b45c7a45c0a19945c77845c7864,0xed1e7125c7e4d55d4e75e4c415c80dc4,0x5c7f45c77e45c7d45c77aba35c7835cb,0x755dbed70a4cf5fab905ce4d7155c705,0xe25c19e0dbed7bed77bed755d755d55d,0xd5f1c0e8de9bed75b3bb35ce4d55d79b,0x5f1c59e8d5989e8de94f1c4f1c384caf,0x255c5f1c0e94a7b190ab15c9a0e8de8d,0xc0c15cf94e0f22c555c84f1c8355ce8d,0xeaf255c68955c6e9100f22c8755c0655,0xd9d1ad9d8c55c6b55c1132c11d1a032c,0x1d11d232ccb10d81dd9dd9d232cd9d1a,0x5c0b032c8e55cd9d0232c39655cd15c1,0x94a09cbe9190a0e959165c6cde9e9606,0xe9e9755cf15ce9e90b6cd432c4a4ce9e,0xd29e919d0365ce98432c265c6cde55c0,0x5cd9f0665c632c028ab855c025c50d45,0x24bd3d45d45d732c2945d2945d632c35,0xc8632c265c45df55c0732c50d50d732c,0xe0832c6a4c555c2b02b02b0865c00765,0x832c765c2b0065c0125cf90f90e0d2b3,0xe02fd2fd667a4c6004a7b191966b6d60,0x2fd2fd63d4c6002fd965c06600225c4,0xfd2fd8b65c00a65c69e02fd325c2fdce,0x8e00a190ade0d65c0a0aaa4c484c1e02,0x96932c08275c11e00a0a8075c008e65c,0xa391a1e396675c398475c172fe65c1a3,0x9011d0ecb10df65c3981d39655c425c1,0x25c292b65c2b017d00d0e39932c775c3,0x965c8d0ce943d2e98d0c00d075c855c6,0x5c050d2226a175c2d3d292291e2c65c2,0x2c6875c6702c725c1a6a0c2228d0c277,0xe94a7b190a0a975c595904d899a02f60,0x55c925c04dfbf04d04d8e4c602c02f60,0x6f3e6b75c0b602ca75c04d04da2dfbf9,0xcf0e94a7b190a0a6a25c80cfb0d6b0d7,0x725c10d610dd75c0cf3a0c6c75c76f60,0x4c622d64bf66e75c622d6875cacdc1d6,0xa085c22df75cc1d10d22dc1d22dc1def,0xc1ddf4c9e4c622d61bcb4c66e0a190a0,0xa0e22d275ca55c22d22d0ec1d0e22d0e,0xa398385c22d22d8185cc1dc1d10d6190,0x5ce95959e9890e96ced6e75cb32c11d1,0x32ce962cfcedced8af4a4ae97b190a58,0x2cfced685cd32cced0e9b25ce9e92cfd,0xd5bf06f3b0ba75c9910d8785c66adde9,0xc999970d52d88985c584c46fd25cca52,0xc3dc3d1e52d2685c50d26a285cd3df75,0xc660c85cc3d52dca6bbcac3dff4cae4c,0xb2b0a9da6d39be4c94d0e9385c188d85,0x90e0d485ce4d1b0bb75c1126d88095cf,0xa6d6e25ca9da6da9d391e94d22fa84cf,0xdf25c81d395c1a1a04d7aa9d94dc85c,0x4d04d888495c604d702c39b55c11dcb1,0x895c04d04d785cfbfc55c135c04dfbf0,0x76fa95c3a0c68495c676f6995c0b602c,0xd95c6396c95c81d6235c80cfb95c676f,0x1d10d81df95c0cf3a0c6e95c76f60cf6,0xcc1dacdc1d1a5c81d22d81d0a5cf25c8,0xec1d0e22d0ec1d682a5c622da95c6695,0xc1d0a610d10d0e22d475cd55c22d22d0,0x55c1a1ad32c7a86a5c22d22d84a5cc1d,0x5cb32cb32c11d11d2cfcb10d81d8a5cb,0x35cd32c82cfd32c3962cf3a5cced9b79,0x6616aa5c2cfced9a5cd32ce9d85c2cf3,0x6ea5c681d6da5c6ca5c435cba5c62e39,0xcca0b5c612f63939e32cfa5c39060e39,0x970d392b5c11dcb10d10d52d81d1a1b5,0xd52d735c52d635ccabb1eca4b4b895c9,0x883b5cc3d52dca29c3d775cf55cc3dc3,0x9970d70d87b5cc3dc3d0e52dca6b5cca,0x1ecabb0eca4b9a5cc3dc3d52d5a5c52d,0xdc3d52d52dcaca29ca7aca0ec3d1e52d,0xb10d39cb5c391abb5c393963989b5cc3,0xc835ca6d3e392b6a5c101d11ddb5c39c,0xb5c393994d9b5c390a9d1e3994d39065,0xd26d391c5c3994d390c5c3939fb5c39e,0xa6d39a6da9d3994d7a5c94d4b995c126,0x94d39a9d3994d935c94d39a9d3939a6d,0x6fa9d3994d94d5b3b5ca6d390a6d7a39,0x919669a6145c92dd84c0cd00d2c5c6a6,0xd92d6652fc35c92d52f92d1e6064a7b1,0x5da2d994c4c09d0b2c5c3c5c52f0cd92,0x3b59895c5c89de4c09d26f9af245c6a3,0x35c0e94a7b191909d0a69afa2d62fa2d,0x8996c5c809da2d04da2d785c62f465cd,0xdc2d00d1e30d4c5c00d7c5c00d30d0e,0xdc2d30d345c3b00d3b00de84c8c5c0,0xc5c00d9c5cc2d30d0b5c29c2d00d565c,0x4c0bc5c00dc2dab00d0e30d59296b89a,0x5c30d005cee4cc2dc2d0e30d6bf00db8,0xc59290ec2d1e3b00d365c00dc2d30de3,0xa2298cc5cc2dc2d30d30d29291b5c885,0xe9fc5c6665c445c43dec5ca7f00d50d6,0xda7f36f4a4ae97b193be90a0e95959e9,0x2ca7f43d43d2b5c01ee9f35ce9f32c43,0x2b045d2545c0d5c2ec5c042c8c5ce9f3,0x765c645c51d20e9e0dcc5c82d5c21d5c,0xdc5c51d1b1b3c5c85d5c24d5c2b098d2,0x1d251d13d7bff84cf90e0de0d13de4d0,0xd3b5c2998d213d745c13d045c98d51d5,0x87d5c2fe4c50d26a6a0cdd3d98d13d51,0xcd92d985c6c75c52f92d52f0e0cd00d8,0x9ddd5c09dcd5ca2d0b887d5cad5c52f0,0xd26a6a09d3ba2d62f899ed5c991f4c0,0xd0e5c809da75ca2da85ca2d62f2fd5c5,0xd82e5c00dc2dc2d00d0e30d991e5c00,0xc2d0e30d4e5c00dc2d00d0e30d8bd5c0,0xd6b5cb85c1e290ec2d1e30deb2f4cc2d,0x2943d43d7e5cfe4c85e5cc2dc2d30d30,0x7f00ddd5c50d50df32c26a6aa7fd3d29,0x5ce92d5cf32cf32c43df32ca7f28e5ca,0x42c28e5c042c4e5c9e5cf32ca7f43d7b,0x2c28b5c050d224bd3d29be5c3e2ae5c0,0xdee5c226a229de5c22ce5c2265c1e204,0xe213d51d2e23f4c13d29e5c13d5e5c50,0xd221f5c20f5c2fe5c2213d29b5c098d1,0xb98d20e13d26e5c51d4bad5c22f5c213,0xcc85c051d29298d2298d2251d98d20ea,0xb02b01cf1cf094c98d213d13d51d2ab5,0x45c2e0e94a09090190ae93f5c5989892,0x90004f5c00891e01cfce5c0e9d85c08,0x6d945c06d2e00e06dcc4caaf59000,0x6d06dde5c1d5cbb5ce85c598e0865c0,0xe9b45c00595f5c2b00142ce968bf1e0,0xce92d5c0cb5c000e94a09090190a0a2b,0xe0904f4c00e09ec4c294c4aae0900142,0x3d5c0909db5cf85c4a0e0900009c45c7,0x5d02b01cf1cf394c06f5c3e00909ee5c,0xf5c0e9095c0d45c3e0e9e4de97f5c0a,0xc00006d2e06f5c4e08f5c00a5d0001cf,0x5e006de45c06d000e06dfc4c494c09f5,0x9bfaf5c4e006d06d1f5c4d5cfb5c195c,0xf5ce4de9055c00cf5c2b00142ce9bf5c,0x9f5c00fe0142ce95d5c00c5c2e0e9d,0x1cd155c1cd2e00e1cdabf594c00af5c0,0xb771cd1cd2f5c6d5c001c5c295c09000,0x6c777419195498ff5c5f0d0975ef5c78,0x53000533000ba60bdef5c7206c75510,0x40d3a5ad956ff5c38900590306c0342c,0x6c442c569e060442c6406c4e0bd1c603,0x442c442c606c6506c5be0442c61e0500,0x29558406c5525a0da0d52525353551e0,0x9689bd1c89bd1c2706c2542c52322529,0x11a1a39dab94923d23d39ea8206c1a13,0xc719f7df7d3939642c39706c3933939,0x777d919498906c7f0d09806c55af7d75,0x77b198b7ddd74d6dd97c06c77b06cf7d,0x806cfdd39def5c7c97e06c7d06cf7d77,0x6cb4dc97c97b19b4d7c919c95719c919,0xd216c09757dbab47116c942c016cc9f0,0xf7d7516c78316c78b77c91e78b7497f0,0xf34d34da42ca42c106c97df7d19f7dd9,0xd41d316c19a42ca42cf06c0e41d82d31,0x816c5016c61d5e6d78b758616ca42ce3,0xfd61d61dc42cc42cb06ca0d916c19e3d,0x8e3d8a416c19c42cc42cd06c0e8a90d0,0xcb9206c78dc06c23dcd1ccd1c498a16c,0x6c19d42cd42c1be06ca931dffdabdd42,0xc0977c91948b7c16cd42c2b616c31d51,0x72b716c778b77c974dd1d747c97c9d16,0x16c1fd56d2696f9d0389b930ba06c16c,0xb29352c0205016c55252c03b5d83d03e,0x8352c6945d5b36969e3d45d8b298b298,0x1b13cfea1aea306cea1aea1a552cf16c,0x4e0940d8e3a8752cf16cead9d7b3116c,0xc09094a3a1e3090933b9b909216c0933,0x9416c026c520952c3033b9b909098026,0x2299b992aa126c2ebeb22692a52c6986,0xeab52c68969226c2a52c229369692692,0x9ea516cea391aeadab9b9ea4939ea391,0x3816c69d52cea39c52c226c3913eaea3,0xd706ca7d13cf390b69916c545c4d07b0,0xa2a55b16c60d269403326c233ba16cf2,0x6cf52c1b43d38696943d55995aaaa552,0x22899526caa22aa0d229269d52c26942,0xd2922062c5c4d2e3d252626c2d52c220,0x2c0b426cc0fc0f992726c2062c2202e3,0x62c79caf2df2d262c7902d162c726c16,0x8b296969826c8162cca226c129262c81,0x6960d26969269362c269926c269e3d29,0xa26c111b11a11a1826c2362c25b32922,0x26c397b31c16c83d183d139ea391b111,0xc09d16c5e092e30337e094a0931462c8,0x9a26c109094b326c0909334a0e091e16,0x47f7dd91949715ca8f7f0d09519562c1,0x6c8449e26c7d26c7c26cf7d1e7b26c47,0xb26c815c7d6d136c662c44d1ddbd98f2,0x62c8436cbfd8236c454e26c662c4dbd9,0xa9b9d1d848e26cb3dd90f3cddd8636c6,0x71f3c19a8fa91bda9a9936cb3d836c49,0xa9d1d4f0d091bd036c5491bdb3d1bd49,0x777a91bda9a9b36cb3da36c4a9d949a9,0x7b3d4484c36cb3d782e449d236c4b3d4,0x4b3da9b3dd1d4477715cd36cd1d476ed,0x4a9962c4962c4d1d44136ca9e36cd1d4,0x346c4246ca9962c48046cb3db3df36c7,0x6c70b836c80d0977719336c712d78b77,0xc52a536c5a54477546c7446c12dd97f3,0xda0d8ac26cd06ca15c2a5646c4c6d046,0xa0d446cd990d3b80b936c61d0ea62ca0,0x6ce06c1bd491bd491bd1bd88746ca62c,0x3d546c5babdb90ea949636ca923da9d2,0x44463d477ab44a46c1e4ab40ea9746c2,0xd0955ac94194484846cd0d7ab4346c48,0x6cd0d79b844736c4d0d77ab4494944f0,0x961f860c19c9b46c39db2db2d4948494,0x6cc98c46cc9c9a9f0df0dc909e26c5ad,0x9156c4498b778f46ca9b46cc98b62ce4,0x9c944848256c74949d484a9f0d094444,0xb9a9a9c984a984ff5d056c4939d156c4,0x756c49fdd990c76d1ea988456c49a9a9,0xed62ca9a9584f46c49da9056cd1df26c,0xb2b1912d0eb2d198c56cd62c888856c0,0x9856ce62c456c91d91de62c7c46c80d3,0x7d0bd490bdd92a166c91de62c88e56c4,0xd82df62c3bd46c34df62cb8fc60c41d6,0x2df62c65dc7de56c49956cf62c556c82,0x466cf0d094990d5a4919366c549266c8,0x172c656c90d90d172c90dc8fd60c4c95,0x54949566c90d172c90dc7df56c49a56c,5]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_d_8_2 : List (List Nat) := decSt W_tab 328 [0x1a9c5a8464d497,0x221853d6a992f49a,0x16220ce6d2f49a,0x88236381741bd882,0x6a3d96cae3d882,0x6a411577dbb482,0x1a9c5a691bd88f,0x1a9c5a691bd0e2,0x1a9c5a690d0abd,0x221853d6abad6697,0x1a9c5a867f4697,0x1a8e9043b1669c,0x16220ce8ed669a,0x1a9c5a690d0ae7,0x1a9cb604d61902,0x6a416650429902,0x1515cde29902,0x6a411577c4b90f,0x6a411577c4b162,0x6a411577cce697,0x6a410ab4798a9c,0x6a3d96cad50a9a,0x1a9c5a690d0af0,0x1ca937e6043902,0x1b8e170f533902,0x1a9c9dc3e3890f,0x1a9c9dc3e38162,0x2218aa22fb878a97,0x1a9c9dc3ebb697,0x1a9c5a690d0adc,0x16785938c78a9a,0x14c4f564c20a,0x1a9c5a690d1b3f,0x14c4f56cf73f,0x14ba32199b44,0x1a9c5a690d1b42,0x114648751b42,0x14ba320fc59c,0x1a9c5a6903459a,0x1146486b459a,0x1a9c5a690d0aa3,0x1a9c5a690d0ab5,0x1a9c5a690d0ab1,0xe87ef092712d0a97,0xb575ce7ec8b902,0x1a8e9030b99184,0x221853d698b59182,0x16220cd5f59182,0x1a9c5a7387718b,0x1a9c5a7387719d,0x1a9c5a73877199,0xb575ce7ed0e697,0x14ba3c93f184,0x1a9c5a73877182,0x114652ef7182,0x1a8e9030b997ea,0x37c102197ea,0x1a9c5a690d0aab,0x1a9c5a696c48c2,0x1a9c5a690d0add,0x1a9c5aa3e95502,0x1a9c5fd74b955b,0x14c4f9a1ca9b,0x1a9c5a690d0ad5,0x16220cd5f5956b,0x16220d4ffd389a,0x16220cd5f5959d,0x1622584034ea9a,0x114bb6b3955b,0x16220cd5f59595,0x13d846d0ada1f4769,0x221853d95b6b488f,0x1c5ba3d8b046b892,0xf7ce0225679432,0x221853d9402aa97f,0x221853d95bcdaa17,0x1c5ba3d8b0a91a1a,0x1a9c5a6b1f943f,0x221853d94075e017,0x1a9c5a6b802217,0x221853d9402a5dd7,0x13d7ff2bfec6c12c2,0xf816844fe5d942,0x1b03efcc665942,0x13d846d0ada1f594f,0x13d846d0ada1f4781,0x13d846d0ada349e97,0xf7ce0225675a8a,0x13d846d0ada1f4757,0xf7d180d0465597,0x881ee936886c12c2,0x221853d9402c12cf,0x221853d9402c0101,0x221853d9402a5cbd,0x221853d95d9c9897,0x1c5ba3d8b278089a,0x221853d9402a5ce7,0x1a9c5abf412942,0x88236381761f594f,0x88236381761f4781,0x8823638176349e97,0x1b8e0c4e1a5942,0x1ae4dc959dd94f,0x1ae4dc959dc781,0x22753a9fb23e5c97,0x1ae4dc95b31e97,0x1a8e92d82e5cdc,0x7308d5ef7e5c9a,0x221853d9402a6d69,0x1a9c5a6b1f5829,0x221853d9402a6d3f,0x1a9c5a6b34af3f,0x221853d9402a6d42,0x16220f7d6a6d42,0x221853d9402a5cee,0x1a8e92d82e5cb5,0x221853d9402a5d98,0x1c5ba3d8b046d752,0x221853d940139da6,0x1a9c5a6b1f47ae,0x1a8e92d8179d6d,0x221853d940139e50,0x221853d940139d52,0x16220f7d539d52,0x221853d9402a5ca3,0x221853d9402a5cb1,0x1c5ba3d8b046a182,0x221853d95b6b318b,0x1a8e92f36f319d,0x221853d95b6b3199,0xe87ef09273549e97,0x221853d95b6b3182,0x16220f98ab3182,0x221853d9416f7802,0x221853d97af98f42,0x1a9c627ec05c9b,0x1c5ba3da50d1c29a,0x1c5ba42409bf8c9a,0x162c68a3b6a55b,0x1a9c5abf412a8a,0x1b03efcc665a8a,0x88236381763642d7,0x16220f7d6c0127,0x6a3d9721092a8a,0x6aa52c2e2e5a8a,0x6a3d96cce75a97,0x6a3d96cce7477d,0x6a3d96ccfe42d7,0x6a2fcf39f800dc,0x16220f7d6c0130,0x1a9c5a6b1f5825,0x221853d9402c117f,0x1a9c5a6b36537f,0x1a8e92d8301184,0x16220f7d6c1182,0x1a9c5a6b1f47af,0x14c4fbb407c7,0x1a9c5a6b1f47ef,0x221853d94013982f,0x1a9c5a6b1dda2f,0x1a8e92d8179834,0x221853d9402c00e3,0x221853d9402c00f5,0x2206ac24fd811384,0x1c5ba3d8b2611382,0x221853d95d85a38b,0xe87ef092735642d7,0x221853d95d85a39d,0x16220f9ac5a399,0x1a8e92f589a384,0x16220f9ac5a382,0x47a5b3ac119ea,0x16220f7d6c00eb,0x221853d94013cdff,0x1a9c5a6b1e0fff,0x1a8e92d817ce04,0x1515ce25e0da,0x6a41157807ff97,0x14c4f5a800e7,0x1a9c5abf411757,0x14c4f5a7ff97,0x14ba884d975c,0x11469ea9175a,0x1a9cb604d7b6e7,0x2218c93634624757,0x1a9cb604d7b597,0x6a416650443597,0x1b03efcc664790,0x1515cde436e7,0x1b03efcc664757,0x1515cde43597,0x14ba342bc7bf,0x78dbabce475a,0x88236381761f57ff,0x6a411577c6663f,0x6a410ab68bd804,0x882355b9e3176784,0x881ee93688536782,0x6ab9ee6943d597,0x6a410ab68a2984,0x6a3d96cce5a982,0x1a9c5a6b1da9d8,0x52eb6945075b,0x1a9c5a6b1f47f0,0x1b8e170f54d6e7,0x1b8e170f54d597,0x2218aa22fd99d7ff,0x1a9c9dc3e5363f,0x1a9c5a6b1f5844,0x1678593ad9d802,0x2218aa22fd99c763,0x24bd3c22123f4757,0x221853d9401367c4,0x1cca325367076782,0x2218aa22fd98298b,0x1a9c5a6b1daa24,0x1cacabcfaa5597,0x1a9c5a6b1da9c4,0x1678593ad82982,0x14c4fbb407e0,0x1189a99ad75b,0x221853d94028bedd,0x1a9c5a6b1f581d,0x221853d94028bed9,0x1a9c5a6b1f5819,0xe87ef092733f57ff,0x1a8e92d82cbec4,0x221853d94028bec2,0x16220f7d68bec2,0x1a9c5a6b3300dd,0x1a9c5a6b3300d9,0xb575ce7eca663f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8_2 : LevelNA s33_T 8 s33_d_8_2 := levelStepA_fast (nl := 1215) (nx := s33_x_7) (decHints s33_P 4358 [0xd2a90d3fd8a69da9495b94984965db2d,0x65d066c49b56c272c3be46c61d272c90,0x72c84c949766ca9c94666c90d272c90d,0xdd0d94fe60c738d16d866ca9c94d56c3,0x6d372c81b8166c49a916da9d1d416d63,0x88b66c5472c4a66cc15c966c472cd1d1,0x84c9f66c7444c9d1d444775e66c472c5,0x80d572c09336c1912db4db4d7b4d1944,0xc572c88076c8572c7b66c791dc46c80d,0x6ce15c3c0c41d97dbfd4bfdd92a8376,0x1bc66c772c82dd46c34d34d772c772cf,0x5ad91988676c772c14d3b076cd4d772c,0x9f15c4c0c5c949a76cf0d976c09c94fb,0x872c4b2b176cd4dc9c9d66c872c436cc,0x5c8ae6d454493d414d7561d544c9c76c,0x46c61d61d972c972c536c2aa0d016c02,0xf8d76c972cb76c14d276cd4d972c90de,0xb9636c4923d116c2c0c31d78d4cf494c,0xb1b376cd4da72ca9e66ca9ffdabda72c,0x3dc9125c77c9c9545c9c98f76ca72c84,0x2ce76cc91b476cd4d4a9c974dd1dc946,0x1949325ca4f7f0d09519562c19f76cb7,0xf3c19a4f7386c78186c1e7a66c474574,0xa9a9d1d4f0d095056c549a975fa9497b,0x845786c72e45847771ea988486c48449,0x92bd1d4477325c886cd1d45ecd775f44,0x72c4c72c4d1d44966c5056cd1d4475fa,0xc86ca9c72c4b86c5a86c75f986c74a9c,0xc7486c80d09777b66c456c78b77d86c4,0xde2d196cebf4ebf77096c78e86c47986,0x34d0ed72c1bc66c556c41d186c525c7a,0x45588296cd72cc6de86c482d1b0b586c,0x6c45b86c5686c50ee72c5286c625c2e5,0x6cfcda949a949a9a958596ce72cc6df8,0xe40ea91b0b096c4abdb90ea9e66ca938,0x4841b396c744d86c48448477744796c1,0xe45a97744494944f0d095482f82f4194,0xcc91bdb3d19896ccf3ce6f4845496c71,0x96cd9493bb3da91bda9a9f0d0955a756,0x80c19b96cd8f0dda9a91bda9a96cb3d9,0xa958c96c4494949d50ea9f0d09c9a951,0xc46c836c521c996c12ddaddad19a95a9,0xd082c082c91d80d082c80d09856cc96c,0x3d3bb3d1a6c91d0a6c082c8e96c49791,0x2c956cd96cd46cc4f41d31fb3db3dd9b,0xc4982d82d182c182c82d34d182c34d18,0xe46c49a95493a6c82d2a6c182c47de96,0xa0d71f8a0fd90d4a6c54947d61db56c5,0x82c90d61d382c61d382c936c480ca96c,0x6a6c90d5a6c847df96c4990d90d382c3,0x4c49c94c9f0d7a6c09c95a9dbd919a9,0x91b0b0a6c49c9a9c9c9a9c56ca9721c1,0xca9c9204c7c949449c98a6cb90ec9a9a,0xb0b1a6c49d1d74dc9d1d4d56ca9c9680,0x6c5fd5fd6e41d3e12d191e12da9c9a91,0x1912dbc0ce96c2e5fde86c076cbc0ce5,0xd8a19889a6cbc0c5fd5fdb1db1dd912d,0x7d27d0e8a7da6c91dca6c80d7b1919b1,0x8ea6c27db1d527df86c276cfc0c066c2,0xa81b6cfc0c0b6c27d27d19b1db1d8a8a,0xf96c2e27d446c0edfc0c0ed27d27d6e8,0x3b6cfc0c27d27db1db1d2a8a198afc0c,0x46c6bc1fc1f5e31d5e91d31d91d91d88,0x2af492b1991d0ec1f096c376cc1fc1f5,0x9b6c78b6c771986b6cc1fc1f3b3b9a6c,0xcd21c1e7476c73af777cb780dab6c097,0xb6c7cb6c7bb6c7776b6c78baa6c471a6,0xcbbd21c755d55d77755d755d73d0c77d,0xc3af63d78b7d21c73d0c166cd21c73d0,0x491e23d8e82d7b6c3d0cd21c74b2bba6,0x6cb1fb1fd7f616cd7fb1fd7f7ed1e23d,0xd02d9a6cd7f4982dd982d0eb1f296c67,0xd881c6c41d0c6cd9d0d8eb6cb1fb1f02,0x16ca35cd0dfb4d0d82d5c6c34d4c6cf4,0xfaaa6c4541c3a6c1ef4d396c776c54f7,0x9c6cf4d87c6c54f6c6cd0dd0deb6cf4d,0x4df4d54f3dd1efb41ed0d541cac6cf4d,0xf4df4d541c266cf4df4d54fb35c904cf,0xc541cf4df4dfafaba6c54f63d3bd9d0d,0x4c8a55090c45495f0d7b19519195fb6,0x58bc6c482c503d8a19482c5482ce35cb,0x55682c190cc04c545f0d094954949519,0x445195dc6c90d682c573dca6c49682c5,0x6c5c9c955882cf35c5495f0df0d50945,0x5aab48b1e714d554c9ec6c882c5e2dda,0x849448493d93d749a9f0d0944d4d44a9,0xed8ada9ec6cabdb9494902d31dbc6c1e,0xc6cd7d02dea6c5d7d596cd76cd7dd7df,0xcc9453d696ce76c4c941d6c50d6cc94f,0x5cedd4dda9dc6cd1d444fa7cc6c882d6,0xd5fc6c53dfafa6c5baf666c53d53d04,0x90c6d6c503d58a55d6c590d561d530d3,0x587d6c482c03d8a55482c345ce04c8a0,0xc90d5573d5982c9d6c561d5c7dc7d58a,0xc90d682c73d0b6c55682c190cf04cad6,0x2d5b30c90d561d61d55c6dc6d58a5bd6,0x882ce2d1b6c55882c882c445ccd6c55e,0x6c916c545ccd6c5ad6c493d6d6c8dd6c,0x490d0e6c61da82ca82c2aa0d646c8afd,0xfed7d6c8e90d0d6c81e6ca82c93d2b6c,0xfedd7dfeda1f2bdd6cd7dd7d4902d02d,0xd2a90d0ed7d746ca1fd7dd7dfeda16c,0xb76c583e6cd7dd7d02d02d3b6cfed499,0xa90d9e6c61d8e6c53d86e6ca0d8a5e6c,0xc1e53d846cb7deddb16c645c2bed6c4f,0x6cb7dedd885b3e6c53dfa4b6c4baf6a6,0xd4fafaedd8d6cbaffe6c53dee6c53dde,0xd745c81f53d53deddb7dbafbd6c53d53,0xedd63d6b2afa53d53dbafb7d53d53ded,0xa931da9a9494e6cbaf53d53dfafa5b6c,0xca9c16c0ea9abd2f6cb9a91f6ca90f6c,0x1ea93e6c6b6b6c4d11c1ea9f76ca9641,0x916d16da9a95f6ca94f6ca93f6ca934f,0xd11ca934fcbd34f641ca9a916da916da,0x641c7b6c34f63da949a9d11ca9d11ca9,0xd097f6c5446f6cd9d11ca94e6cebfb6c,0xc0c6c71944086c444945ca97194494f0,0xc09c958b4c9d1dc9a45c198f6c4845e6,0xe6cd9d0d8b6c1edbd9c949af6cf0d9f6,0x477744494f0d095ad9194c90f6c251c6,0xc095454b45c19bf6c5484db1c6c71e48,0x351c557b9b6cc9c9d4d549df6cf0dcf6,0xc94c9477b94c94c9409474d1e4c91f6c,0x9007c098ef6c0e09a97e6c3c6c744c94,0x9c45cf4f09dbd0944df0d74d4107cb90,0x96c4c9b9766ca46c4c9b944d09d16c70,0xe6cbb4c6c44dab6c09f0d09b98a6cc97,0x47494f0d0954207cd919474d42f6cb98,0x84448407c44307c44849e6c5c6c7492e,0x4ce6c6c6c744e45ca97707c444607c74,0xd1df45c788907c251cc9807cfb4607c8,0x8bd0dbb6cc9c9d07cd1dc07c4c9c963d,0xe07c4807c4844463d4743f6c251cde6c,0x7f07c351cc9e07c4849b7c6c744a9774,0xbcb6c5c9217cd1d117c4c94055c7017c,0x617c84517c48317c4744f6c351cc99ba,0xd744dc9717c4f07cc94907cc947707c4,0x774d474d4a9866ca944d7155c214c75d,0xc4817c4745f6ca9ee6c9b9c6c44ddb6c,0x484fe6cac6c744784717c44a07c44917,0x7c6a17c1b46c83d086d7cd35d65d8dd6,0xfd5983d3b17c56d1a17c00f111c82cb1,0x17cc0d3c0dc46c4a4ac0d7b1912ddfdd,0x69192c179e46caa5cf1c0d132c8e82cc,0x88192c69c17c369aaaa69eb2a6991f29,0x111492ce17c6d17cb911f46c01060669,0x592c027c6f17c891e1056c01f9046606,0x56c1f90000b1bb17c66300b1ba17c111,0x2c5599227c356c8930401048127c0031,0x925d208d208daa2222aa0d2922995269,0x99f9d30897a00f00dfd2208d2692c209,0x6183d0339956d227c9969127c6b9890,0xbd88327c1e14901f904d9514c00ad06,0xc527c6427c656cbadf17c327c456c111,0x11892c58727c891e15180c627c79d027,0x727c856c0d17c00f17cf9521c8fd8fd1,0x9688b27c992ca92c8927c890e992c01d,0xc89b92cb92c66827ca56c60606dab3d8,0x89995b56c554989e27c6b92cc7d99927,0xc2e17c25d79027ceadc7d1fd77d15c7d,0x11515118f27cc92cc7d99a27c890ec92,0xd011d92cf27c6b27c8911c56c1116689,0x111d56c001f95bb5d58d891137cb91b5,0x7a70dd5d59237c7a11e92c0b0bc27c89,0xd70df56cd5d0c0d70d337c4a7b1912d,0x7a437c70df92c0a2c70d6ba927cf92c7,0xd297a537c2a2c7a70d70d066c237c10f,0x99baa27c3a2c2c17cd2d2b1d0ed35d35,0xa2c0c0d7a737cc0d0637c70d82a2c70d,0x6cf9083af86d86d026d837cc0d0c27c4,0x655926d4a2c5a2c0b437c1ba01d26d16,0x2cc7d56237c896a2c566558955a89556,0x5ad959896a37c66937c1635da0937c6a,0x66c814c6d5d7a2c59d03595b37c40d3a,0xc37ce1d87a2ce1dd5dbad27c8a2ce1d3,0x99337c566a2c466cc7d996a37c669966,0xc9a2c0399e37c30666f9dd37c6a2cc7d,0xdd37cf904d0d1790c37ca1df37c30e27,0x9a2caa2ca1d437c1679a1d566c914ca1,0x6c937c7cd15da491a14c28d54907da1d,0x9d59955589955c14c89d565da2da1d66,0x5d08d047cba2cc7d99537c55ba2cc7d9,0x7cca2c29b99247c692147c99692556d6,0xd14c22ad1047cda2c179a1d347c69203,0x93a1dca2cda2ca1d637c19960d2fab7d,0x6ce14c093adda1eb93a89b90bdb5d89b,0x737cda137c1b91b9b9766c001309b9e1,0x47c301e10118547c11447c11b9b92b5b,0x37cb9111866c444df14c09cd11547c34,0x93e04d4d11f90f904d92e01ea2c2b5b8,0xb5d3e01966c11f90f90442e0104747cc,0x93e030847c0b2c747c20f0340104847c,0x47c005f9000b47c01b2c8947c00a66cf,0xb66cf91e01045d47c0005f91e01045c,0x755c8157c3003030057c02b2c8e47c30,0x58457c83b2c3be47c38c47cd66c947c,0xb2c5b2c2bf47c3550b2c2a47c855c355,0x2c0b2b057c31e66c83d1b47c115657c0,0xd591045557c035f91e0308757c00116b,0xcdc0dc0d7a957c4a0909c0d1912d02c0,0xdb57c87b2ca57c30c0d2e47c176c6cd6,0x90c57cab2c02f47c276cd2dc0d92f0c0,0x2c70dc17cd2dd2dbb2c2b1d0ed0e45d2,0x9d1a132c7ad9d8d57c8ab2ca57c690bb,0x2c39057c376c7fd7fdcb2c3982afd9dd,0xc0d0c0d00f57ccb2cdb2c0bb57c10cb,0x57cc0d30476c01dc0df90f9085dc0d1e,0xc7bd59389640d3a5ad9590f57c0eb2ce,0xfb2c067c6cd03876c3165c424c6cdfb2,0xb9b909976c093334e0940d8e3a3167c8,0x3b9b909098267c09093a3a1e30909033,0x957c13366a76c689340d3a5a88905963,0x693c2c357cb76c267c23efd3681c2c9b,0xc89b99467caa367c2eb2aa0d29067c69,0x5c2c68969567c83c2ca57c5b36969265,0x7cc76c0eeadab9b9ea4923d1ea1a167c,0x124d365c340ea86c2c8bb57c13eaea45,0x76c60d4050657cd76cf2dea9c2c1c4d4,0x96955c4d14d79a2f69424d565c514d2e,0xcbc2c921c69c57c386969665c8695552,0xf16ccaa7d1667ccc2c17986f9986f667,0x2c6bd57c169dc2cf2df2ddc2c797ba1f,0x9765c269ec2c0269869867c50767c8cc,0xc8ec2c69e57c369796960d60d696bfa6,0x6c83d183d195dea391b1e11b11b11767,0x334865c10053010d2c767ceaf57c31f7,0x286c5b65c529045593104867c300086c,0x99c65c624c2aa22aa0d21d2c5295a47c,0xdbd1cb0d11891cb2967c21d2c2203e28,0x67c3939011b47c386c113911dab94923,0xa67c59e0441e01100449d48e0112d2c9,0xb24b205a67c57952225222e500110044,0x12d12d1e001d327c0012d1912d8e0527,0x5d90500d67c01d0012d12d8b67cd97e0,0x5527c5252aa0d5075c56dd0515f908b4,0xaa0d5258e67c751ca0db67c751c5747c,0xea0d1e2175c924c222a0d25795751c52,0x51c2a0da0dc67c2d95279751c227b221,0x923d1e13923d397dd8e1177c2077c797,0x2fe01e123d23d0b8d67c39d99e123d4,0x1100440bf67c00d900044001100463d4,0x72f3bf1912d72ff17c72fba486c00059,0x686c158934072f01d03bf277c6e04a09,0xaa0d219f29624c08d599525d5027c599,0x25d277c027b2ab797908d2aa208d25d2,0x5d2052225a67c525d5222e57908d7979,0x377c063e01616886c7e0446656527b22,0xf1e001df17c003bf986c3bf9e0103d2c,0x500677c01d003bf3bf8477c9e001d3b,0x7c525b86c25d5b65c560f0515f904455,0x5258777c1bf25d477c1bf1bf5847c502,0xe2c65c377c22225d2508d51bf525d25d,0x7c2052791bf21bf27b2225d7925d25d1,0xc39f2f8e1a77c2977c791bf225d25d57,0xb8677c390ae1361cc86c361c1e139361,0x11004d86c49e0b77c6e01e1361c361c0,0x7cf86cc0d04af1100440b877c3e04400,0xe2c67c20ed2292243d22041c7bb67cf4,0x7a397a3922c77c2041c502577c2277c2,0xc102e39d67c392af39057c096c391a39,0xe67c657c596c1b1b41c990e394d2cc77,0x202952525225557bf67c696c34d77c23,0xabad79eae41c08d9908d9908d527b24b,0x79e41cc77c152e79077c79a1f79967ce,0x2177c2b7d2223694b22e77c22357c30e,0x5aa52a2a5529527b24b2352a77c27b22,0x796c406fe027b24b2052225552599995,0x93590011448d77c2e0b77c011e044114,0x627cb96c1b6d15038900f77c40d3a5ad,0xb6d5972f1115d2c187cb6d087c115d2c,0xa7b1912d01d12d6d2cc0d72f727cc96c,0x72f01d6d2c287c307a7a001d001d01d4,0x25a0d5a0d7d2c5187c05f331e501d01d,0x9508d797d2c287c3599525d508d79795,0xd2da27c287cc17cf96c7a01dc0d8d2c7,0xd29d2cb1d0ede9de9d2970d8387c9d2c,0x89d2c990270dad2cad2c70dd2dad2cd2,0x9c0d1912dc0d01dc0d59687c70d587c,0xd01dbd2cb27c0a6c01d7ac0d0394a09,0x7c00c0d01d01dbd2c587c303901dc0dc,0xc01dc0dc27c01dc0d1a6c0007a07a078,0x9134901dc0d0cd2c687c300f9f900cd2,0x1ed2c887c57931694a6cdd2c24d234c8,0xd60d037c79696a6c1134987cf27c5a6c,0x5f55aaaa552a2a5529524d15fab79547,0xdd2c69badfd2c331c387c386969331c2,0x1299ab7979aa22aa0d29a87c634c6979,0xab87c2eb2aa0dbb796951e79dd2c487c,0x969796969790e2c39f790e2c9969269a,0x999b9969c87c79696979790e2c587c39,0xd6979691e2c796935f2697979691e2c,0x34e0940d8e3a7969791e2c687c3ab796,0x7c0909da3a1e3090933b9b9097a6c093,0xb90dab93b9b90b900033b9b909091b88,0xb9133b98a6cb90934cb93330b909edb9,0xb933b9b91b0b787c0da00eb933b9137c,0x7a70d92d59537c0b6c70d6cfb1d70db9,0x70d237cca6c70d0c0d4a7b19196cf12d,0x31cd2db1d2d87c70d86cf70d57a86cf,0xd7b1919c0d12d0243d59c57c1b6ce87c,0x3d30c0dc0d2c0dda6c43d7ac0d4a4ac0,0x45d22b6ce87c5e2cc0df87c4e2c031c4,0xfd39a8da8d2b2afca1a70d70dca70d7a,0xc3cd3cde7d3b6ce7dea6ccaca39f87c7,0x97c2c0d0097c3cde7d99293cdc77cd57,0x8397c2c0d06fd2e57c4b6c0c0d85d81,0xc51d51d801dd87cf9085d85d0b3af51d,0x6d60d29401c637c6fd236d5b6c36dfa6,0x87cd2d2b1db1d6cf0ed92d29097c6fd3,0x597c70d86cf570d70d86cf0e70d6cf23,0x87cd2dd2d4e2c2b1db1d031c0ed43d29,0x5c0d197c4e2c4e2c43d2697c031c70d3,0xe20ed229222697c5e2c8797c4e2c031c,0x22a97c25e2c202997c1]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_d_8_3 : List (List Nat) := decSt W_tab 328 [0x14ba343f80c4,0x1a9c5a6b3300c2,0x11464a9b00c2,0x1a8e92d82cc52a,0x37eb794c52a,0x1a9c5a6b4d3fa7,0x14c4fbb41803,0x16220fb8398e02,0x114e5e26c29b,0x247eaf30ca4ff4757,0xe87ef092733f4763,0x2206ac24ddfcaa24,0x1c5ba3d892dcaa22,0x247eaf30ca4ff4763,0x1a8e92d81776e4,0x221853d9401376e2,0x16220f7d5376e2,0x390aad455aa3f4757,0xe87ef092733f4775,0x1c5ba3d892dcc132,0x390aad455aa3f4775,0x221853d940138df2,0x16220f7d538df2,0xe87ef092733f4771,0xb5724fd3eb4771,0x2206ac24ddfcbc14,0x1c5ba3d892dcbc12,0x1a8e92d81788d4,0x221853d94013e3c7,0x221a4bec6c5a4757,0xe87ee2cae0376784,0xe87a764785736782,0x221853d9401367c5,0x2206ac24ddfca12a,0x47a5b1b3ca12a,0x221853d940136793,0x1a9c5a6b1da9c5,0x1a9c5a6b4d3e57,0x22185e32490c9e9b,0x1a9c627ea96783,0x221853d9401367bd,0x1c5ba3d892dc9ef0,0x1c5ba3d8931afc42,0x1c5ba3d892dc9eab,0x1c5ba3d892dc9edd,0x16220f7b412edd,0x1c5ba42409a89782,0x16220fb837df82,0x162c68864c9e9b,0x1c5ba3d892dc9ed5,0x247eaf30ca4fda98b,0x1c7bd9e7a425597,0xe87ef092733da98b,0x1a8e92d6053a24,0x221853d93e013a22,0x16220f7b413a22,0x390aad455aa3da99d,0x2c853610aaa5597,0xe87ef092733da99d,0x221853d93e015132,0x16220f7b415132,0xe87ef092733da999,0xb5724fd3e9a999,0xb575ce7eca55b1,0x1a8e92d6054c14,0x16220f7b414c12,0x1a9c5a6b1e25c7,0x1a9de3d7beb597,0xb575c3bd8e2984,0xb5724fd3e9a982,0x1a8e92d605312a,0x37eb56d312a,0x1a9c5a6b1da993,0x1a9c627c972e9b,0x14c4fbb26983,0x1a9c5a6b1da9bd,0x16220f7b412ef0,0x16220f7b7f8c42,0x16220f7b412eab,0x114e5bff2e9b,0x16220f7b412ed5,0x1a8e9312fd7d5c,0x14c247b5edeb,0x47aa692089dea,0xdd7c080d3db,0x1a9c5a6b65df5a,0x1a9c5a6b1f4786,0x14c4fbb49442,0x1a9c5a6b1fb812,0x1a9c63837a3d5b,0x1576d7fc275b,0x1a9c5a6bdf59da,0x16220fd7c62b5a,0x114e5e116cb3,0x16220fb8397d9d,0x114e98f77d5b,0x16220f7d53a3ba,0x114648fd4b5a,0x114e5ec5f49a,0x16220f7de3d71a,0x162db6b1de9b5b,0xf5309a7a6b5b,0x114e5e11b6f3,0x162210736b1f5a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_8_3 : LevelNA s33_T 8 s33_d_8_3 := levelStepA_fast (nl := 1215) (nx := s33_x_7) (decHints s33_P 2055 [0xb797c3cd3cd0ee7dcaca3e70dca1e70d,0x7d9970d7a70d2970d0e3cd1ee7d3eca1,0x97c22b1d2229a57c28b97c3cd3cde7de,0x902687c6fd1e236d1e2897c36d70d22d,0x2401c22f97c236d222e97c2b97c236d6,0x1d51d22251d2401c597c6fd20e36d51d,0x36d36d60d2051d2926fd236d36d6fd25,0xa8d390a7c39391a01d7ac97c401c6fd2,0x916f39f57c6b6c0e395b39391a7c3939,0x392a7c0e395b393916fb97c10d51c1e3,0x926d01d26d01da6d26d39393a7c3916f,0x51c3916f7b6c16f3939a6d39a6d395b3,0xc3916f16fab097c139001d7a3916f39d,0xa090901912d12dc0d0c0d9b6c0059d51,0x900a7c06e2cc0d197c3000c0d7a4a7c4,0x7c01e0900001d737c09ab6c8e094a9e0,0x7c3e01a7c8b09099b297c3a094a09078,0xc0d7a7c1e0c0d6a7c3afc0dcb6c0005a,0x961c9e05a7cce02a7c06e2cc0d397c30,0x97c300900001d961c01d837c961cdb6c,0x955d6c7c5c05543a7c01d961c961c9b4,0xfa27d6c90f7cfca02dca6d6c8c5c5486,0xae1d1b689bc5c548d6c9c5c53f8cf51d,0xbc6c7cfca9ad1eadab949497cf23d8bc,0x5c0349a7c308a7c0b7cfe1dca1a59e2c,0xfbd155ff90448cfd0d02aa7c30ae2ccc,0xc0b8cf51d51d05cc6cdc5c89f51d8cf2,0xd9cfdb79ad6c4be2c86959d6c05548a7,0xc30de2c034ba7c30be2c54047cbd6ca1,0x37cdc6cf44cf90449cfd0d179055fca7,0x869cd6cf94a1d89cfa1dd87c159cf799,0xcfe2c5e87c0ee2c5b35ec5c55055ee2c,0x67cdd6cda7c131cf2d02d08d3da7cee2,0xa1aeabad689ed6c231c60dfa28ea7c36,0xf87c131eeaec6cdadaeab94949ea1b1e,0x4fd6c0d5ca0f8694005ea0f2c131cbad,0x86f791e6cda7c1f2c147c8690e6c115,0x1ea95d80b7c791b120d6c343692e6c45,0x79a1da1d182b7c791b14fd79767c3e6c,0xc09fb0f83d195d95d0b641c398a7ca1d,0xfd46d097c60d994fd7946d4e6c46dfc6,0xa2eb22925b3867c5e6c1d5c04526cd04,0x7c0550527b24b231e23ea7c20d52992a,0xe69556b7c55b7c255a0da0d52d5c54b,0xc0346923060d690b7c171c151c5197c3,0xa7caa60d9b7c05d8b7c27b7c3a2697e6,0x5c2bdd033fa7cb9ba7c090905d44d099,0xd77c6979247c20d8e6c05d1d6c326c3d,0xc4525c2c060d1b7c05d297caa9be77c2,0x2c69557cae6c4ab7c2557ca1dfa699e6,0x4d5c4eb7c23db7c2cb7c0be6cbb7c22f,0x22327b222fa2225b32d6c4fb7c03ce6c,0x69081c7c3d6c408fb7c37b24b232224b,0xcb7d695d5c694c7c151c023c7c171c69,0x151c69397c38697c7c696c7c269695c7,0x30ab7c0ac7c05d9c7c28c7c02b7c171c,0xca7c4405d44d0aa7c6b1b0c7c692eb7c,0x60d79347c20dee6c05d4d6c6d5c227f1,0xe6c4bc7cdc7c2cc7c03b7c05d497c60d,0x22aa0d29223e5c7b225520d2e5c520df,0xf0ee1d994e5c593d227b24b20ab79aa2,0x7cf7cfcaca79426cf2d7902d02d7cfa1,0xc26bfafc7c695ec7c0b7cfcae1dca50b,0x254c60d2fafa8cfb7d0d7c692ae2c5e5,0xb8cf0e51d56e5c65f51d8cf8cf251d79,0x2c222aa0d291e25520dbe2c520dec7c0,0xfa1d7c69593d227b24b20ab7979aa2be,0xd2fafa9cfb7d2254c2d7c692de2c26b,0x1d89cf597ca1da1d59cfa9f79a1d9cf6,0xc697c55ee2c8e5c1e5ee2c20da2f93da,0x3697b24b206926969ea7c3d7cee2cfe2,0xf2c7902d02d131ca1fca426cbadbad99,0xea0b7c50f2c0f2c793d7c131cf2df2d0,0x92695d7c3f2c2e694d7c0f2c131c797c,0x6959e5c231c796960d60d696bfafa696,0xaa22aa0d4f2c2254d7c3f2c231c897c3,0xc24f2c22022be5ce54c224f2c2899b9f,0x25f2c2aa0df54c29b9f797955f2c26d7,0xc1f2c79ab2e795f2c997c022ab7979aa,0x1f2ca97c121e79a1f796d7c726c793d7,0x24b20227b222b7d22220d52226950e79,0x797d7c797902d79ca79567c79799927b,0x7c1694fd1e7946d79826c794d7c46d1e,0x9799d7c7946d7909f798d7c1e7946db9,0xe46d09fec7c7979a1d79a1da1d79a1d7,0xd60d79ab794fd794fd7946d46d4fd790,0xaa2eb2ad7c54fd7946d46dc97c09f1a1,0x27b24b23291e269de5c7b2220d292992,0x269269226920d69269269269260d691e,0xd2cd7c7b205d4b222bd7c21b4b232269,0xd25d7c69791d7c05d20d05d2fc7caa60,0x87c692697905d2926c692ee5c064c205,0x60d697d7c7905d20dd97c23a60daa22c,0x4b239926922220d992aa2eb2292dd7c5,0xdfd7c22ed7c69a1d7b1e2fafa2e27b2,0xd691e7c2f2c690bed7c697b24b205222,0xe97c5b369fe5c693e7c692e7c26969b7,0x2690e7c7b222fa24e7c28d7c371c2f2c,0x6e7c27b24b23221f5c7b220d5e7c224b,0x692695e7c269fd7c27e7c7b205d4b222,0xc205d792d7c05d20d05d20d7c698e7c2,0xdf97c2360d60d6960d27905d22f5c164,0x79698e7c1e2fa2229e7c29d7c7905d20,0x1b1ea1f6c1aae7c18917b24b2322220d,0xf2ceaeb0a7c3111eadab9b914923d23d,0xf6cb91a26c1b9b93963f7e8da9eb9116,0x1b9b97d7ceb1a7c393a8da0eb9111b92,0x1eade7c641cea4f6ceace7c111be7c3e,0x3973f6e1be7c01fe16f2ceaeb2a7c32e,0xb3a7c3931b9111f61c5f6cf61c39f61c,0x5107f6c454f5c105930f61cf61c9d7ce,0x10455000593589140d3a3a05ad9d950,0xf6c35f5c264c0059389640d3a5ad9059,0x334e093a3a3ae7c07f2c4b7c043d333b,0x9091e3090933b9b909cf6c0940d5e3a,0x3a5ad9089659633b9b909095b7c53a3a,0x3a3118f2c6b7c64a7c3331df6c89340d,0x3b9b909fe7c09ee7c000007c2e0902e,0x93e09da6e3a0b9090f7c8b7c093ab900,0x3a0b901e09000b9b909107c2e091f7cb,0x50150591e0b9b90909cd7c9b7c0909da,0xc0033e01045500089389340d3a5ad9d9,0x4fb43f7c10507c4407c8f5c100302f7,0x5c104fe02f7c2e01044f7cdb7c00111e,0x11445e7ceb7c1e009044114707c409f,0xaf2c409f2c0001043fb7c0033e07c00,0xaf2c0af5cc9f0af2c36f7c3093f5f7c1,0xa7c09f2c04af2c37f7c1e31547c4f07c,0xd006f7c030333be7c1af2c4331b0c7c5,0x7c08f7c3017ccf5c564c001464c004d0,0x5c664cd1d471df7d0d8e3ce7c07f2c4c,0x4a9647cd1d4a9d0dd1d4d0d63dd0d7df,0x7ca9971c42b1c7cd0dd0d6a7c7d93d1d,0x442b2c7c1e03a344114117c4ce08e3de,0x17cf904d0d01764c0464c37f7c133311,0x2c309f2c3e0118f2c7c7c9f7c7a7c312,0x7c9c7c03a0114bf7c4af7c517c2e039f,0x44114617c40df7c18e05f7c9e014cf,0x7c46e0ef7c00fe011447e7cac7c003a0,0xef7c0030011448e7cbc7c3e04411471,0x104008cdc7c0013004fb4ff7c1917c1e]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_d_8 : List (List Nat) := ((s33_d_8_0 ++ s33_d_8_1) ++ (s33_d_8_2 ++ s33_d_8_3))
theorem s33_l_8 : LevelNA s33_T 8 s33_d_8 := (LevelNA_append (LevelNA_append s33_l_8_0 s33_l_8_1) (LevelNA_append s33_l_8_2 s33_l_8_3))
def s33_x_8 := toC16 s33_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_8 : 781 = s33_d_8.length := by decide +kernel
def s33_d_9_0 : List (List Nat) := decSt W_tab 328 [0x221853d940137981,0x1a9c5a6b1f4769,0x221853d9401379a4,0x1a9c5a6b1f478c,0x159db968851bf4765,0x10df011961a56da,0x1a9c5a690d0aa5,0x221853d9402a5ca5,0x221853d9402c00e5,0x88236381761f4765,0x2218aa22fd99c765,0x221853d94013799b,0x1a9c5a6b1f4783,0x221853d94013796f,0x1a9c5a6b1dbb6f,0x1a8e92d8177974,0x221853d940137972,0x16220f7d537972,0x221853d940136a21,0x221853d9680b7b59,0x1a9c5a6b3e795a,0x221853d940136a28,0x1a9c5a6b1f4770,0xf3d5012b097f4759,0xbe4ed5345256da,0x1a9c5a690d0a99,0x1a8e92d82e5c99,0x221853d9402c00d9,0x88236381761f4759,0x1ae4dc959dc759,0x221853d940136a15,0x1a9c5a6b1f475d,0x221853d940136a0f,0x1a9c5a6b1dac0f,0x221853d940136a12,0x16220f7d536a12,0x1a8e92d8176a21,0x1a8e93000f7b59,0x1a8e92d8176a28,0xbe4eca7317c759,0x14ba32198a99,0x1a8e92d83000d9,0x6a410ab68bc759,0x1a8e92d8176a15,0x14ba342bc75d,0x1a8e92d8176a0f,0x14ba342a2c0f,0x1a8e92d8176a12,0x37eb77f6a12,0x1a9c5a6bc6ba1a,0x1a9c5a690d0ab7,0x221853d9402a5cb7,0x16220f7d6c00f7,0x1a9c5a6b1f47c2,0x221853d94013907f,0x1a9c5a6b1dd27f,0x1a8e92d8179084,0x16220f7d539082,0xd000e29f60b902,0x1a9c5a691a3442,0x1a9c5a691bd882,0x6a411577c4b902,0x1a9c9dc3e38902,0x14c4f564b90f,0x14c4f564b162,0x1a9c5a690d0a97,0x14c4f56ce697,0x14ba32198a9c,0x1a9c5a690d0a9a,0x114648750a9a,0x221853d9402a5ca9,0x221853d9402aa972,0x1a9c5a6b1f9432,0x13d846d0ada1f5942,0xf7d180d04656da,0x221853d9402c12c2,0x88236381761f5942,0x1ae4dc959dd942,0x1a9c5a6b1f594f,0x221853d9402a5cc1,0x1a9c5a6b1f4781]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_9_0 : LevelNA s33_T 9 s33_d_9_0 := levelStepA_fast (nl := 781) (nx := s33_x_8) (decHints s33_P 4227 [0xdb8db8dc5dc5d018d4a7b1919c5dc5d,0x5d69dba8876db8db0df5d0eba859d0eb,0x6cbb8d3a65a5ac5dc5dd9638db0db8dc,0xdc5d79dc5dbabab0dba63ebab0d00ad3,0xc5dc5db0d6c5dc5d877db0db0d6b8db8,0xdc5d81adbaba3ed6b0d87d60eb8db0d6,0xd4a4abf2c7b194cd889db0d6b8db8dc5,0x71d03ad02adc91c59df904cd4cdb0d18,0x385adbf2c4cd6bd71d84adbf2c9cd71d,0xd00071d071d8933340d40d333a35a3d9,0xf9033c91c97df904cdd6d4cd33071d71,0xf2c04cd4cd8e6d71d04e3f90334cd4cd,0x92e03ad02ad128d004df2c33a7dc91cb,0x4ed0c2f0b2f4a090019df2c05988bd5,0x900dcd011004ccd459ee040f0df2cd2f,0x5ed0100040d03a4e05a0d9000441e05,0x80d96f96f5a0e7b1e011004489bd0089,0x80d96fae195b3b4b9cd49cdd5bf5df0d,0x886adcddecd80d96f96f6edc9dcddc9d,0xc9d1919850fcdd0dd96f80d96f80d96f,0x598959b0d6b0d883ddcdd96f80d882dd,0xb590b59b0d197d8989b0d6dab949ff2c,0xdbd003cb0db0decd0cbd4a7b19c9d0e0,0x3c5971d593371d7ddb0d8ff2c88edba8,0x71d05971d5971ddcd0bcd3177df90410,0x3c0ebd6adb0dcbd4a4a203c7b19c9d0e,0x158d0040a1c89ad8103c8f2f71d60f20,0x9001903f0c9d0ebfcd0a1c7ad592e03,0x9303c00f6f00a1c13f0d6f070f0c6f4a,0xf3df3d0038987d676d1107f3318dda04,0x3c4a09303c19c9ddbd0df7b0ddf3d59,0xb303c90ff3d17f0b0d503c503cf94a5,0x7f4a7b19c9d595929bdd298a0fb0d53f,0x9bb5bd56f67d96d96dc8dc8d063fb0d2,0xe2993f29873f96dc8d292996d50f0e2,0x8956f81df40d96d3a96d5ac8dd9c8d59,0x6f5dd96d96dc8d1ddc8dae2903df32df,0x8d1e29592956f17f2e96d3ec8d6b60f5,0x59bdd2955959298837f56f96d96dc8dc,0xae5d2a64d05dfb0d57f4a7b19191bc9d,0x5d64d7ed64dbbd2929529bbe6d991ada,0x867fe5d64d2929e5d5b9ed2cd6dde5de,0x2cd87fe5de5d0e64d5929b3f29592929,0xb6bd992cd7b69daa0ee5d2a0e64d86df,0xe2959292cd90f2ee5d3e64d6e294b5b4,0xdaeb0d89b0d88c3f2cde5de5d64d64d1,0xd5cd6e1a15b4b5adda9fdb99fd490e5c,0xf59b0d0e9fd1e5cd5b9ad9fd9fd5cd3d,0x897f9fd9fd5cd5cd4b67f1a1a5b73,0x4d8db0d04a04f0907b0f0f05903f3f3,0xa0f603c1e0d8d0bb8ad5e0337bd189d0,0xd8d0ded00037df0097f0d8dd3f047f0,0xd001aad8b38df9f90040ed8daad0001f,0xad7ddf90d8d4ddd8d075d75d00075d75,0x8d5b77f75d06b83f590f90d8dd8df90a,0x8eed6064a7b191966e3faad603c0d8dd,0x6b7fba6b0d29dba7b3c6b8d6c5dc5d66,0x629d37dc7fba66b0d629db0d6b0d6b0d,0x98932d32d8bb3c72d72d1e9a8eed68df,0xf9a821f32d24f6814f0e32d72d5932d5,0x2d9a9a018f898932d595932d4a7b1908,0x2d38f07d72d9a844f32d28f07dadf0e7,0xe32d9a9a72d72d9a9a5958932d532d3,0xd91fd0b5831f507dfdd07d572d5ddd9a,0x53cdf895595932d32d40d53a72d5a5d9,0x9a48f5ddf532d32d07d07d2e72d4e9a0,0xa67b19196658f6841f07d07d72d72d9a,0xf1101f3dedf06f90a4da4d66bb3c64a4,0xa4d68ff3d6606a6fa6ff90fad6fad6fd,0x40d333a35a5a33d938d3c3337d3c6a6f,0x90a4d64fa4d3330f3d6000f3d0f3d40d,0x8ff3d06e3f9f90331a4d6f9033178f6f,0x44f8df8d3b7b3c33fad1a6f0a4da4d88,0x1f8d0fd3c18dd3c59059893e0edf0600,0xe3c890895905900e3c014a0900019f8d,0x110043e3c459089ce010f8d2e3c01,0x90001040d03a3e05a0d9000441e04e3c,0x87e3cd90a1e011004485e3c008905905,0x2b2bfdff0d80d2bd2bdab14f79db7f88,0xdbe3c0a49490a9b8b0a4e192bd4e194b,0x2bd49492bd498de3c4949ce3c9b80d2b,0xd8861f0a191980f3c4949a8f492bd80d,0x499b8e7f6590b596ba68b8f49492bd80,0x5b49490e0b590b59baba62b78f6da60e,0xc49083fd64ada096190e490ebadaa03c,0xc6a03cdaa03c1e4989f3cdaa03c49ce3,0xc3368c4fa03cda494988cf3c6bababf3,0x71d03f90d4d419d19d89b21f77d88104,0x94a4ab03c7b190a171d10171d5971d59,0x66d19d0404c66dabde3c898966d3fd6e,0x4f8b03c19d8604c71d504c0e9b03cf90,0xf590596e0904c0603004417d17d558de,0x4a091e019a04c00a117d0404c1ab98,0xf87d6001017dd04c0c04c89089b04c01,0xf3d00e3c06591591f3d6dada01e49ad,0x49a8f49100591590f3d6da104949f3d,0xc4ada0904949192e490e9e04c13fd6da,0x949881ff3d0f04c6d03cdad03c04ad03,0x14c0a66414c8989691f0214c1d03cda4,0x1d610d10d6628f60614c595964a7b195,0x11d7a67a67a60f3c1a62b11d1a1e3c61,0xc68914c897a7a814c611d10df8f7a7a6,0xc591a640d63a11d5a6d9d9c14c10db14,0xf3c10d0e1a0e7a1a61a11d3e1a063d14,0x610d10d5b504c7a7abf3c611d11d10d1,0xaf04c60e11d7a2b11d610d10d7a7a10d,0x4c7a611d11d10d10d8e14c7a7a5967a7,0xa7b19196a0a59724c298888224c65802,0xf544f81adc7f019f898999924c6824c4,0xf0e2950d1e298b88faa50d2a2a6a6add,0xbd4f0e99b4f99d8f50d50d6a4f3c6a84,0xc9950d6a29e14c9981f50d9950d996a4,0x9134c9950d50d0e6a29034c298888b24,0x2b4b4b68faa0e50d2a2a1e6a8234c999,0x50d996a6a99996a996a6a4e2950d0e29,0x6a29296bf8f5989999f4f990e50d9999,0xf0591003634c3000815f999950d50d6a,0xe0de0d41f89d89891e04a35f0907b039,0xe0d1e0d0e4f18bb8f17e0337d3c0044,0x34c0010e0d15f0024c00091f01e03c3e,0xf99d8dfa5d100049f0e0d0a34c001039,0x10075d75d075df9f90063d41ee0d8b38,0xa5df90a5d171fa5df90e0dc8fe0d1000,0x8bb24c75d07b814c590f9f900a5d1e0d,0xa29d09619190e37d6a5d1e03c0e0de0d,0xeba8144c629d637d37d68859f0845f64,0x29d8444c29d29d37d344c37d1eba29d3,0xd879fbaba69f6644c60e29d37d37d29d,0x4c72d72d1e9a8859f855f29d29d37d37,0x32d0e72d9a9a5932d5932d892e32d8c4,0x54c9a254c9a88f44c72d72d9a89f9a0e,0xc0e72d1e9a088454c4a72d0972d199a3,0xf68b9f72d72d9a9a88899f32d32d8754,0x4c64a4aa6ff909019190ea4d68f54c45,0xf3df3d0f3d0164c0f9f900ea4d69b14,0xa4df900e9f90a4d264ca4df3d000a6f0,0x4da4d8564cf3d0464c6c9f6a6f0a6f00,0x9be0164c0000ef8d9b244c764c0a6f0a,0x7b0f8d4e0d9f2e0f8d864cf8d5905908,0x4c0a3e0f8df8d8c64c00885f4a0091e0,0x1e192bd4e194b264c80d2bd9b344c8e6,0xa5f2bd80d2bd8f9f80d2bd074c0a8b0a,0x8a74c45fe98e1f2bd80d880af0a19198,0x5971d59071d71d0e9f900e19d89b444c,0x9d0a19d71d071d00b03c0071d71d071d,0xc5f0f9019df9f19d4a4ab03cf9090191,0x19d88e5fe971d08d5fb03c00019df900,0xc0384c2e00e17dab544cf5f0b03c019d,0xa3e0c5f00017d95f17d59059de0484,0x17d17d88af008684c4a0092e07b0584c,0x84c0ad84c10d9af68a84c89897a7a3e0,0x2e10d68eb69f6068f84c4a60911d196e,0xda5f10d1e1a11d3e1a84b464c60e11d6,0xd8aaf1a1a0e11d1e10d7bd5f11d11d10,0x4c10d8594c897a7a8394c11d11d10d10,0x4c10d1e1a11d3e1a8894c11d11d10d79,0x7b591a0e11d1e10d7b6af11d11d10d47,0xa4c2988888caf11d11d10d10d8a94c1a,0x4a50d0950d19196a6a0aeb5929eaf292,0x295b564c50d50d0e6a8eb879f0884a4c,0x87af1e50d6a6ad1f6a1af6a1e2950d6e,0xc50d50d6a6a29297baaf0e50d1e6a85b,0xe6a8ca4c50d50d0e6a29ba4c298887a4,0xe50d1e6a1e2950d0e295b664c50d50d0,0x8ea4c50d50d6a6a29297b294c59290,0xbf09007b0002b4c000590faf0000b4c0,0xfe0d75dce0764c0000ee0db9f55f4a00,0x7b394ce03c4e0e0d2e0f5f000e0de1,0xd06b4c005b4c04b4c000e0de0d5b7a4c,0xd75d075df900ee0de54cb44c07b4c0e0,0xb494c590f90f90e0db5fe0d0e03c0075,0x34e0593e0e03c0e0de0d5b8a4c75d07,0x5a0d9d90003ab4c352bf0058b4c562c,0x62c562c1e05959038908bb4c0040d03a,0xd1c00562c562c0002f50003000300035,0xdf03c78b4c7d6dc9fb4c7d9f7d034bfb,0x7d80df7d9e1949764fc9f0df0df03c80,0xd7722fc9cd1c12f80d75bf7f7dcd1cf,0x84c4cf7d191926f77c9f03c80df03c78,0xf97d09c4c03637bf746fcd1cf03c80d8,0xb59ba8978f6b5ddada113cb949013c2b,0xc8013cac4c1fad12f034a7b19f7d1ba0,0x933ec4cfad8013c8cc4cbabc4cb5d113,0x1d71d00071d071d3596e3ab4c3335935,0x552cac4cf90252c22f252c3e3193307,0x2c252c8fc4c3371d033f90252c252cf9,0xc3a335a3d933303033abf552c213c025,0x2c26f952c30336e059338930340d32d4,0xe300033952c952c00333b52cbc4c0095,0x35335d4cb52c00952c952c83d4c00594,0x4c317d4c4a7b19192bf7d5929006d4c3,0x8faaaa8cd8cd2ae3d02f528e6d69008d,0xfc4cc0f8bf8cd2e3d36fe3d6bf2e8998,0x89d4c8cde3d293d4c8cd8cde3d29bf69,0x69c0fdd4c8cd20ee3d2929cd4c2bbf69,0x9274f69aaaa8cd28cdeb2a0ee3ded4c2,0xc6959292698cd28cd698cd24ee3d7e89,0x910e4c69fd4cc0f8cd2e3de3d29294d4,0x39a7d1b1e1fad1fad1fadfad1fadfad8,0xd11e1adada413c83db9149393cfea4bf,0x1ea83d11abfea83d13cf46f3cf11a183,0x4b9d4c1a1a5d4cea591413c1413c13cf,0x19333035933359331e4c1413c13cf3cf,0x13c7e0333a3d01e3033303e32e4c0933,0xad4c0033593004613c001ec4c0047bf6,0x4cbe3cd1d476edd9d91e4c100613c44b,0xc1bd4e4cd1d44ed91943e4c745bf7707,0xc4813c4813c4d1d4713c45a713c485e4,0x9d9be4c7494888e4c847e4ca9f0d4813,0xd0bd0f4c4fe4c4ee4c1bd813c48ce4cd,0xc49b2d39db2db2decd19b2d79d1f4cb2,0xe4c0bd0e494b0bd5a0e49b2d12f49ce3,0x9886f4c0e490e39d8882f4cf0d0e39d4,0x88bf4c0bdaf4cb2d499f4c490e39d494,0x9b4dd6dc9b4dbfd8005c494939d39d88,0xd22fc9b4df9fde3cb4d3bdb4db4d6ad1,0x985e4c8b4cfbfd3bdbfd5ad4dd9d4db4,0x6f4c0e3bd494cf3f4cc9f0df0d0e3bdc,0xcb4d4cfc93bd3bdc93bd3bd88205c4cf,0x9a05c4cf3bd3bd88705cc9605cbfd505,0xc05c747795f98fd1d4587ad7ebfb05cc,0x88205c587f4cd1d44ebfa9ebfd1d4194,0x8d05c84a9f0d4a13c4a13c4a13c4d1d4,0x315ca9a13c4215c5115cebf015c74948,0x64fc9dada9dad0dddadb3d515c4415c4,0x9615ca9d9c9b13ca9a9c949a8f4919a9,0x715ca93f4cc9b13ca97e4ca9c93bb3d4,0x49f0db13cf0da9b13cc9a9c9499f4c49,0x915cb3d815cdad0e49b13ca9b13cc90e,0xc13c8e19d15cc94949c15cc9b13ca988,0x5c91daf4c80dc13cbe4c12d91d12d80d,0xa1991d815cc13c80dc13c80dc13c9b50,0x5a1ed988125c91dc13c80d88e15c12d5,0x41d4c4c41d0af61f41d34d41d2dd3e0b,0x982d915c2e34d9b605c82dbf4c34d34d,0x25c588425c82d34d8b2a2ae15c41d5ad,0x990d825c5f0d61d61d55a5a2a2a198a7,0xa1af84f8a61d8a58bbd8aa0d88925c54,0x561d61dce4ca0d90da0d61d61d8a6bf8,0xda15c2e61d215c58805c90d58ef4c61d,0xa2a8a888c25c90d61d9b2a2af15c8a90,0x3c8a61d8aa0d8135c90d035c61dcb5a2,0xdde4ca0d90da0d61d61d8a36f8ad1f4f,0xd61d9b2a2a025c8a5a2a90db15c2e61,0x46f31dffd31d3dd31d23d8e4988335c9,0xeffd7ba05cffdffdee4c23dffd23d31d,0x35cffdffd5b6b425c23d125c31d5a490,0xc4b35cc9a35c4935cdbab48b7835c486,0x478ad7d0d49c9e35c4f0d4d35c74dc35,0xd0dc9a9d0dd1d455d47bf77e1fb8fd1d,0xd4d1d4415c4b05cc9a9005cd1d4fe4c4,0x6b525cd0d225c716d4d15cc90e74d474,0x45c74d88045cd0d55d7b635ca974d45b,0xc8f74d74d55d4dd55dd0d16d445c74d3,0xd16d105c74d74d16dd0d74d74d55db5f,0xd74d5b6b625cd0d325c55d5a63d74d74,0x5d66baba6ba16dab9494966735c16d74,0xc645c6ba66d13c6b0d1f4c545c6b8d6c,0xf6dada6b94966dfd6ba6745c6d13ce13,0xc66945c6f13c166d2f4c845c1683d15c,0xdfd5cfdfdcbd59333b45c6f13c5cfa45,0xc5cf40d40d333a35a3d933313fd683d1,0x5cdfd2e311331683d1331683d15cf3f4,0xf0545c3366d1f13c15cf5cf8d45c33c4,0x9055c114f4c845c16f904023c1f45c94,0x8355c89255c11155c11dab911490bd18,0x8900655c0110045f4c459be01e1023c8,0x49d010001040d03a4e05a0d9000441e0,0x9f3cba97d077d1e01100448755c00890,0xd655c0055c3f904bfd8966d89336ac4c,0x5c166d6f4c898966d6dada123cb9490b,0xe55c66d123c223c888a55cb5d123c195,0xf4c323c7f4c03f904ebf1f55ca4f058d,0x9255c111dab91149065c10bd1955c118,0x149498fddbd8fd87d61e1323c88165c8,0x1649d1255c16dada10e491b5d178f6da,0x13e491b5d1465c16da1499f4c490155c,0x988665c6565c8fd423cda423c1423cda,0x2d10fae0b59baa65c1965c1423cda494,0xaf4c10f05b1b945c4a00f0900f1910f1,0x10f7a7a10f10f5ba55c0e7a00f00f10f,0xf888b65c89ba7a565c7a0e00f7a7a10f,0x490bd89896688f65c7a7a00f00f10f10,0x4c455c6f9d61ed66d5d618275c66dab9,0x959688475c6f9d1ed99b65c6f9d699cf,0x75c99775c640d63af9d5a6d91ed89999,0xc4c99cf3c6d5df9dd5d1edd5d8ed0638,0xd5bb55c0e996f9df9d1eddf4c1edd5dc,0x89699665c60ef9d9961ed1ed9961ed1e,0x8975c996f9df9d1ed1ed9999c65cd5d]) s33_cfg s33_l_8 s33_n_8 rfl (by decide +kernel)
def s33_d_9_1 : List (List Nat) := decSt W_tab 328 [0x221853d9402a5c97,0x1a9c5a6b349e97,0x221853d9402a5c9a,0x16220f7d6a5c9a,0x88236381761f5a8a,0x6a3d96cce75a8a,0x6a411577c668ca,0x1a9c5a6b1f5a97,0x1a9c5a6b1f477d,0x221853d9402c00d7,0x1a9c5a6b3642d7,0x1a8e92d83000dc,0x16220f7d6c00da,0x1a9c5a6b1f47a7,0x6a4115780800da,0x14c4f5a800da,0x1a9cb604d7b6da,0x6a4166504436da,0x1515cde436da,0x6a411577c656e7,0x88236381761f4757,0x6a411577c65597,0x6a410ab68bc75c,0x6a3d96cce7475a,0x1a9c5a6b1f47b0,0x1b8e170f54d6da,0x1a9c9dc3e526e7,0x2218aa22fd99c757,0x1a9c9dc3e52597,0x1a9c5a6b1f479c,0x1678593ad9c75a,0x1a9c5a6b1f57ff,0x14c4f566663f,0x14ba342bd804,0x1a9c5a6b1f5802,0x11464a875802,0x221853d94013678b,0x1a9c5a6b1f4763,0x221853d94013679d,0x1a9c5a6b1f4775,0x221853d940136799,0x1a9c5a6b1f4771,0xe87ef092733f4757,0xb575ce7eca56da,0x1a8e92d8176784,0x221853d940136782,0x16220f7d536782,0x1a9c5a6b1da98b,0x1a9c5a6b1da99d,0x1a9c5a6b1da999,0xb575ce7eca5597,0x14ba342a2984,0x1a9c5a6b1da982,0x11464a85a982,0x1a8e92d8176dea,0x37eb77f6dea,0x1a9c5a6b1f476b,0x1a9c5a6b1f479d,0x1a9c5a6b4d3f9a,0x1a9c627ea96b5b,0x14c4fbb4075b,0x1a9c5a6b1f4795,0x16220f7d536b6b,0x16220f7d536b9d,0x16220fb8397d5a,0x114e5e116b5b,0x16220f7d536b95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_9_1 : LevelNA s33_T 9 s33_d_9_1 := levelStepA_fast (nl := 781) (nx := s33_x_8) (decHints s33_P 3676 [0x275c65dab9494965d0bd898999bab75c,0xcaa56d2aa0dd8f35d6dd291ad1c75c89,0x5c9999556d56d65dff4c65def4c8bd45,0x935d8d75c9956d65d994b765c56d4bd5,0xc8085c8999f75c9956d56d0e65d89999,0xbf99b4f9935d56d65d65d2935d68d645,0x1b5b2ba45caa0e56d2a65da0d65d35d8,0x9865c990e56d999965d65d999965d65d,0x999956d56d65d65d9999e65c35d89999,0x685cb91491585c13485c3010ba18285c,0x3b45cf904d0d1ec4cc4f089d898911da,0x1a65c11623c1e17cd1e55c11005c0013,0xcd1885c13785c0186d1117cd7b8bf65c,0x7cd86d7dd086d99d745ca5d111985c17,0xdf983d0147cdd0d7cd171fa5d83d17cd,0x6d891e1a5d83d11a5d183d17cd105c7c,0x1e03a5d1623c17cd7cd4b1b4b2b075c8,0xc040311004405c4205c13f9033430003,0x3104c85c300b85c010300723c3030a85,0x3430d85c00c5f404c000823c0ebd030,0x823cf901955cf904305c823c13723cf9,0x95c5195c3095c00f85c100f900e85c44,0xe300334e033495c0395c1723c0823c42,0x33110044332e033003332e03344004,0xf71d0071d71d00071d071d071d71d590,0x2cc45cc0d4a4a923cf90901992f12d92,0x95c0132ca55cf9092f505c92f7a13,0x88595cc0d300c0d923c00f9000e92ff9,0x593a95c3995c0895c132c923c092f92f,0x333893c95c340d3b95c3a335a3d93033,0x3336cde5f604c6cda23c6cdefd6cdf2f,0x195c335c2cc55ca23ca23cefd705cefd,0xefd86b595c6cd4e3a23ca23c331eefd3,0xd0093d00a5c33f95c5c2ca23ca23cefd,0x45d9ed29e6d033511a5cf90d4d414dbf,0x805c99d45caaaa57d57d2aa0dfc4c7af,0x7d4bc85c586fd55c57d57d14d905c14d,0x4d093d5a5c45d882a5c57d14d5b695c5,0x78d6905a5c7a5c6986f6a5c57d57d0e1,0xd9bf6945df1fd4f45d57d14d14d2945d,0x86fe45c69aaaa0e57deb2a14da0d6945,0xd86f6957d57d6957d57d14d691e14d99,0xc86f57d57d14d14de95c69795c45d314,0x6d166d166d66d89166d66d19a5c698a5,0xa83d1d9d9c2cd9d9ad1ad9da7d1b1e16,0x2cdadac23c83db91499c2c23d1b1abfe,0x23c111ea83d11395c183d19c2ca05c9c,0x23c19c2c9c2c4b1bf95cea895cd9d31c,0xfe4f000d23c0fbd000fe3ba5c3aa5c1c,0xcf904b05cd23c1333a3df91e343330f5,0xc44b3a5c33995c033f904d23cf901e55,0x40d03a05a0d9000590aa5c1e23c0d23,0x55c004c05cf23cde0590890484c904c0,0xc100f23c48ca5cbe04f23c000d85c01f,0xc01ce044000e85c011004713c4ee0ea5,0x4c00d9d9003f1e01100440b5c51e0fa5,0x3ed90a85c1065cf900b5ad9000584ca0,0x4b5c1033c0d9d9881b5c001033c00f90,0xd1e0b04c1590904c100049d0c6f5b5c0,0xb4d91f900111255c111891f904d05c49,0x8911010f9f90040df93a0044449d18,0x4e05c4ce0102e1049d4886b5c00011,0x449b5c5de0fa5c0400044000f85c011,0x5c49d000484cab5c00049d070f1e0110,0x33c0f9004449df900b85c1255cf904f0,0x5c0eb5c1133c049d488bb5c001133c01,0x95c072f165c004af015c4af00599e0fb,0x4a0094e07b01b5c012d0004af4af0000,0xc72f004af4af80c5c1e0bb5c06b5c000,0xc8af513f335005315f904455051e02c5,0xc5a0d4bc85c55365c525215cc6d55ca5,0x5c20fc6d0c5c5cb5c57b5c50e20f52b5,0xe2d55c5c23508d520f5c6dc6d525583c,0xd21ec6d2295da5c1e206fd04c222c6d3,0xa520f220f220f220f22a51b0b5ca0dc6,0xf2c6dc6d1c5c2059952b88b5c7b279a,0x9f6f11891899e18c5c57c5c26c5c08d2,0xc111b41c315cb41c11ea5c2e139b41c3,0xc5c3901da1b92e14914b5c123d3e1395,0x39c5c000303300303e1b41cb41c1b82,0x5c016e05b5c040440011004415c4de03,0xd90300592e01100441b4c5c000300fb,0x11004515c4be089891e040d03a05a5a0,0x3c50df001100448c5c5be0441e0495c0,0x715c233c13591ac5c11e04c111233c23,0xe135a1d91d911233c1e13311465c1115,0x5bc5cb6d018931389149d3e1340d13a1,0x3d59000f3d0f3d0133e1233c233ccc5c,0xcc0df908d2c815c8d2c00f3df3d0f3df,0xc12dc0df900c0d7a565c7abc5c01dc45,0x904a333c4af90900c0d7a8d2c7a198d2,0xd2c8d2c8dc5c89007a0333c0333c0f9f,0x4947db3d080d5c07a7afc5cc0d333c08,0x88fe9d90f038989996112d5c335da049,0x5c69d45cead7947db15c47da15c81f29,0x47d2a7b799b99865c99765ccc5c795e4,0xead47ddc5c9999eadead99aaeadaaead,0x796d5c69ead790e47de9d84d5c993d5c,0xbb7974f69e9d7947d47d799b0e997d5c,0x9947d3b5b79a0d6947d79799b99f4f99,0xead79ead9b0e99aaeadaa79ead69799b,0x998d5c69ead7947d47dec5ce9d891e99,0x3ad5c3a335a3d933313593139d5c9b99,0x214c111302ced2c302c53f893303340d,0xed2c111331965c111ed2cc15ced2c331,0x2ced2c3b2bfc5c302c893313e3111331,0x433c0a0f8933389333bd5cb97e31e1ed,0x65c11333f904d15c433c091f10333000,0x893f9f90a3d3f93334433c14333f901a,0xdb1d29295929113310433c43b2b0d5c0,0x7a70d8cd5c4ad2d09d2d1919b1db1d12,0xdb1db1d025cb1df15cb1dae29088ed5c,0x2d3eb1d80c5c8695c70d70d8d65c1ed2,0xe5c70dd2dd2db1db1d292970ddc5c2ed,0x2985e5c70d4e5cd2dd2d0eb1d2929881,0x1db1d2929592970dec5c2ed2d3eb1d6e,0x8d5e1a5e7a1a7a7a887e5c70dd2dd2db,0xe7fd1ea8d2c5c895c7fd7fda8d125ca,0x8ae5c7fd7fda8da8d4b1e5c897a597a,0xe07a0004a0de5c09007b000ce5c2e059,0xd85d1e0995c001df65c0085d225c85da,0xd85d4b2e5c30000d5c0533c6e085d001,0x26d00fe5c085d0ee5c000ae5c01d0085,0x5cf9085d325c85d75d75d00075d075d0,0x5d4b3e5ca3d0590f9085d85df9026d07,0x995aa52a2a552955be5c26d533c085d8,0x291f5c5cb524d503d03d55292950f5c5,0xc524d5f25c03d52a4c624c2903d5b3f5,0x55929582f5c24d03d29524d54a5c5e75,0x589e1d224c540d24d3a55a5a03d03dd9,0x29eaf724c2e2903d29295bdd2904f5c3,0x24d3e03d50a5c5b75c524d5725c03d0e,0xd24d24d03d03d2952929595e1d1d5c2e,0x2d58f5c5aa52a2a559955295885f5ce1,0x5824c587f9f5c599995c4d573d73d559,0x5c4d73d56a5c5f75c9955c4d5035c73d,0x5899955992d224c5af5c99c4d73dcd5c,0x557f0bf5c3540dc4d3a55a5a73d73dd9,0x25c73d92d7d4c99924c692dc4d92d73d,0xd9973d673d73d51a5c995275c65c4d58,0x73d995dd5c92d8959960ec4d99673d73,0x52a2a55c6d552958cf5c996c4dc4d73d,0xf5c5bad515d5e2de2d5543d5995aaaa5,0xc6955085c515d5135ce2d54a4c56df8e,0x3593338006c15de2ded5c515d15d57a5,0xd55df8933340d40d333a35a5a33d9303,0xd5925ce2d3343d5a4c19f43d15de2de2,0x5c43d5e315d15d331ee2d1e35c75c515,0xd93d01f5c33206cbad15d15d0ee2d5fd,0x6c8d4c6a4c2d0f8ef5c519f5cf904493,0x5a5c79185ca2f293d235c93da25c2930,0x6caaa2fa2f2aa0d14d5a5c14d5c5c25,0x4b25c459ce088506ca2f93d0e5c994,0x100040d03a3e05a0d90004400032e011,0x2f5cce5b89991e011004493d93d00890,0xdaf2db9f2d494902d02d23d02d8bca1b,0x9d4ccaf2dca02dcaca4b67f11b0b006c,0xb2a5c1ef2d02d02d335c02dc25c02dca,0x2d02d1e5cca8990ef2d1e02d1b3c5c4,0xb706c229a06c3d95c30508806cf2df2d,0x99f06caae06c60dd06c2aa0dc06c8692,0x606c33106c1cf5cf90442bd0d06f5c,0xc60d2fa435cfad25c51dad4c7a4c2d3f,0xe60dfafa7c5c24c5c9a5c693a5c79285,0x16c3116c06b806c60dfa2e5ca1d4d5c1,0xa1d816c60d716c60dfafa888316c51d2,0xf960d060d63d4fa2bd0dfa051d2b3f5c,0xc60d60dfafa51d51d5b77f1a1d1baf5c,0xc1e60dfafa535cfae25cfa51d8a4cb24,0xc51d290e60dfafa60d60da1da1d4bd75,0x2a03d03da0d5906ca1d60d60dfafa3e5,0xe298916cbbf599e1d05f5aa24d24d52a,0x34c2e2903d29b16c5cb524d503d03d50,0x295295e1d5d5c2e24d3e03d0e29ba4c0,0x2992d05f588c16ce1d24d24d03d03d0e,0xf16c6d5c5aac4dc4d52a2a73d73da0d5,0xd92d73d126c50e99c4d573d73d592d58,0x973d9973d73d92ddd4c99134c9992dc4,0xe5c92d99599599990ec4d999973d73d9,0x52943dbbf58226c9999c4dc4d73d73d4,0x9bad6d5c5aaaa0e15d52a2ae2de2da0d,0xe2de2d88426cbad515d5e2de2d543d59,0xe2d691ee2d43d6943dca4c234c43d15d,0x5e5c43d35c06c5bad690e15d6915d15d,0x3d2b16c826c69726cbad15d15de2de2d,0xa4c334c22293d88426c79126ca2f20e9,0xeb2a0d93d21e93d2292926c22ed4c22d,0x2093d992a26c7b279aa2a2f2a2f227b2,0x99b06c2c26c2b26c79a2f293d93d6e5c,0x2dca02d2b726cf2df2d0e02dcac16c8e,0x7e5cca89998990ef2d1e02dcafd4ccaf,0x26c2e95c698c5c28d26cf2df2d02d02d,0x6c2aa69136c60d036c22acba0d22969f,0x2826c6979226c60d20efa2d16c996923,0xa60d251d20e4c692ea4c15f222fac26c,0xd29d5c690e60d260d697b2fa2fa6979f,0x51d884bd26c7960d2fafa8e5c2360da1,0xefa51de16ca1d736c60d636c60dfafa,0x1dfa4c25f60d60dfafaa1d326c60d60d,0xa9e5c51da3d60d290e60dfafa60d60d5,0x1836c1111a2e1891e26ca1d60d60dfaf,0xc1113995d3997fae1da1936cb9114911,0xc4e195d2e1aa5c11195d635c95d111e4,0x1a6d2e195d95dd26c806cae5c3931633,0xf11a5d1a5d1a5da5d11b36c195d1a36c,0x3d183d195d735c95d83d195d95da6de3,0x3c195d95de26c906cbe5ca6da3d18918,0x59008900040d03a05a0d90c36c00063,0x344000ba5c311004835c400330faf15e,0x1e03110044f26ca06c005900300031e0,0x4a35c40039e08900040d03a05a0d9059,0x442b706c2e030030003441e0331100,0x3302b4c39f00082f593d36c30f0f0311,0x6c3a335a3d9d93e31585cf904b35c82f,0x3e3f9033482ff90333893f36c340d3e3,0x37e033836c19f2c082f433c06c5ce5c0,0x35c403334e03303330333033303a3d30,0x1144036cd06c2e03330333440333114c,0x40da3d0146cb93aacf093a046c3a093a,0xc09d35cacf092e4c3090bf35f0e0904f,0xc0940d3a0bd5c309309b99c5c03b9685,0x59000a3d3936cb9acf09136ce06cde5,0x35c4036e0890040d03a05a0d90246c00,0x6c0089000330003000344000311004e,0x3314e04000346c1e03110044236cf,0x1004f35c405b4c15e0303446c0004303,0xe044e0110044536c216c00031e044001,0x11004145c46e03030030546c3330014,0xc1e3546c1e31100448316c00031e0440,0xca34c00082f33746c30ded333646c9f2,0x1e3846cd0d331885cf904245c82f06b4,0xcee5c033f90482ff9033a46c333946c0,0xacf40b46c000a36c19f2c082f4338516,0xcf001f3d46c030646c303446c0c46c10,0x3a3d04acf1985c4345cacf07b4c49f0a,0xe46c4e0b36c1acf4636c716cfe5c0a3d,0x4445c46e01333d46c000303032e04000,0x110044736c816c00031e044001100]) s33_cfg s33_l_8 s33_n_8 rfl (by decide +kernel)
def s33_d_9 : List (List Nat) := (s33_d_9_0 ++ s33_d_9_1)
theorem s33_l_9 : LevelNA s33_T 9 s33_d_9 := (LevelNA_append s33_l_9_0 s33_l_9_1)
def s33_x_9 := toC16 s33_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_9 : 148 = s33_d_9.length := by decide +kernel
def s33_d_10 : List (List Nat) := decSt W_tab 328 [0x1a9c5a6b1f4765,0x1a9c5a6b1f4759,0x14ba342bc759,0x1a9c5a6b1f4777,0x14c4f564b902,0x1a9c5a6b1f5942,0x1a9c5a6b1f5a8a,0x6a411577c656da,0x1a9c9dc3e526da,0x14c4f56656e7,0x1a9c5a6b1f4757,0x14c4f5665597,0x14ba342bc75c,0x1a9c5a6b1f475a,0x11464a87475a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_10 : LevelNA s33_T 10 s33_d_10 := levelStepA_fast (nl := 148) (nx := s33_x_9) (decHints s33_P 793 [0x8828d89b0d818deb4a833c833c5a0e19,0x3e19838db0d69d4a833c1967d199e598,0x7d5959877db0d79d833c4a833c4a833c,0x1e1982ad59d8881adb0d833c4a191988,0x94e594bd3e598889cdeb4a4bd4bd5a5a,0x198919198d6d89897bd894a4bd195ad1,0x89e6d894bd4a4bd89894bd8919198989,0x88b2f89894bd4a191988bd5959878d89,0x19dcd191e594bd3e59840f4a4bd0e198,0xecd59598e2f4bd4a4bd1e1985ed4a4bd,0x33c35a0e190dd0f5d387ad4bd4a19198,0x1950f199e598904ad340d40da33c4aa,0x3a33c4aa33c34a04e7b02dd3fad1dd4a,0xdd38adfada33c4a191987ed5959bbd30,0xdd91950f19db5ad19b33c1967d19d94,0xdb33c85dd49dbdf0db33ccbdd949d9f,0xf0d88ebdd97dd19496ddb33cf0db33cf,0xc33c4949ba69d59ba59d8889ed49b33c,0xddac33cc33c5a0e49ba1dd897bd89da,0x49498f6f0e89dac33c49dbd49888c6f4,0xfba890df89c33cdac33c898949498989,0x971df5d38bdd8989c33cda4949888817,0xd2dd371dcbd6d71d2ed71dd4d71d38d5,0xd8966d70f340d40d0e2ed35ad4dd9371,0xd31ed4d8863f66df6f2ed2edd4d5ddd4,0xd881df393f71d66d32ed2ed32ed2edd4,0x713c00ad37f33df66d2ed2edd4dd4,0x63f107ff9048ed713c59047f1e0cb97d,0xc0e33c0f905a084dfab4044713cf9088,0x3c488b3f0890885df10140d0e33c0e33,0xda14949f3d79dd3f0c3f0d0f1e33c071,0xf170f3da1496dd491389e6d895914ad3,0xaf33c34949894985a2e4913890df89e0,0x3d0e89f33cdaf33c30e8940df33c40dd,0x8e5904f38989f0f3f33cda49498897ff,0xa043c3e19ab93f7a17f4a043c197dd19,0x3c4a191987df5a597a97f043c4a043c4,0xd0eaa5a5a2a8d92a5929888801f7a04,0x29aa4b2a2929887d888bb3c89998c7f4,0xf1eaa2a2af2f2a60f2a297ed29bb8bd,0x2a7df899e3f2eaa3e2a88b8a3f99998a,0xadf9918faaaa0e2a2988824f99aaaa2a,0xf3f2eaa3e2a293dd29bbbcd29aa4b2a8,0xad8e898844f99aaaa2a2aded7b5a2a99,0xfda143c499ed491a8adda143c49491a1,0x95b9b01f1a5a89143cda143c1e499b3d,0x3d901fd30fd059331f08ddd143cda494,0x63d068d89348f040d3ddfa3dcdf05a,0x7f31bddf9049ad63d75d04dd30bbb2f0,0xea3d0a3d3f9063d063d3463df90c3f03,0xd6bddd1a3d063d45b9beed0a5d004f30,0x5d89da5dfdfa3dedfa3d63d63d851f75,0x3d63dfbd63d75dbbc2fa3da3d63d63d7,0x75d5a0ea3d63d63da3da3da5d27fa3da,0xfdda5da3da3d63d63d5b9b11f]) s33_cfg s33_l_9 s33_n_9 rfl (by decide +kernel)
def s33_x_10 := toC16 s33_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_n_10 : 15 = s33_d_10.length := by decide +kernel
def s33_d_11 : List (List Nat) := decSt W_tab 328 [0x14c4f56656da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_11 : LevelNA s33_T 11 s33_d_11 := levelStepA_fast (nl := 15) (nx := s33_x_10) (decHints s33_P 38 [0xa76d5a59f5d59859d40d40d5a5a5918d,0x598938d2e40d3e5a867d8930f40d40d5,0x8858d8940d40d5a5a880ad]) s33_cfg s33_l_10 s33_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowNA s33_R s33_T 12 := lowSearchA s33_B s33_l_11 (by decide +kernel)

def T_raw : Nat := 7089440698298068672
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s33_B (by change LowNA s33_R s33_T 12; exact s33_L) h hlt

end PEqualNP.Outside.L_lib_25231

theorem PEqualNP.Outside.L_lib_25231 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7089440698298068672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25231.lower 11 h
  omega
