import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25229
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
def W_tab : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0x5555555555555555,0xf0f0f0f0f0f0f0f,0x3333333333333333,0xcccc0000cccc0000,0xff00ff00ff00ff,0xffccffccffccffcc,0xffff0000ffff,0xfafafafafafafafa,0xf5f5f5f5f5f5f5f5,0xaaaa0000aaaa0000,0xff000000ff000000],[0xa0a0a0a0a0a0a0a0,0xfcfcfcfcfcfcfcfc,0xfcfcf0f0fcfcf0f0,0xdddddddddddddddd,0xffcc0000ffcc0000,0xfff0fff0fff0fff0,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a,0xffaaffaaffaaffaa,0x8888888888888888,0x5555000055550000,0xaa00aa00aa00aa00,0xfff0f0f0fff0f0f0,0x5555ffff5555ffff,0xff55ff55ff55ff55,0x505050505050505],[0xccffccffccffccff,0xfafaf0f0fafaf0f0,0xfafa0000fafa0000,0xffccccccffcccccc,0xf0f00000f0f00000,0x3030f0f03030f0f,0xdddd5555dddd5555,0x5050505050505050,0xa8a8a8a8a8a8a8a8,0xf500f500f500f500,0xfcfc0000fcfc0000,0xdddd0000dddd0000,0xfffcf0f0fffcf0f0,0x33003300330033,0x3300330033003300,0xf000f000f000f000],[0xffccff00ffccff00,0xf5f50000f5f50000,0x3333ffff3333ffff,0xdcdcdcdcdcdcdcdc,0xf5f0f5f0f5f0f5f0,0x5500550055005500,0xff555555ff555555,0xa8a8a0a0a8a8a0a0,0xeeeeaaaaeeeeaaaa,0xffaaaaaaffaaaaaa,0x3333000033330000,0xf0f00000f0f0000,0xff550000ff550000,0xff50ff50ff50ff50,0x303030303030303,0x2222222222222222],[0x5454545454545454,0xddccddccddccddcc,0xeeee0000eeee0000,0xff0aff0aff0aff0a,0xfefefefefefefefe,0xaaa0aaa0aaa0aaa0,0xfff00000fff00000,0x33ffff0033ffff,0xdcdc0000dcdc0000,0xccff00ffccff00ff,0xffaa0000ffaa0000,0xf0f0f000f0f0f,0xfefefafafefefafa,0xffffff00ffffff,0x1111111111111111,0xfaaafaaafaaafaaa],[0xeeeecccceeeecccc,0xaa000000aa000000,0xaa88aa88aa88aa88,0xf8f8f8f8f8f8f8f8,0xff000000ff0000,0xf555f555f555f555,0xcc00cc00cc00cc00,0xfffafafafffafafa,0xf4f4f4f4f4f4f4f4,0xa0a00000a0a00000,0xffaaff00ffaaff00,0x5757575757575757,0x4444444444444444,0xecececececececec,0xff0a0a0aff0a0a0a,0xff500000ff500000],[0xdcdc5050dcdc5050,0x30f0f00030f0f,0xe0e0e0e0e0e0e0e,0xa8a80000a8a80000,0xfaf0faf0faf0faf0,0xf5f5f0f0f5f5f0f0,0xfafaaaaafafaaaaa,0x303ffff0303ffff,0x505ffff0505ffff,0xfffc0000fffc0000,0xff0f0f0fff0f0f0f,0xf5f55555f5f55555,0xf000f000f000f00,0xaaa8a0a0aaa8a0a0,0x5454505054545050,0x55555500555555],[0xececa0a0ececa0a0,0xfffafffafffafffa,0xfdfd0000fdfd0000,0xffeeaaaaffeeaaaa,0xffdd5555ffdd5555,0x5544554455445544,0xfa00fa00fa00fa00,0xccff0000ccff0000,0xcfcf0f0fcfcf0f0f,0x3300ff003300ff,0x33333300333333,0xff88ff88ff88ff88,0xfefef0f0fefef0f0,0xfaf0f0f0faf0f0f0,0xbbaabbaabbaabbaa,0xeecceecceecceecc],[0xa0a00000a0a0000,0xddcc5500ddcc5500,0x1111ffff1111ffff,0xa0f0a0f0a0f0a0f,0xf5c4f5c4f5c4f5c4,0xddddccccddddcccc,0xb0b0b0b0b0b0b0b,0xff44ff44ff44ff44,0xe0e0e0e0e0e0e0e0,0x55ffff0055ffff,0xfefeaaaafefeaaaa,0xfdfdfdfdfdfdfdfd,0xf0c0f0c0f0c0f0c0,0x1111555511115555,0xc0c0c0c0c0c0c0c,0xa5a5a5a5a5a5a5a5],[0xf5f4f5f4f5f4f5f4,0xfdfdf5f5fdfdf5f5,0xf5000000f5000000,0xccffccccccffcccc,0xfefe0000fefe0000,0x5050f0f05050f0f,0xf2f2f2f2f2f2f2f2,0xfffcfff0fffcfff0,0xfcccfcccfcccfccc,0xfff5f5f5fff5f5f5,0xc8c8c8c8c8c8c8c8,0xc0c0c0c0c0c0c0c0,0xfcf0fcf0fcf0fcf0,0xf000f000f000f,0xffdc0000ffdc0000,0xddcc0000ddcc0000],[0xff505050ff505050,0x2323232323232323,0xff0a0000ff0a0000,0xfdccfdccfdccfdcc,0xddddffffddddffff,0xf1f1f1f1f1f1f1f1,0xfaaaf000faaaf000,0x555055505550555,0xf5f5fffff5f5ffff,0xd5d5d5d5d5d5d5d5,0xabababababababab,0xfaaa0000faaa0000,0xababafafababafaf,0xfcfcccccfcfccccc,0xffcf0f0fffcf0f0f,0xf5550000f5550000],[0xff0cff0cff0cff0c,0xc4c4c4c4c4c4c4c4,0x2233223322332233,0x707070707070707,0xfffaf0f0fffaf0f0,0xfca8f0a0fca8f0a0,0xeeaaeeaaeeaaeeaa,0xfaf8faf8faf8faf8,0x57575f5f57575f5f,0x5550555055505550,0x3030303030303030,0xf3f0f3f0f3f0f3f0,0xff050505ff050505,0x3ffff0003ffff,0xcfcfcfcfcfcfcfcf,0xf5f5f500f5f5f5],[0xffdcffdcffdcffdc,0x505000005050000,0xfaeafaeafaeafaea,0xdd55dd55dd55dd55,0xe0e0a0a0e0e0a0a0,0xf500f000f500f000,0xcececececececece,0xaeaeaeaeaeaeaeae,0xeaeaeaeaeaeaeaea,0xffc0ffc0ffc0ffc0,0xf3f3f3f3f3f3f3f3,0xfffeaaaafffeaaaa,0xff540000ff540000,0x2323ffff2323ffff,0x9999999999999999,0xff0e0e0eff0e0e0e],[0xff545454ff545454,0xa0b0a0b0a0b0a0b,0xcccfcfcfcccfcfcf,0xffce0a0affce0a0a,0xcdcdcdcdcdcdcdcd,0xff54ff50ff54ff50,0xa0affff0a0affff,0xaaffff00aaffff,0xdddcdddcdddcdddc,0xf550f550f550f550,0xe0e00000e0e00000,0xecec0000ecec0000,0x13135f5f13135f5f,0xfffefafafffefafa,0xfffa0000fffa0000,0xfa000000fa000000],[0xfffaff00fffaff00,0x5050500050505,0xececccccececcccc,0xaaa00000aaa00000,0xfaf8f0f0faf8f0f0,0x5050f0f05050f0f0,0x5500ff005500ff00,0xff55ffffff55ffff,0xfdfd5555fdfd5555,0xfaf80000faf80000,0xf5d5f5d5f5d5f5d5,0xd0d0d0d0d0d0d0d0,0xaaa8aaa0aaa8aaa0,0xff03ff0fff03ff0f,0xf555f000f555f000,0xfffaaaaafffaaaaa],[0xfff55555fff55555,0x505555505055555,0xa8a88888a8a88888,0xf5005500f5005500,0xaff0aff0aff0aff,0xf500f500f500f5,0xbabababababababa,0x5d5d5d5d5d5d5d5d,0xd0d0d0d0d0d0d0d,0xfff5fff5fff5fff5,0x7755775577557755,0xfefeccccfefecccc,0xaa880000aa880000,0x7777777777777777,0xccc0ccc0ccc0ccc0,0x55005500550055],[0x23ffff0023ffff,0xa500a500a500a500,0xf055fffff055ffff,0xa5a50f0fa5a50f0f,0x202ffff0202ffff,0xffdc5050ffdc5050,0xdcdcd0d0dcdcd0d0,0xdddc5550dddc5550,0xffdcff50ffdcff50,0x2323afaf2323afaf,0xdddc0000dddc0000,0xffdcff00ffdcff00,0x7350735073507350,0xc4f5c4f5c4f5c4f5,0xf5ffff00f5ffff,0xd8d8d8d8d8d8d8d8],[0x101ffff0101ffff,0xf1f11111f1f11111,0xe4e4e4e4e4e4e4e4,0xf1f10000f1f10000,0x1313ffff1313ffff,0xffeca0a0ffeca0a0,0x50f0f0f050f0f0f,0x5757ffff5757ffff,0x5454fcfc5454fcfc,0xabab0303abab0303,0xfaeaf0c0faeaf0c0,0x5550fff05550fff,0xf555fffff555ffff,0xdcdcfcfcdcdcfcfc,0xff50fff0ff50fff0,0xf500ff00f500ff00],[0xddccffccddccffcc,0xff0aff00ff0aff00,0x5757000057570000,0x202aaaa0202aaaa,0xabab0000abab0000,0xfaea0000faea0000,0x11555500115555,0xeeecaaa0eeecaaa0,0x555ffff0555ffff,0x5757777757577777,0xf0f5f5f5f0f5f5f5,0xfdfdf0f0fdfdf0f0,0xffc4ffc4ffc4ffc4,0xfd00fd00fd00fd00,0xfff5f0f0fff5f0f0,0xa0a0f0f0a0a0f0f],[0x7575757575757575,0x5151515151515151,0xffc8ffc8ffc8ffc8,0xfefefcfcfefefcfc,0x1111333311113333,0xfa00f000fa00f000,0xeecccccceecccccc,0x1515151515151515,0xffeeffaaffeeffaa,0xffffffff00000000]]

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 651061555542690057
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0]],[0,3],[1,2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,8]
def s1_QM : List Nat := [2,4,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,5,8,3,6,7,4,10,11,12,17,9,24,18],[25,23,13,14,15]]
def s1_d_2 : List (List Nat) := decSt W_tab 315 [0x10ca,0x163e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 315 [0x4a732,0x4fe79,0x1b45bf,0x1b50c4,0x13b27e,0x1b45b5,0x48ff6,0x1335e08,0x48d45,0x49235,0x61843,0x48d59,0x30fe7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [0x8080]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 13 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 315 [0x599d401,0x5b99d02,0x599d3f8,0x183c99ac,0x1b4477,0x599d3ef,0x48fbf,0x599d3ee,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 13) (nx := s1_x_3) (decHints s1_P 23 [0x19db4bb5b379bb888409883cb828800]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 9 = s1_d_4.length := by decide +kernel
def s1_d_5 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelNA s1_T 5 s1_d_5 := levelStepA_fast (nl := 9) (nx := s1_x_4) (decHints s1_P 14 [0x888388b098298b8880]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 6 := lowSearchA s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 12514849900987264429
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[0,2,3,5,7],[1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,4,8,32,128]
def s2_QM : List Nat := [2,16,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_2 : List (List Nat) := decSt W_tab 315 [0x6760]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 315 [0x48fd1,0x1b4477,0x48d47,0x48fbf,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 5 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 5) (nx := s2_x_3) (decHints s2_P 5 [0x88880]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 11212726789901884315
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,16,128]
def s3_QM : List Nat := [4,32,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_2 : List (List Nat) := decSt W_tab 315 [0x29f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelNA s3_T 2 s3_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := decSt W_tab 315 [0x30c2f,0x1b433c,0x48d47,0x48fbf,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 1) (nx := s3_x_2) (decHints s3_P 1 [0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 5 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 5 [0x88880]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9476562641788044163
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,128]
def s4_QM : List Nat := [4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,1,5,2]]
def s4_d_3 : List (List Nat) := decSt W_tab 315 [0x48d5b,0x48d47,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 3 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 9765923333140350855
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[0]],[0,1,2,7],[3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,4,128]
def s5_QM : List Nat := [8,16,32,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,0,4,6,2,3]]
def s5_d_2 : List (List Nat) := decSt W_tab 315 [0x4af,0x2005]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 315 [0x48fd1,0x3cb,0x48fbf,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 3 [0x81]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 4 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 6 [0x843021]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 795741901218843403
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,2,8]
def s6_QM : List Nat := [4,16,32,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9868381788054980851
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (6148914691236517205,4,[2,1,3]) := mkSliceA (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceDA := [(6148914691236517205,4,[2,1,3]),(14757395258967641292,4,[0,2,3]),(1085102592571150095,5,[0,1,3]),(12297829382473034410,5,[1,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(3,[(1,1,2)]),(3,[]),(3,[(2,0,0)]),(2,[(2,1,0)]),(2,[]),(3,[(2,2,0)]),(2,[(2,2,0)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,1,4,5,6,7,11,15],[2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,16,32,64,128,2048,32768]
def s7_QM : List Nat := [4,8,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 11 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[5,1,8,0,11,12,13,14,15,10,3,16,17,19,20,22],[9,2,18,4,21,6,7]]
def s7_d_4 : List (List Nat) := decSt W_tab 315 [0x2903f84f,0x599ef03,0x2903f851,0x9554f96,0x599f179,0xa3e599e,0x2903f87b,0x954e34a,0x2903fab3,0x28ff6fea,0x953af0b,0x59ce00f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 12 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 315 [0x9552faa,0x9552fac,0xb7bd1f141,0x2903f839,0x955320e,0xb7bd18b26,0x599d3f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 12) (nx := s7_x_4) (decHints s7_P 47 [0xdbb982b64eb3ab297361b33588341183,0x19bb2b01958893b5b20db8803b71188]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 7 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 7) (nx := s7_x_5) (decHints s7_P 22 [0x86b22cb10072216222051e040]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 3399988123389603631
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,2,4,8,32]
def s8_QM : List Nat := [16,64,128]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 4 := lowSearchA s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9910603678816504201
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,8,128]
def s9_QM : List Nat := [2,4,16,32,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,4,1,2]]
def s9_d_3 : List (List Nat) := decSt W_tab 315 [0x13b13f,0x48fbf,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 5 [0x83810]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12460524401540771052
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceDA := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s10_QM : List Nat := [1,2,16,256,512,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_4 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 701164865913031099
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceDA := [(18374966859414961920,6,[0,1,2])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,3,4,5,7,8,11],[2,6,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,8,16,32,128,256,2048]
def s11_QM : List Nat := [4,64,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x3fe0]) s11_cfg (LevelNA_nil s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 7 := lowSearchA s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 12225489209634957737
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[],[1]],[0,3,5,7],[1,2,4,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [1,8,32,128]
def s12_QM : List Nat := [2,4,16,64]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,4,2,7,3]]
def s12_d_2 : List (List Nat) := decSt W_tab 315 [0x162c,0x52b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelNA s12_T 2 s12_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_2 : 2 = s12_d_2.length := by decide +kernel
def s12_d_3 : List (List Nat) := decSt W_tab 315 [0x1b433c,0x162a,0x48d47,0x30c25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 3 [0x80]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 4 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 315 [0x48d45]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 4) (nx := s12_x_3) (decHints s12_P 6 [0x548120]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9847552321945962665
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (3689348814741910323,6,[0,2,3]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceDA := [(71777214294589695,5,[0,1,2]),(1085102592571150095,5,[0,1,3]),(3689348814741910323,6,[0,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(0,[(2,0,0)]),(2,[(1,1,2),(2,0,0)]),(1,[]),(2,[(1,1,2),(2,3,0)]),(1,[(2,2,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,1,0),(2,2,0)]),(2,[(1,0,1)]),(2,[]),(2,[(1,0,2)]),(2,[(1,1,2)]),(2,[(2,1,0)]),(2,[(2,2,0)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[0,3,5,7,11,15],[1,2,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,8,32,128,2048,32768]
def s13_QM : List Nat := [2,4,16,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 19 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,4,10,14,16,2,17,18,20,7,8,19,21,22,15,6],[13,3,5,23,24,25,9,11,26,28,32,33,38,39,42,43],[44,1,12,27,29,30,31,34,35,36,37,40,41]]
def s13_d_4 : List (List Nat) := decSt W_tab 315 [0x292b55c3,0x292b55c5,0x953b181,0x3c2f8c3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 4 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := decSt W_tab 315 [0x3277f31344,0x1055d7eb3e6,0xb8e7450e3,0xb7bd18b3c,0x1dd29116ae,0x39586bc39f,0x39586a427d,0xb7bd18c1c,0xb7bd18b62,0x3277e3ef4c,0xb7bd18bba,0x3277e26e69,0x1057d2d7c8b,0x3277e26e29,0x2903f83b,0x3277e26ec1,0x953af0b,0xb90513e24,0x47197b6c43,0xb79f7a788,0x6e447c4a9,0xb90513e26,0x47197b6c45,0x953b0ea,0x599d667,0x3bff191]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 49 [0x9fb1a91b188149599899990953900800,0x199b9b027b55bb3b18829290953900ba,0xaa59017919]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 26 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := decSt W_tab 315 [0xb8e7450e1,0x39586bc39d,0x3277e3ef4a,0x2903f839,0xb7bd18b22,0x9552f96,0x953ae74,0x599d3f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := levelStepA_fast (nl := 26) (nx := s13_x_5) (decHints s13_P 137 [0x8369db006985918980904b898987b11,0x141a114344109ba0db10a08b692beb10,0x10d1238fa00448eb1e4008da00044ca0,0x40d530d292284a22a22c95bb292220d0,0x666d919665e17a56a2922323b1a293e2,0x772b5a30777fb79775e08a19662b4a31,0x8a79]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 8 = s13_d_6.length := by decide +kernel
def s13_d_7 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := levelStepA_fast (nl := 8) (nx := s13_x_6) (decHints s13_P 19 [0xa0d9133888fb13e3090db133]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 8 := lowSearchA s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 12240126131765619165
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (3689348814741910323,5,[2,3,0]) := mkSliceA (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (1085102592571150095,5,[1,0,3]) := mkSliceA (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s14_B s12_B s12_L (by decide +kernel)
def s14_Z : List SliceDA := [(3689348814741910323,5,[2,3,0]),(1085102592571150095,5,[1,0,3]),(18374966859414961920,5,[0,1,2])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0)]),(1,[(2,1,0)]),(0,[]),(2,[(2,0,0)]),(1,[]),(2,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[0,2,3,4,6,7,8,11,13,15],[1,5,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,4,8,16,64,128,256,2048,8192,32768]
def s14_QM : List Nat := [2,32,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 6 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,4,5,0,1,3,6,7]]
def s14_d_5 : List (List Nat) := decSt W_tab 315 [0xb7bd18b22,0x9552f96]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 6 [0x583883]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 2 = s14_d_5.length := by decide +kernel
def s14_d_6 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := levelStepA_fast (nl := 2) (nx := s14_x_5) (decHints s14_P 19 [0x281100861112e0281100]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 7 := lowSearchA s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 9477688558875018119
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s15_B s9_B s9_L (by decide +kernel)
def s15_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(71777214294589695,5,[0,1,2]),(14757395258967641292,5,[0,2,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(1,[]),(0,[(2,0,0)]),(2,[(2,0,0)]),(1,[(2,0,0)]),(2,[]),(0,[(2,2,0)]),(1,[(2,2,0)]),(2,[(2,1,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,2,7,8,9,15],[3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,4,128,256,512,32768]
def s15_QM : List Nat := [8,16,32,64,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,2,0,3,4,10,7,8,9,1,5,11,12,13,14,15]]
def s15_d_4 : List (List Nat) := decSt W_tab 315 [0x953b0ea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := decSt W_tab 315 [0xb7bd18b2d,0xb8e7450e1,0xb7bd18b22,0x9552f96,0xb7bd18b23,0x953ae74]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 23 [0x609508688613540348881282]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 6 = s15_d_5.length := by decide +kernel
def s15_d_6 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := levelStepA_fast (nl := 6) (nx := s15_x_5) (decHints s15_P 21 [0x1186b008ab2112e021185000]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 7 := lowSearchA s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 10015876926448569087
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceDA := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,1,2,3,4,5,6,7,9,11,15],[8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,32768]
def s16_QM : List Nat := [256,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 0 31 11 5 32 1162219258676257 36028797018963967 s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_4 : List (List Nat) := decSt W_tab 315 [0x9552f94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 5 := lowSearchA s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 9847672495130932725
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,1,5),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SlicePropA s17_R s17_T (3689292520605548544,6,[0,2,3]) := mkSliceA (w := 16) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SlicePropA s17_R s17_T (57421771435671756,5,[0,2,4]) := mkSliceA (w := 2) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SlicePropA s17_R s17_T (14355442858917939,5,[2,0,4]) := mkSliceA (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SlicePropA s17_R s17_T (1080880403494997760,5,[1,0,4]) := mkSliceA (w := 8) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SlicePropA s17_R s17_T (4222189076152335,5,[1,4,0]) := mkSliceA (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SlicePropA s17_R s17_T (18374966859414961920,7,[1,0,2,4]) := mkSliceA (w := 8) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SlicePropA s17_R s17_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SlicePropA s17_R s17_T (1085086035472220160,5,[0,1,3]) := mkSliceA (w := 16) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SlicePropA s17_R s17_T (14699973487531969536,5,[0,2,4]) := mkSliceA (w := 10) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SlicePropA s17_R s17_T (12297829382473034410,5,[1,2,4,3]) := mkSliceA (w := 1) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SlicePropA s17_R s17_T (3689348814741910323,7,[2,0,3,4]) := mkSliceA (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SlicePropA s17_R s17_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SlicePropA s17_R s17_T (71777214294589695,7,[0,2,1,4]) := mkSliceA (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SlicePropA s17_R s17_T (1085102592571150095,7,[1,4,0,3]) := mkSliceA (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SlicePropA s17_R s17_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SlicePropA s17_R s17_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SlicePropA s17_R s17_T (3674993371882992384,4,[2,0,4]) := mkSliceA (w := 8) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceDA := [(12249977906276641280,4,[1,2,4]),(3689292520605548544,6,[0,2,3]),(57421771435671756,5,[0,2,4]),(14355442858917939,5,[2,0,4]),(1080880403494997760,5,[1,0,4]),(4222189076152335,5,[1,4,0]),(18374966859414961920,7,[1,0,2,4]),(3472328296227680304,4,[0,3,4]),(1085086035472220160,5,[0,1,3]),(14699973487531969536,5,[0,2,4]),(12297829382473034410,5,[1,2,4,3]),(3689348814741910323,7,[2,0,3,4]),(18446462603027742720,8,[0,1,2,3]),(71777214294589695,7,[0,2,1,4]),(1085102592571150095,7,[1,4,0,3]),(71776119077928960,5,[0,1,2]),(17361641481138401520,5,[0,1,3,4]),(3674993371882992384,4,[2,0,4])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,0)]),(2,[]),(3,[(2,1,0)]),(1,[(0,0,2),(1,3,1)]),(1,[(2,2,0)]),(3,[(2,0,0)]),(4,[]),(5,[(0,0,1)]),(6,[(1,2,3),(2,1,0)]),(1,[]),(1,[(2,0,0),(2,2,0)]),(3,[]),(1,[(2,1,0),(2,2,0)]),(7,[]),(8,[(2,0,0)]),(6,[(0,0,3),(2,1,0)]),(5,[(0,0,1),(2,2,0)]),(9,[]),(2,[(2,0,0)]),(4,[(2,1,0)]),(10,[]),(11,[(2,1,0),(2,0,0)]),(1,[(2,0,0),(2,1,0)]),(11,[]),(5,[]),(2,[(2,1,0)]),(4,[(0,1,0)]),(5,[(2,2,0)]),(2,[(0,0,1)]),(12,[]),(12,[(2,0,0)]),(8,[]),(2,[(2,2,0)]),(12,[(2,0,0),(2,2,0)]),(13,[]),(14,[(2,2,0)]),(15,[]),(9,[(2,2,0)]),(4,[(2,2,0)]),(14,[]),(1,[(0,0,1)]),(5,[(2,1,0)]),(1,[(1,1,2)]),(5,[(0,0,1),(2,3,0)]),(6,[]),(1,[(1,0,1)]),(1,[(2,1,0)]),(4,[(2,0,0)]),(12,[(2,2,0),(0,4,0),(1,5,3)]),(6,[(2,1,0)]),(14,[(0,0,1),(2,2,0)]),(14,[(2,2,0),(2,1,0)]),(9,[(2,0,0)]),(6,[(2,1,0),(2,3,0)]),(13,[(2,0,0),(2,3,0)]),(16,[]),(15,[(1,1,2)]),(17,[]),(3,[(2,2,0)]),(12,[(1,1,3),(1,2,3),(2,0,0)]),(12,[(1,1,3),(1,2,3),(2,5,0)]),(6,[(1,2,3),(0,1,4)]),(2,[(1,1,2)]),(12,[(1,1,3),(1,2,4),(2,0,0)]),(12,[(1,1,3),(1,2,4),(2,5,0)]),(3,[(0,0,2)]),(4,[(0,0,2)]),(1,[(1,0,2)]),(6,[(1,2,3)]),(8,[(1,1,2)]),(9,[(2,1,0)]),(12,[(1,2,3),(2,0,0)]),(12,[(2,0,0),(1,4,2)]),(12,[(2,0,0),(1,4,2),(0,5,3)]),(12,[(2,0,0),(0,4,3),(1,5,1)]),(12,[(2,0,0),(0,4,3),(1,5,2)]),(12,[(2,0,0),(1,4,3)]),(12,[(2,0,0),(2,2,0),(2,3,0)]),(12,[(2,2,0),(2,3,0)]),(6,[(1,2,3),(2,0,0)]),(6,[(1,2,3),(2,4,0)]),(12,[(1,2,3),(2,0,0),(1,5,3)]),(13,[(2,0,0)]),(12,[(1,2,3),(2,0,0),(2,1,0)]),(12,[(1,2,3),(2,0,0),(2,4,0)]),(12,[(1,2,3),(2,1,0),(2,4,0)]),(14,[(2,2,0),(2,0,0)]),(12,[(1,0,3),(2,2,0),(1,5,3)]),(5,[(2,0,0)]),(8,[(2,1,0)]),(12,[(2,0,0),(2,3,0)]),(14,[(2,0,0)]),(11,[(0,1,0)]),(14,[(0,2,0)]),(6,[(0,1,0)]),(14,[(1,2,0)]),(9,[(0,0,1)]),(6,[(0,1,3),(1,4,2)]),(12,[(0,0,2),(2,0,0)]),(14,[(0,0,1),(2,4,0)]),(12,[(0,0,2),(2,3,0)]),(14,[(2,0,0),(0,4,1)]),(14,[(2,0,0),(2,1,0)]),(6,[(0,0,3)]),(6,[(2,3,0)]),(12,[(2,0,0),(0,4,2)]),(12,[(1,0,2),(2,0,0)]),(12,[(1,0,2),(2,4,0)]),(12,[(1,0,2),(2,3,0)]),(12,[(1,0,2),(1,2,3)]),(12,[(1,0,2),(1,4,3)]),(1,[(0,0,2)]),(12,[(0,0,3),(1,4,2),(2,0,0)]),(12,[(0,0,3),(2,0,0)]),(12,[(0,0,3),(2,2,0)]),(12,[(0,0,3),(1,2,3),(2,0,0)]),(12,[(0,0,3),(1,2,3),(2,1,0)]),(12,[(0,0,3),(2,1,0)]),(12,[(1,0,3),(2,0,0)]),(12,[(1,0,3),(2,2,0)]),(12,[(1,0,3),(2,4,0)]),(12,[(2,0,0),(0,4,3)]),(6,[(0,1,3)]),(1,[(0,1,2)]),(12,[(1,1,3),(0,2,4)]),(12,[(1,2,3)]),(12,[(0,2,3),(2,0,0)]),(12,[(1,2,3),(0,0,4)]),(12,[(0,2,3),(2,1,0)]),(12,[(1,2,3),(1,0,4)]),(12,[(1,2,3),(2,4,0)]),(8,[(2,2,0)]),(12,[(0,0,1),(1,0,3)]),(12,[(1,0,2)]),(12,[(1,0,3)]),(12,[(2,2,0)]),(12,[(2,3,0)])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[0,2,4,5,6,7,8,10,12,13,14,15,16,19,21,23,27,31],[1,3,9,11,17,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1,4,16,32,64,128,256,1024,4096,8192,16384,32768,65536,524288,2097152,8388608,134217728,2147483648]
def s17_QM : List Nat := [2,8,512,2048,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 138 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[12,1,10,25,0,14,2,24,32,3,21,47,35,7,40,45],[37,31,36,30,19,56,28,18,6,5,83,46,20,26,41,50],[93,34,33,22,73,92,53,67,43,91,134,23,42,89,16,39],[38,11,105,71,79,8,104,13,54,123,48,87,51,52,72,135],[29,68,55,107,126,108,96,109,77,94,27,137,15,136,58,119],[49,120,99,142,157,162,164,140,153,160,112,152,154,155,159,161],[163,197,103,106,141,147,149,156,165,166,167,173,180,196,198,203],[218,329,78,95,139,143,17,158,168,170,171,182,188,220,223,224],[225,269,271,275,278,286,287,317,324,344,358,387,391,402,138,144],[146,150,151,169,174,176,178,179,184,187,189,191,59,202,208,214],[228,239,259,262,265,270,274,276,290,291,292,301,320,323,325,334],[336,337,343,356,357,364,365,368,386,400,406,424,493,494,111,145],[148,172,175,177,181,185,190,204,66,210,213,215,222,233,240,241],[248,255,256,257,258,260,261,264,272,273,279,289,300,304,318,319],[321,326,328,330,335,341,345,346,348,350,359,366,367,376,377,382],[385,388,390,392,393,82,396,397,398,399,401,403,405,407,408,410],[411,417,429,461,462,472,474,491,495,97,110,121,131,186,194,199],[201,205,207,211,216,221,226,229,230,235,246,249,250,251,253,263],[266,268,283,285,288,293,298,302,303,307,309,310,313,314,315,316],[322,331,332,333,338,339,342,347,349,352,353,354,360,361,362,363],[369,380,381,383,384,389,395,404,409,412,413,414,415,416,420,421],[423,432,436,445,447,449,451,456,467,473,476,477,478,479,487,497],[100,114,183,192,193,200,209,219,227,231,232,234,236,238,242,243],[247,254,277,280,281,282,284,294,295,297,308,311,312,351,355,371],[372,373,375,74,378,419,425,426,427,431,437,441,442,443,444,448],[450,455,464,465,471,480,481,489,492,496,500,101,102,122,195,206],[212,217,237,252,296,299,306,327,340,370,374,379,75,76,418,422],[428,430,433,435,438,440,452,453,454,457,463,466,469,470,475,483],[484,485,488,490,498,519,520,521,526,527,528,529,534,535,536,537],[555,561,613,633,650,807,841,864,874,887,888,1008,1091,127,1262,1280],[1503,1505,9,69,245,267,305,394,439,446,459,460,468,482,486,499],[508,509,510,512,513,517,522,523,524,530,115,531,532,533,118,546],[547,548,549,550,551,552,556,560]]
def s17_d_4 : List (List Nat) := decSt W_tab 315 [0xb13d290a,0x27bb6bf2,0x17c2cdfd5,0x53f5b67c,0x53f5b67e,0x276219be,0x5d96b49,0x27621c34,0x5d96dbf,0x27245b23,0x17e06c57e,0x20eeb84,0xb2f5c894,0x17e06ce1b,0x24cff05,0xb2ee3695,0x71a9b3bc,0x71f4d2bb,0x1283c5ec9,0xb2ee3697,0xb2dd8b80,0x71a9b3be,0x71f4d2bd,0x1de46065,0x1de46067,0x1debf264,0x1283c4141,0x1dd3672b,0x54c6b0d0,0x5e58b40,0x71a9d8a8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 31 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := decSt W_tab 315 [0x2542fa0e0,0x25f7472af,0x27b5128a0,0x2543e0634,0x2be6e9c99,0xb7c342633,0xb7c1122b9,0x3ce5d4526,0x3ce5bc406,0x3064ee4a9d,0x25436399d,0x268a9d24f,0x2542f535c,0x24e988c8d,0xb79f8515b,0x24fd9e0d74,0x24b13f154d,0x674f49e7c1,0x3064efcbb5,0x3064ee4a93,0x302950a295,0x50411fd6a2,0x26e5164ce,0x26e519741,0x281fcfc77,0x2fbe7ae8d,0x251f6df7f,0x2542ba0e2,0x26c944318,0x193d20caeb,0x193d20cafa,0x193d20d86b,0x2543e0629,0x2be6e9c8e,0x2543dd172,0xc4c7ae232,0x24fdb02629,0x24fdb0262b,0x24fd9dffec,0x24b318edd5,0x24fd9dfd87,0xbc658526b,0xbc668c665,0x29af87f1e,0x250a0b547,0x3d03a3269,0x268bbfab6,0x3d03a326b,0x2fbef408a,0x26c75fb24,0x2542beb05,0x2652c84ec,0x2543e1621,0xb90500818,0x26c75da16,0x26c75fb26,0xc4c795ae9,0xb7bd18e97,0x26c65bea0,0x2948f7bfe2,0x25f593232,0x29eb550d7,0x2542ba2b6,0x302d0c3189,0x25fba182d,0x193d421c84,0x25f59326a,0x199a078d5a,0x2542ba326,0xc845d28c8,0x25f913494,0x250a9caa3,0x25f91370a,0x250a9cd19,0x25f5b257e,0x1994724cd5,0x25ba5672d,0x674fb0dc65,0xec227bf8a6,0x3068a82580,0x674f4ceef5,0x3068a82574,0x302985b3cb,0x303e03cf86,0x302985b3cd,0x303e03cf88,0x725792dde,0x193d1662e9,0x193d1662eb,0x29ebe666d,0x25f593248,0x195e6b974f,0x323fc6bde,0xf3248c7bd5,0x1d3f809e8da,0x67ed8f7ca4,0x674f17f438,0xf3248c7bc9,0x29ecd8a65,0x29f5ecd9f,0x674f17f395,0x29ecd8a67,0x29f5ecda1,0x674f17f60b,0x271fa76e6,0x29ece756a,0x27336e459,0x390e12ebe,0x302990394c,0x27243772,0x27215b4d7,0x2508d0662,0x3080e1b2a0,0x302776d86f,0x6e447debe,0x30296c142c,0x27243774,0x27215b74d,0x2508d08d8,0x271fc32bd,0x432f7514a,0x303dd0554b,0x3080e1b2a2,0x10c5bd55c80,0x302779dfa1,0x6e44ae5f0,0x390fdf047,0x24e9aea72,0x3d5d0fa32,0x3d5cf7912,0x342a3d8ab,0x25f98c691,0x195c900024,0x25f5f87af,0x342a3d8ad,0x25f74fc7f,0x193cfd00d6,0x25f98c907,0x250b15f16,0x27023990e,0x195c930756,0x705d3abcb,0x25f5b07f6,0x193d2cea26,0x342a243db,0x130e7ca461e,0x25f5932b8,0x1a456cd16e,0x260210cd1,0x25611a696,0x26098a908,0x4a0e84449,0x25445981d,0x2be762e82,0xb99e9098c,0x26e4240d6,0x250a0b505,0xf306bda76f,0x26e6f8947,0x2da683b92,0xf306d761f0,0xb99a0600a,0x25446e0c6,0x26e6f8915,0x254469bbe,0x25446e33c,0x26e5bdcca,0x3d9a30e4a,0x25505a3e7,0xc4c931325,0x8bdee1f113,0x25549ca6f,0x24e9b1059,0x1f9da3f,0x26e6f8935,0x3aeb3339e,0x20ee90e,0x2a63faaa1,0xdc16946474,0x288602ede,0xa2cb423e2b,0xa2cb51681a,0x25445cf7c,0x2be76371f,0x2543dd1a0,0xb99e91229,0x26e427349,0x250dec886,0xf306c8409e,0x254458850,0x26ead9cc8,0x2da686e05,0xf306d76a8d,0xb99aaf939,0x25463a521,0x26e789eaf,0x26ead9c96,0x254458887,0x25463a797,0x26e78a125,0x3d9a316e7,0x25505ac84,0xc4c931bc2,0x8bdee1f9b0,0x254dfce99,0x25ba58d2e,0x1fa0cb2,0x26ead9cb6,0x32c4a534c,0x24cfc8f,0x2a65c6c86,0x250a9caef,0x2a65c6efc,0x250a9cd65,0x2a6265d70,0x70b080239b,0x25ba56779,0xcbe1f6b27,0xcbe1f6b29,0xa2cb49d61d,0xa2cb392b06,0x2542e6369,0x2543e3d7d,0x2be6ea520,0xdc169ef77c,0x73b00dfb6d,0x72a3d19532,0x2849dd753,0x284e8f652,0x8bdb18f539,0x2c9949f07,0x2543e3d7f,0x4388e8df8,0x2542d26f7,0x251019d9f,0x2be6ea522,0xb2dd8f04,0x2be5dfa0b,0x72ec70aaf4,0x299248639]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelNA s17_T 5 s17_d_5_0 := levelStepA_fast (nl := 31) (nx := s17_x_4) (decHints s17_P 90 [0xdf2d80ac4d400c8400c866d1966d8844,0x1c3dd0dabfabfb2d592b19c3d59859f2,0x80b0bd4d48879d879d16b2d8d4d8d4d2,0x890d8896d4f0d5e3d00b90de3d1890d8,0x3d843d42d03d03df0d533d00b90d33d1,0xf4d0b42df4d8860d96dc2d8884]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := decSt W_tab 315 [0x73b00dfb6f,0xbd362a0ab,0xbd36bb615,0xb7bdc2798,0x72a3d197a8,0x2849dd755,0x254ed6edb,0x284e8f654,0x254363c07,0x8bdb18f7af,0x8bdec9bc9c,0x8bded2d206,0xb7bdc2799,0x25652c125,0x32c51bde9,0x2d4c22e99,0x2542e671a,0xb7d17131d,0x2810dc8f9,0x2849bbb6e,0x25431b37a,0x2b787b60e,0x2b787b886,0x312322900,0x28dec5dbd,0x28e8b524c,0x28e079e3a,0x24e9aeaa5,0x281321cdb,0x2b151f740,0x281321f51,0x2b151f9b6,0x268afe55b,0x268bc37ff,0x24b3846a6c,0x376de5d6c,0x25071c618,0x2fbd88a95,0x2fbd70be9,0x24ff7aed2f,0x268bc3801,0x1dd3b8d4,0x376de5d6e,0x376cdbac9,0x25071c88e,0x312475d6c,0x25611a6b6,0x2fbd88d0d,0x2fbda1591,0x2ef5958ba,0x24e97e3b8,0x25446e127,0x2543e1ff5,0x2652cc235,0x2543dcbac,0xb909b70eb,0x26636fddf,0x2fdc61f69,0x2be6e9efd,0x8e3a647f32,0x2bcccbb8f,0x284e8f02f,0x4772e667b8,0x2c99016b2,0x37a8611b5,0x9be51f1ac9,0x25446e39d,0x24e9b87b4,0x348544c66,0x394b64c21,0x2543e1ff7,0x2652cc237,0x2543dce22,0xb909b7361,0x3b26bb598,0x3731418db,0x1283c276a,0x1ba72b2907c,0x25445b1f4,0x43e253839,0x2542d26bb,0x250dd4747,0xb7bd85bf6,0x7417127df,0x26636fde1,0x2fdc61f6b,0x2be6ea173,0x8e3a6481a8,0x2fdb57cc6,0x8e25ec60a1,0x252060869,0xc4c7bb225,0x37c62fef8,0x177f7f082cd,0x2991ffde4,0x604d0d83cd,0x604b30954f,0x250730cac,0x2849dfc3f,0x2bc81566f,0x284fca169,0x471620f958,0x2551adac9,0x25432859e,0xb7bd870e1,0xbf13600ba,0x2bcccbb91,0x284e8f2a5,0x2849bbba6,0x4772e66a2e,0x25431b3b2,0xbd8fdf58e,0xb79fb49c9,0x2885ba689,0x2564cb2f6,0x2565edded,0x25611a6bd,0xdd001b847,0x32a6a3774,0x4ba9991856,0x35e942ac8,0x37a891b5d,0x9be8dbfc81,0x24e97e407]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelNA s17_T 5 s17_d_5_1 := levelStepA_fast (nl := 31) (nx := s17_x_4) (decHints s17_P 38 [0x4d6c988d2dd2d42d73d73dc9863d863d,0x8fb60be2d44e2d0b5b0b03d73d2b42d0,0x13d05d9bc2d8883d24d]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5 : List (List Nat) := (s17_d_5_0 ++ s17_d_5_1)
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := (LevelNA_append s17_l_5_0 s17_l_5_1)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 364 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := decSt W_tab 315 [0x2de2a6ec35f,0x2dd91adcbc9,0x392aa514cfe,0x2dd9387a183,0x2dd9387ceb4,0x2de2a80dc16,0x2de2a6eb5d7,0x2dd9387a451,0x392ac2b2586,0x392aa5140b0,0x2d8fbfeb0ce,0x3ee5c0ef91a,0x3ee72688fb8,0x331ddec80,0x2ddb8ee8338,0x2542d2446,0x2dd95894112,0x306d8b7e26f,0x2dd9413073b,0x2ddaf905923,0x2dd957b5fb2,0x2fb6272a23a,0x2eb54ae1adc,0x2ddaf8bce58,0x2ddaf9de0e9,0x2dd93abfa34,0x2fb60a33cbc,0x2fb62802b3a,0x2eb58757d28,0x2eb56988fe5,0x25f5ac6bf,0x2eb69171a5f,0x2eb54bba2a2,0x25f7d8845,0x250961e54,0x252730cd2,0x2ddb3336517,0x2dd95206a15,0x2dd93d37021,0x3603d9c7e68,0x2dda805ee42,0x2d6dddf2ff8,0x2de0e8765ad,0x2dea386f16e,0xeb8a6827f8d,0x2de76d0b326,0x2eb79d9d586,0x2de0e7e5633,0x2dd93a797c9,0x2dd93a797cb,0x2ddb8d4c60f,0x2d92324e330,0x2dd9eb8943b,0x306e1e73598,0x2de779d1652,0x2dea3887286,0x2dea386f164,0x2dd9387a238,0x2de0e7cceea,0xeb8a85c5815,0xeb8a682733f,0x2de78193d54,0x2de76d2343e,0x3f0a8c0ce29,0x2dd93ea1eb6,0x2de0ac2f464,0x2d975131185,0x2dd947e6c15,0x2dd91ae5762,0x2d8fbfe7483,0x36bb1fa382f,0x2df8c684c3b,0x2dec367ae49,0x2f6f0118cbb,0x2f6cacf0165,0x2f6c8f51f05,0x2dd93a79df2,0x2ddb8e56da2,0xe21820de2f1,0x2dd9524f4e0,0x2ddb8d03dba,0x2dec33433f9,0x2dd91b11e98,0x2dd9387a400,0x2dd91b0c65c,0x306d4dfbff5,0xe4f33b81823,0x8ab044befbe,0x2df902226c1,0xf97042ed170,0xe1f1429ab05,0x2d8fbfe4d23,0xe215ad6a551,0x2d6b4e4c103,0xe1f13bd1931,0x40e4be8a3874,0x2ddcdd3a4ce,0x2dd9412f250,0x2dd94d1af01,0x2dd9387a23c,0xe2206386fc4,0x2eb674327ab,0x2eb9034f23e,0x30253a7fce6,0x2eb673ba5a4,0x1f24d58a3317,0x2dda6d0f2aa,0x2dda6d0fb47,0x2de1d6ecfc5,0x3428350fe71,0x2dda6338ef9,0x2dda62bfd29,0x2dd9eb8480a,0x2eff577d37c,0x2ddcf25598c,0x2ddcf2860c0,0x2dd91adcb7e,0x32256fc165d,0x324b64f2285,0x2f6dd7055a5,0x2f6dd735cd9,0x2f6c8f52b10,0x2dda63f9e3a,0xe3847595011,0x2efec3ad504,0x2dda62bfd31,0x2dd957b496d,0x2efec3ad4df,0xe384b132d0d,0x2542ba06e,0xe1f13cbeaba,0x24afd17c8000,0x2eb8e5804fb,0x2ddcd486c49,0x2ddcd4b737d,0x2dd91adcbab,0x3200c2424ec,0x2eb708940bf,0x2ddaf843148,0x2dd9eb84829,0x2fb6baf8ab1,0x24fd9dfd80,0x2ddde0cc3a4,0x2dd91adcb7d,0x334adbba1e5,0x2f6e6c0f7f4,0x2ddaf8bb0d0,0x2ddaf94d8db,0x2ddaf904089,0x2dd91c16c90,0x2fb5eb8af18,0xe43bd910746,0xe1f13cc10df,0x32ca480aee37,0x2eb54a1f301,0x54f855a4a85,0x33966ce0996,0x3024106c83c,0x2d8fbfde87b,0x2eb54b28aa0,0x2eb6916fcd7,0x2eb54b29a94,0x2eb54ae0242,0x1f0de92e65e9,0x2eb549a613e,0x30490409113,0x2dd942fae0e,0x2dd9387a204,0x2d9cac5b119,0x2ddb156855c,0x2dd91adcb3b,0x2fda97cff4d,0x304904099b0,0x2dd942fb6ab,0x2dd93923b33,0x2d9cad04a48,0x2ddb1611e8b,0x2dd9eb84810,0x2fdb6877c22,0x34270afc9c7,0x3048fa32d62,0x3048f9b9b92,0x2dd939e59c7,0x2d9091c064e,0x2d8ffcb9b5e,0x3048faf3ca3,0x3e1983b13b44,0x3e19876b1840,0x324a3adeddb,0x2d8fbfde8ae,0x2f6cae5b977,0x2f2351f1e2a,0x2f27dc8c47e,0x2dda807591f,0x2f2351f20a0,0x2de33bf65ae,0x2d917f2cb6e,0x2dd939e59cf,0x2d917f2cb49,0xe2176cb2377,0x87afc870866,0x2dea740cbf4,0x2dea743e31c,0x2d8ffcba536,0x87f9239f27a,0x2dda63b0e8a,0x2dda628f366,0x2dda6e4a17a,0x2dda62a674c,0x2eb673a0fac,0x2eb67389bfb,0x2eb54975776,0x2efea473a66,0xe38491fa4f4,0x2dda62a8964,0x2dda62905ca,0x2dd9387c145,0x2efea474cb7,0x2dda63c997d,0x2dd939b54f8,0x2efea5ae06a,0x2dd91be667a,0x2efe87df1ec,0x2dda805e0b1,0x2d8fc0ea245,0x2efea7619cf,0x2f6dd71c6ec,0x2dda62a6744,0x2efea475a40,0xe38491fb26e,0x2d8425e38857,0x2e77234d8121,0x3b47a960838a,0x2eb673a1831,0x2efea51c60c,0x3b5a00200f12,0x1f3769c2be2c,0x3064efcbb3,0x2eb90367356,0x2eb9034f234]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelNA s17_T 6 s17_d_6_0 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 218 [0x366d1666d297811b4adb5b480bfb1929,0x548ba5ac4d1b484c4d18184483c92929,0x22d0aeb90df2d190486441b430df2d6b,0xc3d44b2d44c3d4429c4df0df2d0a050a,0x76d199ad4d990995b5abbc999888e948,0x90b4954a4192999fbc9d4d99879d490a,0x969889d488889d81dd3dd3d199cb31b4,0x9596a7b09ab81d22095b333d33d496d2,0x5b0e2903d11ad0d803d181d43d6a03d0,0x5b1993b1970d1a4a15900d25902cbe9,0xb184197912b1c20c7bd0d05b1d0dd0d0,0xf3d7953d23a63a59d3d8793a01793a22,0xc2d5f3d188c2d3a]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := decSt W_tab 315 [0x2eb54974a36,0x32258d5ec93,0x33966deaea6,0x4cf261d79cd,0x30253a97dfe,0x30253a7fcdc,0x3024106b857,0x2efea472cf7,0x2eb673a1482,0x2eb673890e8,0x1f24d7640b9f,0x2eb673a1244,0x2efea4a38fb,0x1f24d58a26c9,0x1f0de91ad722,0x24b218871472,0x2dda628e5fd,0x2ddb1671a7a,0x2fdbdf819fd,0x2efea762261,0x2dda6337f2c,0x2ddb1672317,0x2fdbe02b32c,0x2de1d65c04b,0x382a04e2228,0x3428347eef7,0x2efea51c658,0x2dda63b171e,0x2dda62a6c07,0x2dda6338171,0x2dd93923cec,0x2efea51c85e,0x2efea4a6dc0,0x2eff577c72e,0x2d909087787,0x2efeab435e2,0x4d227883ee4,0x1429f5f10e060,0x2ddcf25499f,0x2ddcf377241,0x2ddcfe10531,0x4d780d57241,0x2ddcf377243,0x2ddcf26cf9e,0x2ddcf254c04,0x2dd9387a406,0x32258d5eee5,0x2ddcf2855ac,0x2dd938aadae,0x32258d8f88d,0x2dd91adbf30,0x32256fc0a0f,0xe215ad6ad69,0x2d8fbfe5485,0x3225904d97a,0x3149b90c368,0x4836278860c,0x314d5517e83,0x39c1506ff94,0x324b650a39d,0x324b64f227b,0x324a3adddf6,0x2efea472d2a,0x314b00ef549,0x314b00ef7c1,0x314affe5046,0x39befc4765a,0x39befc478d2,0x2f6cacf01e4,0x2f6dd826e5a,0x2f6dd826e5c,0x2f6dd71cbb7,0x2f6dd70481d,0x2f6cacf0398,0x2efea472f73,0x2f6dd7351c5,0x2f6cad20d40,0x2efea4a391b,0x2f6dd7045b8,0x2f6c8f51ec2,0x2f6df4d3303,0x48376f6b7ed,0x2d8fbfdfaf6,0xe385d9db6c8,0x2dda628e853,0x2f032f0d30d,0x2efff01ec08,0x2dda63b136f,0xe385d9db93e,0x2dda62a85b3,0x2dda6290219,0x2efea472f54,0x2efea4d402e,0x2dda62a6c0f,0x2dda62ef91c,0x2dd938db497,0x2efea4d4009,0xe3849259837,0x2efe870518b,0xe384748a9b9,0xe215ad95a12,0x2efea7619c6,0x24b21889ef58,0x2efea761c3e,0x2dda62b00bf,0x2efeb04737f,0x2dda62c30ab,0x2dd938aec26,0x2efea4a7798,0x2efec2d3343,0xe384b058b71,0x2d8ffbde39c,0xe215e963bca,0x2efea4a3922,0x24b21c46d110,0x2efe86d5f44,0xe384745b772,0x2d6b4e46e92,0xe1f13bcc6c0,0x24afd16d5c06,0xe3a921db2bb,0x2d935bb8c3f,0x87ae4765989,0x2efeaf9d2c3,0x24b2524494af,0x2efeb24377f,0x2de7c677d5b,0xe22458ff2aa,0xf3fe647184a,0x1fee919f0801,0x2de4a1bfe93,0x2de4a1bfae4,0xf02035a8635,0xf02035d8fdd,0x30b6c7134b8,0x30b7797324e,0x47107fd9ef3,0x37e0a93c39b,0x37e0a96cacf,0x37e08b9dd8b,0x2d8fbfdf646,0x30b6c8dde03,0x30b6ab0f0bf,0x468b35344216,0x30b6e6acdbb,0x468b38ee1f12,0x4688ee162c66,0x304c59f64e1,0x2eb52e1bc91,0x1f0de93f0d7c,0x1f0ba220f7cc,0x3048be96065,0x2dd9edc90c0,0x3048c0609b0,0x3e14ee11fff5,0x3e14f1cbdcf1,0x2ddc220e009,0xe218b495558,0xe1f407162ac,0xe23d6244cc0,0x2dee1030827,0x2ddb266fa79,0x30b703a133a,0x30b702058a7,0x2dee10310c4,0x2ddb2670316,0x30b703a1bd7,0x30b702af1d6,0x30b6cac29a6,0x30b7021dec3,0x30b702af42d,0x30b7023998f,0x37e0ad9491b,0x37e0ad94b93,0x2d951ad7396,0x30c0708ebdb,0x30c0708ebdd,0x30b6cac25f7,0x468b8abf8696,0x468b8ac2903e,0x30bcd4830be,0x30bcd4830c0,0x30b84a01079,0x30b849e8cdf,0x30b84a19687,0x4710bb8fa86,0x37e0e4f06aa,0x37e0e4d8310,0x2dd9387a427,0x37e0e508cb8,0x2dd938aadcf,0x2dd91adbf51,0x30b70266bd8,0x468fcc9fc58b,0x468fcac2d70d,0x468fce7fb8c5,0x2de24d7ee0e,0x2ddce9d034b,0x2eb8e580544,0x2ddcd48c61c,0x2ddcd4bcd50,0x2dd91ae257e,0x3200c247ebf,0x304c59f6517,0x2ddcd485ca8,0x2ddcd485d28,0x2ddcd5a8509,0x2ddcd4869e5,0x2ddcd485c6d,0x2ddafa9f8c4,0x2fb9a3f9f0b,0x2eb8e598613,0x3200dfdfb22,0x2ddcd485c8a,0x3048fc8f4de,0x2ddcd5a8500,0x2ddcd49e25b,0x2ddcd485ec1,0x2dd9387a433,0x3200dfdfd74,0x3200e01071c,0x3200c24189e,0x2d8fbfe8be4,0x3200e2ce809,0x2ec39bd490d,0x2de78ada076,0x2de78adade7,0x2de78b0b51b,0x2dd91adc9b6,0x3a2b8131d1d,0x3a2b8162451,0x3a2b639370d,0x2dd9387a23f,0x2dd9388174d,0x2dd91ae313d,0x2d8fbfe4e5e,0x2dd9387a240,0x2ddaf8bb0d9,0x2ddaf7995b5,0x2dd9388f73d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelNA s17_T 6 s17_d_6_1 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 108 [0xbc963d026c2d39f3d8479253d1e0f4d6,0x3d99010073d1113d0013d111aaa39811,0xb9d2d00191906391224900b919195b57,0x51775177fb43916b0099119b9d2d83d8,0x1014d104d39e919921d4a8b91949e2d,0x49693b690159014d2919]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := decSt W_tab 315 [0x2fb60add37a,0x2df3891165c,0x2ec8620c9e0,0x2ebe40c2826,0x2ecf9a0bf02,0x2ed5e3c4c3c,0x2ecba4abd3f,0x2eb558e1447,0x2eb558e1456,0x1f0de91ad4bb,0x2eb52bd83c1,0x2d8fbfdf860,0x2eb54b28a9e,0x2eb54b2981e,0x2eb6916fce0,0x2eb52ce0dcc,0x2d8fc0e826b,0x2eb5497576e,0x2eb52ce0f18,0x2d6b4f06cbb,0x2dec511213c,0x2dec51123b4,0x2dd9387a243,0x2de22fc7f8f,0x2de22fc8f78,0x2dd9387af58,0x2dfa0e67e1c,0x2de2e2a0f12,0x3048faaacf3,0x3048f9891cf,0xe21a912163b,0xe8d1a556a3f,0xe215ea0cece,0xe1f13c8dd5c,0xe21a912164a,0x2dd95359f01,0x564056797bf,0x2dec8c97b7f,0x566503f8930,0xe8d1a556a4e,0x45585de4d95,0x2dd953a29cc,0x4e5f102b941,0xac1b2234cbd9,0xe215eb784c5,0xe1f13df9353,0x87ae4736740,0x2dd958ef819,0x2d8ffdf153a,0x2dd9387c13d,0x2dd91d51c69,0x2d6b507228e,0x2d935bb8c3d,0xe21a91223bb,0x2dd93d36298,0x3603d9c70df,0x2dda805e0b9,0xe3a93f783f0,0x33264bd940b,0xe8d1a5577bf,0x2f27dc8c487,0xe3aeb8886cb,0x2dda8076432,0x2dda805e098,0x2f2351f2bb3,0x2dd93e894f6,0x2ddf0ae05cc,0xac1b2234d94a,0xe217311604e,0xe1f28396edc,0x2dda9e8d3a2,0x2d91438f0c3,0x2dd9387a41e,0x2dd91b0c67a,0x2d6c960fe17,0x2d935bb99ae,0x2dd939b54f0,0x2dda9ebd9aa,0x2db5f13e82b,0x2d8fbfe720d,0x36dfeac1997,0x2d8fc0e986d,0x56ae4159373,0x2d6b4e4e5ed,0x36dfcd23375,0x36dfce2d141,0x2d6c962969b,0x31dc14c3102,0x2da34f68504,0x2da34f6877a,0x2de90e72e0b,0x2eb54974a29,0x2eb5497775a,0x2eb52bd914a,0x2dd93923ab2,0x2dd939267e3,0x2dd9eb86579,0x2d90908829a,0x2f6cacf015e,0x2f6cacf2e8f,0x2f6c8f5487f,0x2dd9387a24a,0x2dd93880d75,0x2dd938b14a9,0x2dd91ae2765,0x2d8fbfe4486,0xe215ad69cb4,0x2dd93c2aff4,0x2dd91e5c2b0,0x2d8fc35dfd1,0xe215b0e37ff,0x2dd959f9fac,0x2d6b517ca21,0xe1f13f0224f,0x87ae483f9ea,0x2ddaf8c1967,0x2eb709b5976,0x2eb70893337,0x2ddaf7b36c2,0x2dd93923a97,0x2ddaf7b36c4,0x2ddaf8bb96d,0x2dd93923d0d,0x2de92c423c8,0x2ddaf8423c0,0x2dd93923d0b,0x2fb60897f93,0x2fb6baf7e63,0x2dd939307d7,0x2de90e72e46,0x2d841340c2f6,0x2e606ec1e091,0x2de90e5acc6,0x2d841340c298,0x24fd9f7e98,0x24fd9dfd76,0x2d841340c2fa,0x24b318eb5f,0x2ddde1edc59,0x2df40064c80,0xe7d0e6dd034,0x2ddde0e4aee,0x2ddde1edc5b,0x2df40064c82,0xe7d0e6dd2aa,0x2ddde0cb61c,0x2dd9387a405,0x334af957a6d,0x2ddde0cb3b7,0x334adbb9597,0x2dd9387a24b,0x2d8fbfe534a,0x29af87f1c,0x2f6e6d310a9,0x2f6cacf0143,0x2f6e6d310ab,0x2f6cacf03b9,0x2f6e6c0ea6c,0x2f6e6c0e807,0x2ddaf8bc6f4,0x2fb74fd15cf,0xe43d3d56dfd,0x2dd938af370,0x2dd91ae062c,0xe215ad67b7b,0xf221b29b7e7,0x2fb6081edbb,0x2ddaf798aa2,0x2fb60add371,0x2ddaf8bc6f6,0x2ddaf7b3ceb,0x2ddaf94cb53,0xe43bf727f54,0x2dda807546c,0x2ddaf8bb10b,0x2543dc8d5,0x2ddaf8bb0e5,0x2ddaf8c8960,0x2dda8898997,0x2fb7539a33d,0x2ddaf8bb5be,0x2dda805d5bd,0x2fb74fd1845,0xe43d3d57073,0x2dd938dfaa2,0x2dd91b10d5e,0xe215ad982ad,0x2de6430efa0,0xc4c7ad995,0x2de92c29c7f,0xf5b6a404e6c,0x2ddb010ed68,0x26c653283,0x2ddaf7f9b6b,0x2dd91b0c638,0x2fb5ea808c0,0xe43bd8060ee,0xe215ad98037,0x26c655393,0x32cc8f185d8f,0x2fb5ea51679,0xe43bd7d6ea7,0x2dd92aa93ec,0x32ca47fbca3d,0x2dd938904c6,0xe215bd3093b,0x26c65be9e,0x2948f7bd6c,0x2dee2de76c0,0x2deb2808431,0x2defb168327,0x2df41e339c3,0xfc0475dcb62,0x2dd922559ca,0xe215b4dcf19,0xe1f142fb969,0x2eb5852d301,0x2eb5852d303,0x2eb585bbfff,0x2ec8f716c2f,0x1fbe6de839bc,0x2ebef39b7ad,0x2ebef39b7af,0x1f0e3eca51fc,0x2ebbb0e4339,0x314a6af2f00,0x314a6adaddd,0x280ef7c17,0x25f592fbc,0x2ebb578fc90,0x2ebb578fc92,0x2eb6ccf58b1,0x3dc0ae32bb3,0x2dd9387a195,0x3394900b67e,0x33948ff35c3,0x33948ff355b,0x29eb53ab1,0x2542ba040,0x3de55bc9e44]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelNA s17_T 6 s17_d_6_2 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 407 [0x19bab6d124d765a05d124d270700714d,0xb6d1bf9f97905deb7b924db93b490a32,0x59382d3493924a4a9129191929815d88,0xb1cb199d42df9709091b44546382d333,0xd1c6d60923a23a22033c9a934d1999dd,0xdb09209e6dc98d6d127ac92e1a9dc903,0xb79cbaa3939265a3939d6d25939db09,0xd41d663bb9c6daa3939b9d2aa0e3943d,0x2b8d6d9a44dc9eb1999a9d44d0bc91f6,0xa01a061b61ad0d35d790ad0de6d21919,0x1c9a9d18a3f26c6d21a35dd0d2c9d1a1,0x96945df972017d2929e6d8bd6d07dd9d,0xfbc9f6d41d2929e917d45dcb580d2095,0x44d2937d445de9d2907dfb99d40e29eb,0x9e9dea1137d44c3f1e9db3f1927d1929,0xfb6c9c934deb1934d9937d01d151d4aa,0xb7c911b3f1c9c929a1d996ed7bc986ed,0x3dc9e910c9d90d54d7ac9c3fe9e91c92,0x63254d1a1a8930c30b49fb3d9d9393d9,0x1903916b029aa40d293d0aaaa40d1e1b,0x91e19c9eb1986813951b1919019247d7,0xd30c0a564d490a50a533c30c64d19194,0xf7ed1919598e30c004999903ab4a1219,0xa5550a50ed9040cd3f191904b3e19ab,0xdbb9b9140c0a5d3f0]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := decSt W_tab 315 [0x30244c22a0c,0x3de55bc9e46,0x30244c0953a,0x2eb5852d92a,0x2eb586c6792,0x1f1280bfc0d9,0x25f5aff59,0x2ebb1bf220c,0x25fa6647b,0x2eb52c0a87b,0x1f0de91df966,0x2de9c14bd7a,0x255041fe5,0x2dd91b14e95,0xe215ad9c3e4,0x2eb585737aa,0x1f127ecda273,0x2ed02f2e269,0x20acd5a24fa4,0x2eb53350270,0x1f0de992535b,0x1f0ba2743dab,0x2eb54cf4ef0,0x25f5ade1e,0x2eb5fc7e30e,0x2d9090857ad,0x25f5ade20,0x2eb54a1e59a,0x2eb69170574,0x2eb54a1e579,0x25f63cb1c,0x2507c612b,0x25ba25ffb,0x2ed72ba7e1d,0x20c60ce9af7f,0x2ed04cfcfac,0x2eb5569d196,0x2ed04cfcfae,0x1f0eec0c8353,0x30e39ed17f,0x14762e8079aa1,0x674f4ceef3,0x3b431768fa0d,0x3029859da7,0x725792b68,0x2eb54cc5b6c,0x2ec18361b6f,0x2eb694a7727,0x2eb54cc5b6e,0x2ec18361b71,0x2eb694a7729,0x3dc1610bb45,0x2eb54974a3b,0x339542e4610,0x339542cc555,0x339542cc4ed,0x29ebe5047,0x25f592fd2,0x3de60ea2dd6,0x2eb76218fd2,0x3de60ea2dd8,0x2eb761ffb00,0x3dc28b38105,0x3dc28b1ffe3,0x3024106b95e,0x3024106b8a5,0x7fe14f8fdc7d,0x33966cf8aae,0x33966ce098c,0x3024106b899,0x33966ce09f3,0x4cf52eef8d7,0x67ed8f7ca2,0x33966ce098b,0x29ecd7441,0x33966ce09e7,0x271fa7470,0x3024121f8ff,0x271fc0b5b,0x30255866b3f,0x3de738b7274,0x302950a247,0x3023f2cd4a3,0x2d8fbfddaf2,0x271fc0b5d,0x3024106bad5,0x30255866b41,0x3de738b7276,0x302950a4bd,0x3024106bab4,0x271fa768b,0x25071c816,0x3024106b84f,0x2d8fbfddc2d,0x3023f2cd5ef,0x390fdf045,0x24e97e340,0x2eb691712fb,0x2eb54d6e0ed,0x2eb549a53b5,0x2eb744614ef,0x1f0e0aa365da,0x25f5ae445,0x2eb54b28a96,0x25f747039,0x193cfc7490,0x402ff8059ad,0x2ebac285a41,0x2f2351f1e4e,0x1f27223bfa9a,0x2eb52bd8010,0x25f5ab5bf,0x2eb567a4a67,0x2d8ffbabf06,0x2eb54974c5b,0x2eb52c06eb7,0x2d6b4e2cc5a,0x1f0ba1ffa8a6,0x87ae44f284b,0x2eb74430dbd,0x2eb691712fd,0x25f5ac72f,0x2eb54b3a80d,0x2eb54b2bbcd,0x25f5ae447,0x2eb54b28d0c,0x25f7472af,0x2508d08be,0x193cfc7706,0x25f5aee1f,0x2eb549d8485,0x1f0de91de82c,0x2eb6916fcec,0x2f327511b4f,0x342a3c287,0x2ebac285a43,0x2eb691701c5,0x2eb69157e2b,0x2f2351f20c4,0x1f27223bfd10,0x2ec5d246620,0x26031af77,0x2eb52c0f73b,0x1f0de91e4826,0x25f5b5305,0x2ec0d088bdf,0x2eb52c08742,0x2eb52bd6639,0x2eb549d5d24,0x25f5f42c7,0x25077d8d6,0x2eb54974c7f,0x1f0de91dbf91,0x2eb52c06ebf,0x2eb52c06edb,0x24e9aea58,0x193b0a58a0,0x6e44afd15,0x2eb549a9ada,0x25f5c807d,0x25257cc10,0x1f0de91acd4a,0x1f0ba201412a,0x49d2e69c3,0x2ddf821afc6,0x2dd91ae64eb,0x354c58ac9c5,0x3048f988466,0x2dd9387a1e0,0x2dd9387e129,0x2dd91adfb19,0x2d8fbfe183a,0x2ddb156759d,0x3048fb23ee7,0x2ddb1580ca4,0x2ddb1580ca6,0x2ddb15677f5,0x2ddb1689e13,0x2de9df1aabd,0x2ddb15677d4,0x2dd9387a3c3,0x2fdab56d7d5,0x2fda97cf2ff,0x2d8fbfe0214,0x26e4240d4,0x2de1d6436bd,0x42e91411fc8,0x2ddb1567610,0x2ddb156b559,0x2dd91adfb38,0x2fda97d2f4a,0x2de1d7df13e,0x382be125d29,0x2ddb1567644,0xf306d761ee,0x42e915ada49,0x2ddb171b61f,0x2544570bb,0x2ddb15675c6,0x2dd91adbdb2,0x2fda97cf1c4,0x2544570bd,0x2ddb156783c,0x2de9e09e44d,0x3193149bbe0,0x2ddb15677f3,0x2542ba27a,0x26e409c08,0x2ddb157454e,0x2fda97d1924,0x2dd92ad9b3d,0x25549c7f9,0x4f3b5cc3bac,0x24e980927,0x1f9da3d,0x3426ecb3cff,0x2a625feb1,0x3428524d39d,0x2a62469df,0xc8500f51ae56,0x2ddd698fe9a,0x2d940e91bbb,0x2ddb33dfbd0,0x2d935c62554,0x2ddd6990110,0x2d940e91e31,0x2ddb33dfe46,0x2d91d8e1b67,0x2dd9417747e,0x2dd93d35b36,0x3603d9c697d,0xe8d1a55705d,0xac1b2234d1e8,0x2d6be336e85,0x250a0bb0c,0x288602c68,0x2de1e8b7a3b,0xc8500fa4f433,0x2dd93db121b,0x2dd93db121d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelNA s17_T 6 s17_d_6_3 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 984 [0xde98edeb194ae99aa94999947ed8ed19,0x9490e1b44191974d457d19490e1b44a1,0x1900e1b4292919190b857d4a9ed4f9d1,0xbaeb20ad07e91aeda1d4ae9a9aed477f,0x919e3fba67d1867d7116010b1713919b,0x130d1adba2ad1960d87f181ad1e10b11,0xa90d77d190119bed6b191930d77d6b5,0x5b40e19019247d75b0a77d050a0afa0a,0xd5b4291dced4593a443ad25923a6459,0x1ded598f3f0ad5900d84d1e00d0b3ad0,0xbaa0ad75d4a4a1284d7a1165d44ad4a4,0xed055d85d70d70d1a75d21a70dced1a4,0x19598e30c00411073950a65d194ad3bd,0x50a1e5040c87d191904b1e19abf04f19,0x41104ffed1919792719140c0a587d00a,0x5900d97f2021979639390a0fd4840b4a,0xdbbf014f00d00f3f26593959597a84d1,0x888834f0ad00d5ad2e00d14f24f0ad00,0x40c64f191905ad2e198897d040c1919,0xe0a140c0a0a140c5987b1fd0a595974f,0xd44f84f1604622fd484140c0a0a64f01,0x793b642479a7f2194fd0ded188ad2155,0x191b3fd30d30d1b8ad85fd84254f8444,0x7d48bad189ad164ad97d94f16fd1b46b,0x47ad10ba7d47a4847a6ad18dad1965da,0xc7deb4b11e30d5b9ad4afad4a18b7d84,0xfd90dc7d190175d19195baad41e1930d,0xa0a5930a640c0fd0a39dbf70d1a5928,0xa0a5b0a70d80a30a0a640c00a0afad8,0x5d024d71ba72fdb6d1119fd5b0ac7d08,0xa39c4d68ad95d35aab51695d2184f168,0x794fd05199fdaad7d2162baa1211d7d5,0x4a45b0a5d51c9a5d741010b175fd5acb,0xfd4e7d41bd0640bd90d8b30dd7df2d4b,0xadb5d57d1bd18b5d1694f11beed0b116,0x4de7d110ba4ffb64f7d44484ba5d5a49,0xdc4fc91c4f48fb6badb4f1e48c5d1847,0x19dad192adafd19d4f1902e19bba7d01,0x57d4abfd4e4f1900e1b441919afd4d4f,0xb7dd5d0b84d5d1884844e7dbfd74d1bd,0x41eb19c930de5d54a130d30d4b0eba5a,0xbe5d5b44a77da4f4a6b4acfd90de5d0,0x90d01d90d90d3bd30d3914ac5d30d30d,0xe5a395aa5d0b7390a3933bd4b2b842bd,0x959f0d1b70df0df0d4baaf0de5d59050,0x92929808d41d09117010a9af0d3bd1a3,0xd0df4f0afa3b19dfd9a41deb199928d1,0x7f510905f1af4fd0d7dfd60e1a00013d,0x95efd00d59d9555d90ad05f57015f10c,0x2d091f30c4bd7111009171efd1d7f0bd,0xb08d1800f1e119ffd19f30c38dba4bd6,0x180eba00f20fba41d25f110f0b1e7f8d,0xf190119195bd90d35f191930d30fbad9,0xf520f09395550a5d90afa45f0790d30,0x5b0a30f0d90a0a40ff0d50f0a0a5394,0xa0b45f708b38d1a1a01a0001a1a8c7f0,0xb480b4a4a60f0b8460f18184bab0d1a1,0x60f191ad9a38db0d067debeb41b4adb5,0xc928d70feb418deb408d4187f29995bd,0xd119890d35fdfd19e9f5dabeb425f2ad,0x8b93b09f0d50af5d05b0a0a90df5]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_4 : List (List Nat) := decSt W_tab 315 [0x2ddf82c48f5,0x2d9627c6616,0x2dd93bfa6d2,0x2dd9eb8e1c0,0x2d90908fee1,0x354d295469a,0x3048fa31d95,0x2dd93923b0f,0x2dd93927a58,0x2dd9eb877ee,0x2d90908950f,0x2ddb1610ecc,0xa2cb516818,0x3048fb24784,0x2ddb1582405,0x2dd93923ac5,0x2ddb1582407,0x2ddb1611124,0x2ddb168a6b0,0x2dd93923d3b,0x2de9df1b35a,0x2ddb1611103,0x2dd93923cf2,0x2fdab617104,0x2fdb6876fd4,0x2dd93930a4d,0x2d909087ee9,0x26e427347,0x2de1d6ecfec,0x42e914bb8f7,0x2ddb1610f3f,0x2ddb1614e88,0x2dd9eb8780d,0x2fdb687ac1f,0x2de1d7df9db,0x382be1cf658,0x2ddb1610f73,0xf306d76a8b,0x42e915ae2e6,0x2ddb18e7a7a,0x25445881c,0x2ddb1610ef5,0x2dd9eb83a87,0x2fdb6876e99,0x25445881e,0x2ddb161116b,0x2de9e09ecea,0x3193149c47d,0x2ddb1611122,0x254363ba9,0x26e4b3537,0x2ddb161de7d,0x2fdb68795f9,0x2dd9fb81812,0x254dfcc23,0x4f3b5d6d4db,0x25ba285fc,0x1fa0cb0,0x3427460a9c7,0x3427460a9c9,0x342746996c5,0x34270dd25b6,0x2a6261610,0x3427bd5b9d4,0x2d9090857f9,0x2a6261612,0x34270afbc60,0x3428524dc3a,0x34270afbc3f,0x2a62f030e,0x2507c6177,0x25ba26047,0x2de22fc8814,0x2dd93923afe,0x2de2e2a17a4,0x2de2e2a17a6,0x2dd9544c908,0x2dd93928b92,0x2dd938af9c2,0xc8500f5c415e,0xa2cb392e8a,0xa2cb392890,0x3048faab587,0x2dd93923d86,0x3048f9a0a70,0x3048fa31fda,0x2ddd6a397c9,0x2d940f3b4ea,0x2dd941776f4,0x3603da6fc85,0x2dda8106c5f,0x33264c81fb1,0xe8d1a600365,0xbd362a42d,0x2f23529b759,0x2dd94496dad,0x2ddf0b89172,0x3192d80c006,0xac1b223f64f0,0x2dd956ad6aa,0x2d8ffbaf3cb,0x2dd93923ce4,0x2dd9ebb42e6,0x2de6f67973e,0x2e6c0ca664d,0x2d98228250f,0x2ddd6a39a3f,0x2d940f3b760,0x2dd94177d1b,0x2542d95ec,0x2be5dfd8f,0x2dda8106ed5,0x2dd938ddc0a,0x2d9090b8891,0x2f27dc8cd1b,0x2991b7453,0xe3aeb888f5f,0xbd362a42f,0x2dda807594a,0x2dda8106eb4,0x2f23529b9cf,0x2542dbe87,0x2ddf0af8203,0x25478dd86,0x3192d80c27c,0x2dd9ebb7caa,0x8bdec9c020,0x31931318769,0x319313a9cd3,0x2dd938de967,0x25431e81e,0x250780d9b,0x2d9090b5ff6,0x2dd9ebb42ee,0x254dfd22a,0x2dd9ebb433b,0x2dd9ebb42d8,0x25ba56709,0x250dece8d,0x2d8fffedf8c,0x25298e69f,0x2d909086daf,0x2c9949c91,0x2e6c0cbfed1,0x32c51bb73,0x2d4c22c23,0x2dece61c38b,0x2dece61c603,0x2dd9387a250,0x2de22fc8465,0xed1dfa3b7f0,0x2dd938aaded,0xed1dfa6c198,0xe215ad6fa38,0xf7937379129,0x2ded5d57895,0x2de2e2a1181,0xedfa0b35e20,0x2df4b33dc12,0x2de2e2a0f1e,0x2ded5d57897,0x2de2e2a13f7,0xedfa0b36096,0x2df4b33dc14,0xe21b08bde94,0x2dd93ee9849,0xe215b3a2054,0xe215ef3fd50,0x304a428dec9,0x304ecc05c6b,0x304a428decb,0x304ecc05c6d,0x304a4183c26,0x4f84b7da209,0x374e2ffe389,0x4fa96559100,0x374e2ffe38b,0x4fa96559102,0x374e2ef40e6,0x3e1999f5a1fb,0x3048f9886bc,0x304a0996901,0x2dda8530813,0x3048faab1d8,0x3e1999f5a471,0x2542e2994,0x2dd938e8f85,0xe215ada1790,0x3048f9e9785,0x3e19857d836a,0x3e1983a094ec,0x3e19875d76a4,0x3e19839da2a5,0x2de4dd5d56a,0x2dd938aae37,0x3be3a351a91,0x2dd9387a251,0x2dd9388c742,0x2ded22c45a2,0x2ded22c45a4,0xe219c472dff,0x3cb7166a2d8,0x2de57267543,0x3c9b069c5a8,0x2f27dfc3ece,0x2dda83ad0fb,0x2f27476a110,0xe219c472e01,0x3cb7166a2da,0x2de572677b9,0x3c9b069c81e,0x2f27dfc3ed0,0x2dda83ad371,0x2f27476a386,0x2d93d355485,0x35715f7fe29,0x35715f67a8f,0x35715f98437,0x2dd938aadb5,0x2dd91adbf37,0x324a767bad9,0x3149b924701,0x314cbf1b83c,0x43326f2839b,0x3149b81a45c,0x39c07ff89f3,0x314cbf03719,0x3149b8327f5,0x2dd91adbdd8,0x2810dc40b,0x43353abc915,0x280e66b6f,0x2542ba2a0,0x2542eac48,0x35035702760,0x350356ea3c6,0x350357029d6,0x350356ea63c,0x31945afb91f,0x31945ae3585]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_4 : LevelNA s17_T 6 s17_d_6_4 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 607 [0xd11d0d62d557bd00d1e5d0d6bd7016bd,0x80fdb141d58d0b18848d41df9709097b,0xe1a00073dd0d68d0fad0d06d41d34d19,0x794d0abd51f7f099bd1a68dd0d706d60,0x7f171bbd90f62d55bbd00d1e50ad9bd5,0x19b0f78dbaa0f62d0918a0f71110091f,0x9d0f2bcbdc0f48d1888d1e11948d1cbd,0xda8d6b518baba88dbae0f41ddbd108f1,0xfaebd0790da8d190198d90d16d191930,0xdf0df0f0a0a539fbd5e0f09391e50a55,0xa01a0001a1a8abd005b0aa8d050a0afb,0x14b010b1711901a1a0bebd708b78d1a1,0x1f181cd1e10b1191901fba0cd180cd71,0xb191930d31f6b5130d1cdba21f1960d1,0xa31f050a0afa0a0a90d31f19011955f6,0xd7bd60dc8de4de4d2b5b8d1965f05b0,0xc20c555860de4d26df961d61d42d60d6,0x1d190bc8d19c20c62d526df900d550ad,0x841f61f41d51f41d41fb0f0cde4d26d4,0x8e8d193cd198d8df9d8d0955ca71f565,0x111f48d98deb78d9af8ddb60d60d4cd8,0xf42d85f41d75ffb42d41d18f48d81fdb,0xf42d60d41da5ff928f42d60d60d8bd95,0xcdb5f196cd1901e192b85f19a5f12b81,0xd1b6cd38f1988838f5c5f21f34d58d5,0xe198cdcb191948f19c1f1902e1987cd6,0xd1bc1f41d0b0bb1f58f1909d19019cb0,0xd80eba89cdacd60d89cdf902d0e60ddb,0x90d46d00b1eb19196b1930d46d59a130,0x46d1b199abcda4dccd30dbcd1ba7b89b,0xa0a5b0a90dccd119890d16d06d19a4d,0xa82dfa5f8df982d55890f0d46d0a055a,0xd50accd05b0a0a800abcd09fa0ac0d0,0x2e91934919a1d1919b8d498904965f1f,0x9c9fbf42929a1d0e198911999c8deb52,0x85deb2b151da1de1fea0b1e1f47bfb6c,0xc190b11b5b84ae939e98419c9eed7906,0xdfcd2aecd59dcde9dcdc9e9150c19050,0x4dfcde9450c0dd1900e19ecdeb1919dc,0xdd300a0aab55550ce90dd319e9550c6,0xecde9132650c0a]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_5 : List (List Nat) := decSt W_tab 315 [0x2ddabc5c0e5,0x3250a265864,0x3250a24d742,0x324a3adde46,0x357731e504f,0x357731e5051,0x3572a76300a,0x3572a74ac70,0x3572a77b618,0x2f6cad20d90,0x2b787b60c,0x2f6c8f51f12,0x2f8f242d7a1,0x35031b4c9a9,0x314d5425a8b,0x39c082e7978,0x314d540d968,0x281155608,0x28dec5b47,0x325048f9099,0x325048f909b,0x324bbe5ecba,0x28e8b524a,0x324a3c91e9e,0x324b82d90de,0x324a1d3fa42,0x2d8fbfddb25,0x28dedf24a,0x324a3ade074,0x324b82d90e0,0x324a3ade053,0x28dec5d78,0x25071c849,0x324a3adddee,0x2d8fbfddc60,0x324a1d3fb8e,0x24e97e373,0x314b01078e0,0x314f8a7f682,0x4333b70b57a,0x314b01078e2,0x314f8a7f684,0x4333b70b57c,0x314afffd63d,0x39c08103186,0x39c081033fe,0x314affe5108,0x314f8a67561,0x281321a61,0x43353bc70a6,0x314b00159d6,0x2f6c8f51db3,0x281321a63,0x43353bc70a8,0x280f71302,0x268a9d481,0x268acde29,0x2d28ade508ab,0x2f6cb1ab4ea,0x4432f1ec209,0x2f6df4d330b,0x2f3416614f7,0x2f6df4eb684,0x2f6df4d32ea,0x2f2351f1e6e,0x35049ee5941,0x35049ecd5a7,0x2f6ccb2019c,0x2d8ffbabf26,0x2f6cacf0390,0x2f6c8f825ec,0x3c77dc9e09a,0x2d6b4e2cc7a,0x24b3587fa1,0x2f6ea7ac4f2,0x268ab906e,0x376cdb5db,0x2f6df4d3581,0x2f6cad53bba,0x2f3416614f9,0x2f6df4eb8fa,0x2f6df4d3560,0x2f2351f20e4,0x35049ee5bb7,0x35049ecd81d,0x2f6cad51459,0x268afe516,0x25077d8f6,0x2f6c8f825f4,0x31247587e,0x24e9aea78,0x2f6cad20d38,0x2f6ccb507a4,0x312475af6,0x25257cc30,0x3abe37282f9,0x2fbd88a93,0x3abe198a099,0x2fbd70973,0x2ddb8ca2ce0,0x2de33c0ecf6,0x254af6c91,0x2dd91adbe13,0x409de2e4a66,0x2ddb336d756,0x2dddfe9a0e9,0x2ddb3366e0c,0xe48532d3c9e,0x2dda62a6bdc,0x2dda8518478,0x2543e061e,0x2dd93f3209c,0x2dd938aab71,0xe21b7fc89f8,0x2be6e9c83,0x3ae2e4a7458,0x3603d9f6d00,0xaee8a2611b55,0x2f27dc7437d,0x2dda809068e,0xe3a921dbc93,0x2dda807a2ef,0x33264bd8697,0x44a0fa6965c,0x33264c0902c,0x33262e3a2e8,0x767ec8276279,0x3450426b860,0x2f2351f1f15,0x27dd98fca517,0x345c7c408db,0x2ddeb18b415,0x2ddeb17307b,0x344bb7d120e,0x2dda80756dc,0x2f235222a48,0xe3a93fa8276,0x2f233453bca,0xe3a921d93f8,0x2f2354e0b35,0x2f2351f1f16,0x2f2351f1e75,0x2784303cfe31,0x2dd9476d99b,0x2dd938aab82,0x2de08e90e53,0xe21d21183a2,0x3198a9dfede,0x284e8edb5,0x2ddf0b101ed,0x2dd91adbe10,0xe93f9035af4,0x35df2c47215,0x3192d796b61,0x3192b9c7e1d,0x5777c354ab10,0x4980054a773,0x3bbef5a1d02,0x2dd958a6d4e,0x2d8ffda8a6f,0x2dd9387bd8c,0x2dd91d0919e,0x2d6b50297c3,0x2d935bb8c3a,0x2dea7424d0c,0x2dd91b10c23,0x2d6b4e2fd6b,0x2d935be95cf,0x2dea74251fa,0x2dd9927c861,0x2dd94fa9512,0x2dd9444e55a,0x2d9e4e0be38,0x2db4e4fc205,0x2dd956ae082,0x2d8ffbafda3,0x2dd938db48f,0x2dd9927824f,0x2db4e4f90d0,0xe23ad27e8fe,0x2d8ffbabf2d,0x87f7dbbc099,0x36dfeac0e84,0x2d8fc00f80c,0xe215ad9503a,0x2dd91b0db04,0x36dfcd22862,0x2df00ad4af0,0x36dfcd530e0,0x2c98a05d8,0x2dd91b10748,0x2d6b89e3f40,0xe1f1776976e,0x2dd91aee759,0x2dd92d67eb7,0x467dac3f57f,0x31dc14c25ef,0x2d6b4e2cc81,0x5ad660426f5,0x2d9d7d02dea,0x8c1f0b8520a,0x2da0bfa213e,0x2de33c0ecf8,0x2de33bf5826,0x2dd9387a424,0x39e2262dcbb,0x254af6c93,0x2de33bf58a6,0x2542ba2db,0x2f0a97c5a,0x3483aa076,0x409f487e104,0x348390ba4,0x2ddb339de88,0x2d6b9205fbb,0x2dfbcd8650b,0x2dddfe9a35f,0x2d94a39c080,0x2ddb33975f1,0x2dd9387a496,0x2ddb339753e,0x2dd91b0c6f2,0x2fff457eba2,0xe48533043d0,0x8a423c41b6b,0x2dda851847a,0x2dd93f31e26,0xe21b7f982c6,0x2543e0620,0x3b26b9bc1,0x2dd93d3a9f6,0x2542d7864,0x2542d268f,0x250bd7bba,0xb7c1d4180,0x2be6e9c85,0x2fdb577d8,0x2be5df9e0,0x8e25e64fc7,0x2f27dc745f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_5 : LevelNA s17_T 6 s17_d_6_5 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 638 [0x50c83850c30a81dd8b98639393b1131d,0xc9eb198660012dd850c2dd4981dd5938,0xa0a56d491e0a33c30c56d1919491e19,0xc0a490a3dd5930a35a0a3dd1219d30c,0xf19c9c91c9f1f1811eb0e8630dcb0164,0x190119c94191930d4dd30d3130d30df1,0x193495b0a4dd030a0a5930a5a690d4dd,0x929dcbbbf3dcd6dcde919491919d2de9,0xde9dcdc9dcde919e95dd1929ddcd5dd4,0x50c7dd190196ddeb19dcd02f2a6dd8dc,0xa0a2b550ce97dd319550c56d02fe9e94,0xdde9812fe98ddc91650c0a7dd300a5a0,0x116c97ac91c9111dd387b29d32f300b8,0x2dc97bfb6c9d5f42dc9c98bbf1fc99dd,0x2f10b68f42de9e972f37abb42dc962f4,0x1930d39d39e9130d30ddb6dd78fe9197,0xe982f342de93ddfb90d39d00b1c9ea0e,0x5a0a8e5fa4d39d319e9a4d4a0ebbab19,0x39d30395ab0d0e0aa50c00a82f319d5a,0xf38b42f79306f82d65ed82d83d83df0d,0x82d0b8b52f35982d5a82d82d33382d32,0x5a95d09b0dbab0dbaadd84add7291117,0xf298dd898f415da969c3d44c3dd7db0d,0xb2d51da8f31d92f12f41d98fa8f46992,0xe9b8f26f469a2f2982b1c51f425da969,0x586492ba8f0b1b16f51d26f31da2f61f,0x962d17d40d59db4b0d8d7935071f8b49,0xf33cd648b33fb8be9b0d19db19f980d7,0xff9a1dd8fe92b190cfd8f49590cf29c8,0xd1936fea11a5d79d8f80db0d0cf4cdc8,0x956fe99a56f4a36f3446ff8d4a4aa901,0x2fbad9298baba66f8466f12911bab0da,0xb841cf1fb1190db2f190291b441930db,0xeb191be9e91cf1b4adb592980b4a1cf0,0xfc941b4f29994429c5dc2f199ddb5ddb,0x8f44e2f4a986f2968f876f4292901dc4,0xdc986b76fc9e8f408d96f48fb68f8f4e,0xd60bc986fc92b42d2cf41dac1c6d5f42,0x2f42d42dbdd7bfb6292cf44c93cfc931,0x6f298cdd95f42929bdd51d3cf9b292be,0xe939ffbe9e928f42d70fc929fb6f4a9a,0x1d42d03fea31df9290ba6fea2b42de9,0xbbd2f0b51d03f9b2901db6f]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_6 : List (List Nat) := decSt W_tab 315 [0x2dda80c0dc0,0xe3a9220c3c5,0x2d903a813df,0x2dd938ddc12,0x2d903a813ba,0xe2162806be8,0x87ae83c50d7,0x2dda807a2f1,0x33264bd890d,0x2f27dc8c493,0x2dda80772f6,0x2dda805ef5c,0x2f2351f3a77,0x58431b67ed9,0x2de92c4f3bb,0x5867c8e704a,0xf222fa96aeb,0x50f7cdb58aa,0x44a24264960,0x2f2928202ae,0x3450426b862,0x2f27dc8c96c,0x2f27dc745d2,0x2f2351f218b,0x33264bd890a,0x27dd98fca78d,0x37c647da4,0x2991b70a4,0x29919ed0a,0x604d0772f3,0x345c7c408dd,0x2ddeb18b68b,0x2ddeb1732f1,0x2dd9387a474,0x344bb7d1484,0x2f2351f20c5,0x2dda80be713,0x2f23525319f,0x2dda8075952,0x2dda80be65f,0x2f23525317a,0xe3a93fd89a8,0x2dda805d5ba,0x2f2334842fc,0xe3a92209b2a,0x36e132bbf00,0x2f2354e0b37,0x2f2351f218c,0x2f2351f20eb,0x278430400563,0x2de08e60721,0xe21d20e7c70,0x2849d8895,0x2542de371,0x2542d26a0,0x2548c889b,0xb7c3273de,0x3198a9dfee0,0x2ddf0af7e54,0xe93fadd4105,0x284e8edb7,0x25478d9d7,0x2542ba2d8,0xbd8f7e4b4,0x35df2c4748b,0x3192d7c7293,0x3192b9f854f,0x5777c357b242,0x2dd996d28f7,0xe2162959e46,0xe1f17bdab9a,0x588b6a20a60,0x35df67fd27c,0x35df67e4ee2,0x2dd9387a475,0x3193136147e,0x577c5ae449cd,0x577c59075b4f,0x2de87950ced,0x4980054a9e9,0x3bd5aa4582a,0x2de4bf8e827,0x2de4bf7648d,0x2dd9387a4cd,0x3bbef5a1f78,0x2dd994447d4,0x2d9039464f5,0x2dd91b0c6bb,0x2dd91d091a6,0x2d6b8bc7249,0x2d935bb8eb0,0x2dd956aa1c1,0x2d8ffbabee2,0x2d6b4e2cc36,0x24e9b1b69,0x2d6b89fadee,0x250a0b75d,0x2dec33438e7,0x2dd9927dad6,0x2dd955265bc,0x2dd9500a376,0x2deec309ca9,0x2dd9927b376,0x2dacbe3aaac,0x48113eb4c6d,0x2d90377d094,0x25611d7a7,0x2dd938df33f,0x25431f1f6,0x250781773,0x2dd938db4b3,0x2d903779f5f,0xe21624ff78d,0x2dd99278276,0x2dd99278257,0x2dd992782a4,0x2dd99278273,0x2dd99278241,0x25611a672,0xb81716c38,0xe21624ffb3e,0x25077d8fd,0x6ebc18d07,0x2d8fc012458,0x87ae80a5a1e,0x2df1ac2449a,0x2d6b89e4918,0xe1f1776a146,0x2dd931f2b67,0x3949b0b5f,0x2d6b89ed1ad,0xe1f17770005,0x2d6b89e6b8c,0xe1f17768634,0x2885595af,0x24e9aea7f,0x4a0e817fd,0x251246b6e,0x71e057896,0x2514ed02a,0x288589f57,0x2de7a8d99c0,0x3f54056e8ca,0x25292d870,0x2dd938aec1e,0x2d9000afc54,0x2dd95badf44,0x252a50367,0x2d8ffbdd9c4,0xe215e9631f2,0x2d8ffbe0610,0x87f81741786,0x2decc866144,0x2c98d0f80,0x2db5207fca8,0xe23b0e054d6,0xe23b0e0bd6d,0x2db520828f4,0xe23b0e0439c,0x25257cc37,0x93a51d565,0x447c4cea4fd,0xbfd530a5b5bd,0x87ae46a3cc1,0xfe2a82b0ea1,0x447c2f4c29d,0xbfd2e98c299d,0x37a860f3f,0x9be51c1397,0x2d6b534a367,0x5ad67fad161,0x2dd91af2eb7,0x2d822056c50,0x32a6a34fe,0x4ba9961124,0x35e942852]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_6 : LevelNA s17_T 6 s17_d_6_6 := levelStepA_fast (nl := 364) (nx := s17_x_5) (decHints s17_P 453 [0x1919bdda1d03f11919ea111bcbe2fa6f,0xf19490e19c944195cd1919c949f1949f,0x96cd59f413f19ddd00e19eb19c6f1959,0x813f8919a1dc6fb5fb5fedde9ddd319e,0xddeb19b3f197cd4a1f4e991f19c5fa1d,0x174d4a57d01d469fc3f19edd4a13fead,0x19cb0e1923f53f443feaf933fe923f4,0x95cf19e6f0291919eaeb1948f19d6f19,0x53f48f48f79fe9e6f329e9d6f57d43fe,0x4a1da1d1919e9e9a1d85cfeb29a1d74d,0x29191999feb1963f4899f2989fe98cd,0xb9fe9a9f329e909df9d6cfe9f6f19a9f,0xd5b33fa1d8f6feb29a1d9ed63f58f58f,0xd1f19979f51df6f1ba31d6b843f99f36,0xba3e91ba6b4ae9e9a944e919d5dacde9,0x11191990dfdd101990deb1b419fdd4a8,0x9dbb9a10e7b5e9fdd130d30d07f1bc91,0xba49d59de5d07f90d49d0c91eac930d4,0xd041eac90edbb9a1ba0e30d0ed0ae919,0x480b4a4ac2fcfd0ed1a10d1191e90d59,0xa4d873fe9fdd31917ff5d0e3b1b4aba3,0xa90d0ed40d10d4be973f0ea4d59d344a,0xd891993d0e90d17f190deb6b90d54d7,0xd5a80adb90dc9f1c9792a90dc973f19,0xf93907f5a6339395ab5ab8f0d5fdd30f,0xd50ada5580d0f0d49dcb039b0d5ab0d,0x9d3039b0d5a27f0a27fb0d36f3f97cfb,0x5982d30b8982d30ed40d1a390a1ef0d5,0xb370d70d82d82d0b7cf46f7982d5a82d,0x17f7bbb4b59f0d3340dc0d70d27f56fb,0x4b5939f0d73fab340d40df0df0d39f0d,0xf0d395ac9f793]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := ((s17_d_6_0 ++ (s17_d_6_1 ++ s17_d_6_2)) ++ ((s17_d_6_3 ++ s17_d_6_4) ++ (s17_d_6_5 ++ s17_d_6_6)))
theorem s17_l_6 : LevelNA s17_T 6 s17_d_6 := (LevelNA_append (LevelNA_append s17_l_6_0 (LevelNA_append s17_l_6_1 s17_l_6_2)) (LevelNA_append (LevelNA_append s17_l_6_3 s17_l_6_4) (LevelNA_append s17_l_6_5 s17_l_6_6)))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 1616 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := decSt W_tab 315 [0x2de2a6eb36b,0x3875e38109ae4,0x2dd9387a150,0x3bf13908f6512,0x3875e38109ac1,0x2de2a703483,0x2de2a6eb361,0x2dd9387a1db,0x392ac2b2310,0x3ee708ba273,0x3ee5de8dcb4,0x331df6b2c,0x331ddea0a,0x386a4af02d681,0x386a4afcc24ff,0x2de0e7e5020,0x2dd93a787cc,0x2dd938ac3ba,0x386a4af02e181,0x2ddb8cd4cae,0x2d9231d69cf,0x2dd9412ec3d,0x386bb7452ce6c,0x2ddaf7c9f5f,0x2eb549a6118,0x3b69cb0aab99f,0x386a487f719c6,0x380fe116cd6c9,0x3bf130c499793,0x2eb673a121e,0x386bb762cbf7c,0x39d3545941b5d,0x3bf12f9a6ecd0,0x3bf12f7cd06c0,0x386c6ec67906c,0x386c6ec677de3,0x2ddaf7b26c5,0x2ddaf7caa5f,0x2dd938ac3aa,0x2fb60820632,0x2eb5852c304,0x2eb5854469e,0x2eb549a6c17,0x25f5ace21,0x2eb549a6c18,0x25f5c51bb,0x25074e7ca,0x386a487e3a139,0x3b69cb284aaaf,0x386a4a968f773,0x386a240e68aa1,0x380fe117a5e8e,0x2dd93a2df79,0x386a48804a1ad,0x386bdc104b0ed,0x3cfff87eb7112,0x386a48804a18c,0x2dd91cf0cb9,0x2d8fc1f29da,0x380fe117a5fc9,0x2d6b501142a,0x397913d444389,0x386a4af0a5876,0x2de0e7ccc7e,0x386a500f886cb,0x3a5abb3d2b1c0,0x386a4aeffcf3b,0x386a4af02d66f,0x386a487e36037,0x3812e315610b0,0x11633ae58a8ed6,0x386bb764c6d8a,0x386bb764c761c,0x386bb768f0bcb,0x386ede4db2d35,0x3a5c27b1f5ff8,0x386bb764c6ff9,0x386bb9b6f2da7,0x117f4220e4edbe,0x386eb9a033bc4,0x3873bd569752b,0x386a4aeffbf54,0x386a4aeffccc5,0x386a487e35dc1,0x386d260c23a4d,0x3812e31560e3a,0x2eb54b712ea,0x397913d44437f,0x2eb79d9d310,0x386a4afcc2b10,0x2de0e7e5631,0x386a4af0a586b,0x2dd93a772e1,0x2dd93923aa5,0x386a4af0a586c,0x2ddb8d4c399,0x2d92324e0ba,0x386a501c4e9f7,0x386a4afcc2275,0x11633be10895fa,0x2dea3887284,0x2de0e7e4d96,0x2de0e7ccc74,0xeb8a85c559f,0x387bc34c60eef,0x386a4af62269f,0x386a4aeffbfb9,0x386d2d9d76395,0x386a5024110f9,0x387bc3508ad3b,0x2de76d2343c,0x386a500f886c0,0x2dd93ea0890,0x386a500f8873d,0x2dd9387a1aa,0x386a500f886c1,0x2de0ac2f1ee,0x2d975130f0f,0x386a4c93481fd,0x386a4c914b92f,0x3814e7041a42c,0x3a5abb3d2b1b5,0x2f6caeeca1f,0x3a5abb3d2b1b6,0x2f6f0118a45,0x386bdc1245ef0,0x386a4af02c8e6,0x386d260c22f3a,0x11633ae58a814d,0x2dd93a7806a,0x386bdc1245ef2,0x2dd93a76f32,0x2dd9387a3ec,0x386a4aeffc1b3,0x2ddb8ca2ce0,0x2d9231a4a01,0xe2181f2a22f,0x386a4af02cb5b,0x2ddb8cd3688,0x2dec33433f7,0x386a487e3ac39,0x2dd91ae1766,0xe215ad68cb5,0x386a4aeffbf4e,0x386a4aeffbf99,0x2dd9387a18a,0x386a4aeffbf72,0x3812e31560462,0x11633ae58a8288,0x386d260c23086,0x386d260c230d1,0x2dd91adbf2a,0x386d260c230aa,0x306d4dcb8c3,0xe4f33b510f1,0x8ab0448e88c,0x386a533458cda,0x2dd9412f24e,0x2dd94d1aeff,0x386a533458cd1,0x2dd9412e9b3,0xe2206386d4e,0x386bb7452cbed,0x386bb75375da3,0x2eb67388e7c,0x386bb745a5061,0x2dda6337f05,0x386bbb1ca4cd5,0x2ddcf254998,0x2f6dd7045b1,0x2dda628f5ca,0x386bb7452ce5a,0x2dda62bfcfe,0x2dd91adcb35,0x2efe86d56a7,0xe384745aed5,0x386a51b0d8075,0x386eb98099a32,0x2ddcd485c55,0x386c6ea8a8322,0x397911627e1c5,0x3b69cb0aab720,0x386a487e36006,0x386a487f40781,0x386a48bade209,0x380fe1169c484,0x386c6ea8aa320,0x2eb708930cb,0x2ddaf842154,0x386c736e96e22,0x2ddde0cb3b0,0x2f6e6c0e800,0x386c6ea8a858d,0x2ddaf799819,0x2ddaf7c9f4d,0x2dd91adcb54,0x2fb5ea50ddc,0xe43bd7d660a,0x2eb54a1e30d,0x3024106b848,0x397911627e430,0x2eb549759d2,0x2eb549a6106,0x1f0de91ac4ad,0x2dd942fae0c,0x386a4ee57422d,0x2ddb1567568,0x3b69cb0b23b94,0x386a487eaf1eb,0x380fe1aa9bf40,0x2dd942fb6a9,0x386a4ee61db5c,0x2ddb1610e97,0x34270afb9d3,0x3048fa31d6e,0x386a494eddcc3,0x2dd93924a5b,0x2dd938ab88b,0x2d909086512,0x3048f989433,0x3048f9b9b67,0x3e19839d9a08,0x324a3addde7,0x3a5ab8cb65267,0x2f6cacf1107,0x2f6cad2183b,0x386bdc10495db,0x2dda807542f,0x386a4a968f77e,0x386a487e36003,0x386a48bb0dbb2,0x380fe116cbe2d,0x11630ac5a13c53,0x2dda8075431,0x386a487f70181,0x386a4a9690772,0x386a487f7013f,0x386a487f7012c,0x2dd939e599c,0x2d8fc118979]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelNA s17_T 7 s17_d_7_0 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 2609 [0x2d6a8c4d8a66d12d6a6a598a8a696927,0x12d68c3d68a6d96b96a8b9b769eb7d91,0xe1c929d4d292b66d6699b7964912d6a6,0x56956912d27d97d918876d17199840b3,0xb7ebeb769639d3dd9576d7db09395935,0x7903989dd9579d739d9555c4db99b8b9,0x90b1a8d3d086d7891a1a1e036f2d1a49,0x79053b673a5b459543a2879053b673a5,0x1e844496d48484e3d1184484444a4124,0x3955e4b117a4a6d4a117441e840b1e84,0x50be3d759593959393950e5939395959,0x293a6655b563a65b5eb6293939595939,0xb6657603d188433d2917112929847296,0x33d397393922d39395551643d291781e,0x6778aeb6691a53d64071b604b003980b,0x59b28a8a3eb74cb596a612d6f3d8a66a,0x22d454222d600e8a76a88c2d88a6a6a4,0xa66db2d8445959cb22d22d13d22d8acb,0x3a23a603a45450463d6f2d6031b8f3d4,0x5b5612d22d22d5929446342943a44545,0x55eb7188d2d171843e12973d6c929c2d,0x65566765b563904d5d2d5739391e5327,0x1b663d0004b0600396583d5765f4d5eb,0x4d17848440b84412944641b68e2d071a,0x3973922d3922d22d0a390b355bb58441,0xd184844413d12460546643922d22d14d,0x5d117441e840b3e8444b6d4605d18424,0xd5395bb5bb5bb555256045571199d481,0x1e3922d0a39395bb5bb5bb5553922d15,0x3e0b4d5e0393934d22d2b24d3957522d,0x7971a1a34d22d99d400701a22d43b4db,0x294062adb1be3d55a412929444844679,0xa9d1c9c6d1181998419c9a9105d41c91,0x918448419b6d19b96dc91d4de6d44888,0xa0b2bba5ac6dbacbba6bd2d4a76da91a,0x30df6dba6b518ba3b14dbaabbaa6d4ab,0x119e2d10d1986d86466b6b1b42a191b4,0xa0b30a35904dd3d3030390df6d19190,0xd45b0af6d0a050a0a53dc0d0a0a30a5b,0x26935d4296b29e1d81dc9d5944d42944,0x20909676b7235d46956b2981d2a3f092,0x73a2092eb6939d967da66232626b79b2,0x7d4178484444a107447039121265626b,0xa5a3907d70e3980a390a539355365840,0x175ed3a6655d9d6b93a602b544d56395,0x6781845d1171991bb19d9d41d117117d,0xb095395096516e9d1176fb11b9660581,0x4b000398e9d3945d7db0939fa0a39d,0xbbab29b3f226b091a37d6027d761b6fa,0x668b49d9d9b963a66b9eb7b2929b9c9d,0xb6c929c3f294d9d41e293a686ed6c3f6,0x554d65a096ed5935550ed993d42954df,0x4d3a93d6aa893a35d0eebb93a64d5ad9,0x7ed257ed0939391b9629162b3f7aaaa6,0xebb968b493ad9556b9d9b9d929b9a3f5,0x957d8b2929991294b763a8edd9d95d3f,0x681874d1128419d3fa91e19918b298b2,0x1877f1123e16aa8b49eb6969ed4b7b91,0x1edb09db0939db095b69d9eb6b0969d9,0x40891af949796390b77f3974d239593,0x3f2bdb29a91a8aed6f9d28ed361b601a,0xd112c9991eb19c9e911217b21263638e,0x39bed20939831e39832ad83687f1c9be,0x291292912aa33d50b7c9708a29395a5a,0x997f29ced43ad0bfb6c957d292977d8b,0x1c984d1729111eb19c931d7111c9117c,0xd8455d162918429298b29429f3f29129,0x4d4ae92b07d5ba3ad5a94ad54ddb29de,0xe927d0440444c981b0b84d3929bed9a7,0xd51d121ced2119910b65d45b0294f9d4,0x5a3955ada55da65875d1122901da1d93,0x767695b5395a5a84d3970e395a0a3939,0x4f6d9d96f3f6b9eed8b494961ad6566,0x5a5a43d4b5a5935aab55a69d9eb69696,0x4f091aa21e1b987d5a5a55d3965ae9d,0x6d967769d9f9d9f9aa87d1128111aa89,0x5ded687fe1dd955d9d95b99b7979d949,0x69b0d64d09090fd836fed696d98fedd9,0x9e1d5e1d09d95959d935695b69e1db0d,0xd3595ad909d9814f54add9d92ad555d,0x395ad5a5a65d0395afb37d0a53d314fb,0x87d3975d26b70d40d0edb0924f39db09,0x1a85d20aa40d1a1a2baa1a1a891a1a3b,0x9607cbeb68aeb78a8a34f26a8a5adaa,0x6098bb90bb96b76a7b0960968a1fd6b9,0xf3d67609609a7f644f68b9b778696096,0x99944f40b1a91fdc9c9fbc90bc929b2d,0xa7b0926a7b090bb90954fc9fbc9c969c,0x97d1e4cb5909809aa6a54f5baa892096,0x84b97d44d5929874f5b464f45986ad59,0x959096ad81d096b0e098888ad0e09fa8,0x5b388bad35b309aad2b3309888b7f090,0xd429dada9693bb7f298ad4296929d929,0xadda693b6fd1ed8b7d81d64f2b381dea,0x9697b4fd4cb5981d6929dbfdb29882bd,0x995d4c7d43692b5fd459339fd4fad29a,0x1b81d226980b3bead09870d74f35d0e0,0x9888a5d0e095909d7d81d6b09260c34f,0xa9969d9b95938989d7d8a22381d8a220,0x207312de7d89ab30bd226aa5d9999a9c,0x8a28a696a5981d8ab5d596a6a598a48a,0x1b81d0922098a4f8af7d0e09fa8a344d,0xd1b81d5909096a86b099b296a2092209,0x309eb381d6a223323098c4f6ab4f092b,0xf29c2d2981dd95b381d6aafd32bd1b2b,0xd5da9691bb4f48b5de911db29bfdd9e4,0xa696aab81d81d2eb338a698a3b769888,0x95da81d599b6b29da81dab81d81dd5dd,0x8d81d81de5dda9b81da4f81d81df4d3,0x8d81d81dcfd3692bc5d463d1a03591e3,0x7808d6a3bd09870d6a6a35d6a21e0921,0xfafa8a28dfa6a6afa8a597d8a26a608a,0x4f6aeb30e6a597ad6a225959dfd0626a,0x7f5efd413d315f56ac7f596a05f1e59f,0xa4a4bd4a305f4a4fbb5d14a419c9154d,0x36aabdb564f26a60eb38a8affd7638d4,0x74f6baa70d6a21e6a26a21d21d4bd21d,0x94f0c78a8a70d70d6a38dcb370d0b70d,0xfb968b9b778a6b09090e8a098bb90bb,0x8a79b29098a09e7f09ebf8a5bd09090,0xf8a10f0e0959098a8a6b9b298a20962d,0x4a10f1fd15bd1d0dfafa595900f09825,0xa09cbf78a8ac5d20f60e7f0d0d3ebf7d,0x945f8a35f090930fb9cb4b0778a090e8,0x8a8a2fd8a20962d08a7092fd8a0940f0,0x584f8a26a4b08a709860f8a50f0e09fa,0xd0d0900930f6afafa8af5dfa6a6afa8a,0xa8ad09509fafa86bd09d0d09fa090efa,0x9a2da2d81b50f99a2dbb1935f1541d5c,0x26a62d06a0e8a78aa2d8bd41d48d41d0,0xd0f96a80f83f48d83f096a6a7bd53fd,0xa88bdfa09fa70ffa5fd89fa40f0fafad,0x58da9abe9e96bd4461d4db294d9437ff,0x950d50d6b50d00d0da1ed81d1ed06d44,0x6d0980e70d8b3e0968d1ed1ed58dda6,0x359381d6aeb3aad6a2233606240d40d8,0xe919c910ee9cabad4b3ca6af7f36a9bd,0xa2de9e9abd1b3e9e9a2d9bdafd991b0e,0xd50d36a50d50dcad226a6a50d00e6a26,0x67d9fbeb6929d92adb29296a50d50dab,0xca94d69d95a9cab9ca8b4949d9a9d955,0xad09ca4394ddadda569ca6915f81d676,0x9ca42a19bbda94caefdc91e4fcadb29e,0xfdc91c94ab0f97fcaa0fa9a990fd9ca9,0x31d1c9cbd5dc91e9a91a9ca29caa9cbb,0xaa9abd31d58d131dea19531d590f878d,0xbeb19e94e9a0f4a4e91b4888d31d31d8,0xc0fe988d1b36be98bdcfd10d7]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := decSt W_tab 315 [0xe215ae9e1a7,0x386a487e36028,0x380fe116cc0a3,0x386a48bb0de60,0x2d8ffcb669a,0x2dd938ab893,0x2d8ffcb6675,0xe215ea3bea3,0x87ae45fa392,0x386bb762cb209,0x386bb76373daf,0x386ede4bb6436,0x386bb762fc926,0x117f41f9c89bf9,0x3bf130c499788,0x3bf130c49a01a,0x3bf133545fb3f,0x3bf2c4390f758,0x44c1badd9e5a3,0x3bf130c4999f7,0x56d307af679948,0x386bb76a43e29,0x397a8047128b5,0x386bb762ca482,0x386bb762cb1f3,0x386bb762fb927,0x386bb7452cbe3,0x386a487e35d92,0x39d3545940dd4,0x386bb76a43e34,0x386bb762cb23f,0x4793d293b465e,0x386c6ff072169,0x3873be80c3aec,0x39795c05462ee,0x2eb673a0f9d,0x3b69cc5275567,0x386bc4e49a7f2,0x4ba1d4a97415b,0x386bb762cb20b,0x2dda62a6706,0x2dda62a76ef,0x2dda628f355,0x386bb762cb20d,0x2dd9387aed0,0x386bb762cb1f7,0x2efea473a42,0x386bb762ca48d,0x2dda62a6711,0x386c728038520,0x387004e1db567,0x3a5ce03da13d7,0x386c6ff072160,0x3ab66aa6bc2fd,0x118d735ea04123,0x591f0e93a3a,0x2de0e7f09d7,0x2eb673acbd5,0x386bb762d5e37,0x39d3546789f8a,0x3873c11089ea3,0x387f34b87ae31,0x3a642ecdf2d5a,0x121d4e17e6a554,0x386bb762d0a8b,0x39795c0546b80,0x39795e950c6a5,0x397aef79bc2be,0x3b3caad713f51,0x39795c054655d,0x263bdb38afdfca,0x2eb673a182f,0x397a84010522d,0x2eb90367354,0x397ba6dd379f3,0x30253a97dfc,0x2eb673a0f94,0x2eb673a120c,0x2eb67388e72,0x2eb549749ed,0x2efea472cdd,0x1f24d7640929,0x2ddb1671a78,0x2de1d65b7ac,0x3428347e658,0x386bb762caa91,0x39d35459b9248,0x386bb767ff06e,0x2ddb1672315,0x2de1d65c049,0x402c5455bb122,0x3428347eef5,0x386bc4e49b084,0x386bb76373d99,0x2dda62a6f8b,0x2dda62a6991,0x2dda6337efb,0x2dd93923a76,0x386bb76373d9d,0x2efea51c5e8,0x3b69cee23b91e,0x4c697e28403aad,0x3d8499671c7,0x386eebcd8679d,0x386bc4e49aa61,0x11804be57bcbb6,0x4ba1d7393a512,0x4ba3681dea12b,0x5ed91631ea3ff,0x18bb8a258f78fe9,0x388df6869d2a8,0x386bbb1cbcded,0x386bbb1cbd065,0x386bbb1ca4ccb,0x386bb762ca4cd,0x386ede4bb643a,0x39d7ea26c147c,0x388df9166366a,0x386ef8075b818,0x5f335bb8733d7,0x386ede4bb6420,0x2ddcf26cab0,0x2ddcf26cd28,0x2ddcf25498e,0x386ede4bb6483,0x2dd9387a190,0x386ede4bb6424,0x32258d5ec6f,0x3de1a111c89f6,0x3149b90c366,0x39bdb464477,0x386c269573e7e,0x386c2695740f6,0x386c256b478d7,0x41c415209cec3,0x3de334863e9d1,0x324b650a39b,0x314b00ef547,0x470e01960640d,0x39befc47658,0x3a5c27aff96e3,0x2f6dd71c6c9,0x2f6dd71c941,0x2f6dd7045a7,0x3a5c27aff96fd,0x2f6cacf0122,0x2efea472cfd,0x386bb7647e2b4,0x2dda63b0e7f,0x386bb762fae14,0x386bb7452c0d0,0x117f41f9c880e7,0x386bb7647e2b6,0x386bb8aac576e,0x2dda63b0e81,0x2dda62a6703,0x386bb762ca6e2,0x2dda62a6bdc,0x2dda628e842,0x2dd9387a3bd,0x2efea472f2f,0xe38491f875d,0x386bb762ca4a4,0x2efea472cde,0x39d3545940537,0x386bb762fb0c2,0x386bb762fb0b1,0x2efea4a38fc,0x2dda62a6999,0x2dda62bf1ea,0x2dd938aad65,0x386bb762fb08c,0x2efea4a38d7,0xe3849229105,0x2dda628e5dd,0x2dd91adbee7,0x2efe86d4a59,0xe384745a287,0x117f41f9c8a0e5,0x2dda805d328,0x2dd9387a1e9,0x2d8fbfdfab2,0xe215ad652e0,0x117f41f9c885d3,0x2efea7619c4,0x2efea472d04,0x24b21886e826,0x386a5729d0fc0,0x2dd94466405,0x2de7c677ae5,0xe22458ff034,0x387853067a34b,0x2ec0b2b9e9a,0x2de4a1bfe91,0x2de4a1bf5f6,0x2de4a1bf86e,0xf02035a83bf,0x3bf0e621d166a,0x30b6c711746,0x37e0a93a629,0x30b6c669b89,0x30b6c69a2bd,0x30b6a8cb579,0x468b351006d0,0x386eb99e372c5,0x479387f0ec540,0x397911627e1d0,0x3b6981afad449,0x386a487e36d8f,0x386a487f4150a,0x386a48badef92,0x386a240d5fe20,0x2eb5497675b,0x2eb52bd814b,0x1f0de91ad236,0x3048be942f3,0x386a494edea4c,0x2dd939257e4,0x2dd9eb8557a,0x3048bdec736,0x3048be1ce6a,0x3e14ededc4af,0x386bdc10495f1,0x386a48bc18345,0x386a240e991d3,0x11630ac5b1e3e6,0x386bdc104b363,0x2dd93af012f,0x2dd91d213eb,0xe215afa893a,0x2dd958bf0e7,0xe215eb46636,0xe1f13dc738a,0x3bf1333690dfc,0x3bf0e621d16a0,0x3bf0eb7cca3ac,0x3bf12f9a6d1d6,0x3bf12f9a6df47,0x3bf12f9a9e67b,0x3bf12f7ccf937]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelNA s17_T 7 s17_d_7_1 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 2412 [0x906dab3bd0b51d54f10e51dca1ea2d99,0xd59ffd81d6d0f769c0f51d98d51d09a,0xa8a78a766a50d62d0708f7681d603065,0xa6a266a50d78d50d350d6a5b7d26a6a8,0xfcbd47f096a6a1ed47f7fd226a6a4b06,0x7d1a21ddbdfb0621d1ed0f95b6adbd47,0x6a21e6a26ae0f21d88d21d38a21d21dc,0xfe0fa3d98da3d098a68da3d8fd3baa6a,0x18d40d95daa1a40d3b8980d0e37f8937,0x9a0df9bb095949e0d5940d2bc0f8b5b3,0xda33093b098b498b3bb091bcb4b00090,0x916d29a8d0923a5622094b093bcb4b00,0x295b33a880cd3af0f3a23a3a33a8ebd0,0xd88811f09b1d99b1df0f2955f09b3d69,0x92b16d09693a882b11f093a2da3a3ab1,0x4bb9ca51ffb42da8d090981b1b21f1e0,0x1d3f1d71fd1d1b0b1b31f09d1dd1d01f,0xd8dd9556fbd6969f1d0b0b1b65f0989f,0x8df8d29b2d9092fbd62d9783cdd9d958,0xa59593a224cd6003cd3291129f8d622d,0x3a5b542963a5b459543a28790559f973,0x3a445543a23a4053a5443a429d95293a,0x2913a81f3a81f29290909cb095434294,0x90d90927904495218f7908b9b7604b07,0xa597d5aa47d8892604b03659318f7b07,0x5f43a53a3a85f55575f3a23a60575753,0x8a5f3a28f7905523a673a745926ad3a9,0xa243a597ad3a28f790405523a886cd3a,0x1f3a7cd2a5f3a95fa1f05991f1e3a623,0x9d597cd45cd4475f48484344343a88b,0x9d593a23a603a564f3a35765689cd448,0xf56cd59595539550cd5559353aacd550,0x1f544247905466473446d595536d59b1,0x401cd595b459079359bcd455459c1f50,0x74f0e3a23a3accd459acd45b45b85f60,0xad9fbf58846d3a9cd59aabb3a23a270d,0xd95e1f3a23ad90d977d9555d9d97d973,0x9ebb968b495467b29b93a29293aecdd9,0x3a287905593b67473a595b43a429d952,0x40ecdfcd375fd9d84291e1f3a5b45954,0xdd3a23a505771e57573a50dd5576b760,0x5552ddebb93a4b0553a2fd53a19d5551,0x3a23a4b0575753a584f54b04b073a56d,0xdb1d09b3d4dd098ad09553af1f5553dd,0x5b1d88829d09b1d99b1dbb190b2dd11d,0x53a7dd5529d093a23a503a53fd3a5575,0x57095098dd555dd1e0950a5550950e09,0x1d12f556dd09d1d55d1d54fdeb54b055,0xd56d019df1dfa5fdf1d0f922f4b00f9d,0x938898940d79349d9f1d88802f0989f1,0x2f55909594942f593352932f37956f97,0xa292969609cb0942f32930932f55b334,0x8f3a48d1d29b99ddd1db96b090952f53,0x298b2962f292999b7f29b9699ddd5f86,0xd88872f09b1d419b1db1d99b1d5cdc91,0x82b72f093a4b05523a3a26fd3a3a76b1,0x909593096cdab5096b09096b0952f3a8,0x2998f8b49d9b9678b7b290981b1b78f0,0x4979d1d1b0b1b82f090ed1dc5fd1d94f,0x1df1d3f1d6043899adf1d497992f8b49,0x2ed33359360f9492f1d0b0b1b39d09f,0xed33d95a8f33092ed3498b33498b3556,0x9d2933529b9793db3b33b3567469d332,0xb39b8b492b1cfb4b05057a192919a8f6,0x603a623a23a3aad3a60a2f49b8f23498,0x32edb8f602ed3333a88c8f3a26f3a23a,0x69d3332ed338836f092ed3498b33498b,0xad3c2f69d1cf33866fb9793369d62a2f,0x9b1d66f1936fb1d26fc91b1d3e976f3b,0xb2f046f3a50dcad3a3a26b1d888d2f39,0x9c8f5adb5b3f2f33f2f3a882bd2f323a,0xaac1c623e9c2f35b32b1b86f3095b330,0xe2f356fd1d0cfd1de9a7db9d1d2cf49c,0x89f1df1d60f1d335938b333d1d1b1b1b,0x9d95429a8deb6912d46f1d3cf31be8f3,0x69dadda5bdd42969529c2f9dd29d9b96,0xd41e2929fdb29a9d429ead09bdd69cdd,0x9f429cddb6f2976f62f29a6f8b29a94d,0xb1d429803f09b1d2929b1d4296929693,0x3f3b31db6fda859f1c909dc9149f0bc9,0xa9cdda9a969888ddd529d2f172fea190,0x692986f9a78f4ae95dd36d54dba4cf2b,0x6dd40e298b29429db0bc929823fa9ddd,0xb02f41b43443444843f4a913f2929e2f,0x9f09b1db1d99b1db1dd6f40bedd3294d,0x60b80b69f9b2901da1d9cd93d109b3d3,0x593a53549f323a56733a1e3495933d1f,0x5b7d3a7653a5079f4b0505cf76006e6f,0xa4b03a47f7fd3a263a5559f3e6f23a3a,0xf5e5f50ab8d89f4e53a88bbc6f093a23,0xfad99f5254b055da576863f5ddd695f8,0xdd0f9acd4b00f98f6f513f5b509fc8d5,0xa1b0bbbedd351a06f26d21dc7d6cf06f,0xb0bbb69f0953baaa3d8fd3a20e3a23a3,0xd9849dd95cdd29f2f52f5955d916dd90,0xd5db296919f552cdd9d909d95935eb69,0xc0dadd8dd5a0a41f49d3349d5933380e,0xd64d3959d090959d2e090b6b9b23f369,0x29452929bdd0986b9b33f09870d40d46,0x679b29c9f4d952929ac1cd95451fd929,0xcf4979d1d4d952909d1d54298b49d929,0xb4bf6f432912f61fe9489494d4603447,0xcd51d9fd889cac9faa20951d1ed1db93,0xd60371f3338898980d2b4bab43f9b29b,0x9597981b7cf330b53f8992f5f1c8b3fc,0xd891ef1d459fdd45989f1df1d60f1d35,0xb3babd6f5b3aa1a40d95d8980d6f1cf1,0x419491b440b81e4191b1e429426b2001,0x5930a30a0a3b0d3980a3db39f1c48f1c,0xd23d895bb989af1c30a0a8f1c8b3090a,0xaaaa9f1c4980d22aa2b809aa8980d2a0,0x4023790891e0759793009593d989af1c,0xcf0b98900890007009e0dd0dbf1c0330,0xf492a4e944170c48cf44842948905508,0xcf490250d00505f950d6070acf44e99c,0xbf1caa209a0d3b895bb98989ff1c0559,0xf089e0d2e0498940d40d8acf1b098989,0x89202c8960b491e8959f989e0dccf0bc,0x2c29bcf292a2a4cb29792989888302c,0x1bd9f049402c4b00600f9f298d9f4493,0x90df590be9f3492bccf593b0d33fcff9,0x2c5949d9a0d80bf9f0b49a0daa8980e8,0x199949dbb979d02c4979028b498979d0,0x1b41b41b48429479459095936b220444,0x490a0a80a3930a2e31af40af1b4491b4,0xbaaaa23dbf1c2baa21e8922af80a0af3,0xd89e0d8900e0dd0d1e0aa2afaa1af0b0,0xb1db19f902dbcf0f989e0dd0d03af0d0,0x93f191df19190193af191999198cf190,0xf0a0a1df0a00e0accf090a0a50a0a095,0xe93df45be9470c3af42aa9442947942d,0x950d3df04950d570cf950d0006004df4,0xd40d84df0b0baaa0d8b098981e895dff,0x4f9f8980de9f359d9f0f94943b69d9a0,0x3df1199cf19db19f9eaeb0b1191b441b,0x1ce959e9594ae96be95af194af190419,0xe93f996afe94af1b34e92b0af4be98f,0xa1d8943bfbacf51d9f1c180dfb80d02d,0x300a0aecf390a5a0a50a0ada5a1d85af,0xbff1caaaa2aa6df6df26df7af0a4af0a,0x8b0940d0e2df09aa0b5afaa8905dfaaa,0x91b0940d86af3bab32af40d0dfaf1c3b,0x302a898b49bb0]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := decSt W_tab 315 [0x3bf131777270f,0x30b703a1338,0x3bf12f9a6d7e5,0x3bf12f7d47dab,0x3bf12f9fa1dc2,0x3bf1317772fac,0x30b703a1bd5,0x30b6cac29a4,0x3bf12f9b16aed,0x30b7021e247,0x30b7021dc4d,0x30b702af1b7,0x37e0ad94919,0x3bf0eb7cca3a3,0x30b6cac2109,0x30b6cac2381,0x468b8abf8420,0x3bf2c30ee3199,0x30b84a00b8b,0x30b84a00e03,0x30b849e8a69,0x577b9e763a0ff,0x4710bb8fa84,0x44c1b9b371fe4,0x37e0e4f01bc,0x37e0e4f0434,0x37e0e4d809a,0x44c1b9b372068,0x2dd9387a1b1,0x3bf130e2684c0,0x3bf12f9a9db68,0x3bf12f7ccee24,0x56d2f0c11e4743,0x3bf130e2684c2,0x30b7021de98,0x30b70205afe,0x468fcc99b4b1,0x30b702364a6,0x468fcc9cbe59,0x468fcabfcfdb,0x386a51b0d80be,0x386eb9a5b0c6e,0x3895fb503ddaa,0x386a51b0d8082,0x386a51b0d8df3,0x386a487e35ea7,0x3875755aeede7,0x381b32642c1d4,0x386a51b0d806a,0x2dd93ff3aee,0x386a51b0d806b,0x2de24d7eb98,0x386a62b0cd0a9,0x386eb98099a7b,0x2ddcd485c9e,0x397911627e20e,0x386a487e3b9d9,0x386a487f46154,0x386a48bae3bdc,0x380fe116a1e57,0x386eb99e372fb,0x4793d505abcd2,0x386c7262516c5,0x397d82827f6fa,0x3b69cec454ac3,0x386eb99e372c7,0x386eb99e38038,0x386eb99e6876c,0x386eb98099a28,0x386a487e35e08,0x3d8713783dcbb,0x2ddafa9f8c2,0x39795e773d962,0x2eb8e598611,0x3048fc8f4dc,0x386edd5d57b29,0x386eb99e372af,0x2ddcd49dd6d,0x2ddcd49dfe5,0x2ddcd485c4b,0x2dd9387a1bd,0x386eb99e372b3,0x3200dfdfafe,0x386a6c78aaaa5,0x387be7f7e3754,0x2de78ada067,0x479387f0ec576,0x3a2b812bd6f,0x397911627e206,0x3b6981afad47f,0x386a487e3b001,0x386a487f4577c,0x386a48bae3204,0x386a240d64092,0x47938d4be5282,0x4793d169880ac,0x4793d16988e1d,0x4793d169b9551,0x4793d14bea80d,0x386a487e35dd6,0x386c6ec645bfd,0x2dd9387a18b,0x386a487e35d9b,0x386c6ec645bb7,0x386c6ec646928,0x386c6ea8a8318,0x386a487e35db1,0x3ab4fbc227c0b,0x386a487e35e6f,0x386a487e35dc5,0x397916bd76f12,0x39795adb19d3c,0x39795adb1aaad,0x39795abd7c49d,0x397911627e2b1,0x397911627e207,0x397921919a069,0x397911627e1d2,0x2eb549749eb,0x397911627e1ba,0x2eb5497575c,0x397911627e1bb,0x2eb52bd714c,0x2d8fbfde5eb,0x3881c7c13e26d,0x2dec511213a,0x387550cb0d506,0x2de22fc7f80,0x387fc6444ae3f,0x386a4dd92eadf,0x386a4dd92f850,0x386a4dd95ff84,0x386a487e35e56,0x386a487e35db8,0x3b69cb2848fb5,0x3b69cb2849d26,0x3b69cb287a45a,0x3b69cb0aab716,0x386a5b78b5a6f,0x3882111c3c54f,0x11630ac59e52b8,0xe215ad63e04,0x386a48badf208,0x386a240d60096,0x380fe1169d483,0x386a5b78b5a7e,0x386a487e370cd,0x3882111c3c55e,0x2dec8cafbc0,0x386a487e370ce,0x606f425e2a4bb,0xe215ad65079,0x2dd938ac85f,0x386a487e36fee,0x2dd91addb1b,0x386a487e36ff1,0x2d8fbfdf83c,0x386a4a968f77c,0x386bdc10495e4,0x386a48badd480,0x386a240d5e30e,0x380fe1169b6fb,0x386a4a96904fc,0x386a487f3fa1a,0x386bdc104a364,0x2dda807543a,0x386a487f3fa28,0x3cfff87eb6389,0xe215ae6da84,0x2dd939b526a,0x386a487f3f9f9,0x2dd91be6526,0x386a487f3f9fc,0x2d8fc0e8247,0x386a48badd6f5,0x2dd95784222,0x386a48badd6f8,0x2d8ffc85f43,0x386a487e35df3,0x2dd9387a1a8,0x386a487e35d8a,0x2dd9387aec8,0x380fe1169b836,0x386a240d5e4c3,0x2dd91adbf48,0x386a240d5e45a,0x2dd91be6672,0x386a240d5e4af,0x386a240d5e44c,0x2d6b4f06c97,0x2d935bb8c2e,0x2dd94b4eaa6,0x2dd9387a25f,0x2da6eb74021,0x4a12bb46d22,0x3c32fb596,0x386a5c0dbfcb5,0x2dd9485fb1d,0x380ff2c85ef30,0x2dd9485fb1f,0x2d8fce3fd8c,0x386c6ec6ef4f1,0x387003b7aefcb,0x386c6ec645bf5,0x386c6ec648926,0x386c6ea8aa316,0x118d5c70571a2f,0x386a487e37dd4,0x2eb549749f6,0x2dd93923a7f,0x2f6cacf012b,0x386a487e37dcc,0x2dd9387a183,0x386a487e37d76,0x2dd9387ceb4,0x2dd938ad5e8,0x2dd91ade8a4,0x2d8fbfe05c5,0xe215ad65df3,0x386c6ece50d6c,0x2ddaf7b71d4,0x397b37aa8dfe1,0x2eb708ab1e3,0x2eb708930c1,0x386c6ec6ef4ce,0x2ddaf7b11da,0x2ddaf84214a,0x2dd93923a95,0x2fb60897d1d,0x387dc6868e216,0x386c736eaef3a,0x386c736e96e18,0x386c6ec645c01,0x387003b7af006,0x387dc96fc0da1,0x2de90e72de6,0x24fd9f7e96,0x387003b7aefa8,0x2ddde0e34c8,0x2ddde0cb3a6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelNA s17_T 7 s17_d_7_2 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 2314 [0xd0d9b12c0007073e079a12c49d909070,0xdb160d2984c12c8b62d0d12c0c12c291,0x72e0f9e12c05090707070fa5fa595593,0x2e08b62d0122c0022c291d05f12c0070,0xd022c0192b0bcf0f989e0dfa007df895,0xd60d88df09972d72d60d41d7dfdb160,0x62d00b8df0291d0583f00060700072d6,0x89df00992d92dfa5fa0accf095fafa8b,0xdf59598bdf2e59896f90b495992dfafa,0xdf7a2a7df7aea4919a22c2a49922c89d,0xd08af49cdf4b00600edf7a4a2a8af49b,0xca0d0b898edf49a0daa81e89d22cf921,0xd7ae92a2a72d7a1ea4919f22c2a49e22,0x91df950d000620072d7a2a8fdf2b9972,0xd92d5939b0d333593391d4b00bfdf492,0x3b9202c598969d5992d59389af495992,0x95332cb97969ddbb9d9b90e5956759d9,0x297a8b292999302c29b9497969dd9595,0x72d49972d99332ca9bdf72dc917a298b,0x91d02402cf976f972d632c7a8432c794,0x832cf91b432c79f991d6b291d25dacdf,0x9392d392dab55992d309dcf69595991d,0xb93ed797992d932c590b532c795992d5,0xeba0d3ed602c5b80d79a0db9eb69673b,0xf93cb29a0da0d80b632c5b80d3edddf,0xa0ea1c9eae92a29f9f8980de9f359d9f,0x32ceaeaa32c02912bfdfea31d8af019e,0x2c384a2bbb9df4a0b4a36b4a3eb4a4ab,0xfb8957ffb8972d9972d72dc32c4a4aa3,0xda5fb01d01d8b32ceb290b51dedf01d1,0xdb0da32c30393b232c0aecfb0d55ab0d,0xda3dd22caafcf20e91d291d91dd32cb0,0xf090e5b0970d92d80d80d0bb32c89080,0x6209270d70d8c32cab370d6b70d40d0d,0x9c9a9118b0bc9299914b761a39171765,0x95b69d9eb6969d91c9e32c112199841,0xc26a6a395a5a39e32c2db09395930edb,0x2c7b09888142c0e09042c260cf32cf32,0xbb093b0911d542cd90b8142cca69d904,0x42cb1d69d9890b542c23a042c52642c5,0x25f1d8342cb96b09942c8b3a8142cb98,0xcd9d95b42c3a3aebeb77d9555d97a42c,0x3a5567575592d7d57908b49d9573ac42,0x95f42cd02c893ae42c555d42c3a28790,0x9260cd95052c2ed2ed3b4949d949d95d,0x1b42c8b29152c2999a5db9691ed92edd,0x52c09b1d99b1d419b1d052cb1dd42cc9,0xc093a23a4b03a5520bd3a5765b1d8882,0x3095d956b0e09d909098b3a652c55252,0x9d9678bb909752cd95352c09096b0959,0x95452c09d1dd1dd955d91bd7b298b49d,0x79260c952c8b49260c49bb09d1d852cd,0x888552c5b30ef1d60c42c389e7df1d49,0xebd0b49d936009ebd5b3d9326b200f1d,0x6498959f98989888b52c8989a52c8989,0x1d542c60a52c8911d88f52c898911d89,0x59162c091bd52c1bc52c02db52c49791,0xfbd8b9b77869eb777642c288f52c4979,0xc696a42cb9b96a6a8462c6a8262c1e6a,0xd9462c5862c69c9362cb42c1762c6662,0xb9011d2b62c6aafc42c0a62cd95962c6,0x1b40b17908b496d62c79c62c490dbb92,0xf62c007902279011d0e62c280a593394,0x4372c7905366272c72184172c2072c79,0x8772c284184672c218472c1121e1f0f8,0x35b72c3518baf11218419d42c4a1e124,0x93b472c22e3980a3939539c72c350cd5,0xcd1ae42c3b6001a1a8911d07939d72c3,0x62c678bb9091ad72c1a3b572c21a3b41,0x89082c098e72c0bb9098b493b096b09c,0x89382c098182c0bb90909d62c4969009,0xc07ae72c192b182c49482c692eb60009,0xc7933b69f42cb93b3742c89282cf9f72,0x2765933782c69f950d054e92a052c682,0x29b97b299999982c3b0969d9882c172c,0x2c18489b82c09caf248caf298b94297b,0x7d9098092ca2df82c88d82cb1dc82c27,0x392cca292c09d950efb9b8b4949d9556,0x92c8b2999372c55f1e99592c93f492c8,0x2c129911111f1692c4b05da211176886,0x5099ac92c69d921feb69b92c69d91899,0x2b992c0b8999a9a472c0e9a792c593ab,0x92c3608910d10de92c49798b49499b9a,0x4b7610d1ba92c10d4b990e10d65f44b2,0x2c091caf2982c89a8db969d9882c672c,0x2c880a2cb1df92c772c991c9441b9ab8,0xfb762cb9a9842ca984a2c99a9152c82a,0xcaaa2c0988a2ccacab986a2cca682cca,0x3a2c8b29998b29da2c41b4198ba2c72d,0x9252c31d24b8a2c22e848ea2c8b29294,0x52ca99a2ca92b2cd1d180b2c12991ea1,0xaf4ae9e32cba09fa2c099aa93b2c2cd3,0xd5b2c1b44191b49a2b0b2c0b8999a9ab,0xd4b9910d552c7beb19894aa2c8910d10,0x97b2cda5b8d5da6b2cda510d1b1b2c10,0xf9396b0b2c992c0920e39b0d0a393953,0x8921a1a26d652c21d1a061a0bb1a4b00,0x57979d91b09d967d911d1a5b1b2ca92c,0x6dd9b911db909099b2c0952b2cd90909,0x2c862c942c8bb909ab2c0916db9b9691,0x2c09bb2c096b2cb92cca0909782c09b7,0x55959d935d909cb2c41f752c3bb2c39b,0x96b09eb2c6b0909db2c53b2c09d90909,0xa2c0909c72c1e096b0909fb2c6b096b0,0x1c2c3595933593593097b7b2cc92c099,0xb2cd92c3b090ec0d5a0a0c2c3db2cc0d,0x8989a62c898971f952c3498960c0d2b4,0xa98429129eb7297891c2c21a5b2ce92c,0x298b49eb696772984db2917129129429,0x60001a30594979084a912971841a917b,0x448444a94124790569671a34047891a3,0x17441e840b1e841e8444a948484a9118,0x18b49eb6911a91671a9171e17a4a9a91,0x1a91e1a984192c2c02a12c2cab7111b9,0xfb192a191b413c2ca91e1998419a9a91,0x926b790de919190119e91910d193c2c4,0x5d97a916d96c92976968a8a4c2c227b0,0xa8a8a568a26a790736778a6a8a8092d9,0x8a58ab96a4b07096b76a67c2c685c2c6,0x8d6b96a64923626a8ac2c8a88c2c6a8a,0xb9b769eb76fb66a6ec2c68cc2c66a66d,0xfb688880d2c62b1b5c2ce8dc9b9fc2c8,0xd2c62b1b6c2c99362c40b1a9a91d966,0x6a62b2b1d2c66526a6078a666768883b,0xd2c62b1b7c2c5a09462c593695eb69db,0x6bc2c3cd689aaf0360eb64979881b2b2,0xcd1b8892090920e9bb90bad2c62b3d2c,0x111dd2ceae915f98bd2c6a2b4d2c66a4,0x4ed2cc946c2cb5d164581c9c9e917184,0x7598751c9c9fd2c1711840b10b111c9,0xe2c395955fd2c7395395959557c2c52,0x1bb0b2e18882e2cd9d9c2cf7d161e2c5,0xa535ac2c527096b096951886e2c17199,0x66076096ae2c6099e2c556e2c70e0950,0xd04b00600396557e2c765eb655a4f5b9,0x74c2c1b69e2c08e2c761a1a006bc2cc5,0xc22aa39fbb969cb5a090969c91e162eb,0x3a2929de2c223a23abe2cce2c6a6abe2,0xc3a29ebb968bcb297b29b93a467b29b9,0x2e6ae2668ce2cf8d2bd092223a429ee2,0x185f2c294f2c666881f2c09228fe2c79,0x9199189f2c2986bfe2c199129362cb4f,0xef2c188bf2c120f2c1c940b2e1992e19,0x9395b6b1e09ee2c462c3920926b0909,0x9ff2c3939bf2c21f2c4b5a59309]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := decSt W_tab 315 [0x387003b7af00a,0x2dd9387a18f,0x334af9577f7,0x3a5cdf1374e18,0x2f6e6c26918,0x2f6e6c0e7f6,0x386c6ec7f9c61,0x386c700e28d80,0x2ddaf8bb0ce,0x386c6ec645bda,0x2dd9387a168,0x387de974d6b79,0x386c6ec645bb4,0x386c6ec676549,0x386c6ea8a7805,0x386a487e3529e,0x3ab4fbc2270f8,0x118d5c7056ef1e,0x2ddaf7b1f63,0x386c700e40ea3,0x2ddaf8bb0d0,0x386c6ec645e50,0x2dd9387a3de,0x2de92c41b2b,0x386c6ec645e2a,0x386c6ec645b9f,0x2ddaf7b0e2b,0x2ddaf798a91,0x2dd9387a3dc,0x2fb607ee664,0xe43bf573e92,0x26c65300d,0x2ddaf7c9439,0x2ddaf79882c,0x2dd91adbf06,0x2fb5ea5018e,0xe43bd7d59bc,0x2dd93886ea8,0xe215ad67905,0x26c655391,0x32cc8f15565d,0x2dd9499a9e4,0x2dee2de744a,0x388058fa473fa,0x2deb26fdc9e,0x386a5f14c1583,0x386a2db662834,0x2dd94ad58a9,0x386bdc104fbfc,0x2dd922b682e,0x2dee4bce2ad,0x2dd93880262,0x2dd91ae1c52,0xe215ad691a1,0x39795adbc3653,0x2eb5852ae19,0x2eb585bbd89,0x2ebe40c281b,0x397916bd76f09,0x2eb54dcecdb,0x1f0e3eca4f86,0x2ebbb0fc459,0x314a6af2efe,0x280ef7c15,0x397aee4f8fcff,0x2eb6cd0d75d,0x2eb6ccf563b,0x3dc0ae4acd3,0x3394900b67c,0x29eb53aaf,0x3b3ca9ace7992,0x30244c213e6,0x30244c092c4,0x39795c2315026,0x39795adb4a6ce,0x39795abd7b98a,0x263bc44a668dc5,0x2eb5852bba2,0x39795c2315028,0x2eb54974c79,0x2dd9387a413,0x2eb5852aa6a,0x2eb585126d0,0x1f1280a48017,0x2eb58543078,0x1f127eca9b41,0x2eca5cc8b53,0x2eb5497ab08,0x2eb52bdc4f8,0x1f0de91b15e3,0x2eb54a1e302,0x25f5ab936,0x2eb54a1e303,0x25f63c8a6,0x2507c5eb5,0x2ecba4abd34,0x397921919a060,0x2eb5569bb70,0x1f0eec0c80dd,0x2ec0ee57920,0x3029859da5,0x3979157593d28,0x2eb54cc4548,0x3dc16123c65,0x339542e460e,0x29ebe5045,0x397ba5b30b434,0x2eb762179ac,0x2eb761ff88a,0x3dc28b38103,0x33966cf8aac,0x29ecd743f,0x3024106b83d,0x271fbf537,0x3024106b83e,0x271fa7415,0x25071c5a0,0x3979137ad7bb5,0x2eb54b28a95,0x25f5ac6bd,0x397aa4f491a1d,0x2eb6916fcd5,0x2eb549749e8,0x2eb549a537d,0x397911627d6a8,0x2eb52bd6639,0x2d8fbfddad8,0x1f0de91ab724,0x2eb54b2881f,0x25f5ac6bf,0x2eb54974c6b,0x2eb6916fcd7,0x2eb54974cb9,0x2eb54974c5e,0x2eb549749d3,0x25f5ab587,0x2eb54974c4a,0x25f5931ed,0x25071c7fc,0x193ce13644,0x25f5ab349,0x2eb549a55f2,0x25f5c3b95,0x25074d1a4,0x2eb549749e5,0x2eb54974a09,0x1f0de91ab85f,0x2eb52bd6785,0x2eb52bd67a9,0x24e97e326,0x193b07516e,0x6e447f5e3,0x386a4ef7e7d35,0x2dd93dae496,0x2dd9387a1b5,0x386a4ee574223,0x2ddf821ad50,0x2d96271ca71,0x386c9373c4d42,0x2dd9387a15f,0x3048fb23ee5,0x386c9373c4d10,0x2ddb157f680,0x2ddb156755e,0x2dd9387a14d,0x2fdab56d55f,0x2ddb156758f,0x2de1d7df13c,0x42e915ada47,0x2ddb156755d,0x254455a97,0x2ddb156757d,0x2542ba004,0x26e409992,0x34270a52099,0x2a625e88b,0x2a6246769,0x386a487eae22c,0xc8500f51ae54,0x3b69cb28495c4,0x386a4ccce936c,0x2dd93bfa3d2,0x386a4a97390a2,0x2dd93a2e814,0x386a24a15ddca,0x380fe1aa9b1b7,0x2dd93bfa3d4,0x2dd93a2e816,0x386a487eae484,0x386bdc1049c02,0x3cfff87eb5c27,0x386a487eae463,0x2dd91b54f90,0x2d8fc056cb1,0x380fe1aa9b2f2,0x2d6be306753,0x250a0bb0a,0x386a4ef7e85d2,0x3874e2c7c4cae,0x6eb6da6d2ea22,0x3b69cb2d7dba1,0x386a4ee61db51,0x2dd93daed33,0x386a4ee61dbd9,0x2dd93923ae4,0x386a4ee61db52,0x2ddf82c467f,0x2d9627c63a0,0x386c93746e671,0x2dd93923a8e,0x3048fb24782,0x386c93746e63f,0x2ddb157ff1d,0x2ddb1610e8d,0x2dd93923a7c,0x2fdab616e8e,0x2ddb1610ebe,0x2de1d7df9d9,0x42e915ae2e4,0x2ddb1610e8c,0x254456334,0x2ddb1610eac,0x254363933,0x26e4b32c1,0x402c532c37bf5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelNA s17_T 7 s17_d_7_3 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 4335 [0xa8b9b7b95b6983f7b29cb2f2c3939626,0x103c3939cf2c23f2ccbaa5e39c4f396a,0x1a01a3b4aafd4f1b6f94979203c6639,0x303c61a0bff2c6df2c21a1a01a0361b6,0xb1c92e1c98503cc9fe2cc9dc2cafd168,0x32332803c1c9c9703c12990f2c1c9eb0,0x39703c2091f2c4b833093935aec2c392,0x29a973d29903c2929bfd129903c5b339,0x2cd92d977d9555d97762c29d9eb69529,0x692976291bf97698a03ceb695e4fdb4f,0x6403c1e2c41e297b297979299b77290e,0x76f2c629d96f03c2ab2de03c48c03c29,0x3c5a113c69c95d2cd5d6c03c5013cc9,0x3ce5d83dd960bc9c3d654d6d2cd2dd9d,0xd1aa1bb03caa47d2ccfde2d64a03c621,0x13cc9a9fbc9fbc9c929313c93d8d2c3b,0x9c911a98613cc9c9513cfb6c97f2c414,0xc11c13c3b8dd2cb13c188813c29313cc,0xc9ea1a988cb113ce13cd9bb8f2c41d13,0x98b297a42929112929a9db290bc9813c,0x3c48223c2929603c4e2c40b713c0bc92,0xdaffb6c9998523cc942a19c95e2cc942,0x629d96af2ca13cc929923cc9823cc9c9,0x1c92be13c1a23cc91a911a9129b2da91,0xcb513c11a9a91a91c9c9b23c71e1eb0b,0x8b23c691703c9abf2c4ae95bfd2ce92b,0x1dc9f13cc9abc940b1c9fbc90d2c2988,0xc9c9f23cc9c23cfb81c930d7e2cc9c93,0xf2c90d8e2ce919c94023cc9ea1b4033c,0xb1b9b613c119911133cc9d23c5b01c9d,0x3222660660600b8e23c12101da1d1e12,0xeb2755769226633a23c013c605e26633,0x9ab5b23ceb73953950a59d2c39335695,0xd98bef2c59553862cd9d952d9d97d973,0xed909d959369d9433cd98233cd95113c,0x330233c592e339ab5c23c669391e5390,0x5a5ad23c0cb5aff2c9e2c5aad2c04d30,0x393964dbd2c39209092333c1e092533c,0x29eb70e29629533c3939e23c2870d40d,0x6433c629296ae2c6b9633c8b49496769,0x8dcbaa892db09aa733caa1efbb9733c,0x661aa62c6633306aa3939f23c261e39,0x3870033c213c6203c61a330833c60796,0x8d1a2baa933c1aaa1a890e1a933c1b66,0x19b7297aa533c1a133c201a1aaacd2c1,0x5935db384a33c2917129129429a98429,0x98bf937b393b0d39a33c730939330e39,0x2ae9e917199840b10b2e1ea29b33c29e,0x998419fba9841ea110b1a33ce9b0d311,0x9e96be919dd2cea1b33c12ac33c11fb1,0x795930d4bba1b314bba4bba4be9c33ce,0x94e33c0d959040b9d33c8b49d9000769,0x4f33c1b4791b41b440b81e41b4179467,0x790a0a0e80a090a0e59335596959043c,0x33c09892a0d23d23db9143c80af33c0a,0x3d043ccb79a0da0d80da0daa22a0d89e,0x19343cbb19bb0b1604b0243ca0d143c2,0x1919443c1799111bb19bb0b1e1bb19bb,0x443c7091e3935fa0afa0adb095fa5391,0x43c790597900707d62c03000390a0a39,0xc4c97a419190743c496643c045904025,0x9289eaf19fb191949197a10e0b119843,0xa0b2baaeaf0baaaa2aa643c89c70c898,0x4a43c040279792200430070791d2e0a,0xb43c279079202ab33e070043053091d,0xc31e08c43cab39e08900d533e000d303,0x4c9c43c7a1b40b1790f43c4964b89e43,0x2b9917a19d43c19b43c0b1e17a19053c,0xe393380aa43c339335933311919153c1,0x9000b90b9091d0003959339153c49590,0x959091d7b0253c029b9790dbb907b296,0xdbb90b9d959592e0b90b91e029353c0d,0xdd9553c3e000dd90590453cb97979590,0xd853cd91e08653cd9bbf00dde000d00,0x99653c99429197a0b84953c0790600d0,0x97a0b111991991184b53c297a19a53c4,0x9c53c1798411849919b4a753c19453c1,0x93939253c0a80a39596959690e4b1191,0x3c795959390e5933933939309db09595,0xa8604b02ac977908b49d94390a5939c5,0x82bbb4af33c4a0af14d80a5935beb19e,0xa4c944c94294401d043c01d1af1aa47d,0xb44f53c44e53cfb6a53c4c944c9d53c2,0x194940e1b44848163c44faf1b4441b41,0x8429298563c29292a192929463c4363c,0x11863c4763c190290e1b442919298b29,0x3c741e1eb19ea19eb19ea0b10b112a0b,0xc4b0b4a763c4a3be53ceb0e4a1191996,0x1991110bf4a4a963c344ac53c4abb443,0x1240b51d01deaf1101d863c01d3bf53c,0xd0a39339533395ada5b0d501d01d0bf,0xe70ddb091e390a0a963c871e395a0ab,0xd70d390bf23396b70d143c70d2afdb09,0xc04590402b63c7905000707597959070,0x1b4791b41b41b41b4184794664794c63,0x5980a0a390a0a3950a59359e63c4d63c,0x25ba0d23d23d2f63c80ad63c0a790a0a,0x3de63ccb79a0daaa0daa23dc63c4baa2,0xf28d1e121605fa173c1073c7a0df63c2,0xb2e1bb1988473c1118273c2e1bb1975,0xfa5256057fa511973c1981bf1173e1bb,0x395fa53955fa539fa51bf3953950a555,0x39a73c0a3954b273c752e39fa0a39395,0x373c701a1a0001a1a85ffa1e01a5e039,0x597900707072c030001a1aa73cfa004b,0xa419190d73c06c73c04590402b73c790,0x9fb1919791b47a11e0b119f73c4e73c7,0x2a0dc73c70dc70ca0dd70c2d70c083c1,0x35b4a0d70d70dc70c083cabaaa0daaaa,0x593a4183c3a59287905925923a67473a,0x595e2283c0ad0e59183c59592223a5b4,0x83c38683c0ad1e592288383c59597959,0xc14a1840b1118b83c44b483c4a44a188,0x790792024300070791d2e010e4a12583,0x592e0707004e83c0559091d40d83c042,0xc3e000d50590f83c2797959079202559,0x93c51e08193c5bbf00d9e000d00d5093,0xb193c847a1b40b84790493c0600d00d3,0x4a7a19293c19f83c0b3e847a19693c42,0x80ad83c0a392e5934b11919793c17984,0x491d2e03980a39793c7959592e39539,0xc0993c0893c22479283ca1f592e02020,0xe02021e000da1fb93c091ff4f091da93,0xe93c0d93c27979c93c00d383c00d592,0xd2a3c00d8e00e00d80a3c3e000df93c,0x598a3c67a3c200d00d85a3c1e083a3c0,0x1893c197cd05f1e12ba3c84aa3c09a3c,0xb3c1988ea3c1118ca3c1483c3a3c3e84,0x3b3c117911583c15bd93c0b8e12b3c11,0x1f593922593959062596b3c115b3c198,0x393b3c390e59e93c593939339395939b,0xe395959399b3c80a5939598b3c397b3c,0x9ab3c0a39396bca3c79598e39993c0a0,0xc1a3e00e1a8cdc7f000792e0492e0393,0xc484841a1a1b7b3c006bda3c7901a683,0x3c7a3ccb3c44772c444d7f1848464bb3,0x3c66496664672c666415f676fb3c48db,0x3c16681c3c7605d468a3c81783c6660c,0xc45675872c534554c3c4a4b6d4bb3c3c,0x72486c3c5955efd9a3c25c3c79005983,0x17178848c3c842ba3c8481e479053664,0x111eb1909d4bd2160521d12a11abdb3c,0x3c3536d4a15d531c3c4cc3c3418ac3c4,0x25dba24d398c3c80a2c3c5aeb3c54adc,0x7982bac3c4ca3c273c30dbaf4ad63cbb,0x2c44a499d1b43b46c3c3b664042a4440,0xd3c3c1fb3c22e120b1bbc3c4373c4a7,0xfc3c8401de63c9cd38d1e1aa47d7c3c7,0xc41c91d3c118118419c94a11c910b848,0x73c185d3c4fafc9c94d3c8443d3c42d3,0x9d3c48cb9c3cfb644ea3c593c1a83c4e,0xfa3c573c4a44847a444bd3cc944ad3c1,0xcc91ed2ced3c4a42d3cdd3c44acd3c34,0xe3c50b3c11e3c40e3c19fd3cc83c4673,0x3c1b48486e3c44faf1b4484e3ccc3c82,0xe3c4ae3c8449e3c48e3c19040e1b443d,0x53664784ce3c8442b3c84184ed3c444b,0x1112a5e84de3c118484444a418424790,0x113bf198ee3c75e1eb0b11eb194bcd3c,0xbffd2c4a3e3c4a7d3c11f3c419c914a4,0xc0e4a0b4a82f3c4aee3c33b3c1b0e4a1,0x30d2bfba30dce3c4aeb5b1d3c0b4a4f3,0xd5f3c4afe3cdb59de3c14a4a4b3c793c,0x3c49d3cc94197a41b42a7a1b446f3c30,0xa3bf197948490d8c9973c19eb199b44e,0x3c1101d2b6b1bad3c9e17f3c90d5f3c4,0x226490667f3c01d2b2f3c11211101d08,0x6088f3cabdb3c662e26022600d1fffd2,0x3953950a583935558f3c256021d57622,0x93959f3c39395ab521d5553921dee3c3,0x3c0afe3cac3c595752e395a0a5393933,0x90701e1aacd21d061e060062e03939af,0x57979590595671a1aaf3c21d3bfbc3c7,0xbf3c59595cc3c56b3c595955b72c5352,0x39239595951f3c239535595790256745,0x70d393946d70dcbaa70d39270dbf3c2e,0x72c550e5933951e595570d392f3c370d,0x5595955640c5cf3c595dc3c5958b3c5c,0x4d0a6e5933e59395954f3c5953955593,0x5f3cec3c790e595aa73c0af0dd72c5a3,0xd70d396b70dcf3c7e39df3cf0daf3c0a,0x39396f3cfc3c239596b70df63c0e6b70,0xe1aa0daa89a0d1aa0daa7e1adf3c70d,0x3c70d1a1a7f3c0d3c21a790e1accd70d,0x129429a984298b298b297292972909df,0xb968b49eb696294b72984ef3c2917129,0xb69d9eb6b0969d984ff3c12971841129,0x3c39ef3c7db09395930edb09db093955,0xa004c4047896432e01a00449790398ff,0x9fbfb96a8b9b778a69eb78ad9d976b71,0x104c06a8404c8a8204c6a6a104c0e8ad,0x200dd9069079b749000707000d9604c0,0xe1f10f1d929d909804c00dd90d90704c,0xb1e199199111c04c2988904c8b29304c,0x1e6b709d9188d04c17199840b11704c0,0x96b0959309556b0e09d9404c52090907,0x8b9b7eb69d97b29d909014cd95d04c70,0xe04c7397b39d90a555d9d95d925f5b96,0x4cecd20f01a497900214c0039114cd95,0x8a778a1a8014c0f04c7361a1a5e0450,0xa8514c6a6a414c2e8ad9314c8a26a62d,0xad90555d97d978b3ad9314c56a8714c8,0xd9b14c0414c03aa14cd9d95914c3a23,0xdd90d90d14c2c14c00dd90591e070700,0x191b614c1e12162d0d98f14c1e14c700,0xb9e1624c1988324c1118124c5e1c12c,0xd97a24cd911924c198724c1173e1d14c,0xd90a5557b39d95d9714c52d962d00909,0xd9d24c5d9c24c7b39b24c5724c397b39,0xe3950e3953939d12c0a3939539d9e24c,0x34c3e03939f24c0a3955b124c77b2,0x5b224c701a1a3e01a1a0b814c1e01a0,0x444a418424790559eb6471a1a2bb24c0,0x42e8444334c4234c8484134c11844484,0x3955e4b117a4434c4a117441e840b1e8,0x134c759593959393951e593939595939,0xd0d2b5e0d79604c6747393959593951b,0xd5cbeb65e0d1ef9097979679f9d95d0d,0x1534cdb1eb484704cd0d2b52b5534cc1,0x243c10e2c6b91b91175ed1073c99117d,0xc1292918634c7111b968b49eb691173c,0x16b91606cbeb6f9f14c804c167294e14,0xc45dbaef3cba834c5634c5a916834c71,0x1224c27d1b4860734c0934c2a273c134,0x8419c04ca91473c343c12e2c19919911,0xc41d234c41324c904c12918a34c1e199,0x8f34c1e34c2918c34c1181991bb195e2,0xc5e2c13e2c334cc04c1b04c573c4a04c,0x41d1a91244cdb1eb484624c144c19673,0xba41dbacbbacbba1bf6e2c0b4ad04ca9,0xa2bf443cbaba434c4abae9c34cbaa34c,0xd444c0e192a191b49a4bfbaba8990e9,0x198e2c19924cf04c1919d34c19b34c41,0xc0a014c36030d0d310d4bf191909910d,0xafa0a30a30ac0d544c0e0a30a3599e2,0xd1e0c0d0a0a4bf009c0d0a37d0a004c,0x34c8989089000034c214c0008989fcdd,0xd0090644c644c8989544cd0d70009b9,0x91bb192dd41d11171944c7178744c8bd,0xb964b05091c44c71844c718a44c11719,0xa39395db0953950909518d44c1173e1,0x1a001a000390bd44c39a44c7db0939fa,0x6b75576b71a8e44c0b44c7891a56dfa0,0xc6a6a054c8a8a50dd8ab96a4b0778a09,0x707005554c0054c06a8354c8a8154,0x9854c00d5050754c2654c00d50090707,0x1e18888a54c2dd254c1dd50f15954c50,0xe6b7095188f54c171991bb0b11754c0b,0x4c55f54c70e0950a555354c520909071,0x3950a3e560f5b964b075095364c50926,0xd70f01a1e0564c0039464c55064c7395,0xa1a0b264c0164c7890e1a0056d454c19,0xa6a764c8a8a5664c8a8a26a62d08a778,0x3a23a50553a5664c56a8a64c8a8864c6,0xd5051e05e64c0764c03ad64c555c64c,0x2d058274c1174c700d5050074c2f64c0,0x74c1118474c3e1022c191b964c1e1216,0xc198a74c1173e1074c0b3e1974c19886,0x50a555a64c52562d009095d74c511c74,0x84c509084c5f74c539e74c5a74c39539,0x5b474c753e3953939122c0a393953951,0xb64c1e01a000384c3e03939284c0a395,0xb0484c1a1a2be74c005b574c701e1a0b,0xbb19bb0b14b04]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_4 : List (List Nat) := decSt W_tab 315 [0x342746084df,0x3427469944f,0x34270afb9c8,0x2a625f128,0x34270afb9c9,0x2a62f0098,0x2507c5f01,0x2de22fc8812,0x386a4dd9d83f6,0x2dd93cd4cd2,0x2dd93923a9c,0xa2cb392e88,0x3b69cb28f28cc,0x3048f9a0df4,0x3048f9a07fa,0x3048fa31d64,0x386a4ccd92c9b,0x2dd93bfac6f,0x386a494edcf5c,0x386bdc10f2f0a,0x2dda8075ccc,0x386a494edcf6a,0x3cfff87f5ef2f,0x2dd938aab02,0x386a494edcf3b,0x2dd9eb83a68,0x386a494edcf3e,0x2d909085789,0x2dd93bfac71,0x2dd93923cf4,0x2dda8075cce,0x2dd93923d02,0x31931318aed,0x2542d2620,0x2dd93923cd3,0x254363b8a,0x2dd93923cd6,0x2507c6107,0x2dd938ae235,0x2542ee0ec,0x250750669,0x2dd93923a6e,0x2d9090858c4,0x2dd9eb83bb4,0x254dfd228,0x2dd9eb83c09,0x2dd9eb83ba6,0x25ba25fd7,0x250dece8b,0x38756478af759,0x2dece61c389,0x2de22fc7f77,0x2de22fc81ef,0x2dd9387a1cf,0xed1dfa3b57a,0x387fc6444ae36,0x2deaafc2792,0xf7937378eb3,0x38762cdc07da3,0x2de2e2a0f07,0x386a4dd92eadc,0x386a4dd95f471,0x11637434a11556,0x2de2e2a0f09,0x386a4dd92ed52,0x2dd93cd4923,0xe21b085cdba,0xe21b088d762,0x2dd9387f263,0x2dd938af997,0xe215ad681a2,0x3b6b5e9cbef78,0x304a4183738,0x304a41839b0,0x4f84b7d9f8f,0x440d33c5ec7b8,0x374e2ef3bf8,0x374e2ef3e70,0x3048faaace8,0x3b69cb2879947,0x3b69cb0aaac03,0x4c696739f6e8a8,0x3b69cc70442a1,0x3048faaacea,0x2dd9387a457,0x3048f9a0a45,0x3048f9886ab,0x3e1985777290,0x3048f9b9053,0x3e19857a7c38,0x3048f988446,0x3e19839d8dba,0x2de4dd5d07c,0x2de4dd5d2f4,0x2dd9387a219,0x3be3a320e73,0x2dd9387a21a,0x3882c87fb7c7b,0x2ded21b9e11,0x386a4c92ff730,0x387953c4f3d59,0x2de572672c9,0x386be005c18c1,0x2dda83ace81,0x386a4c917c290,0x3814e49253755,0x386a4c92ff732,0x2de572672cb,0x2dda83ace83,0x2dd93bca190,0x2d93d2f43ab,0x2d93d324d53,0x35715f7f93b,0x35715f7fbb3,0x35715f67819,0x2dd9387a197,0x3de19fe79c437,0x324a7693985,0x324a767b863,0x3ca5b587f29ea,0x3149b819f6e,0x3149b81a1e6,0x39c07ff89f1,0x3149b801e4b,0x280e66681,0x280e668f9,0x2542ba02a,0x386c26b342bbf,0x413b1c0fd6708,0x350357024e6,0x3d018bf32b5db,0x386c256b78267,0x386c254da9523,0x386c26b342bc1,0x350357024e8,0x31945afb431,0x2ddabc133a5,0x2ddabbfb00b,0x2ddabc2b9b3,0x3250a265862,0x471406664c860,0x41c413f670904,0x3572a762b1c,0x3572a762d94,0x3572a74a9fa,0x41c413f67096e,0x2f6cacf0172,0x314d5425a89,0x281155606,0x3de3335c12412,0x324bbe76b66,0x324bbe5ea44,0x324a3addddc,0x28deddc24,0x324a3addddd,0x28dec5b02,0x25071c5d3,0x3ca748fc689c5,0x314afffd14f,0x314afffd3c7,0x39c08103184,0x314affe502c,0x280f70e14,0x280f7108c,0x268a9d20b,0x3a5abae3be9ec,0x3a5ab8cb64500,0x3a5c4c5d78854,0x2f6df4eb40a,0x413caf844c6e3,0x35049ee56c7,0x2f6cad20ab2,0x3a5ab8cb644df,0x2f6c8f51d6e,0x2d8fbfddaf8,0x2f6caea3f54,0x2f6cacf03a0,0x2f6df4eb40c,0x35049ee56c9,0x268ab57d6,0x2f6cacf037f,0x268a9d43c,0x25071c81c,0x2f6cad20d27,0x268acdde4,0x25074d1c4,0x2f6cacf011a,0x2f6c8f51eba,0x31247587c,0x24e97e346,0x2dd93a76a44,0x38769ae4851f6,0x2de33bf55af,0x409e0082e00,0x2dd93a2e246,0x386a240c8adba,0x386a4a968f795,0x386bdc11fd425,0x386a4a968f788,0x386a4d61f35bb,0x386a4a96c011d,0x386a487e3529f,0x386cb803a5ae7,0x3812750ce2ed4,0x1163340502acfa,0x2dd93c735cf,0x386a4a968f774,0x2ddb33362a1,0xe217c5bd7f0,0x2dda62a66ee,0x386a4e5069fd3,0x2dd93d3550f,0x3603d9c6356,0x2dda805d330,0x386a48ba05df5,0x11630ac590be96,0x386bdc104960b,0x3cfff9c6b0902,0x386bdc10495f0,0x3a060c609c49a,0x33264bd8682,0x38710476289bf,0x386bdc1079f85,0x386bdbf2ab241,0x386a487e35277,0x3a0075d4a18cc,0x118214117e96f2,0x386be09ae3c31,0x2f27dc8c47c,0x386be1895a649,0x2ddeb18b19b,0x2dda80756a9,0x2dda805d30f,0x386bdc10495df,0x2f2351f1e2a,0xe3a93f77658,0x386a4ff1b997d,0x2dd93e8876d,0x3871727ea5e12,0x2ddf0adf843]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_4 : LevelNA s17_T 7 s17_d_7_4 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 4147 [0x4c1799111bb19bb0b111bb19bb19584c,0x91e395fa0afa0adb095fa5391191968,0x1214b05fa884c1784c7390a0a39684c7,0xb1988b84c1118984c2e1bb193ddf5d1e,0x57fa511094c198e84c1173e1bb0b2e1b,0x5fa539fa5e84c3953950a555fa5254b0,0x954b984c752e39fa0a39395395fa5395,0xa0001a1af1ffa1e01a5e03939194c0a3,0x700900901a1a194cfa004ba84c701a1,0x494c0090394c090294c0b9090009090,0x191941d991e0b119594c197df294c19,0xc2b5b9d0d4b0009694c75bf1941d1919,0x744c5080ce0dd0d8794cd0dd0de0d554,0xdf989654c509d0dd0d8bd0d895d0d09,0x8994cf9c1d89c1d5cbf90909e0de0d5e,0x6bd8bd0d2b5d0dd0de0d8bd0d09b94c5,0xd754c60dd94c60d1b994c60d794c3af,0xe94c099a94c61d60d61d61d1941ddb16,0xd505005894c07bd60700061d60d60d8,0xdd0d0900909009500d505e94c02b94c0,0x1944c1095fa5f94c009d0d095091e5d0,0x2b484c1274c854c1117844c1784c174c,0xc41d882a4cb1d180a4c7111b914b0509,0xb005ca55575ca5095585a4ca2d4dd4a4,0x89a4c72dca8a4c0955cacab97a4cca54,0xd2162d0583f3e171ca4c1960dba4c198,0x941dfa4c09518da4c991118df1929d48,0xafa0a0a4c51b4c41d0b4c0955dd41d50,0xbda4c999a984c9a9a9df1dfa44cba099,0x10d3b4c192b00bbb194b0192b0f99a3,0xd10d02f8bdb44c198910d8a4cfa1a4c,0x584c1674ca54c1e110d2bea4c99574c1,0xb4c41d1184b4c1e1991bb19e54c41d4b,0x4cb54c41d9b4c99b3d8b4c60d41d1986,0xa41d9b4cb3dbb4c41dab4c0941db3dc8,0xc60ddb4c19cb4ccadbd84ce54c1c54cc,0xb1ca2c4cfa4c80c4c5ca99fb4ccaeb4,0x4c1903e196c4c991984c4c19193c4c19,0x60d41d60ddb160d974c196c4c57f197c,0x102d60d60d89c4cf9998c4c02d60d02d,0xc4c71993e1e94c0b119c4c194bab4c8e,0x41d999a41d1941d141d6dd11dc4c198b,0xbbc4c090e9af94c41de84cf54cba1c4c,0xb4cba9a9a41d80d4c41dba41dfc4c9a1,0xcba091b991e9a7b684cba9a9a1b7c4c4,0xbb199910d1941d0b11960d9a9a84bcc4,0x4d4c0e1960d10d2d4c19010d19bb1e19,0xc1910d10d5b4b5b4c191910d10d1960d,0xd3b8dc4c19010d991910d10dc74c164,0x953950a583f391e52562d083f57510d1,0x93953939583f583f55395398bbc4c093,0x4c0acc4cda4c095752e39adf0a0e3953,0xa4c00701e1a7dd80f65e01a5e039396d,0xb9b90909e0d2b50095571a1a86bdc4ce,0xd0d0f9097d4c095fa4c509095550950b,0xfa264c0a8ddfa89abfa0fa7d4cfa0afa,0x950957e098d4cfa1e5c0d5bec4c09ab,0x9393950909fa0a0909395099d4c50b4c,0x55fa50909ad4c0a7093950d4c1b4c4e0,0xfa0a50afa095090a51d4c050950a2e09,0xafac0d0a2d4c0fa0e0afa0afa0a0a09,0xdad4cfa0afa9d4c0aabfabd4c0e0afa,0xa3d4c2b4c0fa090ac0dc0df44c0afac,0x4c564c000898922fd0d1e0c0dc0d6d4c,0x9bd4cd0d70004d4c3b4c898908900038,0xc098b1b096b09543c67098bb90909898,0x94c4291294969296900989ed4c098cd4,0xe4c429a9fd4c692a29cd4c294297a2,0x4cdafd4c6902dd4c005f9282c0da6070,0x2c4a9197b298b49eb696769292e4c01e,0xbb909093e4c4a91e4c29692a394c438,0xb0e4c1b893b0909643caa23b0947d09,0x3e19c90bc94ea29191949606893e4c09,0x9094e4c1919a9196919990b841919a91,0x2aa3b09209aa3b093baa47dc70c090bb,0x192ba9192aa22c192a2b809aa4e4c692,0x9492a4a9eb69494c743c67582c922c19,0xe4c697e4c2a2ba96e4ca92ab95e4c8b4,0x4cdb897e4c098affd4c1906e4c029498,0xa97a594c843cc919e4c192aa919edf0e,0x4c2aa9a9be4ca92a99ae4c42a192a4a9,0x11919be4c19eb0b1199e4c19de4c29ce,0x51d5bf5bf995bf6bf1931d1900e1931d,0x1d51d6bf09191b51deaf4e4c1a1dce4c,0xdd22c2e4caaaa2aa180c180c2180c1b5,0x9444a941799b794aaa3daa6bf090aaa3,0x8af9f9760f4c4e9fe4c4fbe9794c44e,0x91f4cf950dfe4c50d7950d2b5250d4b0,0x9a0d80d8b09893b09aa2a0d080c080cb,0xc7ae92ae979382f4ca0d40d80f4c40d7,0xf4c2b1be961d2aa961d7a11b7ae984f4,0x200d00d00f950d050d620061d7a2ae96,0x3b33b369d67469d3300d4b050d6f4c49,0x798f4c69d29337f4c29b9793db3b33b3,0xabf4c297aaf4c992a994c290ee99f4c3,0x9961de92ae92a1be9a94c61d534cc917,0xdf9f976f961de97ae9cf4c794e941be9,0x900d6b200d200d5000d0250d7f4c0e50,0x4682c29d94eb6900d50df950dcf4c79f,0xdf4cd9469544b2f4c094949d949d95d9,0x959359ef4c69eafe4c3df58df950d2b5,0xe901d0f4c4df06d80d2b80ddf4c4ae9e,0xc61d2a47bf4ff4cc94c1e429442a2a6b,0x9305cc92929205c44ef4c105cd94b4f4,0xe9d94c44295b298b297a429292a2a292,0x5cea105cea1c9ea505c4e9405c329e9,0x5ceaea605c0414b6f4c450c1931dea4,0x9e9f94c4a6b4a4a6b4aa919a9a919a97,0x205c61d990e61d805ce9e9605c6944ae,0x1d8705c0941b51d01d101d01d505c01d,0x550d50d550d50db0d55500d0550501d0,0xdf68d20e00d20e00d905c5b0d605c690,0x594980d80d0b705c090aaa3d80d1f4c5,0x5c335ef4cd93355959782c5933095949,0xd6b70d70d40d3b3b090989a05c2e09a0,0x1d4291296929296940d40d8805c09870,0xd429a9b05c69b1d29b1d294298b2999b,0x5c693a23a4b0523a23adada3a3a76b1,0x297b298b49d929b96769293a8c05cdab,0x949793d1d4a9c05c2969d1dd1d4d1ddb,0x7f1d43d05c41b89f1d1e3f1d60f1d335,0xa612d68e05c66a612d6b96a8b9b769eb,0x91e1c929115cc929f05ca91629015c66,0x215c669783c81c9c9a9169199840b119,0x4949315cd9b9ca883c67caa92ba92aa9,0xa9db2929ca515c2ba9415ca9cab9ca8b,0x15ca9cab9615c4ca983c015ccaa96929,0x5c331db05c31d1b415cdaca815c2ba97,0x3cc91caa9915cc9a9a83cc9e94e91b51,0x9a9b15ca9ca99ca42a19a15c3b99cab8,0xca99d15c4cac83c115ccadb29cac15ca,0xea191bb15c31d1e1caf15ca9a9e15ca9,0x91bc15c4fb1b4e91025c31d31d299111,0x1a0bb1a10de9e9025c39910de910deb1,0x1a21d21d025c321a1a21dd05c21d1a06,0xa298b29429a92a72d298429cb2929490,0x5da091d006700072d2948125ccb297a2,0x330adb3391d425c00b125c4924b00202,0x525c38225c1b09592e392dab5a43c92d,0x43ed42919b9797929b9eb6967cb2992d,0xea0b160f94963ed48425c29492a2a3ed,0x91abeb19ea0b1e1c929ea19c948b2919,0xab0d35bdb33311919625c12b992e849,0xa339625c1b095939359391e33939335a,0x98725ce98b29e92aa8fe9d9359d93390,0x9961de92a199b61dc91b43ceb19925c2,0xd671e061de92ae9a25c2b997a2a4992a,0x505a25c4924b00202500d000550d0550,0x5b25c09bbf338b38b35605280c33300d,0xeb1909ebd93bbf59c25c4960280cd933,0xc2a9b61dc43c61d61db25ce92a2a192a,0x1d035ce9f25c2a19eb1961de25c2ad25,0xa192a2a19c961d19eb19d43c191961d6,0xd61d235ce92a19135c19499b61de92a2,0x25c490500d3e000d00d550d1e065e061,0x34ed4ed333ab56e300d00d335c5002bd,0x4ed33335c52be25c8b1e35a4ed5e43c3,0xc19199919f22c2a8b49d9492f4cd94ed,0x92ab9eb693f4c02d67f43c02d1949e22,0x25c19292902d492a8435c2ab9792adbb,0x3535c3a9d25cfdf19125c194b0435c0c,0x97a19925c194f4c725c9afe9225ce959,0x2a99925ca95f4c02dc91053c02d192a1,0x2d7a1ea2902d2a2a8635c2a997a2a499,0xd7a2a8835ccb9902d7ae9f25c2a825c0,0xc19135c19a25c19835c19635c0b2e102,0x35c0ee96be96be911919a35c299116f4,0xa35c3994be99a153ce9625ce9935ce97,0xa325c0a0e3953950d0ada0ada54be9e9,0x20291d2e0390a0aa35c323939232c0,0xe35c391d08c35c0b35c024b02200a2f3,0x2a2a72dc91b35c72d4919f35c4902a49,0xd006200072d2a2a8045c2b9972d66fe9,0x3391d345c00b045c49291db2f50d0091,0xc1b0992d92d5a39c35c92d330a33445c,0x2a8645c3624919e35c4992d545c38145,0x345c2a492a2a3edd35c3ed192a19b979,0xb00202ab33e0200a2f30b8f303ed2a0b,0xab39e08900d945c33e000d3030845c24,0x35c0b160d45c4964b89c45c31e08a45c,0x19845c0b111eb19e45c19c9a45ceb19b,0x33055c33311919f45c12b991eb19b45c,0x390a339f45c1b093939335a0ac35c339,0x2e1eb1926f9bd1e12160255c366155c2,0x11493e1eb0b4e1eb1988555c1118355c,0x3c8f33923960623b55c11a55c198855c,0xa3393d55c39c55c39855c59393833939,0xa39394b355c8b35e395a0a0e3933930,0x1a1ad8ff7f1e079000491e03939e55c,0xf55c31a1a0bc55c004b455c4901a1a2e,0x9465ce98265ce966fe92a36fe9165c38,0x565c2b1be961de9199b61dc91845ceb1,0xd00b2f50d046f50d621e061de92ae9,0x60945c280c33300d50d050d565c4920e,0x65c4960280c865c338665c09280c280c,0xce92a2a192aeb190961db65c3a65c2a9,0xb1961dd65c2ac65c61da45c61d61d665,0xb19b45c191961d61df65ce9e65c2a19e,0x75ce92a19075c19499b61d7bc961d19e,0x65c4901e00d765c50d1e065e061d61d1,0xd4ed3335a0a6e300d00d275c50d002bc,0x33275c0a2bd65c8b35a4ed0ac45c334e,0x75ce988475cb1d375c155c1c914ed4ed,0x5cca255c62303cca1b3c2fe92ae976f6,0xa75c38875ccab9ca165c4949775ccaf5,0x45c02d1949e35c1919965c19f35c8bca,0x8b75c2ab979165c3a65c2a065c02d62d,0xd2fabd21b75c0875c50d1e12602d492a,0xc3e9f75c3d1d18d75c99c65c11045c19,0x9ac75c35a39185ce9085c35b86fe9975,0x3bd75c999a355c9a9a145ce9bed30d09,0xbeb198910da75c36040e2a192a492a9a,0x1555cc91c91110d2be75c990e10de8f7,0xe911c9485c116c999385c1c9eb19c9e9,0x3d655ce9785c1be9685ce9e919585cc9,0xc91503ccae9785cb3de9e9885c3e9e9b,0x5cca99ca465c2a19985cca265cca755c,0x5c02dc91e45c02d192a19cabbf75c8a8,0x2d2a2a8d85c2a9902d465ce9e65c2a36,0x1991119b565c0b11d85c190b885c7e10,0xe9994be919c91e9e2f11195c198f85c2,0xc4be9f85c34b0ee99a855c703ce9b85c,0x85ce9485c30de99a395c0e3b30de9295,0x9095c30d31b1be90e9a8bf45ce99a9ae,0xbeb197a2a2a190e2a0e192a9a9a495ce,0xa991910d7bc910d19eb1910d10dc85c7,0xd050d595c2610d10d495ce9195c19492,0x50df85c3393950d0af8f50d1e3923950,0x39245c0a7e39795c50d0a50d695c0e39,0x2e04b7e03939895c0a095cd75c33920e,0x895c50d195ce75c490201e1a96f50d06,0xc09f2f3b909a95c3995c8b3f2f621a1a,0x5c35adb5b33595cf75cca3309b55c803,0x85c3975c09d55c095b1e30909c95c3b9,0x33055c33095b33445c335a0a5b3695c0,0xe309098b333795c0a395c185c330e5b3,0x285c8b3335ac0d0ac0dc0d5a0a3e3597,0x129429a984729297c0dc0d895c0a495c,0xb29b0f1d929d929e95c84d95c2917129,0x429b0f29119b22940d929f95c129729d,0xb229790559f9f9297840a5c118429129,0x95c29629841a5c118429129484a29119,0x2bd95ca9842a5c729811171bf9f9298e,0x77d11298429681a9bb3c1903c4eb6ba8,0xa5cdb3cc9771296375ccb3c99f92c291,0x9882c4b76fb3c1ced11b44eb3cba3ad2,0xc281666215c8b49eb69810c3c1e6b91b,0x5a5a69d94a5ceb691c3c5a69d91163a5,0x395ac6d65a093a5c593834c2c3c0eab5,0xaa2b8093c3caa1aa12aa111b915a5c5a,0x1d294b1d4291296929295baa5a5c2116,0x6d7a5c629629b1d429a96a5c69b1d29b,0x6d9b1beb68a5cdb296962944db29129d,0xa5c475c9a5c4290a2c29429a9db2929d,0xb9d9b29793ca5cdb2969f929ba5c4a9a,0x4a98da5c3a4c4291a2c29429a9db2929,0xa2ca969e6d29ca5c42987a5c0e29fa5c,0x5c12b5c4691b5c2929675c0b5c4a4c42,0x449d93b5c51d1b2bba5cb1d31d1b6b6a,0x360e9a6f0b5c4b5c3a2c29297ba92aa9,0xb5f4a2c2a1929f7beb19894b5c2a49d9,0x9a9cadb298b5c2a86b5c2a2a5a4c5b5c,0xcdb29296b5c31db6f1b5c2a6a4c5a2c2,0xd98b5ca2d39f2b5ce9444cdd694697b5,0xd899b5c775c615cd95605d96a2cd932e,0x99b5c775ca957a2ca9bb5c3ab5cd95bb,0xcb5cd9d9b97a4cca55c3c67982cb969d,0x50c5c5765cafb5c098db5ccaca8b4949,0x90fd9875c2db5c4b005715c58a2c58a5,0x55d959a2ceb69d9429d9529d981c5c55,0x979483c5c695a9d9975c09eb5c5933d9,0xc1b34e97c5c49796c5c7945c5c8b4944,0x1c5ca0fd989fb5c815c8a4c60a03caa2,0xb03c51d09bdd51dcacab90eca8c5c30b,0x90b2c5cfbd988989bb5cdf4c7c3caa2,0x29493b5c36044192912919eb60608c5c,0x5c429ba2c292a429295b2919eb1bf9f9,0xdb29e9dc5cd93d93cc5c48ac5c2a2a9c,0x295b2919eb29ec5c42949d93600e2a29,0x1d5c48fc5c2a2aaa4c429ca2c292a429]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_5 : List (List Nat) := decSt W_tab 315 [0x3192d7626d7,0x386a48ba06f2f,0x386a240c87dbd,0x11630ac590cfd0,0x4249e4f41eb4a,0x3cfff87ee5faa,0x3cfff86117266,0x6ba603cf6d0479,0x386a57dca9f49,0x387877b3f94b3,0x386a48ba04df6,0x386a240c85c84,0x386a57dca9f5e,0x387877b3f94c8,0x2de4bf8e337,0x2dd938ac4ae,0x386a487e36c3d,0x2dd91add76a,0x2d8fbfdf48b,0x2dd9387a3dd,0x2d8fbfddad9,0x386a240c84523,0x380fe115c1910,0x386a48ba036dc,0x386a48ba036cd,0x2dd938db4b7,0x386a48ba03748,0x386a48ba036bc,0x2d8ffbabf07,0x2dd938aab0a,0x386a48ba03694,0x2dd956aa1c1,0x386a48ba03697,0x2d8ffbabee2,0xe215e931710,0x2dd9387a147,0x2dd9387a3b5,0x386a487e3529b,0x380fe115c17d5,0x11630ac59095fb,0x386a240c84401,0x386a240c843f9,0x2dd91b0c611,0x386a240c84470,0x386a240c8444e,0x386a240c8441d,0x386a240c843eb,0x2d6b4e2cc36,0xe1f13bb2464,0x11630ac59099ac,0x2d935bb8c25,0x2d8fbfddaff,0x87ae44efbff,0x2de33c0d6d2,0x254af566d,0x3483a8a50,0x2dd93a2e4bc,0x386bdc10498a8,0x386a487e6c4a5,0x2dd91b12fd2,0x2d8fc014cf3,0x386a4a968fa0b,0x386bdc11fd427,0x386a4a968f9fe,0x386a4aacb3ed7,0x386a4a9a88c17,0x2dd93c735d1,0x2dd93a2e467,0x386a4a968f9ea,0x2ddb3336517,0x2d91d838238,0xe217c5bda66,0x2dd93d35299,0x2542d5e8d,0x2be5df4f2,0x2dda805d5a6,0x386a487e6836f,0x2dd938ddbdf,0x2d8fc010bbc,0xe215ad963ea,0x386bdc1049881,0x3cfff9c6b0904,0x386bdc1049866,0x2dda8075446,0x386bdc1056bf5,0x387deabcd1e7d,0x386be09ae3c33,0x2f27dc8c47e,0x2991b6bb6,0x639b9e52fe46d,0x386be1895a64b,0x2ddeb18b19d,0x386bdc1049853,0x2dda807591f,0x2dda805d585,0x386bdc1049863,0x386bdc1049855,0x2f2351f20a0,0xe3a93f778ce,0x2dd93e884f7,0x2542d6fc7,0x2ddf0af7966,0x25478d4e9,0x3192d76294d,0x2dd938ded19,0x2dd91b0ffd5,0xe215ad97524,0x35df67fcd8e,0x3193131873e,0x319313003a4,0x577c5ade38f3,0x386a57dcaa1d4,0x2dd944f799b,0x387877b3f973e,0x2de4bf8e339,0x2dd938dcbe0,0x386a487e6736f,0x2dd91b0de9c,0x2d8fc00fbbd,0x2dd938aaad7,0x2dd91adbd93,0x2d8fbfddab4,0x25071c7fd,0x386a487e65c0e,0x2dd91b0c73b,0x2d8fc00e45c,0x2dd938db4c6,0x2dd938db532,0x2dd938db4a6,0x25077d8d7,0x2542d2628,0x2dd938db47e,0x25431b335,0x2dd938db481,0x25077d8b2,0xb7bd79e78,0x2dd9387a3d9,0x2d8fc00e321,0xe215ad93b4f,0x2dd91b0c619,0x2dd91b0c688,0x2dd91b0c666,0x2dd91b0c635,0x2dd91b0c603,0x24e9aea34,0xb79faaffa,0xe215ad93f00,0x250a0b26f,0x25071c823,0x6e44ad0c9,0x2dea7424d0a,0x386a487e399c4,0x2dd91ae04f1,0x24e981437,0x380fe115f1f07,0x2d6b4e5d368,0x250a0b4e7,0x2dea7424f84,0x386a48ba382ae,0x2dd956deddb,0x2dd94fa929c,0x2dd9444e2e4,0x2deec309a33,0x2dd956dd8f0,0x2d9e4ddb706,0x48113e8453b,0x2d8ffbdf60e,0x25257fd21,0x2dd938aec0d,0x2542eeac4,0x250751041,0x2dd938aad5d,0x2dd938aad81,0x2d8ffbdc4d9,0xe215e961d07,0x2dd956da7f0,0x2dd956da7c9,0x2dd956da81e,0x2dd956da7ed,0x2dd956da7bb,0x25257cbec,0xb7db791b2,0xe215e9620b8,0x25074d1cb,0x6e807b281,0x36dfeac0c0e,0x2d8fbfdf0da,0xe215ad64908,0x2d8fbfe1d26,0x87ae4507f98,0x2df00ad487a,0x36dfcd229ae,0x2c98a0362,0x2dd91ae0016,0x2d6b4e464ba,0xe1f13bcbce8,0x2dd92d67c41,0x3949b08e9,0x2d6b4e4f727,0xe1f13bd257f,0x2d6b4e49106,0xe1f13bcabae,0x288559339,0x24e97e34d,0x49d2e3d77,0x251246b6c,0x71e057620,0x2514ed028]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_5 : LevelNA s17_T 7 s17_d_7_5 := levelStepA_fast (nl := 1616) (nx := s17_x_6) (decHints s17_P 3653 [0x2d5c3ba4c64cb298dc5c1bf9f9297929,0x5c4aa9192bfc5cea15d5c4983d5c2979,0xa02d2a292d5ca1d2b3bcc5c72de97bbc,0xc6b4a4d5c19ea3d5c99ca4cda2c29197,0x29db29d929294291296292993f01d5d5,0x969296d5c0e29429fa2c9a9aea2c112a,0x9d95cacab9ca8b4949d9fbd95567d9b,0x5c122911caf03f4b05da211176ca7d5c,0x5099abd5c69d94cfeb69ad5c6929188d,0xa2b8d5c0b9b299a9a8c3c9ab82c593ab,0xc4eb2910d4447d5c3608944dd5c499b9,0x91c971998419ed5cdb0bc91710d1b9d5,0x367842a2a1962d491c98bf171119c3cc,0xa8bf55a10e5c12a1013c1149fe911215,0x1eb86045b069bf4ac3c84dbaab50e5cb,0x93e5c74e17c911eb192e5cc917167c91,0xea194b05e5c1962d031d54e5c3b581c,0x9bf1159f78d21550d1e17816e5c1962d,0xac9c6fcbd214b00c5c47f1112817e5c1,0x5ddd31d53b31dae5cda5188e5c99111e,0x8d5cb0d0a87e5cba3e5c55a31dbe5cda,0xa0f98ce5ca91d75c30d0b2ca32c4af39,0xc195b06ee5c19ea0f9bc3cea194b019e,0xc4190d1b2cedd88d1a9d5c1c5c21d9e5,0xf69f98d3baa2c5ca3d11122e1211bce5,0xb298b49d9296769290bde5c991b32c5a,0xdc91a969d1d4d952969d1d54d1dd9297,0xc113cad5c2b3b992b2c7a40f5c1929cd,0x81f5ca9ae5c2ba9f75ca9ef4cfa4ccc3,0xd23fe93c5c341f5c34a9d9292b2c9b29,0x93f5ca9a933f51d4c5c0951d2f5c09d1,0xc7f5c4a6f5ce95f5cbaa92ba9d94f5c6,0xc0b4cdc3cbd5c8f5ca9a9693f5c9a3b2,0xa5c8cf5cbabf5cd98cbbe5c2ba9a9085,0x98f5c6942d3b2c09d9e9594ae9593ba4,0xf5c30ed8ef5c6b4a3594ae95936b4a35,0x92b4ca4d4b2c65df6dc0dcd5c5a0ae99,0x5c3951daf5c0917f2e0b09006cce5c4a,0xe5c99a9fc3cc32c6af75d30d70d40d5a,0xc5c34962d6001dfb8898fb8980d006cd,0xc213c90d5b2c53fe9192aeb1989dd5c5,0x5c360306c4489792bef5c19bf106c934,0x10d10dfbee5c410d410d44a490d8947c,0x90d8c5c7baa1a206c8fb8980d1e10d89,0xe1db29c13c292bfbfe5c994d6fc0f85d,0xc29806c129188506c17199840b1840b3,0x8906c1172941e840b1e841e129429c13,0x1e841e129429d06c29c06c12911b06c4,0x92b406c29117a4e06c4a1172941e840b,0x929d06cc13c84f06c129291129c06c42,0xae06c4abae9cbbacb0b4a506ca9db291,0x192a44430d016c6b582980ebaf06cabb,0xb90d016c190429191b410d42b706c444,0x4d3cc9c9410bc9c91a92d3c1313c4ea6,0xd53c1413c19919911291c915d3c1c9ea,0x16c116385c1c9915c419116ca9116d3c,0x9416c181e1eb19c931d8411291129182,0x6ca98616cdafa97d3c513ca9516c11c,0x85c9a216c4ae9c34c8d3ce53c1d3cbaf,0x34ceb1b4ea1b4c948816c8bf416c5a14,0x13c1e19910b816cc9fb81c9316cc9e9d,0x98916c1e101da1d823c51dad3cf53c16,0x1fbc9f34cbd3c4c9c9a9a9b16c10bc92,0x929d16cc9fbc9c969c999c16c7a4eb0b,0xc988f16c4c9a9a942d29429e16cdb0bc,0x26c4a9a9226cc969294585cc9a9a94fb,0xa9a942d29429526cdb29ea29426c42d3,0x9294626ccba9a947aea8b4c044c7a4cb,0x4291bb16c29826c42d7a4a9a9726cbb6,0x4a9a26c2929785c926c9b4c40e29526c,0x198c26c131d1c9cd3ceac91e9129b26c,0xd3b31d29885c31da26c131d726cea31d,0x4ce9410d4326cc9444e92a4448e26c31,0xbd16c51d10eb3d99036ce9e26c3429bb,0x26c0951d29dd3c51d1b826c0b51d51d5,0x29236c29294a92aa94197bf8036c51df,0x5c8436ccaca99336cca4caed3ca13cdb,0xc9836c19836cb13c736cc13cca636cad,0x6cd13c336ce9926cb36cff4c7bf8936c,0xcd9b5fe36c985cd15cd36ccb4ceb19c3,0x9eb19b5f236c2a19bbd7beb198888f36,0xe2a19b5fe92a2a19c9db4c19446c191,0xccab36c746cb5f2a19646ce9546c1949,0x144c1e3cc91cadb29cae36c985ca9eb4,0x888946ccaca42a19846ccaca99fb4cca,0xc1c9e46c192e3cc91e13cd46c1c9a9ca,0x46c19f36ce15c105c436c31da26c8f46,0xdb298256cae5c156c5a9a85c1946cea5,0xe9046c1c4c3e3cdafba536c456c4290e,0x98556ca9156cd9a9b85c9aa46c4a646c,0x97a956c44856c41b41b44246c756c29a,0xc46cf15c2c4ceb19023c636ce94a56c1,0xcaca990ecab56c1f5c1b256c94da910d,0xca1d346c205c5e3c823c1123c51db26c,0xa10bc929b56c2f5c1b356ccaa901d746,0x9990b841919eb19eb19faf41919eb19e,0x429136c0bc929d56c19c56c191949191,0x42a19c9f56c19faf419eb1948f29e56c,0x48f2a4166ce9066c19cb2942a1948fe9,0x4c4c163cc91eb19366cdb297bf29266c,0x9466c492a1be942a195b58fe942a192a,0x1958f29666c4297bf0bc929566c2ae9e,0x42a1958fe942a19c95c4c19263c419eb,0x6cea29966c58f2a4866ce9766c19cb29,0x8b66c2929a66ce96c4c4291b366c29e5,0xb66c1191b466c1919eb0b10b119d66c4,0xc0ee96be96be9f66c19e66c019290e19,0x6c35b29e97c4c363ce9c66c4be93bc56,0x6c1b51d3bd56ca1d10e57f99076ce9e6,0xca1d8f66c89a1d29a1d463ca1d2b2b56,0x6ca97a8c4c02d244cc917a02d2a29a66,0x2d476c7a8276c79402d49902d9902d17,0x941276c835cea31dea19b66cea1c9ea0,0xc4a0b4ae9c66ceb4a4a676ceaea576cf,0xd02d776c4a4a576c5b44a376c935cac4,0xd40b51d01d01d101da1dd66c02d9902,0x9a91ae3c41c91292942901d01d8676c8,0xdb2929976cca291c9876c1181998419c,0x9ca99ca42a19a76cca4cabe3cc91923c,0x9111436cea19b76c31d1e1ca888b76cd,0xca9186c536cc76cdb29db2918f76c112,0xc9abb299a9ace3c9acb4ae9876cba286,0xd10d4636ce76c4c944486c449a2bf76,0x5c31d214b05da1e17610d1b086c44291,0xa593ab5a9a969d918586c29111ea196a,0xb586c299a9ade3c9acb4ae9d95cba099,0xd410d4e941989494d36042a44499b9a0,0x46ce92e12a0b12a12a1910d8686c2910,0x911c911886ce911712a0b2e1a23c1e1d,0xa55d31dbaa9c23cee3cb23cba4bbafbc,0xe3c963cbaba416cba9b1b4a886c4bbab,0x4eaa86c1e197a1b430d986c5130d8baf,0xb90d986c01eb19eb19eb1919eb19eb1b,0xeb19d86cc91c9c86c6295e1eb19b86c6,0x1f86c19e86c0b1c931d71c911e46c3e1,0xc19196c0b119096c710b11ea19ea0b3e,0x8396c7111a86c0b1e1f46cc26c8e1296,0x596c71993e1eac911eac9056cd26c6e1,0xba31d1896cea1931d13f1c911796cc98,0xa9f85c30d31d605c31d156c31d0b396c,0x6c30de96c31dd96c31dc96cba88996c5,0x5c30d8b5be66cba696c8ba2b096cbac8,0xc30d8f96c39586ccbba131d30d095ca3,0x9ea19ea19eb190b1ea19ea19ea1191a6,0x3a6cea19ea19ea193bf191bf96c04ea1,0xd086c256ce26c19796ceb19eb19eb19,0xa6c90d5b996c0686c7a0b11990d025c9,0x2199111705c6bf5bf66c356cf26cee14,0x1f3c456c41999dbc9142d290b85ba96c,0xa0ee91b49a5a6ca9896c7b999a9a0b9a,0xe9ec4cd23ce9556ce9e95a6ceb19e944,0x1d1b51d151d43f2e1b99bb996c3a9a4d,0x6c09a9805c51d2f3ce23c30d656c51d5,0x3f3c286ca90b9a186c4ae97a6cbaaba9,0xabae9aa6cba8abc96cd929a9295cfc4c,0xcba691ba8babae9616ca90babbaba6c4,0xe91d4c4a4aa9eb4a6b4a6b4a3b30dca6,0x4abb42d5b42d186cda6ce9d96c6919e9,0x6b4a6be99aebe96c2b0b0e9a4f3c0eeb,0xebf96c344ae92d4c4a6b4a1e6b4a6b4a,0x6ce98a6ce91b6c4a0b6c6b4a6b4ae9e9,0x4d3d4c4bfa4d386c6b016ce9ea6ce9ca,0xe9a2b6ca4d0a6c986c3786c7ae96be9a,0x76c916c30d51dda6c51d30d51d9a6c7,0xb1a6c30d091b999a0b9a6f3c0bf30d5b,0x90d01da1d1b51da1d1801d1e10d991bc,0x6c856ce9192aeb19bb2a6c89401d801d,0x93b6c2a192ac9444c19033ceb1990d48,0x4b6c90d0b6ce9119a86c19492a90de91,0xd10dea4a10d4a56c4ea47a45b6c7a444,0x9e10d1b6c4a3a6cea49499410d4aea10,0x56c036ca16c90d801d4b6ca1d90d801d,0xb4a6c90d8910d9910d7a10d133c90db,0xa6d9d96ed5c6b988b4956676eb7d0fab,0x939593395a5b69d98f3c5aebeb76963,0x59ae3395a398bf0b739399f3c5a39ab5,0x590e395886c0e5c3873393950e395333,0xab0d6b6c0e0a380a595a0a0a3600650d,0xf0d986c055a0a5a0a0a5a0a5a5a0a35,0x1a1a01a0001a1ae6f50d00061e0791e,0x5708f667661a1a6b6c50d70a86c9bf49,0xa5ada5395da6da63a6552e5c6623a60,0x5da66766395a3e5c390b72e39539395a,0x5cf607003a6554e5c69623a6057753a6,0x7b6c62d5e5c4900291d07705da91d00,0x6c490200d07705000550d50d6070091d,0x3939539397b6c0ab0d55ada500d055f8,0x1d79f6073e0390a096c30a73939b0d0a,0x7074e091d8b6c62d6e5c490291d550d9,0x66562d000d55296c490200d5550d50d6,0x6c350d539550d39395553950a2550d57,0x51e398b6c0a39550d559b6c550d53939,0x63939496c7e5c356b6c0a75393953939,0xe39b0d5a89f47f0e392394b047fab6c2,0xa4e39b0d5a47fcb6c0e39bb6c596c090,0x63939db6c5a696c8e5c093973e39b0d5,0xc9e5c66701e1a6cfdbd1e60eb6060606,0x5ab6c5525f92b5055761a1a0bbb6c796,0xa50c5768eb6c5ae5c695595cda56b2c5,0xd0f9390c6c5896c6923955da3954b025,0xb6c0a5a1a0c6c21deb6c0621d0ab0d21,0xb6c23e3921c6c996c38f0d21d63f21db,0xa96c095905ca3da9fa3d0e7b3baaa3df,0x9399b6cab55a39555395ab52c6c51c6c,0xdada553953c6cb0d1e5395ab96cd9653,0x1d55584c6cbe5c6955695c7b2ccb6c55,0xc5556c6c0ad96c69050a0aab50a53952,0xa5397c6ce96c6955393953955b0d5a50,0xab0d0a5a0a0ab0d0a39b0d0ab0d50a0,0xd0ab0d0aaf3c0a0ab0d8c6cf96c30b0d,0x5a0a5a21d7c6c21d4c6c0a5a0a9c6cb0,0xd0a6cce5c30a08390af0d8b2c0adb6c,0x2c7af2e39a3d6c6ca3d5c6c9e39ac6cf,0xd22e1a20b8c6c1a6cde5c093920e39d3,0x68c6c2a6c8903baa3baa1a1aaa3baa80,0x5c4902bb1e1afdd21d0eb606061e4b06,0xf1e1aaa3baa80dce1a9c6c21d3a6cee,0xf9d97b1c6c4a6cfe5c891a21a01a07fe,0xcd9bc6c5959559d9ab2cd9382dd959d9,0xb2c349d6059338b34979cc6c595950f5,0xb6c1f5c94ddb37d4c233cbb2c49d3899,0xa0d80dcc6c3b0959daa22e0bb9dc6c3e,0xc09fb6c2f5cca69a05cbf3c333c59d09,0x969c0d3c0d33c0d6049b2c5934979dc6,0x80dc0d40dc0d3b8940dc0d30c6c5a6c8,0x5b3533c40d73f7baa1a40ddc6c0e3b89,0x5a095595953555b69569d9d91c6c6a6c,0xfb2cd90e59382dd95d9ec6cab555f5c6,0x93593593590d6c5956f5c59d9fc6c559,0xc59b0d8d4c50e5982deb2c5959b0d535,0x92d6c82d59593c6c51b4f5c793591d6,0x93d6c58f5c09d90909509592e09d90e,0x99d4c0c2c3d6c333c0ddb2c5a0a593e3,0xd6c40dec6cdb3e09eb4c6c9f5c33c5c6,0x5c6caf5c094c5c69cf3c1e092d6c70d0,0xc70edb09395935b69693955b69d9d9db,0x39395359359359359396d6c395d6ccf5,0xa6cdf5c73593959393951e5939395959,0xa33c0d0a6d6c0a594e339395959395b,0x90970d6b70d8b1e095b0aca6c00a690a,0xcdb2c5933340d6c6cda6c090b870d8b0,0xd7c6cea6c3c0d69c0d333d6c5a0a480,0x70d1e40d3b1b5b091b70d40dc0d8b09c,0xf0d1c2c335a0a6e38c6cfa6cab370d1b,0x36b6c0a0b6cef5c8b337d6c35a544c0a,0xdf0d3593593599d6c1e593598d6cf0d3,0xd9c6cb0d1b6cff5c8b35959b0d1e6bb0,0xd40d40d2ec0d40dc0dc0d1b70dc0dc0,0xd5adf0d40df0d40d4d6c8d6c1b70d1b7,0x898960ac6cf0d2b6c006c898b09fb3c0,0xab3ab366890833c6079689089895f1c3,0xb89891a1a9e897d6c32891a03b6c106c,0x91a1a4b6c206c490e89933c1a1a6f1c3,0x1e689066089897f1c3b66608d6c40d28,0x89899d6c5926605b6c306c893b649]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((s17_d_7_0 ++ (s17_d_7_1 ++ s17_d_7_2)) ++ (s17_d_7_3 ++ (s17_d_7_4 ++ s17_d_7_5)))
theorem s17_l_7 : LevelNA s17_T 7 s17_d_7 := (LevelNA_append (LevelNA_append s17_l_7_0 (LevelNA_append s17_l_7_1 s17_l_7_2)) (LevelNA_append s17_l_7_3 (LevelNA_append s17_l_7_4 s17_l_7_5)))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 1393 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := decSt W_tab 315 [0x2de2a703481,0x331df6b2a,0x2dd93a76cce,0x386a487e36002,0x386bb762ca47e,0x3bf12f9a6d1d2,0x2ddaf7b0bc7,0x2eb5852a806,0x25f5ab323,0x3b69cb2848fb1,0x386a487e36b01,0x2dd9387bc3f,0x386a487e36b02,0x2dd91add62f,0x2d8fbfdf350,0x386a4aeffbf47,0x386bb764c6d7f,0x386a4aeffbf45,0x2eb54b712e8,0x2dd93a772df,0x386a4afcc2273,0x2de0e7e4d94,0x386a4af62269d,0x2dd93ea088e,0x386a4c93481fb,0x2f6caeeca1d,0x386a4aeffbf3c,0x2dd93a76a44,0x2dd93a76cbc,0x2dd9387a176,0x386a4aeffbf3d,0x2ddb8ca2a6a,0x2d9231a478b,0xe2181f29fb9,0x2dd9412e9b1,0x2dda628e5d6,0x386a487e35d83,0x2ddaf798825,0x2eb549749de,0x386a487eae1f7,0x2dd93923a67,0x3048f98843f,0x2f6cacf0113,0x386a487e35fee,0x2dd9387b12c,0x386a487e35ff0,0x2dd938ab860,0x2d8fbfde83d,0xe215ad6406b,0x386bb762ca480,0x3bf130c49977d,0x386bb762ca473,0x2dda62a66f7,0x386c6ff07215e,0x386bb762d5e35,0x3873be80c3ae1,0x386bb762d0a89,0x39795c05462e3,0x2eb673a0f92,0x386bb762caa8f,0x2dda62a6f89,0x3b69cc527555c,0x386bc4e49a7e7,0x4ba1d4a974150,0x386bbb1cbcdeb,0x2ddcf26caae,0x386c269573e7c,0x2f6dd71c6c7,0x386bb762ca46a,0x2dda62a66ee,0x386bb762ca46c,0x2dda62a6966,0x2dda628e5cc,0x386bb762ca484,0x2dd9387a147,0x386bb762ca46e,0x2efea472cb9,0xe38491f84e7,0x2dd94466403,0x2de4a1bf5f4,0x30b6c667e17,0x386a487e35d8e,0x2eb549749e9,0x2dd93923a72,0x3048bdea9c4,0x386a487e36d77,0x2dd9387beb5,0x2dd938ac5e9,0x2dd91add8a5,0xe215ad64df4,0x3bf12f9a6d1c7,0x3bf12f9a6d7e3,0x30b7021e245,0x30b6cac2107,0x30b84a00b89,0x37e0e4f01ba,0x3bf12f9a6d1be,0x30b7021d9aa,0x30b7021dc22,0x30b70205888,0x468fcc99b23b,0x386a51b0d8073,0x2dd93ff3aec,0x386a487e35dcc,0x386eb99e372b8,0x2ddcd49dd6b,0x386a487e35dc4,0x4793d1698809d,0x386c6ec645ba8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelNA s17_T 8 s17_d_8_0 := levelStepA_fast (nl := 1393) (nx := s17_x_7) (decHints s17_P 4353 [0x22d90ae722c3d069d98c4dd966d12d77,0x79dd976dd9778b2d222b922279d94902,0x92792279795e7227979d3d59772286d0,0xd224b029a6d5e722797996d5977889d7,0x853d643d29772e24b0222b4d6003d633,0x59598a366d88a69f2d88a7eb722f4d08,0xd88a513d8aa6d212d4b063d612d7098a,0x4d88ae2d88a6a12d83d8ad2d22d8a73,0x96753a14d513d529095d3d5953eb696a,0xd03ab6d55505d53a23a4b0524d4503d2,0x7b4d00f9580c0014d0f98907979049c3,0x91d4b025d015d0291d0f912d00b4d4b0,0x4d602224b0224b003d699d573d12d8e7,0x41b7e722b9d0d6d6a9d5834d773e2b,0xde6d4776e2b4d00b4d00022b4d00b4d0,0x72e2b4d022b4d03bd2d2e7221e0f6d22,0x797907077979049eb692207d088844d7,0xb4d4b07b4d00f9f9d9d083d0f9090,0x512d677296617d00d4b0505ed0200d05,0x5d192b8b43d12999189d411b2d1214b0,0x837d81116e9d11845d1e144d4134d111,0x111c6d1199111e3d7a1e1d4d2e1c3f19,0x91154d1986ed1e173e15ed0b1111be6d,0x76dd9569695254b0677512d5695eb77d,0x12d535dbb5a9d1e512d5f3d095595953,0x5539512d56953953993d56ed539512d5,0x39c2ddb093939596d5939393512d512d,0x45d395752e3952bf6d39395393925d0a,0xd1e01a6e0490490790393964d0a3955b,0xa1a000b9d001a1a2b04d0f4d08900086,0xa6d2e1d4b0671a1a893d005b27d00701,0x957d5938ede1d296987ed81de1d298a,0x3fe1d5b5298aede1d88f9de1d74de1d4,0xbed59362967eb7296969291ad467297e,0x2772ced4293ad2977d292ad287f4b009,0xf2b9211d8984d091e2e3f224b097fe1d,0x663b62e72260047ed777288ded28f3,0x3f7772260885d667775d42e2601e2796,0xb9222e0d60087d60904f3e7224b08bd,0x97e1d633d2234f08814f6778fed2e24b,0x1d644f6e1d661fd2e62e1d6004f66672,0x3e62984d66298ede1d603d6a7f6e1d6e,0x97d29666b9654f6796496d9e1d66687d,0x64fe1d1e2727272227ad3a1e66add966,0xd72b92e26cbf64f0c274f1e26661fd60,0xf9496884f692fd8e2b92b91e2eb67b57,0x29e1d1e29ad68885fd2283fd2e2eb679,0x593e1d6969e1d6e1d66969e1d2227e1d,0xb74d1e2cade1de1dbad2aad2224b0b92,0x6228a7d22660b92226649066367e2608,0x19b21b4b07fd2977296629722608ead6,0x293fd29429a9fed42955d29429f9d43d,0x99fd297129dbfc97298fd4c7d293ba7d,0x92a497d29a944f10fd175d41c9112942,0x95d17294dadc91aad4c98b295b74f7a2,0x7b9ed723e761e767e7d11bd488d7d29,0xb5d663bfad772e2601e2660066da6226,0x53d6b9666796496a4f6691e676622608,0x971e81bad66614f3e629ded662977f66,0x696698d4fd967298b4f1668c5d66d7d2,0x969e1d5b85d5a393ade1d5f3d2e4f4b0,0x8bead39e1db0de1d096fd5936add95a6,0x8de1d5a69e1d8cfde1d39e1d885b1b2b,0x5ad39eed5a39394adb0d5a39c2d39390,0xbc7d7e1d39b7d5a09397bcbf59835a39,0x4907966000628d3918d5a2bd5af7d395,0xd66636634f060465d4aed0f4d00eb606,0x3e2dfd1a4bbfd66601bd4701acad669a,0xaa2baa7ad809a7f2e23baa6b67d7e2b9,0xd6dfdaa4b4bb4faa226b8fd723baaa0d,0x9605f2e60e6b09f4f6669eb76f2d6663,0x91e6815f6661e8bb96c7f679649670e6,0x2938d094bd5932913d3e69d7f0966696,0x695910f3098ebf595930988ffd5938ed,0x9096b096940f0945f335f298825f2969,0x960f6950f8ab9b9090911d09f4f2b9b,0x98848d0e097bd098f5d0e094bd59370f,0xed81d06d81d73d8a22eeb7696b0958d0,0x8f7f59593099bd8a68d593309f5d5938,0x978d3b0f81da0f8a8bbd69695994d309,0xd597edd2d8a25959379590365973cbd0,0x593595936a88d8a68d5936a6bd0e59ff,0x769dbd6a0e59308f8a8c0f5935998d0e,0x8aa8d8ab9cb4b005f66b7709e0f8a6b7,0xbd098a0959598a316d098a6b0900fd3f,0xf098a8afbd0e09ebd090988dfa8a8a9,0x901f8ab90e09e0d090090cd6b70909f,0x911f090955ffa8a1cd1e09fad0d095bd,0xd895e6b0909b8dfa090965f8a821f5e0,0xb3e3095bebd59335933097bd592e3483,0xb3e38b363232cd5b1e326d1edc8d469d,0xe0941f3394d33095b33310f374d9bb93,0xcd8ae8da9d8d095b1e371f6a851f5e30,0xde2d99a94a915f1094cd593a96969293,0x51fa94db6bbbda2d8bd4ae925fdb29f9,0x8f4ae91ea9885fa975fa9881fa9f8da9,0x990fa93b990ea9cb0ea9efda91a9a2d2,0xb4a61fe90ea9c8da9a9a2d6b5bd0f4ae,0x769696c5fa2d6cde9a9a98a5fa9a92be,0xda778a096a59338a8a69698a8a38f78a,0x1d8a8aa0fda8a8a520f9ed8a26a4b066,0x8a6da6a91fdaa5fda6a6a1ed6a8a08f2,0x9da0da8ab1f6a8a7cd50d8dada8aa1f7,0x6ddada6a80f21d50dda30fda26adadaf,0xdada6bf8ddada698a6a71f50d6adada2,0xab33363033596e38b37938cd6ac1f21d,0x1e337f7bbb78d3337f58d345f3aed04d,0x92be0bb90909d37f332b1b6b81f33db,0xd090970d8b0940f0967d6aa0d0e09d7f,0x6a6b18f09096b092cd0909dbd70d6acb,0xd46036d329335b33694309d8b09098cd,0x914d46d343acd43389d1f7979298b39c,0xcbcb5969596959ccd5953b60bcd32935,0xfcdcb598e1f89fbf7979593b49698b49,0x94bde3f3a593eb691dd50dd5959cb59,0xd20db99b11d8920d19d84d29b293b36d,0xa7dd0986dd20d6b095dd3a20d888882d,0xd842f090932f090920d20d812f3a8dd3,0x888862f09d5f3a89dd0920d20db90920,0x67d9769697dd29f5fd9e5f6969520d09,0x8add0988f593206f4b0662977d9d9553,0x8f5953eb693a538d29695816fd9eb695,0x1e5a2f3a23a505b8f452b1c5b5d9095a,0x329c8feb6542b1c5b58ddd929293a26f,0x693a3329336f42929d9529d8f090cf59,0x35346f3288b495356735b3f91bf97873,0x69595956f35674712f5b45b435b43a35,0xf59b2f266f7979590047979594949459,0xb459ffd5b424d576f595b459c2f4591c,0x90450e593ad2f5647b8f7555b4bb19d5,0x19f4f2f5996f509f4598e8f24886f795,0xfd956920d0900f1ad55b52cf3aac1c59,0xf5587d56757509cdd5953bdd5b57573c,0xf520da6f1e529f20db920d4b00954b56,0xf57539f5090920d20d3b9cd095bd09b6,0xb90920d20de0d5059f090950984cf503,0x20d098869f5edd0913f58c6f0920d20d,0xb498b3eb696955933b6032f591e36969,0x53f33eb695459330943f797959498b38,0x8d6f3295b3336959f4604342f29db333,0x95595592b552f2935979f34335cf4389,0xf63f5959cb595cb59899f292bd6f3cb5,0x6920dabc8f3aa9f52920d690e20d09eb,0xd88888f6f20d20d9b291be6f593d9eb,0x20d3bd1f6920db920d20de7f0987f3a2,0x920d20d5b66f3a60ed73a06f0920d09,0x7973f4917f20d090943f0920d20db909,0x20d0988885f1c0927f3a8c9f0920d20d,0x1c336920db2f3af1c36220de1f329333,0xb920d797999f498b38cf329498b333bf,0xdbcf3310f32ad3a20d33ff1c389cf5b3,0x30920d20d8ccf36d8f23aadd30920d20,0xa8602cb90920d20d8402c8b35b3302c3,0xfd92969d02c2920d090df388f9f3e9f3,0x6d29425fdb292905d9bcb5936969290a,0x93af42987b602c29c9f294c6f4291295,0xfa9b1d5df294292bdb2983df69291df2,0xb1da94a9b1d7b7b09f446f97d2914b98,0xa984af692948b9cf8b298bf6f7a292a4,0x97656eb69298b12cb1da12c47af296af,0x656757553a520f77d5093a59d12c3572,0x12c3ae12c554af3a23a4b03a56bc2f55,0xb5bacdda30fda57df3a58022c7561e5f,0x3a8bacf258bb9f2b505cf5da5da3aeb4,0x3e69ddf69cdf3a889df58df56b1af695,0x5936ad7b39509ebf1f5933ad51e69ddf,0x6959f9f309098bfdd59593309edd5f2f,0x969298af09a22c3922cd98df56b2af69,0x94545b572fd9299bcb5930afd95b5296,0xcd9657292bdb29edf4d9529ecf2949d2,0x35fdb5b5b9d1de22c29794cb29e8dd22,0x9a9d1d69f519f45d9529fb4dd29429a9,0x4922cd99df57af2969294abff1cd9a9d,0x598b3497959793db359359fdfd1df22c,0xf1c797959498b33323f5936082f591e3,0x3795933232c3593599af43adf4593898,0x4b16f3439d29d345f34b6d3332c598b,0x2ba12c4db38949b59df1d3f1dbba6f64,0x20d0920d20d09432cf1df22c4a22c36b,0xf09ced3a20d20d0920d20db90e0920d,0xf099b76f3a7ad36f23a92f095b46d094,0x88af09cdf3a8b3af6b09a0d63f892b53,0xe490089532cf949494870791e01b82b,0xe49ab3f9493bb90007700e4960692e0,0xb3791e360832c0b4949732c31e0632c4,0x96b32c0a32c494966706089932c4949d,0xd32c0c32c40e3b3b3333b0e49ab330e4,0xf32c293603efbf94949e32c0b498b1e3,0x94979142c6bab30e796042c00e796089,0x90b49542c897979442c3342c0242c294,0x42c360b9b98989932c09532c2b9b98b4,0x942c89842c0e89f32c36d7979742c496,0x9a32c0e4909b749498989888a42c8989,0x6bab30e792e089842c0e794300020e4,0xe070052c897979f42c300e42c4494979,0xc5e089890042c09cdd0d00b9000b32c2,0x49898900452cd0d008252c2e08989152,0x96089942c0e79333601e493b49fbf949,0x652c0552c449497936bab336152c00e7,0x8b49cb29852c36079794752c89797933,0x252c447b242c4294e941b42a4a941894,0x942a4c52c4c94797a4b52c48952c42a4,0xb199942a19c32c4a919632c411993f47,0x2a1993fe9552c419c9352c19e42c419e,0xf52c93f2a4e52ce9d52c192a44944,0xc42c0342c0acd50d2000d32c1e065e07,0xc50d2b952c00491e06df50d652c006df,0xa0a5b333732c9e3db333162c6df00062,0xb1e35a452c0af42c332dfd42c3442c35,0xae5bb989262c2df33062c0a2ba52c338,0x42c8946d7baa23de32c3b0989832c892,0xc890b4989752c8989052c892baa3b895,0x498362c3608989262c40d162caa2bb52,0xd09aafab11d211deb2989f32cbcd8b49,0xe04b07b0ab11d11d888662cb971dab11,0x7e0d0004b07979070779790498a62c1,0xd62c00c62cb971d0f90904b0e0d4b07,0x8f62c08971d0042c0ccdfae62c071d4b,0x71de0df909e0df9172c0e0df970e0d00,0x2cfa472c08272cabf971d71df971d089,0x4989aaf5930e496071d89e0df9e0d057,0x72c795930e8b0e496172c00e7960f949,0x360a72c8979795934949baf08772c796,0x671d07979279f94949608971d0e49e1f,0x72c08b72cb97971d6bab3797938b1e49,0xc79ecd59f991d71d89798b4949e72c3d,0xd0e799b5971d8971d4971db971d79142,0x98f72c695979672c79f971d71d6f9791,0x2cf98182c797971d0edbb971db96b895,0x949782c36071d898582c7979482c5938,0x2c242c42984a2915deb2949cb2979792,0x48882c294bb72c29a93b272c29842976,0x2d29492a297a4cb29b82c29ea29caf29,0x4872c7aea5bc62c7a2917a7a47aea4a7,0x298b29282c7a4c72c7a72d4a7a29a97a,0x606e82c72d7a297a4d82c4ac82ceacb,0x91d862c0342c0fcd21d0eb6706604b0,0x382cf9f9d72c091d21df9f9daf9f9baf,0x9092c91d0e4b0f82c21d2b882c4902f9,0x62c3442c3b0d25d359db30e593335935,0x959e72c3b0d6bd62c5959390e59392d9,0x2d0e593f82cb0d2b982c8b35959482c5,0x8971d898971d8971d71d8971d89192c9,0x80d91d89542c890dd880d91d71d71db9,0x4b09a0d80da72c89a0d80d291da0d889,0xda0d89192c70d092c91d2bcaf4989a0d,0x492c091e25dd2b92eb68292c222a0d80,0xd50f72b92e288792c28592c2b9211d89,0xa92c2e266b9222796496666967e2661d,0xbb292c6a11d09e92c222668c92c66228,0xa2c09882a2c0e091a2c0e095930a2c09,0x1e20db920d60f84b0a2c09ab392c5095,0x9b11d8920daa2c20d9a2c492c28a2c09,0x920dd970f0997f520d88888ba2c20db9,0x56d9751b2cd9090920d362c642c69d9b,0x495b2c0920d094b2cd9090920d582b2c,0x8b2c586b2c0920d20db90920d20d79d9,0xeb2c3b09db2c220d0988ab2cd99b2c09,0xc2c8989462c6dd1c2c890c2c6a2c3608,0xa2c59f962d89898884c2c89893c2c892,0x1d211d89471db9742c02f1c2c890c2c7,0x11d11d8889c2cb971dab11d098c2cab1,0xb066492c88dc2c1b2cd98a2c692772ab,0x81d2c2b9211d895e284d0d2c7ddf5d24,0x2883d2c2]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := decSt W_tab 315 [0x39795adb19d2d,0x2eb549749dc,0x386a4dd92ead0,0x3b69cb2848fa6,0x386a487e35d90,0x2dd9387a145,0x386a487e35d78,0x2dd9387aeb6,0x2dd938ab5ea,0x386a487e35d79,0x2dd91adc8a6,0x386a487e35d7c,0x2d8fbfde5c7,0x2dd94b4eaa4,0x3c32fb594,0x386a488c972c7,0x2dd93885c35,0x2d8fce3fb16,0x386c6ec645bc2,0x2dd9387a150,0x2ddaf7b71d2,0x2eb708ab1e1,0x2ddaf7b11d8,0x386c736eaef38,0x2ddde0e34c6,0x2f6e6c26916,0x386c6ec645b9f,0x2ddaf7b093d,0x2ddaf7b0bb5,0x2ddaf79881b,0x2dd9387a166,0x2fb607ee3ee,0xe43bf573c1c,0x2dd9499a9e2,0x2deb26fdc9c,0x386a48860fa8a,0x2dd9388074e,0x2dd922b65b8,0x2dd9387a17a,0x2eb5852ae17,0x2eb54dcecd9,0x2eb6cd0d75b,0x30244c213e4,0x39795adb19d24,0x2eb5852a57c,0x2eb5852a7f4,0x2eb5851245a,0x1f1280a47da1,0x2eb54974a20,0x25f5ab934,0x2eb5569bb6e,0x2eb54cc4546,0x2eb762179aa,0x271fbf535,0x2eb549749d3,0x25f5ab099,0x25f5ab311,0x2eb549749d4,0x25f592f77,0x25071c586,0x193ce133ce,0x2dd93dae494,0x2ddb157f67e,0x254455a95,0x2a625e889,0x3b69cb28495c2,0x386a487eae1ec,0x2dd9387a754,0x386a487eae1ed,0x2dd91b54d1a,0x2d8fc056a3b,0x2dd93daed31,0x2ddb157ff1b,0x254456332,0x342746084dd,0x2a625f126,0x2dd93cd4cd0,0x3048f9a0df2,0x2dd93923a5c,0x2542d29a4,0x2542d23aa,0x2dd93923a5d,0x254363914,0x2dd93923a60,0x2507c5e91,0x2de22fc7f75,0x2deaafc2790,0x386a4dd92eac7,0x2dd93cd4435,0x2dd93cd46ad,0xe21b085cb44,0x2dd9387a16d,0x304a4183736,0x374e2ef3bf6,0x3b69cb2848f9d,0x3048f9a0557,0x3048f9a07cf,0x3048f988435,0x3e198577701a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelNA s17_T 8 s17_d_8_1 := levelStepA_fast (nl := 1393) (nx := s17_x_7) (decHints s17_P 4130 [0x911d006d2c797911d4949eb2b2c32772,0x911d8d2c2e211d7d2c11d842c12f2797,0x227722211d11dbd2c289d2cb922211d0,0xb19d6bd2227911d0cd2c8b9a2c591a2c,0x2c22888fd2c2e211ded2c5e211ddd2cb,0x697e2c096e2c696b0960225e2c11d83e,0x909aaf099e2c098e2c0979798c2c1b09,0x90988be2c093b0bb909098d2cae2c20,0x33ee2c8b4949db4b2cd9aa2c6960093b,0xd211d09411dfe2c942c32f7bd797911d,0xb11d11d8880f2cb9c1dc1d893b091b11,0xf2c996f2c11d895f2c094f2c2b9b9991,0xc0e99fd2c99999dd3b4c2c7bbb592c17,0x4988df2c69cf2c6bf2c71b90e99888f2,0x2ca42cfb2dd48df3f199103c9979003c,0x3e993bbe2c0e995b9d2c11d2c11e9966,0x3c09703c2b9b90e998888203c1998b9,0xd842a6b2ca9a92c1b97f2c8b2911d898,0x3c0e991e2c998b29762cb42c56d8bd55,0x11b999213c9988888c03c1b90e998890,0x12d2c17aac2c2acb9bca2ca96b3b692c,0x88313c1998b93e993bce2c0e996bad2c,0xbc2c0cb9bda2cda4a2c7e27222999988,0xb93e23bde2c222862cc42ceb3dd80ff9,0x96b09698c13c09228883b8b5b8b8f2c,0xa2c696b09c92c5b909093b092098e13c,0x9eb3d2c0e0962f09f1f095939b2c09e,0xc6b098123c096b2bfb303c0e093f2c09,0x7c2c3b892c39db0e09523c09db098323,0xd2cdb0952d09962cd42c4ad3959cc2c3,0xb4b9b9f2cb9090952d52d0952d52d7bb,0x911d490b497911d7952d098bb913c399,0x797911d494989bb2c360b9893b098928,0xfb503c898911d898911d0e8911d8982f,0x911d823c891a8911d49897911d89ab2b,0x65d1aab0b2c35a2c6992c01a8932d898,0x2d8932d32d5d2c1a8932d8939d29d58d,0x32d895b3bb13c1aab3babaf2cb989893,0xb922279594901eeb9e72225900eeb777,0x22b23c06969a23c2977923c9b2221e8b,0xb778c23c7923b1eeb5e722793b69eb77,0x214b056967f23c1e23c779b22793b69e,0x1991c23c41e1fb19a9a911923c129111,0xa3e1fb19a9a911133c1e1033ca92e1a9,0xa9a91e173e1a90b3e1a91199111d23c7,0xb23c1e0593e04904907900011233c19,0x31e00b033c7033000300890001a1a330,0xd699d2ec2c607696906deb7799d1a1a3,0x68533c66433c666a333c6612d1e6d906,0x79f94967c4d6912d69678a833c66733c,0x6a0d2ceb68e5f12d668ab96afc2c933c,0xf9c33c66a12deb66b33c8aa33c66612d,0x77443c6a343c6243c12d143c6888d33c,0x778543c3e27960222603e72260663387,0x3e7226066a33c6568d5977722606638,0x7226066eaf59778743c4e27960022260,0x2224b05e7224b087d66b333c59bd6b77,0xd43c6c43c6b778a43c222b9222e0d600,0xeb7272226433cf43cec2cf7f222e43c0,0x68153c2053c6262226660222727691e2,0x94e2eb68453cfc2c353c88fabd091e26,0x26279f94961e2eb67272b96e2692b92b,0x94d32e2c53c688953c09228753c2653c,0x53c262664902226609e26066c33c6add,0x3c6966faf7226066f53c3228d53cb926,0x6d134d2663c4b06688363c29263cd916,0x997dc9298b633cf33c98f90fa9bbdc9c,0x53c99753c42a11b0b543ca9112d2ceac,0xac9173cc9888d63ca9c63cc9188888bd,0x9fba91b43c1843cc9643c1a9111273ce,0x7373c1e53cc99916b053c7ac92ac911a,0xeb77672bf11bfc9673cc9573ca9473c1,0x26066143c65a0fda7277973c677eb1e7,0x226066a73c5bb763c774e26600222602,0x9b733c5aa9d52eeb71eeb76969b73c69,0x593309c43c5eaf5933093d2c5936add9,0x73c5bb863c76959f53c309096b153c59,0x7666966f73c666e73c09d73c3c73cd9a,0x6394d2c66d9b0fda6d6d6b9666796496,0x966bb963c71e639d9da666d43c3e6da6,0x649079606183c660006083c3966c73cd,0x3001a5d2c66343c616f78d36b9d00eb,0x6d73c360bb0bf7066c53c61a1a36e43c,0xdaaab833c92fcbd095e2b96e2283c1b6,0x22bbb63c72a0daa2baa4b094e23baa7a,0xe7220ecb298777283caa083caae73c09,0x3c290e4922493bb92221efbf9f969f99,0xbf9f93f933877224949483c3f9f97738,0x3c0e3bb92223b0e492220e9bae72249f,0x367f9f9783c779b2249fbf9f93877858,0xc1117a1946fe911383c129111218b495,0xe911983c1e12a883c1e841543c991583,0x117a11643c1199111683c2e17a19a83c,0x7e3db2e3112a19b83ce91e173e17a0b1,0xc71e33939533935b333393933395483c,0x979c83c069049070393933395331b883,0xe790047d2c1e79459000b900077798b4,0x83c5900d83c4007907923d590e790000,0xe0d000e0d00056ffa777f83c23d7979e,0xcfa778093cb96e2e0d000e0d0005e722,0x898d2c0e79593393c0e49000221e0293,0x8493c790795930e7920e493e09b749,0x793c0e49b2f3222693c8979795934949,0x3c49893c0e491e2499b7491e27979079,0x49c93c3228a93cb97927922797907999,0x92e2d93c00079790791cf592e2798b49,0x93c069079790791e2492b92b920e7927,0x3c0e792797797dbb92b9792592f93c0e,0x94943a3c36647220079792a3c592280a,0xe42c4444a4e6d8424797940029797944,0x4a942b093c484ad2c7a429d83c447a44,0xa3c47a3cc946a3c4484a3c40a3c4a93c,0x1193c17a11c91847a4aa3c47a49a3c48,0xa3c0b84b93c0b14a7a4a9197a4593c0b,0xe767da3c17a47a4ca3c4aba3c1749941,0x2260004b000c2f21d7279b1e7499b2,0x59221e0ea3c21d5b4a3c777e260004b0,0x59f42c35af6d39359db30e5935933593,0x93c339293c39339339bd2c5959e83c0e,0xe593ea3c395b5a3c7359592a3c0e59c,0xa0d80d052c8976f70d2e2b99e2fa3c39,0x9a0da0d80d693c892e2a0daaf83ca0d,0xa0daaa0d89fa3c70d225b6a3c72a0d8,0x2e04dd2c0e794591e020000b3c2e0770,0x9792b3c59001b3c4007907923d590e79,0xe2e0d077722e0d0d2f88d7773b3c23d7,0x795939b3c3e0228b3c086b3c7784b3c2,0xab3c790795930e7928e070d70ced2c0e,0x3db3c59593222cb3cd70c79795931e08,0xc2eb3c2591e25937959034e272221e59,0x791c3c000e8f592e20e593593228fb3,0x79790793c3c02c3c0003e27273e27979,0x8d2e27979006c3c592284c3c0e792592,0xc228ac3c2eb3c288c3c0ae27c3c0f8f9,0x482d3c5b41d3c68fc3c7422ec3c08cc3,0x409f48c0f75d4c9d144d1214d3c47940,0x3c4ab3c14b3c1743c18481e2c7a41b3c,0xad3c19d3c18d3c4885d3c844b4c3c1fb,0xc3c7abb3c15b3c1843c11fd3c7a8888,0x75e3c14e3c7a881e3c170e3c14b5c3c1,0xd3c772e260226096f08f7279b2e76e3c,0x9303b68759593ae3c59229e3c084bab5,0x3e2c5959f2f5959385d35d523be3c597,0xc5939595930e593396b3c5eaf5959339,0x939598ce3c3959597e3c5ab6d3c59cc3,0xc39394e2c592b3ceeda3f3959ee3c0e5,0x3c598e3c39ab7d3c759595b6c3c397b3,0x5e2cac1c3b607d02e8b491e793bf39fe,0x3c599e3c0ab8d3c7791a3b68b3c0601a,0xdcb3c22a0d3b3c2cfdbdae21f3c1afe,0x29a8d1e71f3ca0d2bce3c22ab9d3c72a,0x929490bdd29692f3c7e74b74b72227b0,0x7f3c0884f3c29773f3c9b2e240b92227,0x22a62c0bddd988f3c3cfd916d6b77722,0x22279d94901e2af3cd9006e74b74b3e7,0x722ff3c0ef3cd9df3c6b778bf3c222b9,0x778304c2e2204c07e722b62c08004c77,0x9796e7227979cdd5977722704c08504c,0x4b040227979a04c59778804c79279227,0x7907077979049af3cd9069f9b04c0ebd,0x1d4b089004b0e0d4b0707e0d0004b079,0x4c1e04c7729c1d4b0500d04cb9c04cc,0xf3c129111b9bb4b0509114c6014c771f,0xf3c119999c62c1929ffbd0fd1fed1113,0xc110e994b3c093c11a43c1804c4116bb,0x9999814c1988514c111414c111998214,0x193c1e1b43c111904c7a1e16bcf3c1e1,0x4c198914c1e1b93e99d04c190e995b3c,0xb4b00966b77096b09eb77090959999b1,0x5953df3c095696b0950924f55f3c5b9c,0x4c0e0950e096b3cfa55c43c0950e0959,0x50909395695b6b0939509509c14c5591,0x952dd62c0a5ad393956f3c393950e09,0x952d097b3c293c0e395a04c59393935,0x9d14c0a3953956b214cb9090952d52d,0x3c1e032d000e14c2e04904907900052d,0xc0006bff3c1e08932da6ff0f34f0007f,0xd898c14c1e06b314cb908932d8900e43,0x24c09f14c3e7222e62c0b6f01f77732,0x778324c2e2224c0b9222e0d124c0003f,0x58a24c39f51cd6b77722924c0888524c,0x222e0d5001e2c24c5004e722f62c003f,0x7722134c0034c5f24c6b778d24c222b9,0xc778534c2e2434c01e722072c08234c7,0x2e0d000e0d0004cffa77722934c08734,0x4cfa778a34cb96e2e0d000e0d0003e72,0x2e2e0d077722e0d049f55f777221e0c3,0x909244c2e022144c08f34c778d34c,0xe084bf00009090090b98e0700909172c,0xe0df9152c0511f09224c009090009091,0xe0df970e0d00c24c5009c1de0df9544c,0xbf9644cc1de0dc1df9c1d03b09090090,0x1c1d09e0df9e0d0a44c09944c08744ca,0xc11b90e99e0d154c088e44c0988b44c7,0xbd24c11e998272c8252c8c6f821f8324,0x4c199998888254c12e992b4b1ba34c16,0x3e992b4b1bb34c16be24c19999888875,0x22472c013f65f27e799998888c54c1b9,0x64c0922364c083b8b254c4b72e2944c0,0xd0dedd0e09724c5b92e0900e6b70e094,0x54c4e09a44c0e09f34cfa5f24c2e09fa,0x764c09db09664c0909564cfa164c58b3,0x2bc34cdb0952d572c452c824cdb0e098,0x52d0985b264c398b454cb9090952d52d,0xd00023ffa00b9089000090007000e0d0,0xcfa008b554c890008989e0d7e08989e0,0x924c0032d890e0db64c000e0d8989964,0x8b654cb908932d6b134c08932d33fb8d,0x988e2c0e490e6960032d893b0b364c0,0x4c1e495e696244c0393c49496670696b,0x74c296969f64c0e64c290e3bb9098c6,0x9ae2cf9494960006969000174c094949,0x90007700e492eeb70e691e00e490e6b0,0x2960474c094949006969008274c0e3bb,0x9774c8b49492aa969674ca9574c6969,0x2c7a772c19a9a9e64cdb29a919fbeb19,0x4c2a43b99a94bf493c274c15bfce2c87,0x19a9a9a74ca9a919eb19974c2aa9a987,0x593c1919a919374c0b1195bfb74c7a2a,0x7a2a19a9a9cba97a99a9a919c9444c19,0x72e0d74c5bf2a190ea919c74c192ba9,0x2000180cde2cbaf00dadaf64c1e063e,0x4c180c00dada002b874c691e0dada0da,0x3b0909174c0e09aac70c4e0bb93e09e7,0xb0909693c893b0909474c09209a72c89,0xb36f973893b1e09e74caa2b974c6b093,0xe2c0e79333f9d9d3b333698b498b8b3d,0x3379379337979f9544cb04c0e79f934f,0x8b33360184c080c797933084cf9f74c4,0x1d07979279f949496009c1d797938b0e,0x3484c08284cb97936bab3349493b496c,0x4c33379379333f900dc1d09798b498b3,0x44cc1dc04cc1d6f9730e79f9309c1d58,0x9db3b3b96bab3338b38b33b379379f96,0xc1d5b33797933884cf98684c797933b6,0xed0947979433297979449984cd946960,0x41f2c7a429f74c444552c444c8da9445,0x4c84c448a84c42b284c61d4a9744c484,0xa47afba961d47a4f84c47a448d84c4ea,0xa61d61da9cba97aea844cd04c7a417a7,0xa4194ca9094cbb694994784c7a4384c7,0x26dda0eb6706604b00606294c61d7a47,0x5da0da000d2f2cf9f9084cf9f9652c05,0x94c54ba84c6902f9884cf9f9484c000d,0xb491e3b491e69594c69494c00d0e4b03,0xa44c5593335933093f2c593e3b0d50e3,0x9694c5b1e3394c54bb84c6969593e309,0xc1db909c1d3b09093b09c1dc1d09c1d0,0x84ca0d80d752c8953f2cd0980d00dc1d,0xb0909a0d80d200da0d8894b09a0d80d1,0x80da0d89694c09494c00d4bc84c6b093,0xa0d]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := decSt W_tab 315 [0x2de4dd5d07a,0x2ded21b9e0f,0x386a4c914b8e6,0x2dd93bc9ca2,0x2dd93bc9f1a,0x2d93d2f4135,0x35715f7f939,0x324a7693983,0x3149b819f6c,0x280e6667f,0x386c256b478bd,0x2ddabc12eb7,0x2ddabc1312f,0x2ddabbfad95,0x3572a762b1a,0x324bbe76b64,0x28deddc22,0x314afffd14d,0x280f70e12,0x2f6cacf0108,0x268ab52e8,0x268ab5560,0x2f6cacf0109,0x268a9d1c6,0x25071c5a6,0x386a487e352bc,0x386a4a968f773,0x2dd93a2df77,0x386a487e35287,0x386bdc10495db,0x2dda807542f,0x386a487e35295,0x3cfff87eb5600,0x386a487e3527a,0x2dd9387a142,0x386a487e35267,0x2dd938aaad7,0x386a487e35266,0x2dd91adbd93,0x386a487e35269,0x2d8fbfddab4,0xe215ad632e2,0x2dd9387a3fa,0x2dd93a2df79,0x2dd9387a3c5,0x2dda8075431,0x2dd9387a3d3,0x31931318250,0x2dd9387a3b8,0x2dd9387a12d,0x2dd9387a3a5,0x2542d25f5,0x2dd9387a3a4,0x2542ba25b,0x2dd9387a3a7,0x25071c7d8,0xb7bd18d9e,0x2dd9387a167,0x25071c587,0x386a487e354dc,0x2dd91adc009,0x2d8fbfddd2a,0x2dd938aad85,0x2dd938aae00,0x2dd938aad74,0x25074d1a5,0x2542d23b2,0x2dd938aad4c,0x2542eac03,0x2dd938aad4f,0x25074d180,0xb7bd49746,0x2dd9387a13f,0x2dd9387a163,0x2d8fbfddbef,0xe215ad6341d,0x2dd91adbedf,0x2dd91adbf56,0x2dd91adbf34,0x2dd91adbf03,0x2dd91adbed1,0x24e97e302,0xb79f7a8c8,0xe215ad637ce,0x250a0b26d,0x25071c5ad,0x6e447c997]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelNA s17_T 8 s17_d_8_2 := levelStepA_fast (nl := 1393) (nx := s17_x_7) (decHints s17_P 3656 [0x59362974b696b0920d20d5931e69293a,0xd79598b33e8bb98bb96b0920d20ddb3c,0x96969894c3a794ccb5920d3b90920d20,0x221e6b94c60e6922220d09a94c3994c2,0x22b922279649621eeb78bb9694e20e69,0xf94c696929e94c2221e66969228c94c2,0xea9aad1b9995932a4ca91a4c690a4ca9,0x99fb3cc94c1999b4ae91ea9794cdb290,0x4c0ea95a4c1994a4ca9a93a4c0e9943b,0x4a1a91d94ca911999b4ae97a4ca9a96a,0xea98a4c1b94e99a9a9cb0e3b0e990c3c,0xd0eda894c0eda5e272e299999a4ce91,0x1eda3b3a4cb94e2dadaf9da0da2221d5,0xc333cad1a3593338b3793e322aa4c21d,0x3b3ab338932d32d3363038932d333a94,0x1d1ecb29360032dab1e3aa4c1a3b4a4c,0xdb30e49671d06670793c4949608971d7,0xc29b9897971d2e3bb93bb949ab38cf29,0x322271d89ea4c294949da4c3ca4c0ba4,0x90f90e491e21e491e26000f90e49af1c,0xa4cb9279220e9b7273bb93bb94922606,0x330e49bf1c33360220049491b4c3228f,0x496c1d06670893c4949660009c1d8cf3,0xb4c3b37930e493b3bb93bb949ab3332e,0xd5b4c30e4960c1d5b33498b334b4c082,0x86b4cab33e496c1d060993c494989c1,0xc49cb29ab4c362c1d899b4c349498b4c,0x7bc91b9997979db4c49492acb4c2abb4,0x72c7ab72c2a192aba4c2a292a192a9cf,0xc2a6b4c2a2b4c3b99a93c1fa4c19999c,0x2a2a190c4c7bc91992a2a8eb4c994284,0xb110b4c0b11c9199992c4c7a2a191c4c,0xc7a2a197b4c2a3b4c2aa9190e99b93c0,0x99992a192a194c4ce93c4c1b93e99384,0x22d72c000ca4c000acf50d4e274e2,0x4c50d3beb4cb93e2484c0008b4c04b4c,0x333da4c3335a393e3db3db4e3221e05c,0x30952d52dc93c3331b4c3330952de72c,0xcf360052d5b1e35c4c393bfb4c3b35b3,0x671d066206c4c4949608971d71d0e49b,0x88c4cb98971d71dab3dcf7c4c331e49,0x49ccf322271d898cc4c4949bc4c3ac4c,0x4c49ec4c0e492220e491e260006c4c0e,0x2e20049492d4c32280d4cb92e26000fc,0x4c085d4c2283d4c2e2604e260202c41f,0x660009c1ddcf3330e49302c33360227d,0xc3b333ab3330e496c1d06620ec4c4949,0xd4c30e4960c1d5b33498b33ad4c088d4,0x4c08cd4cab36c1d060fc4c494989c1db,0x2e4c31e4c60e4c21c1d89fd4c34949ed,0xa8602c851f8a7d11b90e9984e4c492a8,0x4c2a0e991b0d4c1d53c11e9988c4c2a2,0x88ae4c199999e4c2a886e4c199992b8d,0x9d4c2a0e991b1d4c1e53c19999de4c2a,0x9f71f7e299991f4c2a886bf1b90e992b,0x4c082b6b6e4cb92222bad4c022ac4c0e,0x3eadfb3b35b3338b36323335f4c3224f,0xb4e30e095d4c33f53c333095b33f9f33,0xf4c3333936f4c095b332f4c396b7e4c5,0x52d52d2b2d4c30952dbc4c3b7d393097,0xb7e4952d098f4c33f4c396b8e4c3b309,0x6b9e4cb949ab3632d0608932d0df3608,0x8af4c29299f4c292932d898f4c34f4c0,0x119b22940529df4c1298b29cf4c42929,0xdf4c12984ef4c1291842912942985f29,0xeac91df95f111dbfc92911105ceb680b,0x5c42a563ca9014c0d3c4fc3cfaf1c03c,0x3c66d02c3cd672e68888305c0e4c9920,0x805c6796496666966114c61d3c4e8170,0x5c1668905c76661b17d6681e94c66b96,0x8b29f05c429298d05c2929c05c2929b0,0xa9db292937d9bcb593015cdb29ff4c29,0x15c4a9115c291e4cd44c429d03c29429,0x3df29a99fdb3fca881b015cdb297bf52,0x2d3c563c1163ccae03cb82cc52c0ea98,0x5c2e4c99815c4715c2a615c1a4c4e44c,0x82c852ca92ba90afd9a9a97fd5888891,0xc53d3c3a3c56d975263cd95ca5b803c7,0xd949498e15cd92a4ca9984cd9a9caf44,0x9225c55bd8dca3e4cab4cb9d98025c79,0x5c29297a2929625cca8425c69d9325cd,0x29b25c429315c3608b298925c2929872,0x2a2a054c429013c292a429295b2919eb,0x2d4b25c429415c59f94e25c48c25c29,0xa94154c4844113c2a447a429444a4c3f,0x35c298b2929235c448035c4f25cdb4c4,0x1998b29429515c29105c29429435c293,0x8535c299999429213c8b292942928f29,0x94cb298835c69296735c729b98b29994,0x41663c18b297f2c8b2945df294cd2917,0x8a35c18b297b2941e994774c0e994d3c,0xa91291e35c405c171762969999d35c48,0x111214b05da66305c7719984f35c2a11,0x3c4a3c11763c111ea194afa5f95d1fad,0x5c1545c118345c716245c18045c1115d,0xcf9035c08b7b915cda115c1845c11864,0x3c2b882c2b952c6b1af6bf8d213b535,0x5c99116e4ceb4c13a4ca84c874c118b9,0x5cb15ca92ba969e45c29d9d45c188894,0xc692ba9905c599055c42aa91db29a9f4,0x92af0ea9a5d6ed09b35c593325cd9a15,0x4ca9354c6d3c863c0b9a413c4ae96afa,0x98455c2ba9922c886b945c7e4c9aa9b8,0xb505c39ef4ca9855ca9755ca9655ca9a,0x5bc7d5b45d099a4b635c59135c3d25c3,0x3c5a3c883c9a9a9ba03c2b982c2ba52c,0x8b045c990b9a8e4cfb4c9a454c214c7d,0x2a42a2947a4449449792979b55c9a8db,0x4e94198947979449494425c3609942a4,0xcbb45c42a42a554c42a4613c7a442a44,0x42ae55c42a4d55c2a42a47a44947941b,0xbd45b27d8910dd35c47bc15c346605c0,0x314c0bf033c10d4abb03ca12c46b81f1,0x5c10d7b3b9b145c99410d4a4c10d654c,0xc896b7bd15c095b2b705c21be8b999f5,0xcaf2bb52c8b3af6b18f6b8fd11a0d235,0x45c19999c84c974c9d3c6a3c1b63c12b,0x129265c7a841298065c111291b87b3bd,0xe840b1e841e129429465c291365c1991,0x865c1365c111765c48565c1172912941,0xbd3c7a3cad3cc91c63cc911a65ceac98,0x18c65c7ac92ac9173cc9a9b65c1514c1,0x35cc9e65c1617d1ae4cc915a4ceac999,0xb298375ca9a9129275c1175cc98f65ce,0xa9675ca9865c2999a9db29575ccba94d,0xa9b3d854c614ccd3c4e9a9a9b3d29429,0x5c4a9a98775c6929db294be4ce9a9a94,0xca888b75ca9675ca93b465ca75cb3d97,0xdd3c8a3ca83c173c085c1f75c8d63ca9,0x2a8185cca7a4ca98d84ca9ca954c714c,0x5c8d8dcace4c0c4c99ca8585c7a8385c,0x2a0b129d85cca8b85cf45c8985ca9878,0xbc929992a2a298095c2a2adb298e85c,0x54c199a3c419eb1957f297a295c4b75c,0x395c19cb292a2942a1957fe942a19c9a,0x47a295c4c75c4ea4595c57f2a4495ce9,0xa47aeab54c814c7a417a7a47aea4a02d,0x794994695c7a42c4c7a02d4a7a4a97a7,0xa95c129995c02d7a47a4895c4a795c6b,0x298d75c29a65c297a42a298c95cdb298,0x2941e994b74c0e99fd3c41273c10e994,0x929617d72999991a5c488e95c18b298b,0xa9a99f4c2911b9998b29794cb298d8d6,0xe3c41373c18b2999997a292a4c05c29,0x99994a5c43a5ca92a5c841e9943b0e99,0x7be65c111992e15a5c2a1e1a9111d7d1,0x1ea0b1e11e3cba3c1e1473c2e1ea19eb,0x18ba5c1aa5c19a5c118a5c1986a5c73e,0x18a4c094cc74c15b2b9beb875c1da5c1,0xafa92b5c1888ea5c72a5c99116bf3c4c,0x8b565c99a93b5ca9cba92a0ea910ea97,0x3c4ae9573c0e0b9af95c4ae9985c0ea9,0xfe4ce99a0ea9194c0e0b9ad54c914c2e,0x97b5ca985b5c9a4b5ce96b6a5c2beb4a,0x83c9a6b2b495c8b665ca99b5ca98b5ca,0x90b9a0f4c4c4c9ae54ca14c3e3cca3cb,0xb842a47a4cb5c9a89b6b7a5c693a5c9,0xd47a42a4b85c4c9499197a42a197a42a,0xde97a42a19c9f54c197a42a19eb1910,0x7adb5c10dab5ce90b5c194947a42a191,0x5c6b8b765c2afb5c7a2a7aeb5c2a7a2a,0xd9a4c10d064cb14c1bf233c10d1a5cc8,0xe990c5c10d5b1b7b8a5c494a5c997a10,0x74c5e3cda3c12bf12b6bd85c6b275c17,0x5c66967671b85b1b2b5c1b90e99294cd,0x76772260c12c38f6777b92227964901c,0x82c5c77e35c405c662e2607776e3c677,0x7973c7722d12c8772e9b79b749492260,0x76966d9224c5c8775a5cf35c49492277,0x3539d956969552c5c254b0665775da57,0xe3c21d55a73c5539555dab5d50939593,0xa5695c73c5395c5c6a5c3953950a3957,0x5954c5c30e3953c5c39395da5da5395d,0xa3c0e3953939b0d0af7d393950953939,0x9039396c5c0a7a5c045c753e3958e3ce,0xe0600060006004b0007c5c4e04907907,0xc145c701a1b600060001a1ae12c91f62,0xf728e71e266008c5c6661a1a85c5c8a5,0x26089c5c8345c77662e2602260f12ca1,0x26022605dada726e71e26600bc5c6662,0xc000cc5c0002260da5aa5c545c77663e,0xe24b000224b000022c50d726e71e2dc5,0x5c0fc5c02200ec5c50dba5c645c77003,0xc745c777c5c01e2122c7cd723e72220d,0x5cb93e2eb622eb67dfb1f6e281d5cca5,0x5dada6d5c57565225d5c683d5cda5c84,0x51d5c50d395da559c5c2397d5c5f9da0,0x5dada39813c21d50d8df5dada53d5c39,0xdea5c945c695392f4c50d395dada394c,0x9dd5cdacd5cdabd5c3989d5c398d5c21,0xcf82c062c394d5c39392bec5c39ac5c3,0x5cfa5ca45c69397da393f4c5c4c39913,0x66e0204b0004b0004b070000e5c398ed,0xb0001a21d4b0001aa13c4b000adf21d0,0x4b09e3c09bf1aed5c21d0b5cb45c4904,0xab13cbdfc1f05d5c6060602e5c4b04b0,0x3e5c1a5b8d5c1b5cc45c490701aaa4c1,0x5cb9272494ce74c092c162ccdf8cdee2,0x598b369ddf69657d90b85b9d5c2b5cd4,0x593ddf0e69c4f5b909d13c9b79794e5c,0x96b09464c5ae3c593b73c696b098e13c,0x5c5f45cb15ce8dd9595f4c30e69594c6,0x966b70e09d13c096e5c095e5c369696d,0x3696b09095930e69e4f579598b3b9096,0xb5c055cb909595b3092e6b0e09be3c59,0x33597e38b379309097e5c369697d5c53,0x3ca22c333bfd93d337e5c36303335e5c,0xdb3c0d333c0d564cc14cd73c333c0d02,0xe5cce0bb9098e5cc0d8d5cfb4b5c155c,0xd40d8af0e09d5ddb09093b0e0920e096,0xc6b09694c0e09ce3c70d39e73c0e0970,0x9339e5c539d98e5c40d9d5c395b5c255,0x569ce5c7e6b0909223cd9be5c59ae5c5,0x6f4c309664c5de3c593098323c593e5d,0xe5c09de5c3bd5c58455c6969325cd959,0xb090939d90f5c59395933fe5c3939d9e,0x959393093953959330939593393956e6,0x359333db091f5c33957b5c655c76939d,0x4c5593309523c333ab56e69593335933,0x2f5c5b33cd5c58b5c755c69db2e30986,0x5e69ce5c695959330909db0e09223c09,0xb0909595b30e09ee3c593090959308d5,0x93db33309093f5c3dd5c59b5c855c696,0x33c0d623c593335a0a9e359333593335,0xd5c0aab5c955c8b3593335a964c0a593,0x3de5c36f5c595f5c359359334f5cc0de,0xda64cd14cc0ddaf18d64d33f5c31f5c,0xd0e097f5cc0d8bf9bbb5ca55c8b3db3c,0x2f5c09db09ee5c52d52d0952d52d0952,0xb9096b093bffa3c39192c262c28ddb09,0x9a0dbe5bb9891b4f5c0e5c39cb5cb55c,0x1aa0d0e899af7baa1a893b090e8920e8,0xbf1adb5cc55c4989a0d0e89a0d0e2baa,0x183c6089823c232c34949604f5c40d9,0x97c5c0eb5cd55cab3498f5c0e496e14c,0xc59bb1a7979af5c1e799f5c895f5c874,0xe55cb96b8959f932d32d9b598932d332,0x2d8932d898932d896f5c592e5cf9fb5c,0x89a0d9f5c891a89a0d32d8932d32d893,0x5cf55cb90b4989283c1a432c09ddfd1a,0xdb3b3e5c1a0c]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ (s17_d_8_1 ++ s17_d_8_2))
theorem s17_l_8 : LevelNA s17_T 8 s17_d_8 := (LevelNA_append s17_l_8_0 (LevelNA_append s17_l_8_1 s17_l_8_2))
def s17_x_8 := toC16 s17_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_8 : 295 = s17_d_8.length := by decide +kernel
def s17_d_9 : List (List Nat) := decSt W_tab 315 [0x2dd9387a141,0x2dd93a76a42,0x2dd9387a138,0x2dda62a66ec,0x2dd9387a143,0x30b7021d9a8,0x2dd9387a136,0x2dd93885c33,0x2ddaf7b093b,0x2dd9388074c,0x2eb5852a57a,0x25f5ab097,0x2dd9387a752,0x2542d29a2,0x2dd93cd4433,0x3048f9a0555,0x2dd93bc9ca0,0x2ddabc12eb5,0x268ab52e6,0x2dd9387a12d,0x2542d2107,0x2dd9387a12f,0x2542d237f,0x2dd9387a12e,0x2542b9fe5,0x2dd9387a131,0x25071c562,0xb7bd18b28]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelNA s17_T 9 s17_d_9 := levelStepA_fast (nl := 295) (nx := s17_x_8) (decHints s17_P 1182 [0xd4d08c3d7f2d74b777c4d791e766d777,0x77889d772e2d3d0777879d77776d7722,0x3d6767253deb6803d7f2d72233d0896d,0xdeb6b92813d79649663d669f4d2c2d7f,0x6925d215d68824d614d78e2d283d62d2,0x936934d69abc3db90e693b0e6999deb7,0x69f6d696b0988d6d593a9d696b09c6d5,0xd5ed09d9d36969888c9d69695944d30e,0x3dc3f7837d6920d88817d6934d69abb2,0xd798ed49d3f20d697ed6920d88886ed6,0xd88881ad6988877f20d8f9db920d857,0x7d360b90e4997f493b49ced9b7493ad2,0xd49496ded055d49496089f3f4984d491,0x4d04f0b4949eed385d0865d2e49ab34a,0x70e8bfb9b5971d87d4984d4945d59f9d,0x4971d59793b69797914ffbf98fed7979,0x8b49a7f5944ff9834fb9795ad797924f,0x3d279cbf498864f698897d7254f71d0e,0x3fd0eb9884f22fd20eb97bf3f8dbc6d5,0xb77dad777b9b988889ad28885fd2eb98,0x1eeb3e7eb774b777ead791e72259069e,0xeba9d69676d722fad069eb1e78b7d222,0x295d79fd6dbf7eb7722fdeb663d68c7d,0xd781bd20bd6b928d7d7964962269f969,0x96ed877b4f7772bd2c5d6a4f6f7d69b5,0x499b7779b77dbf774b777c4f77722494,0x7f3b679d7224949e4f81e78d4f0e4922,0x2d5d79b7767284f7979bfd0e7955d496,0x793bd0e79cfd49259793b690e79e5d49,0xd8b86d7f4f20e8b49dfd5928d7808db9,0x2efd7915f2c7f79fd728ad7905f54dd6,0x725f77710f2e7f798800f7838d798d7f,0xf791e7820f1e7b9b9fed093db9dc2d77,0x840f2eb945f00eb98bd5d1e795d77735,0xb97bded64de6d6bd7b9b9f5d0860f1e7,0xb98888f7f7868d2eb98888bd787bd7b9,0xeb76b093fd14f49496969a0f0e6960b9,0xb49698bb90e69658d0e5d49496969b0f,0x9d3d98d0949491e6988d0878d0e49693,0x9c1d4fd7979c0f79794ad497edf6d69f,0xc1d3b496969f9ab45f797970e8bfbf96,0x6d69a8df98dbdb97908f7979d0f49c1d,0x95930e69fbd0e69d2d2ebdc1d0e8b491,0x93b0e8b0eb9efd5926969f0feb78bb9b,0x9d362b9b955f31e691cd280cd3eb9696,0xe4921f9b74962b9b924f0e4911f0e49f,0xeb9d0f0e4965f4931f493b3b0eb9cfd0,0x499edfb83d2b9b91e492cd326d28b8d2,0xdb9b9871f3b0eb9851f490bd2b9b941f,0xa5f698885f775fb9b918f49884cd28e8,0xb877f8eb8db889db999838f79c5f4988,0x8d99abab9b6b7b9bb7d999986fd88b8e,0x8888836d9988888a1f997bb8d995b5b7,0x8d995b5bcbd99abab9b6b7b9b7fd9988,0xeb7773dd756d9988888ecdb9e1f997bc,0x7224b067dfb14d7774b72777f1f9b1e7,0x87bdba1f2e24b027779b28d1e7b5d77,0xbebe3f07d712f2787dd702f76dd225dd,0x888ebdb7cd4b727b26d25b5b88d29ad9,0xdb969d5f0e3b490eeb70e6968f699dd2,0xbd593f7d0e6b09aad5931ad0e6905d96,0xdbb1f59f8d352d0e6916d0e6b09bb9b5,0xd69e5f6939d6982f69872f0962f36b5b,0xcd52dbb9bab7be4f52dbad9beedb6da6,0x8b4988f52d8ab6b5bdbc1fb96952d8b2,0xb0e492ad360b9498b0e493b0e9b70e49,0xe49ab38b0e496bbd08b0e496089cad8,0x998f498b4979add89f5f342f0db8cd8b,0xcbfad32da7d77ddb15d33d4916f8b497,0xd5b2b7b4bdb09db94932d55f32dcbf5d,0xbbf4f22bd29bab3addb25d27eb992f32,0x1b85b2b9dd2db36db9b96b98d]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
def s17_x_9 := toC16 s17_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_9 : 28 = s17_d_9.length := by decide +kernel
def s17_d_10 : List (List Nat) := decSt W_tab 315 [0x2542d2105]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelNA s17_T 10 s17_d_10 := levelStepA_fast (nl := 28) (nx := s17_x_9) (decHints s17_P 33 [0x53db98833db988888879db988888866d,0x4db98888888c2db98]) s17_cfg s17_l_9 s17_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 11 := lowSearchA s17_B s17_l_10 (by decide +kernel)

def s18_T : Nat := 17582035355803033941
def s18_R : List Nat := [0,1,2,3,4,5]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (6148914691236517205,11,[5,2,4,1,3]) := mkSliceA (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(6148914691236517205,11,[5,2,4,1,3])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[0,4,6,8,13,17,23,25,44,48,51,56,57,63],[1,7,10,12,24,32,38,59])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1,16,64,256,8192,131072,8388608,33554432,17592186044416,281474976710656,2251799813685248,72057594037927936,144115188075855872,9223372036854775808]
def s18_QM : List Nat := [2,128,1024,4096,16777216,4294967296,274877906944,576460752303423488]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 1 255 14 8 256 (ofL [72340172838076673,17661175009296]) (ofL [1152921504606846975,4503599627370495]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_11 : List (List Nat) := decSt W_tab 315 [0x375b369842a83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_11 : LevelNA s18_T 11 s18_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1efe0]) s18_cfg (LevelNA_nil s18_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 12 := lowSearchA s18_B s18_l_11 (by decide +kernel)

def T_raw : Nat := 17582035355803033941
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s18_B (by change LowNA s18_R s18_T 12; exact s18_L) h hlt

end PEqualNP.Outside.L_lib_25229

theorem PEqualNP.Outside.L_lib_25229 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582035355803033941 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25229.lower 11 h
  omega
