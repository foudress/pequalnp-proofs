import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25179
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0x5555555555555555,0xf0f00000f0f00000,0xf0f0f0f0f0f0f0f,0xfff0fff0fff0fff0,0xff00ff00ff00ff,0x3333333333333333,0xf0fffff0f0fffff,0xa0a0a0a0a0a0a0a0,0xffff0000ffff,0xeeeeeeeeeeeeeeee,0xfcfcccccfcfccccc],[0xfafaaaaafafaaaaa,0xaaaa0000aaaa0000,0xfff0ff00fff0ff00,0xcfcfcfcfcfcfcfcf,0xcfcfffffcfcfffff,0xa0a00000a0a00000,0xccccffffccccffff,0xf000f000f000f00,0x303333303033333,0xecececececececec,0xdddddddddddddddd,0xfcfcfcfcfcfcfcfc,0xe0e0e0e0e0e0e0e0,0xf0f0c0c0f0f0c0c0,0x5555000055550000,0xffffccccffffcccc],[0xeeeecccceeeecccc,0x5050505050505050,0xa0aaaaa0a0aaaaa,0xeeee0000eeee0000,0x1111111111111111,0xf00fff00f00fff0,0xc0c0f0f0c0c0f0f0,0xfafafafafafafafa,0x5f5f5f5f5f5f5f5f,0xafaf0f0fafaf0f0f,0xfefeeeeefefeeeee,0xafafafafafafafaf,0xf0f3f3f0f0f3f3f,0xa8a88888a8a88888,0x5555ffff5555ffff,0xf5f55555f5f55555],[0x5050f0f05050f0f0,0xfcfc0000fcfc0000,0x5050000050500000,0xf00ff000f00ff00,0x505555505055555,0xaa00aa00aa00aa00,0xf000f000f000f000,0xfafaeaeafafaeaea,0xc8c88888c8c88888,0xffffcfcfffffcfcf,0xefefefefefefefef,0xafafffffafafffff,0xfafa0000fafa0000,0xcfc0fff0cfc0fff0,0xe0e00000e0e00000,0xcdcdddddcdcddddd],[0xffff0f0fffff0f0f,0xececccccececcccc,0x303ffff0303ffff,0xf0fff0fff0fff0ff,0x3030303030303030,0xff55ff55ff55ff55,0x1313131313131313,0xa0a08080a0a08080,0x3232222232322222,0xa8a8a8a8a8a8a8a8,0x5f505f505f505f50,0x1f1f1f1f1f1f1f1f,0x505ffff0505ffff,0xfafaf0f0fafaf0f0,0x8a8a8a8a8a8a8a8a,0xcfcf0000cfcf0000],[0xc0c0c0c0c0c0c0c0,0x55ff55ff55ff55ff,0xf5f5f5f5f5f5f5f5,0xeeeeffffeeeeffff,0xfff0ffc0fff0ffc0,0xf0f0a0a0f0f0a0a0,0x8888888888888888,0x5f5fffff5f5fffff,0xafaf0000afaf0000,0x5500550055005500,0x3232323232323232,0xefef0f0fefef0f0f,0xa0a0f0f0a0a0f0f0,0xceceeeeececeeeee,0x3333030333330303,0x1111ffff1111ffff],[0xecec0000ecec0000,0xe0e0c0c0e0e0c0c0,0x1111333311113333,0x303030303030303,0xffccffccffccffcc,0xfff0cfc0fff0cfc0,0xefefcfcfefefcfcf,0x202222202022222,0xfefeaaaafefeaaaa,0xffa0ffa0ffa0ffa0,0xfefeccccfefecccc,0xff000000ff000000,0x3f3f3f3f3f3f3f3f,0x44ee44ee44ee44ee,0xfaaafaaafaaafaaa,0xccffccffccffccff],[0xcdcdcdcdcdcdcdcd,0xfefefefefefefefe,0xefe0efe0efe0efe0,0x1010f0f01010f0f0,0x1010303010103030,0x5454fcfc5454fcfc,0xdcdcfcfcdcdcfcfc,0xff50fff0ff50fff0,0xe0e0f0f0e0e0f0f0,0xf003f000f003f00,0xafa0fff0afa0fff0,0xa5a55555a5a55555,0xcf00ff00cf00ff00,0xffe0ffe0ffe0ffe0,0xfefef0f0fefef0f0,0xe0eeeee0e0eeeee],[0xfefefcfcfefefcfc,0xa8a80000a8a80000,0xfdfd5555fdfd5555,0x202aaaa0202aaaa,0x5454545454545454,0xfdfdddddfdfddddd,0x8a8aaaaa8a8aaaaa,0xf5f50000f5f50000,0xfcfcfffffcfcffff,0xf8f8f8f8f8f8f8f8,0xc8c8c8c8c8c8c8c8,0xe4e4e4e4e4e4e4e4,0x10f010f010f010f0,0x1030103010301030,0x11ff11ff11ff11ff,0x1133113311331133],[0x50f050f050f050f0,0xee00ee00ee00ee00,0xeecceecceecceecc,0xf303f000f303f,0x1f101f101f101f10,0xafa00f00afa00f00,0x5f50fff05f50fff0,0xafaf8f8fafaf8f8f,0x2222020222220202,0xf1f11111f1f11111,0xefef0000efef0000,0x505373705053737,0x101333301013333,0xcdcdffffcdcdffff,0xa0a2a2a0a0a2a2a,0xefefccccefefcccc],[0x5050ffff5050ffff,0x3030ffff3030ffff,0xa8a8aaaaa8a8aaaa,0xfafac8c8fafac8c8,0x5757575757575757,0xffa0ff00ffa0ff00,0xffaaaaaaffaaaaaa,0xffffffff00000000]]

def s0_T : Nat := 11140386617063807642
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16,128]
def s0_QM : List Nat := [1,4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,8,4,5,6,9,10,7,11,12,13,15,14],[16,17,18,19]]
def s0_d_2 : List (List Nat) := decSt W_tab 169 [0x197,0xd36,0x43b,0xd3a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 169 [0x3c24d5,0x1aa78,0x18432,0x15072,0x234e3b,0xc348b,0xc3539,0x7147,0x14f5e,0x152b4,0x738f,0x7128,0xe6aa,0x1504a,0x197,0xe66d,0x15be9,0x8b8ae,0x8b7ff,0xd36]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 10 [0x881888080]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 20 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 169 [0xdd6565,0xe37e55,0xdd651b,0xb835c46,0xdd9937,0x1842e,0x80f8b9a,0xc3487,0xdd6514,0x14f62,0xdd6519,0x15010,0xdd6516,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 20) (nx := s0_x_3) (decHints s0_P 29 [0xb488bb584b84884b788846288888880,0x3b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 14 = s0_d_4.length := by decide +kernel
def s0_d_5 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelNA s0_T 5 s0_d_5 := levelStepA_fast (nl := 14) (nx := s0_x_4) (decHints s0_P 14 [0x88888888888880]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 6 := lowSearchA s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 8029759185026510703
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0]],[0,1,2,3,5,6],[4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,4,8,32,64]
def s1_QM : List Nat := [16,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,4,5,8,2,15,7,10,11,12,16,19,9,24,18],[25,23,3,13,14,6]]
def s1_d_2 : List (List Nat) := decSt W_tab 169 [0x8da,0xd41]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 169 [0x158f1,0x18439,0xc3492,0x15072,0x15753,0x782e,0x14fa6,0x1504a,0x14f5e,0x152b4,0xe66d,0x15be9,0x8b8ae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [0x8080]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 13 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 169 [0xdd6565,0xe37e55,0xdd651b,0x14f69,0xb835c46,0xdd6519,0x15010,0xdd6516,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 13) (nx := s1_x_3) (decHints s1_P 23 [0x9db4295bbb319cb884272b682cb8800]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 9 = s1_d_4.length := by decide +kernel
def s1_d_5 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelNA s1_T 5 s1_d_5 := levelStepA_fast (nl := 9) (nx := s1_x_4) (decHints s1_P 14 [0x888388885b88880]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 6 := lowSearchA s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,5,2]]
def s2_d_2 : List (List Nat) := decSt W_tab 169 [0x8ec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 169 [0x1505c,0x14f62,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 5 [0x43210]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 1953184666628070171
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,16]
def s3_QM : List Nat := [4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_3 : List (List Nat) := decSt W_tab 169 [0x1589c,0x70f0,0x14f62,0x15010,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 5 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 5 [0x88880]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 10055284024492657547
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,8,128]
def s4_QM : List Nat := [4,16,32,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1995406557389593521
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (3689348814741910323,6,[2,3,0]) := mkSliceA (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SlicePropA s5_R s5_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SlicePropA s5_R s5_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SlicePropA s5_R s5_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SlicePropA s5_R s5_T (1085102592571150095,4,[3,0,1]) := mkSliceA (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SlicePropA s5_R s5_T (71777214294589695,4,[2,0,1]) := mkSliceA (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceDA := [(3689348814741910323,6,[2,3,0]),(14757395258967641292,5,[0,2,3]),(17361641481138401520,5,[0,1,3]),(18374966859414961920,5,[0,1,2]),(1085102592571150095,4,[3,0,1]),(71777214294589695,4,[2,0,1])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,0),(2,2,0),(1,4,1)]),(1,[(0,0,1),(0,0,2)]),(0,[(2,2,0),(0,1,2)]),(0,[(0,2,0),(0,2,1)]),(1,[(0,0,1)]),(2,[(1,0,1)]),(0,[]),(3,[(1,0,1)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(1,[(2,2,0)]),(1,[(0,0,2)]),(2,[]),(0,[(0,2,0)]),(4,[]),(5,[]),(3,[]),(0,[(0,2,1),(2,3,0)]),(3,[(0,0,2)]),(2,[(2,0,0)]),(0,[(0,2,0),(2,2,0)]),(0,[(0,2,0),(2,1,0)]),(0,[(2,2,0),(1,3,1)]),(3,[(2,0,0)]),(0,[(2,1,0)]),(2,[(2,2,0)]),(0,[(2,2,0),(2,1,0)]),(3,[(2,2,0)]),(0,[(2,1,0),(2,0,0)]),(1,[]),(0,[(0,0,1)])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[2]],[0,4,5,7,8,9,11,12],[1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [1,16,32,128,256,512,2048,4096]
def s5_QM : List Nat := [2,4,8,64,1024,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 31 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[12,16,6,8,14,29,31,13,33,23,24,34,32,35,36,39],[19,5,7,44,15,18,49,37,38,40,43,45,25,3,4,9],[10,41,46,48,47,22,52,53,0,2,54,61,42,67,20,50],[51,75,26,1,57,58,62,11,64,17,70,69,21,27,28,55],[59,60,65,30,71,66,72,74,73]]
def s5_d_2 : List (List Nat) := decSt W_tab 169 [0x903,0x2ec2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 169 [0x69266,0x15073,0x1eb880]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [0x3900d66]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 3 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 169 [0xe3a15d,0x451c7ac,0x6ad32,0xe37f4e,0x12d2cfe,0x451ac98,0x156fccd,0x1424ef36,0xe381aa,0x451a94b,0x77bf19f,0x131f839,0x77bd68b,0x4a8ec2,0x6137ea,0xdd99e4,0x4aa0f6,0x14240ec2,0x4f5516,0x1447c344,0x1447c348,0x17e1818c,0x4c4971]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 11 [0x900d6810d0b649b0d639]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 23 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := decSt W_tab 169 [0xc35fbf8d,0x12d25c2,0xc37136bf,0xc35fbf86,0x127f384,0xe37f06,0x9227d9f1,0xc359acdb,0x9227bedd,0x131f0fd,0x4aa98e,0xdd6560,0xc2c6cefa,0x1271310,0x4a8e7a,0xe26cda19,0xc3712d85,0xd4c5bce1a,0x9227ba3e,0xc359a858,0x1424e5f8,0xdd67bc,0x4a8b2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 23) (nx := s5_x_4) (decHints s5_P 121 [0x3d0d590b998998696a59c0d6a0920d86,0x1a8a7928a69a9a979e0d327a7a0a30d2,0xd095a4901d9a2a6a40d49a787a06f0d,0x8bfb3b8021d11daa18b39c98ab5a8b95,0x1d0bca0692ad9e960d31d040dba6b089,0xa198bcb886bbb10d8b0a70d1b5b01eb4,0x4a51dfa8b13eaa0daa1990d4b11980dd,0x61dfa10db]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 23 = s5_d_5.length := by decide +kernel
def s5_d_6 : List (List Nat) := decSt W_tab 169 [0x127f380,0xc359a59f,0x1270bd4,0xc3712d81,0xc359a598,0x127ea46,0xdd6518]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelNA s5_T 6 s5_d_6 := levelStepA_fast (nl := 23) (nx := s5_x_5) (decHints s5_P 139 [0x269a981d9955839992b3e5a9820d9986,0x49772b41a7479070a40404f900614554,0x5284aa4093a3b7782aa1d877d99a91d,0x59339311ba1b00c1d45223104b1dca00,0x8970d333e9e1d3194b30dd1d894b0a6b,0x1ea1990d9b332389ca1e380d1902df1d,0xfa829291be92129294a4b1bab296b4e]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 7 = s5_d_6.length := by decide +kernel
def s5_d_7 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelNA s5_T 7 s5_d_7 := levelStepA_fast (nl := 7) (nx := s5_x_6) (decHints s5_P 21 [0xf91b90228590391e21879088622]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 8 := lowSearchA s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 10995706271387654296
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [1,2,4,32,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,4,1,2]]
def s6_d_3 : List (List Nat) := decSt W_tab 169 [0x116f53,0x15010,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 5 [0x83810]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 11000209939735550120
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (17361641481138401520,6,[0,1,3]) := mkSliceA (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceDA := [(17361641481138401520,6,[0,1,3]),(3689348814741910323,5,[2,0,3]),(18374966859414961920,5,[0,1,2])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,0),(2,2,0),(1,4,1)]),(0,[]),(1,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(1,[(2,1,0)]),(0,[(1,1,2),(2,0,0)]),(2,[(2,0,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,2,0)]),(2,[]),(2,[(2,1,0)]),(1,[(2,2,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,2,0),(1,3,1)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,1,2)]),(0,[(2,2,0)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[3,5,7,11,12,15],[0,1,2,4,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,128,2048,4096,32768]
def s7_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 19 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,10,3,1,4,5,12,7,22,18,20,16,17,19,23,11],[14,21,15,25,6,8,9,24,26,27,28,31,32,35,36,37],[0,13,29,30,33,34,38]]
def s7_d_3 : List (List Nat) := decSt W_tab 169 [0x1270c54,0x1270c55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 169 [0xc359a621,0xc359a622,0x1270c58,0xdf98de,0x10dc44a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 3 [0x8a859]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 5 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 169 [0xc398d60c,0xc35fbedd,0xc359a5b7,0x962e6627,0xc399459d,0xc359a5e4,0xc359c7ec,0xc35a3782,0x132f9ec219,0x1d10165f,0xc364f9a5,0xc359a5ec,0xc35a17d2,0x9227ba3e,0xc364f9a9,0xc359a890,0x127ed98,0xdd67bc,0xddda9a,0x10dc446]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 5) (nx := s7_x_4) (decHints s7_P 43 [0x120b78cb4b021b558850888282983593,0xab067b0e0b669aab108790be9ab]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 20 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 169 [0xc35fbed9,0xc359a5c8,0x1d10165b,0xc359a598,0x127ea46,0x127eaf4,0xdd6518]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 20) (nx := s7_x_5) (decHints s7_P 125 [0xb113339396905ba99903b3b1593bb1e0,0xb008fb15b10001149db00139886b4b14,0xa54a23a21a27b922db51ba32aa01149d,0xa445e06a7225a531e22a752227da22c,0x19198b6111ea1e17a5b442b3a3044479,0x19197a62b4a31194b6]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 7 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 7) (nx := s7_x_6) (decHints s7_P 23 [0xdb133f908093339b1833312933fb0]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 8 := lowSearchA s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 11502087481254191007
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,2,4,8,16,128]
def s8_QM : List Nat := [32,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,1,2]]
def s8_d_2 : List (List Nat) := decSt W_tab 169 [0x3586]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelNA s8_T 2 s8_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := decSt W_tab 169 [0x14f69,0x15010,0x70eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 1 [0]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x83810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 10997676626289858719
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (6148914691236517205,5,[2,3,1]) := mkSliceA (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (3689348814741910323,5,[2,3,0]) := mkSliceA (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SlicePropA s9_R s9_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceDA := [(6148914691236517205,5,[2,3,1]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,5,[2,3,0]),(71777214294589695,5,[0,1,2])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,0)]),(1,[]),(0,[(1,0,1)]),(0,[(2,2,0)]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[]),(2,[(1,0,1)]),(1,[(1,0,2)]),(3,[]),(2,[(2,0,0)]),(2,[(2,1,0)]),(1,[(2,1,0)]),(3,[(2,2,0)]),(1,[(2,2,0)]),(2,[]),(3,[(2,1,0)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[0]],[0,1,2,3,4,7,11,12,15],[5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,8,16,128,2048,4096,32768]
def s9_QM : List Nat := [32,64,256,512,1024,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 17 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[9,6,15,1,14,4,17,13,19,12,18,2,10,25,27,20],[3,5,7,8,21,23,26,28,31,33,35,11,24,37,16,29],[22,38,41,42,30,32,36,40,44,0,52,57,53,54,59,34],[66,39,56,63,69,43,64,58,65]]
def s9_d_3 : List (List Nat) := decSt W_tab 169 [0x3edc6,0x436b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 2 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 169 [0x2c88bbe,0x2a31150,0x2a84c86,0x2974dc8,0x127eb44,0x1283432,0x2982f35,0x297c2ee,0x2976920,0x1293f95,0xdf98de,0x981e0d,0x981dff]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [0x861b6]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 13 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 169 [0xc365d8c7,0xe349ce44,0x1b67b0f7e,0xc359a5b7,0xc6cd7646,0x962e6627,0xca9bec13,0xca8bcc66,0x1c11aed6f,0x2a84bd4,0xcdff9d7c,0xcdfebe57,0xc359a5f6,0x799b7ea40,0x2982c91,0x1b674f63f,0x2974d6c,0x127ed98,0xc35a1b1c,0x1278151,0xddda9a,0xc359c14e,0x9227bb9e,0x9227bb90,0xc2d91583,0x4a8b3b,0xc359a59a,0x4a8b2d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 13) (nx := s9_x_4) (decHints s9_P 79 [0xb9cbfb398b960a8a9ab888896396810d,0x7bbeb0198cb0195b3ba93a792a4909bb,0x26a1be9522b6b6a89b217b44a5a0440,0x7aba05440f9aa077734eb00b69]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 28 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 169 [0xc35fbed9,0xcdff9cca,0x2982bdf,0x127eaf4,0xc359a59a,0x1270bcf,0xdd6518]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 28) (nx := s9_x_5) (decHints s9_P 125 [0xe9b95b1b220d2fb11883b21093086111,0x333840d4b33385939fb39ca30d869130,0x9120a192b7b8969893e233880aa960d8,0x7a0d49f9530090d80d29a15a198870d8,0x44945fb54ba7c0d49aa53b2ab0d1a4da,0xf0d3aca99fb994e000d7ea49e0d51d0d,0x2b1b5a3a01d9910]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 7 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelNA s9_T 7 s9_d_7 := levelStepA_fast (nl := 7) (nx := s9_x_6) (decHints s9_P 21 [0xcb0883b26910930328b231ab161]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 8 := lowSearchA s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 11168816023509900031
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (3689348814741910323,6,[0,2,3]) := mkSliceA (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceDA := [(3689348814741910323,6,[0,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,2,3,4,5,6,7,9,11,12,15],[8,10,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,4096,32768]
def s10_QM : List Nat := [256,1024,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 15 12 4 16 18764998447377 281474976710655 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7fe0]) s10_cfg (LevelNA_nil s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 3399988123389603631
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32]
def s11_QM : List Nat := [16,64,128]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := decSt W_tab 169 [0x14f5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 4 := lowSearchA s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12389310145789668335
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[0,1,2,3,5,6,7,8,9,11,13,15],[4,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,4,8,32,64,128,256,512,2048,8192,32768]
def s12_QM : List Nat := [16,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 15 12 4 16 18764998447377 281474976710655 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x6e0]) s12_cfg (LevelNA_nil s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12155119391699085487
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceDA := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,3,5,7,11,13,15],[4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,32,128,2048,8192,32768]
def s13_QM : List Nat := [16,64,256,512,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_4 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 5 := lowSearchA s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 255301699471344523
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,3,7,8,9],[2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,8,128,256,512]
def s14_QM : List Nat := [4,16,32,64,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 169 [0x127ea42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x6e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 10997694287195383983
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (67555025218437360,6,[0,1,4]) := mkSliceA (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (3689348814741910323,8,[2,3,0,4]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (6148820867675914240,5,[2,3,1]) := mkSliceA (w := 16) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (14355442858917939,6,[0,4,2]) := mkSliceA (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (3689292520605548544,5,[2,3,0]) := mkSliceA (w := 16) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (17294086455919964160,6,[0,1,4]) := mkSliceA (w := 12) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (56294136361779,4,[0,2,3]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (71777214294589695,7,[0,1,4,2]) := mkSliceA (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (23925738098196565,4,[4,1,2]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (281470681808895,5,[0,1,2,3]) := mkSliceA (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (2459565876494606882,5,[2,3,4]) := mkSliceA (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (6148914691236517205,6,[4,2,3,1]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SlicePropA s15_R s15_T (3674993371882992384,5,[2,0,4]) := mkSliceA (w := 8) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_18 : SlicePropA s15_R s15_T (1229782938247303441,4,[4,2,3]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceDA := [(67555025218437360,6,[0,1,4]),(3689348814741910323,8,[2,3,0,4]),(18374966859414961920,8,[0,1,2,4]),(6148820867675914240,5,[2,3,1]),(14355442858917939,6,[0,4,2]),(18446462603027742720,8,[0,1,2,3]),(71776119077928960,5,[0,1,2]),(3689292520605548544,5,[2,3,0]),(17294086455919964160,6,[0,1,4]),(56294136361779,4,[0,2,3]),(71777214294589695,7,[0,1,4,2]),(18374686483949813760,5,[0,1,2]),(23925738098196565,4,[4,1,2]),(12297829382473034410,6,[1,2,3,4]),(281470681808895,5,[0,1,2,3]),(2459565876494606882,5,[2,3,4]),(6148914691236517205,6,[4,2,3,1]),(3674993371882992384,5,[2,0,4]),(1229782938247303441,4,[4,2,3])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_18
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0),(1,3,1)]),(1,[(0,2,0),(1,0,1),(0,0,3),(2,4,0),(0,7,5)]),(1,[(0,2,0),(1,0,1),(0,0,3),(2,6,0),(0,7,5)]),(1,[(1,0,1),(2,0,0),(1,2,5),(1,5,3),(0,6,4)]),(1,[(1,0,1),(2,0,0),(1,2,5),(1,5,3),(0,4,7)]),(2,[(1,0,1),(0,4,3),(2,5,0),(0,6,2)]),(0,[(2,2,0)]),(3,[(1,0,1)]),(4,[(2,1,0)]),(1,[(0,2,0),(0,0,3),(2,5,0)]),(3,[(2,0,0)]),(3,[(2,1,0)]),(0,[(1,1,2)]),(1,[(0,2,0),(1,0,1),(0,0,3),(2,4,0)]),(1,[(0,2,0),(1,0,1),(0,0,3),(2,6,0)]),(5,[(1,2,3),(1,1,2),(0,5,0)]),(0,[(2,0,0)]),(6,[]),(0,[]),(2,[(0,0,3),(1,4,1),(2,5,0),(0,6,2)]),(0,[(2,0,0),(2,2,0),(1,4,1)]),(5,[(1,1,2),(1,2,3),(2,0,0)]),(1,[(1,0,1),(2,2,0),(2,3,0)]),(4,[(2,0,0)]),(7,[(1,0,1)]),(8,[(2,2,0),(1,3,1)]),(5,[(2,0,0),(2,2,0),(0,5,3)]),(1,[(0,2,0),(1,0,1),(0,0,3)]),(1,[(1,0,1),(0,0,3),(2,5,0),(0,6,4)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,1,0)]),(0,[(2,1,0),(2,2,0)]),(5,[(1,2,3),(2,2,0)]),(4,[(2,2,0),(1,3,1)]),(5,[(1,2,3),(2,0,0)]),(1,[(1,0,1),(2,0,0),(1,2,5),(1,5,3)]),(1,[(1,0,1),(2,0,0),(1,2,5),(0,6,4)]),(1,[(1,0,1),(2,0,0),(1,5,3),(0,4,6)]),(4,[(0,2,1),(2,3,0)]),(9,[]),(0,[(2,0,0),(2,1,0),(0,4,2)]),(5,[(2,0,0),(2,1,0)]),(5,[(2,0,0),(2,2,0)]),(5,[(2,1,0),(2,2,0)]),(5,[(2,0,0),(2,3,0)]),(8,[]),(10,[]),(0,[(1,0,1)]),(11,[]),(2,[(0,2,3),(2,0,0)]),(8,[(2,2,0)]),(2,[(2,0,0),(2,2,0)]),(12,[]),(2,[(2,0,0),(2,3,0)]),(2,[]),(2,[(1,0,1),(0,4,3),(2,5,0)]),(13,[]),(14,[]),(1,[]),(5,[]),(1,[(2,0,0)]),(4,[]),(5,[(1,1,2),(1,2,3)]),(3,[]),(7,[]),(15,[]),(2,[(2,1,0),(2,2,0)]),(2,[(1,1,3),(0,2,4),(2,5,0)]),(5,[(1,2,3),(2,1,0)]),(5,[(0,0,2),(1,2,3)]),(0,[(1,0,2)]),(16,[(1,1,2)]),(1,[(0,2,0),(0,0,3),(2,4,0)]),(5,[(1,1,2),(0,4,0)]),(2,[(0,2,3),(1,1,4),(2,0,0)]),(2,[(0,2,3),(1,1,4),(2,5,0)]),(2,[(0,2,3),(2,0,0),(2,1,0)]),(2,[(0,2,3),(2,0,0),(2,4,0)]),(2,[(0,2,3),(2,1,0),(2,4,0)]),(2,[(0,2,3),(2,4,0),(1,5,1)]),(17,[]),(2,[(2,0,0),(2,1,0),(2,2,0)]),(2,[(2,1,0),(2,2,0),(2,3,0)]),(2,[(2,2,0),(2,3,0),(1,5,1)]),(2,[(2,3,0),(1,4,1),(0,5,2)]),(1,[(0,2,0),(2,3,0),(0,5,0)]),(0,[(1,1,2),(2,3,0)]),(15,[(2,2,0)]),(13,[(2,3,0)]),(2,[(0,0,3),(1,4,1),(2,5,0)]),(1,[(2,2,0),(2,0,0)]),(5,[(2,2,0)]),(16,[]),(13,[(1,1,2)]),(2,[(0,0,3),(2,4,0),(0,5,2)]),(0,[(0,0,2)]),(0,[(2,0,0),(2,1,0)]),(5,[(1,2,3),(2,2,0),(1,5,0)]),(13,[(2,1,0)]),(13,[(2,2,0)]),(8,[(0,0,2)]),(5,[(2,2,0),(1,4,0)]),(1,[(0,2,0),(2,3,0)]),(1,[(0,2,0)]),(1,[(1,0,1),(2,3,0)]),(8,[(2,0,0)]),(1,[(0,0,3),(2,2,0),(2,4,0)]),(7,[(2,2,0)]),(5,[(1,1,2),(2,0,0)]),(4,[(2,0,0),(2,1,0)]),(0,[(1,1,2),(2,0,0)]),(1,[(1,0,1),(0,0,3),(2,2,0)]),(5,[(2,2,0),(0,4,3)]),(1,[(1,0,1),(0,0,3),(2,5,0)]),(1,[(1,0,1),(2,2,0),(2,0,0)]),(5,[(1,2,3),(2,0,0),(2,2,0)]),(15,[(0,0,2)]),(8,[(1,1,2)]),(1,[(0,0,3),(1,4,1),(2,2,0)]),(2,[(1,1,3),(0,2,4),(2,0,0)]),(8,[(1,1,2),(2,0,0)]),(1,[(0,0,3),(2,2,0),(2,0,0)]),(1,[(0,0,3),(2,2,0),(2,1,0)]),(5,[(2,2,0),(2,3,0)]),(1,[(2,2,0),(2,0,0),(0,5,1)]),(1,[(2,2,0),(2,0,0),(2,1,0)]),(5,[(2,0,0),(2,2,0),(2,3,0)]),(5,[(2,1,0),(2,2,0),(0,5,3)]),(1,[(1,0,1),(0,0,3)]),(5,[(1,2,3),(1,1,2),(2,5,0)]),(5,[(1,2,3),(2,1,0),(2,2,0)]),(5,[(1,2,3),(2,2,0),(1,5,1)]),(5,[(1,2,3),(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,1,0),(2,3,0)]),(10,[(2,0,0),(2,2,0)]),(2,[(2,0,0),(2,3,0),(1,5,1)]),(1,[(1,0,1),(2,0,0)]),(1,[(1,0,1),(2,0,0),(1,2,5)]),(1,[(1,0,1),(2,0,0),(1,5,3)]),(1,[(1,0,1),(2,0,0),(2,3,0)]),(1,[(2,0,0),(0,4,1),(2,3,0)]),(2,[(1,1,3),(2,0,0)]),(2,[(2,0,0)]),(8,[(2,1,0)]),(1,[(0,0,3),(2,0,0)]),(1,[(0,0,3),(2,1,0)]),(1,[(0,2,0),(0,0,3)]),(2,[(0,2,3),(1,0,4),(0,1,5)]),(1,[(0,0,3),(1,2,4)]),(13,[(0,1,3)]),(1,[(0,0,3),(2,4,0),(2,0,0)]),(8,[(1,1,2),(2,3,0)]),(1,[(0,0,3),(2,4,0)]),(2,[(0,2,3),(1,1,4)]),(1,[(0,0,3),(2,2,0)]),(5,[(2,2,0),(1,4,1)]),(8,[(2,0,0),(2,1,0)]),(8,[(2,0,0),(2,2,0)]),(8,[(2,1,0),(2,2,0)]),(5,[(2,0,0),(2,1,0),(2,2,0)]),(2,[(0,2,3),(2,1,0)]),(5,[(2,1,0),(2,3,0)]),(5,[(2,1,0),(2,2,0),(2,3,0)]),(5,[(0,0,2),(2,3,0)]),(7,[(2,1,0)]),(7,[(2,0,0)]),(3,[(0,2,0)]),(2,[(2,0,0),(2,2,0),(2,3,0)]),(18,[]),(3,[(2,2,0)]),(1,[(2,2,0),(2,0,0),(1,5,3)]),(5,[(2,0,0),(2,1,0),(2,3,0)]),(1,[(2,2,0),(2,3,0)]),(1,[(2,2,0),(2,0,0),(2,3,0)]),(1,[(2,0,0),(1,4,3)]),(0,[(2,1,0),(0,3,2)]),(1,[(2,0,0),(1,2,4),(1,4,3)]),(1,[(2,0,0),(1,4,2)]),(1,[(2,0,0),(1,4,2),(2,3,0)]),(1,[(2,0,0),(2,3,0)]),(1,[(2,0,0),(0,4,1)]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,1,0)]),(7,[(0,2,0)]),(1,[(0,2,0),(1,0,1)]),(2,[(1,0,1),(0,2,3)]),(2,[(1,0,1),(2,2,0)]),(1,[(0,2,0),(2,0,0)]),(2,[(1,0,1),(2,3,0)]),(8,[(1,0,1)]),(2,[(1,0,1),(0,4,2)]),(1,[(0,0,3)]),(1,[(0,2,0),(2,1,0)]),(5,[(1,0,1),(0,4,2)]),(5,[(1,0,1),(1,2,3)]),(5,[(1,0,1),(2,3,0)]),(1,[(0,2,3),(1,0,1)]),(2,[(1,0,1),(0,4,3)]),(5,[(1,0,1)]),(4,[(0,0,1)]),(5,[(1,0,1),(2,2,0)]),(1,[(0,2,3),(2,0,0)]),(1,[(1,0,1),(2,2,0)]),(2,[(1,0,1),(2,0,0)]),(2,[(1,0,1),(2,4,0)]),(1,[(0,0,3),(1,4,1)]),(5,[(1,0,1),(2,4,0)]),(16,[(2,1,0)]),(2,[(0,0,2),(1,4,1)]),(5,[(1,1,2)]),(5,[(0,0,2),(1,4,3),(2,1,0)]),(2,[(0,0,2),(2,1,0)]),(5,[(0,0,2),(2,2,0)]),(2,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(2,2,0)]),(5,[(1,2,3)]),(8,[(1,0,2)]),(2,[(0,2,3),(1,0,4)]),(5,[(2,0,0)]),(5,[(2,1,0)]),(2,[(2,0,0),(2,1,0)]),(10,[(2,0,0)]),(5,[(0,0,2),(2,1,0)]),(2,[(2,1,0),(2,3,0)]),(2,[(2,3,0),(1,4,1)]),(5,[(1,0,2)]),(5,[(1,0,2),(2,4,0)]),(5,[(1,0,2),(2,1,0),(0,5,4)]),(5,[(1,0,2),(2,1,0)]),(1,[(1,2,0),(2,3,0)]),(2,[(0,0,3),(1,4,1)]),(2,[(0,0,3),(2,4,0)]),(2,[(0,0,3),(2,0,0)]),(2,[(0,0,3),(2,1,0)]),(2,[(0,0,3),(0,2,3)]),(1,[(0,2,0),(2,4,0)]),(15,[(1,0,1)]),(5,[(1,1,2),(2,4,0)]),(5,[(1,1,2),(2,0,0),(0,5,4)]),(15,[(2,0,0)]),(15,[(2,1,0)]),(5,[(0,2,3),(2,0,0)]),(5,[(1,2,3),(1,0,2)]),(2,[(2,0,0),(1,4,1)]),(2,[(2,0,0),(0,4,3)]),(2,[(0,0,2),(0,4,3)]),(5,[(1,0,2),(2,2,0)]),(5,[(1,0,2),(2,3,0)]),(5,[(1,1,2),(2,2,0)]),(5,[(1,1,2),(2,3,0)]),(2,[(0,2,3),(0,0,4)]),(5,[(2,3,0)]),(5,[(2,0,0),(2,3,0),(1,5,2)]),(1,[(2,2,0),(2,0,0),(1,5,4)]),(0,[(0,1,2)]),(0,[(0,0,1)]),(1,[(2,0,0),(0,2,4)]),(1,[(2,0,0),(0,4,3)]),(2,[(1,0,1)]),(1,[(0,2,3)]),(1,[(1,0,1)]),(1,[(2,3,0)]),(2,[(1,1,3)]),(2,[(0,0,2),(2,4,0)]),(2,[(0,0,2),(2,0,0)]),(2,[(2,1,0)]),(2,[(2,3,0)]),(2,[(0,0,2),(2,3,0)]),(1,[(2,2,0)]),(2,[(0,0,3)]),(2,[(0,0,3),(2,2,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,2,5,7,11,13,15,16,17,18,19,20,23,27,28,31],[4,6,8,9,10,12,14,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,4,32,128,2048,8192,32768,65536,131072,262144,524288,1048576,8388608,134217728,268435456,2147483648]
def s15_QM : List Nat := [16,64,256,512,1024,4096,16384,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 271 16383 17 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,17593259851780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[18,63,16,65,39,92,6,12,57,56,30,61,17,59,64,52],[91,95,23,45,168,0,54,47,58,60,46,48,42,142,154,191],[98,29,149,8,7,90,96,110,116,207,70,93,71,34,31,88],[50,10,202,44,80,43,87,179,144,99,128,103,145,152,209,172],[41,49,53,148,239,218,225,32,215,153,198,136,199,221,38,11],[62,68,27,146,220,236,106,155,184,187,104,112,177,86,108,123],[260,268,109,251,261,101,141,200,240,69,160,174,180,102,105,182],[259,20,169,192,205,117,271,161,165,194,219,272,118,217,275,277],[77,196,269,276,278,279,280,282,285,113,134,397,189,223,258,273],[274,281,311,324,325,333,345,375,396,417,216,266,24,26,283,286],[51,289,292,297,300,302,313,316,318,326,327,328,330,331,332,121],[341,347,362,373,374,143,398,399,402,403,425,163,211,212,244,265],[22,284,288,67,291,293,294,301,312,314,315,317,320,100,107,111],[114,336,342,343,344,346,351,354,356,361,363,365,366,371,380,381],[382,387,388,392,150,394,395,401,195,197,287,295,296,298,299,304],[306,307,308,309,319,322,323,329,122,340,368,372,376,383,386,391],[393,400,159,418,426,224,243,254,28,290,303,305,310,321,334,335],[337,339,348,352,355,357,364,369,370,377,378,379,139,389,390,404],[406,407,412,415,422,427,433,435,436,185,229,230,262,74,79,115],[124,338,349,350,353,358,359,131,367,384,405,408,409,411,413,421],[424,164,429,431,434,201,204,213,462,233,494,497,498,499,513,514],[33,66,76,78,125,126,360,385,410,416,419,423,428,430,432,173],[437,175,438,188,203,439,449,450,452,459,460,461,463,469,231,475],[232,476,478,481,492,496,509,510,512,517,518,521,522,525,526,527],[538,544,545,548,549,572,574,592,595,605,606,612,617,637,644,645],[647,668,669,678,679,682,683,250,696,701,707,708,709,710,713,718],[736,738,742,750,756,758,75,132,135,140,414,420,222,441,442,443],[444,445,447,448,451,456,457,464,468,470,474,477,479,480,483,488],[489,234,495,507,511,519,528,237,529,540,546,550,551,552,553,554],[556,561,562,565,575,576,578,579,580,581,582,585,586,587,589,590],[591,594,597,599,600,601,602,603,618,619,621,633,634,635,636,639],[640,641,642,643,649,655,658,660,667,675,676,677,681,684,685,689],[690,697,698,700,702,703,704,711]]
def s15_d_4 : List (List Nat) := decSt W_tab 169 [0x85853fe,0x2a23f1a,0x4e72034,0x49adcbe,0x2049fbf,0x4ab76a,0x11d6d1be,0x49be333,0xf7fab4,0xdf98fa,0xf7f9f8,0x1d6125b9,0x10e1e4b8,0x1d7224cc,0x5c177eb,0x5dc0c3d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 5 [0x8888d9]) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 16 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := decSt W_tab 169 [0x1b7a7c454,0x1b79b9167,0x1bdefe50d,0xf3f8b648,0xf5b29e7d,0xf5da45ed,0xc4a7e85a,0x962e6643,0x1b7a675a1,0x1b79b9162,0x1bd12f0e2,0x1b67fe93f,0xc3649748,0xc3633c4f,0xca0136af,0x99622690,0xc364a32a,0x1c5c11d55,0x1b5e21fc6,0x1ba7ed617,0x1ba7eb13b,0x1ba7eb909,0x1ba7c1ba4,0x1b79b9893,0x1ba328ab5,0x1ba326dc5,0x1ba3274e5,0x1b5e21fb2,0x204003d,0x1b79c1a76,0x1b5e23221,0x1b7a0ce96,0x1b5e6e641,0x1b6309047,0x154a3ff7d,0x1b5e6ea4e,0x1bba2af46,0x31381002,0xf3f95580,0xf5b29e7e,0xf5df1128,0xf5b29e7f,0x1b79b914c,0xf5e60a38,0x1b5e23790,0xf5b32cac,0xf5b2b877,0xf5c47c4d,0xf377a830,0xc7636097,0xc7173761,0x16cc938f9b,0x154a41725,0xc4805ae4,0xc4921eba,0x1bdafd4c4,0x2a31f92,0x1bdca782a,0xcabf477a,0x1c5b55945,0x1b674f908,0xd299581d,0xaa3a91a86,0x1025adc2d4,0x922992b1,0x92299241,0xf4134a99,0x93e130ec,0x9227c4ea,0x1ba7cf2fc,0x1ce58c5e9,0x1b67793e6,0x33b6d7765,0x1b677bc8d,0x1ba33594b,0x30ace6744,0x1c1f7e1c6,0x1b674f8f4,0x1b67dada4,0x9227ba5a,0x1b6772a09,0x93e1331f,0x1b67dace8,0x92297c94,0xdd67d8,0x93e1a5fd,0x92755122,0xdddab6,0x93e18038,0x93fbc53b,0x9227cf77,0x9240fe90,0x1b5e25475,0x925c7325,0x97e84e99,0x1b5f23857,0xa3b40220,0x1bba2c7a8,0x9802e359,0xf7f9f4,0xf5bdfea7,0xf5bdfeab,0x1b7564a10,0xb06a93bfe,0x1bb590b32,0x1bc35ff57,0x1b6750eaa,0xb06ba3b11,0x11439edbf,0x1d6125b5,0x1bbaaf655,0xf4433b61,0xf89400ae,0xf8942955,0xc35c42cb,0xc760e0c4,0x33b6d9455,0x39cae3530,0x39cae5dd7,0xc35a440e,0xc480deee,0x93e1cecf,0xc3751a4d,0xc49bb52d,0x93fca50e,0x39cab9a3e,0xc71808aa,0xc71838d7,0xc71fd453,0x30ad71e7c,0xcedbcf8e,0x82b9537af,0xc7177fff,0xc2c88a04,0xc3625fa3,0x9229850d,0xc887d234,0xc3822d58,0xc3625d4e,0xc36a3531,0x97e8cd3d,0x39cadcb53,0x39cb44e32,0xc36506d9,0xc36506dd,0x939bec14,0xc43afc09,0x939bebea,0xc3751cf1,0xc2c8a508,0x97e8514b,0xc2d6ea56,0xc8877707,0x981e580c,0xc8876140,0x97e85121,0x315aed36,0x3bd85d68,0x3fd66f9e1,0xc3126a1b,0x126e81727,0x1297709,0x126e80de9,0xc2d6ea52,0x45e96bc76,0x45e96bc68,0x9237da33,0xc33959ce]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 16) (nx := s15_x_4) (decHints s15_P 106 [0xd00c76d7d9890d35d88868e4d500ce4d,0xc35d49865d865d20876dca8286d1b78,0x94d94ddbba0b94d894d8310c65d75de0,0xd8296d94d8d5d5bd9c5d498a2dca882b,0xd0ed9490eddbfbd9c5d60de5d4989ae5,0xc867d850df5dd93b0ed96d0ed975d0e,0xc88884806d8520cf5d799d520c67d42,0xb0b82]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 168 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 169 [0x12239b97abf,0x12239c5ade7,0xfcce9051d37,0xa23398379b,0xa151a4f5e3,0xa12105e5c4,0xa234b0013d,0x1b7a7c450,0xa23389665d,0xa2337d3370,0x1217b44585a,0x80f7f3fab2,0x80f7e7c7c5,0x80fe3c1b6b,0xa147dcd3f5,0xa1173dc3d6,0x80fe3c1e11,0xa13fcf3580,0xa10f302561,0x80f62e7f9c,0x85e655f612,0x65cd54519b,0xa2573934ec,0x12174ff4492,0xa2338c7354,0xa2337d3384,0xa23cfbb105,0x80f7f707a9,0x81c2bbeafa,0x61a9ba4533,0xa149e06304,0xa1194152e5,0xa14061e2f3,0xa13fcf42b4,0xa10f303295,0xa140898a63,0xa159fcd8d8,0xa753b10ccc,0xa753b10cbe,0x121750b08dd,0x1290ca68b69,0x12174f61db1,0x12174f0048b,0x121773d3a3a,0xa236f1067c,0x121773d3ce0,0xa232ea6c66,0x1217336a2ca,0x123baab5131,0xa42536bfd1,0x80f802cbf4,0x81ca80807d,0x61b17edab6,0x26a06b70543,0x888f9bb1c9,0x8890c24ca9,0x564c7280922,0x2626f06978b,0x2626f007e65,0x262714db414,0x80fa34fff1,0x81bcb14071,0x61a3af9aaa,0x9da4964ccb,0x80f62e65db,0x81b8aaa65b,0x619fa90094,0x80f7e7c7f9,0x80f62e55ce,0x6324a17145,0x833da316e2,0x6324a1711b,0xa356a6785b,0x827203890f3,0xa356a6784d,0x833da4d288,0x6324a32e11,0xa0ae4abfd5,0x8271c31f6dd,0xa0ae4abfc7,0x8095491a02,0x607c47758b,0xa16c1ce05f,0x8b98f9d9f0,0x1e1a84ea0c8,0x1e1a84e978a,0x1223ce3a4b2,0xa233a708dd,0xa15b6d1a75,0xa12ace0a56,0xa234aeb28a,0x1b7a6759d,0xa2338817aa,0xa2337d336b,0x1217a67642f,0x80f7f2abff,0x80f7e7c7c0,0x80fd5f2740,0xa146ffdfca,0xa11660cfab,0xa13fcf3233,0xa10f302214,0x80f62e7c4f,0x855478c5af,0x653b772138,0xc364989a,0xa23399864e,0xa15281ea0e,0xa121e2d9ef,0xa2337daff4,0xa1402168a4,0xa10f825885,0x1be398bc7,0x8b07bc263b,0x80f62e5624,0xa23786ee0c,0xa2373aaa96,0xa234a444e7,0xa232ea5c92,0x13138823f26,0x1241da2e641,0x1ba7eb11f,0x123ed03d620,0x1ba326da9,0x1b79b9144,0x1b79b9864,0x1b79c07fa,0x12235b2d374,0x1b5e21fa5,0xf3f8b5fe,0xa2337dbc7f,0xa23382709f,0x12173850394,0x121798a7003,0x8372dcfae6,0x839f76d025,0x839f76ab49,0x839f76b317,0x839f7415b2,0x80f7e7cef1,0x836ed51b5b,0x836ed4fe6b,0x836ed5058b,0x80f62e5610,0x80f7e850d4,0x80f62e687f,0x80f7ed04f4,0x80f6331c9f,0x80f67cc6a5,0x80f63320ac,0x80fbeee5a4,0xa14029b067,0xa10f8aa048,0xa143449987,0xa112a58968,0x80c906ff5c,0x60b0055ae5,0x84c29b9893,0x64a999f2cc,0x80f63e6eb6,0xc359a62e,0xa14061e570,0xc359a62f,0x8bfacad700,0xc359a883,0xc35a1b61,0xc39e10d8,0xc35a4ff2,0xa2491efcd0,0xa233a7786e,0xa15bb6c12e,0xa12b17b10f,0xa257cb33ab,0x12174fdf5df,0xa2338b24a1,0xa2337d3387,0xa23c1ebcda,0x80f7f5b8f6,0x81c1def6cf,0x61a8dd5108,0xa149036ed9,0xa118645eba,0xa14061e2f4,0xa13fcf44af,0xa10f303490,0xa1408e559e,0xa15d2702cb,0xa6c1d3dc69,0xa6c1d3dc5b,0xa249118583,0xa23aae7b64,0xa23aae85cb,0x89e3f52d3a,0xa147932ac1,0xa14061e2f5,0x1241c7ee81f,0x123ebdd3b41,0x12174f00495,0x12174f00efc,0x12174f07e92,0x1217336963d,0xa2337d3355,0xf5b29e3a,0xa2337dc075,0xa232ea7300,0xa233849e74,0xa232f150ff,0xa2333afb05,0xa232fbc3fd,0xf5b2b873,0xa23861457f,0x265168cc53c,0x83a09ab3df,0x80f7e7d23e,0x2223cfd3d48,0x836ed508d8,0x836e422af9,0x20222421eba,0x2626f0088d6,0x80f7e7c7aa,0xc48040a7,0x81b8aaacf5,0x619fa9072e,0x80f7ef32c9,0x80f6354a74,0x81b8b18af4,0x619fafe52d,0x81b8fb34fa,0x619ff98f33,0x607c3f2f16,0x81b8bbfdf2,0xc4805ae0,0xa140954eae,0xb7487531a4,0x80f62e6dee,0xa140627122,0xa13fcf23ad,0xa10f30138e,0xa1402c4dcd,0xa10f8d3dae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 168) (nx := s15_x_5) (decHints s15_P 476 [0x35da2de4d8f9a2df9f90a2d8b498b9ca,0x8887d76d80d35d0e4d91d35d1be4df98,0xde90075d19b5d730c65d284980d49e90,0x1d076dc5d0e4d3a001a8b5dbb2a80965,0xdf90f90a2dca82d7b0390ca860b975d9,0x60b8d5da9f98e5da2dd5df9dbf9a2da2,0xd49692cd592e1677d681b96d61b8d5d6,0x77a9dca3aa2d393b81a39398899d31f5,0x2d082da2d97db9da9d71797da2dcaca7,0x2d20d888c9d20d20da2d1eda2da2d889,0x75cda2d84cd7773cda2d82da2dca82d8,0xb0228c7d2024cd2c9dca6cd2ca8bca02,0x7d92d1b0e9b28d7d202b7d50dd5d2ca7,0x8cdf1dd9df1d3edca49290b0bc7d029a,0x2ca22fbe940d680bf9d066e00c96d688,0x11d9caf5d0bc7dbcdca2bcd40d06cdca,0xf4cd73cd940c78d9d900c8c9d840c1ed,0x2ed85dd7da2ff9d6c7d295cde7fb7d50,0xa98c0d299cd900c60f67d8cd097cdb2f,0x8450c2cd72d77d5b90d350c06dba250c,0x53d0b09453d53d4e0d353d453d0b0941,0x360d6949a9ae0d8199a1853d53d4e0d3,0xde0dd9d934e0dd9694d9460d60de0d09,0x77db2adbb9397060d60de0d70d360d60,0x6dbb2a4ede9a9da7737a6d950c4ed5b2,0xd492930de7d70ad095b91920ad77890a,0xae50cf7d40d8e50ccae50c40d40d88e7,0xad990b9999796ba6d0b9983adea0f7dc,0xcd59e7db92775ed37ba6d0b9908d40d3,0x2929c6d88ab6d3ecdecd09419909409d,0xd40d1ad99d3dc6d1b6d5ad5ed99594ad,0xecd84b4f7dc0d2addc]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 169 [0xa0ae4f1b7f,0xa0ae4f1b71,0xa144b4db24,0xa11415cb05,0xa14061fced,0xa13fe075f2,0xa0b2d7a8d6,0xa0b2d7a8c8,0xa14073c0c3,0xa14b9abe38,0xa0e378e6cc,0xa0e378e6be,0xa145460f32,0x127f910,0x12632bf218c,0x1bda640fa,0x2a31f8e,0xa14061e566,0x89e3f5772a,0x94562199fe,0x9953cfb787,0x80f62e519b,0x9953cfb78b,0x89e3f5258b,0xc359a879,0x89e3f52328,0x80f62e7a21,0x85b653564a,0xc359fc1b,0xca8bdaa8,0x85b66df9b0,0x1217b8dff4d,0x12b84c4631d,0x1217b8dff0b,0x1b6819901,0x1217b8dff32,0x1b674f664,0x404d616d422,0x616795430,0xd29a08a0,0x8616f5306d,0x65fdf38aa6,0xab2f1419ac9,0x8b07af8397,0x8b0f7418f5,0x70612db6ef6,0xaa8e80b36b7,0x1025ba62cd,0x1025adc030,0x80f62e5185,0x8616f504db,0x65fdf35f14,0x80fe85c4e9,0xc359a863,0xcb1e3dc1,0x9a7f2da2,0x65fdf378d3,0x80f62e6bb6,0x9227d46d,0x9227d3fd,0x4035169b979,0x4035169b96b,0x6142e4d9f,0x6142e4d91,0xa237852fd1,0xa2373b8908,0xa2337d333d,0x12174f00485,0x12174f00729,0xa2337fd339,0xa2337d35d4,0xa2337da8b2,0xa23385e9d1,0x121750c5790,0x1241c7c4b66,0x1241c7ee823,0x123ebdd3b45,0x12174f004be,0x12174f011a0,0x12174f08136,0x121733698e1,0x123efe537c8,0x1241c7f0d07,0x124345ff60a,0x1241c7ee813,0x1241c7ee8c1,0x1241c7c4b5c,0x12174f0049b,0x12174f00494,0x123ebdfd7f2,0x123ebdd3b3b,0x12174f0047f,0x123ebdd3b5d,0x1291062448a,0x123ebdd3b35,0x1ba334c1b,0x123ebdd3b48,0x1b674f650,0x12174fb5879,0x12174f00499,0x129ffc1dc0e,0x12174f076a6,0x12173368e51,0x12174fb587d,0x12174f0073d,0x129ffc1dc12,0x1b677964c,0x12174f00716,0x1b674f8e7,0x12174f079f4,0x1b6756bc5,0x12174f00489,0x12174f02ab2,0x12174f8bb13,0x619fa8f02f,0x93e1307b,0x1217336925e,0x121734fd287,0x12178f72290,0x1b67dace4,0x9227be50,0xdd6534,0xa23a64d484,0x1217336a0cf,0xa232ea6870,0xa23335c039,0x1217381f69d,0xa238614573,0x1211243d460,0x121798a6ffc,0xa23a64d728,0x12173385f13,0xa232ec26b4,0xf5b4d1d7,0x1b6772a0b,0xf5bae529,0x1b5e3da9e,0x1b67e8c0a,0x1b62faf2c,0xa2386145bc,0xa243a1f2b8,0xa23883b285,0xb06a93bfa,0x1bb59088e,0x1bc35fcb3,0x1218b20bfda,0x1b6750ea6,0xa144690dd9,0xa14061efe8,0xa3b875c16a,0xa41dbbf5ff,0xa41dbbd10b,0xa41dbbd1b9,0xa419b3d4a3,0xa14064802e,0xa14064a8d5,0x839f740e6f,0xa41d722a52,0xa1441f5c90,0xa14061e53c,0xa387d6a6b9,0xa13fcf08ad,0xa10f3003b6,0xa419b3d745,0x2626f008103,0xa419b67483,0xa419b3d71e,0x81b8aaa265,0x619fa8fc9e,0x80f6302029,0x81b8ac60a9,0x619faabae2,0xa140641651,0xa1418ab131,0xa110eba112,0xa1406a9930,0xa10f31b98f,0x80f7e7ca29,0xa10f31b965,0xa10f7d8df3,0xa114f08b6a,0x80f8041aa7,0x81cb5d74a8,0x61b25bcee1,0x265168cc540,0x839ee13dbe,0x2223b43c727,0x83a09ab683,0x80f7e7d4e2,0x2223cfd3fec,0x836ed50b7c,0x836e422d9d,0x2022242215e,0x2626f008b7a,0x81b8aac806,0x619fa9223f,0x80f7f0f10d,0x80f63708b8,0x81b8b34938,0x619fb1a371,0x81b8fcf33e,0x619ffb4d77,0x8095429321,0x607c40ed5a,0x81b8bbfdf6,0x264e9f5b1a2,0xc761a257,0x8372dc1c68,0x839f740e7c,0x204cb87d3d9,0x265168f86e1,0x810ea4fc47,0x839f8c7627,0x83a0b31107,0x2223d159a70,0x265168f61ed,0x265168f629b,0x265168cc536,0x2626f007e75,0x839f741113,0x83a09aabf3,0x2223cfd355c,0xc35c4341,0x839f7483f1,0x83a09b1ed1,0x2223cfda83a,0x839f7cc510,0x80f62e5571,0x2223b43c0b7,0x839ee13724,0x80f62e5583,0x2223b43c08d,0x81b8aa9363,0xc35c6be8,0x619fa90b24,0x81b8aaac4c,0x619fa90685,0x26a0a72be64,0x264e5f051cc,0x264e5edb50f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 168) (nx := s15_x_5) (decHints s15_P 732 [0x5ed95e11a29295b08d1b39225b3ad179,0x5beb6a93e9a28d8510c18d1ed9854d11,0x3d818d0e23d0ed90e82d3ed938d47d9a,0x1e0d9a9ae2d0929a1e2d464d21ed9392,0x4de0d9a9ae0d70d199a9ae0d18d11e0d,0xe94d869a3d28d94d94d163d194d6ad19,0x1efacaca73a7a9d48d0b38d1fcd11690,0x7d494933d49f1dd94949fafa58d7ad3a,0xaa9fa8adb9df1d16d58d3ab9d53db9d9,0xd3dd6d00d68d4148d413bfa8ad7a91ef,0xb50d845d45d7d6d768d444d6d4968deb,0x6edebf1d444944944770c870c6ed45dc,0x2d4158de2d7ed14ae2d6edfa1b9df1d4,0x912efa4a78d8918bfafa14a78d9ad4ae,0xed4962d44944f1d44962d3afa9ad0dd4,0x3d62d9ad49862d4973dd962db9d33d47,0x5b2a98c2f7a9dafafa57d80f7a90efa7,0x2d8890fe7d14d078edd9f70c8b240d00,0xa92da7daad50d7ad88d20d88d1ed21d8,0xd2ca1dd0021de9d0cadf1d16dd9dbadc,0xefab7d782d98d98d3cd779b6dad82de6,0x9a0f53d82de6dfaaedfa7ad7fafa50d2,0xa053d53d16daed71e53d5cd4949180cd,0xeadcb20eea7ad7ad222ed6b0fd7dab0c,0xd621e9aced9afad50d70f8bed50deaea,0x16dd0f60dded92dfb16d0bd92d9a9aea,0xde0f14dca4960d60dead62960d7cd60d,0xad0ed3ed2b9ed8498499b6e2f47dd9e6,0xf16d88a8d160c8cd1bdf1d662bbed06d,0xdd9fedd92dd2ed99cd16d84bdd93bdf0,0x933d3bd0ed81bd633dd9d9db16dc0f0f,0xb0f89b1e6c5d9b3e9b61bfad9b66acd4,0xa3dd18dcaca8ad5bdca5bd66d0f0ed3b,0xef7fb8deacb2a9eaea8adeaeaa9eaeac,0xad223dd580cb8dba9ba9580c580c89d0,0xd9af6d9a4dd9af6d2a98ad02c8da98b8,0x9d28d94d89d08fca9ab8d650d29a9a26,0xa0e60d280c60d08f4dd889d3a08f1fd8,0xc82fd4bf0f32d60db8d6ba2960d60db,0xf0f747da80cc8d6bdf0f7782f772fda8,0xd94fdd96ba4fdf6d0618f664fd67bd6b,0xd38d47dd932d4fd4dd3a0ed94fd4933d,0xd48bdd9d947d47d1fd0ed93a3a0ed947,0x10017925b2da2e3d2485dd11f45dd245,0x763de9c0d5a85d2179a9150c81da9792,0x4db6d8a2fecdb907d4d5ed50ff2f4ad7,0x1dd1444111445ad680dd3d29d8dc6d26,0xd45d88d8841d9bd01d6dd9bd00d6dd41,0xd00daaaadabd00db1d8dbe2d5fd4caab,0xd5fd00daadbd62d8ddcbd44886fd886f,0xd041d06ddb901dd3debd888ddb1daaca,0x49b]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 169 [0x3a069ed65,0x39cab979a,0x837bc82b42,0x837bc82b46,0x836ed500f2,0x836ffb9bd2,0x80f7e7ca36,0x20223fb8f93,0x836ed4fe65,0xc71808a6,0x836e422703,0x20222421ac4,0x81b8aa9347,0x619fa8f8a8,0xcedc9121,0x836ed51b54,0x836e423d75,0x20222423136,0x889359292a,0x888f9bb1d6,0x5673e153feb,0x99dbe4c358,0x836e42230d,0x80f62e5171,0x202224216ce,0x99dbe4c35c,0xc7171fa3,0x836ed500ff,0xc359a84f,0x30ace69cc,0x836e422470,0xc2c6cbc0,0x836ed4feaa,0x20222422359,0x80f62e5e4b,0xc3625cff,0x9227c6c9,0x2626f0bd253,0x26af9d255e8,0x2626f00f080,0x2626d47082b,0x2626f0bd257,0x2626f008117,0x26af9d255ec,0x39cae3796,0x2626f0080f0,0x39cab9a31,0x39cac0d0f,0x2626f007e63,0x2626d470c38,0x39cb44e2e,0x80fda8cdf9,0x81c0250e79,0x61a72368b2,0x81b8aaaf99,0x619fa909d2,0x8982b99fd3,0x8982b7026e,0x8983dd9d4e,0x6054430460f,0x80f62e63e0,0x80f679b9ae,0x81b8f5fa2e,0x619ff45467,0x80f63013b5,0x80f647983e,0x80fbeee59d,0x607c39f474,0x80953b9a11,0x607c39f44a,0x80fda8d09d,0x81c025111d,0x61a7236b56,0x8982b99f52,0x80f6302d5d,0x81b8ac6ddd,0x619faac816,0x8982b99f41,0x8982b9a277,0x8982b70512,0x8983dd9ff2,0x605443048b3,0x80f6302224,0x80f62e5164,0x80f7e9fb4b,0xc35bd964,0xc4827444,0x93e36425,0x80f7f07e2a,0x619faaae81,0x81b8ac541e,0x619faaae57,0x80f63013c7,0x80f653cc1a,0x80fbeee847,0xc3625c43,0x92297ca2,0xc2c88c97,0x92297c78,0x80f7e83d1e,0x81b8f828ac,0x619ff682e5,0x80f67be843,0x92755130,0xc3146125,0x92755106,0x619fa90a94,0x80f8104e7f,0x81b8aa9351,0x619fa8ff42,0x81b8c3d61a,0x619fc23053,0x81be6b2623,0x61a569805c,0x8110ef7064,0x80f64795b1,0x80fbeee5ba,0x607c3cac31,0x80953e34ee,0x607c3ca0df,0x80f62e8ad3,0xc2c703d0,0x80a5e9a1b7,0x608ce7fbf0,0x97e84ea7,0x80f62ea68d,0x80f63e6eb5,0xc2d6e7b2,0x84615d77a8,0x64485bd1e1,0x80fbeee61e,0x80fbeefe06,0xc8877703,0x981e5808,0xc8875e9c,0x97e84e7d,0xa1406d431d,0xa14751cba2,0xa59e197ba3,0xa59e197b95,0x809547cb4f,0x607c4626d8,0xa10f3007ba,0xa0ae48226f,0xa0ae482261,0xad6825eade,0xa0e0051620,0x8271c7d4ab0,0xa0e0051612,0x80c703704d,0x60ae01cbd6,0x607c39fc3a,0xa13ff4f191,0x80a150f1cd,0x207bfd3acf,0x207bfd3191,0x84c29b93f4,0x8873697c3a6,0x64a999ee2d,0x80f63e6eaf,0xa1406d4321,0xa14751ce46,0xa59e1b39e7,0xa59e1b39d9,0x80966e6633,0x607d6cc1bc,0xe99e2580,0xa10f31c5fe,0xa0af6ebd53,0xa0af6ebd45,0xad6825ed82,0x80f7a2806e,0xa14b52d5c3,0xf4da0996,0xc598c57f6,0xf4da0988,0xc43af96b,0x939bea9c,0xa140844f9b,0x7466dc17c3c,0x80fba54190,0x92298468,0xc359a842,0x80fc8235b5,0xa156890ad0,0x746729d4a11,0x8430c0232d,0x325c84e5,0x325c7ba7,0xc91aaeb2,0xceb1db084,0x987b9e93,0xc359be05,0x9a6a0d33ae,0xa159205a2f,0x88bff57ad3,0x646bd6a3,0x127b8c5,0x646bcd65,0xa1407b28ff,0x7466dd27b4f,0x80fbf72cb3,0xc2d6e7ae,0xa1454610d1,0x746729d6321,0x8430d0aebd,0xa16d8d21fc,0xa13fcf6d9d,0x84c2addf1a,0xa1507e8dd4,0x7467dd5ad9c,0xa13fcf6e46,0x8466d46138,0x45e94fe32,0x45e94fe24,0x8467b15563,0x905ed64d82,0x7045d4a7bb,0x9237d78f,0x8118bd9baa,0xc3633c02]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 168) (nx := s15_x_5) (decHints s15_P 719 [0x4484909450f07d0b45d42fa50d45d45d,0xa07d8bfa36daaaa69e7f790c407d453d,0xd4f8d0936d4e6d51d095b095b094e8df,0xdfbd4498d144862d790c9dd12d7f8d9d,0xa00d8fbd09d77fbdd4d19d50f6a09d00,0xaede2d1e2d6b36dfa7fd78d763dfa4af,0xd8fdfa0dd763db0dfafa0b7fde2d463d,0xbe8d53dcbd7fd4753d53df2d9fd89f8,0xd2b9fd421f09a0f403f4d9441f41f46b,0x2eaa2f45d53d62d8fd7862dfbd951f62,0x9a85d29a50d70f61f250da2fc90cafd4,0xfd09460db2f29492d4485dd90cafd092,0xc09461fd962d0947d094d94b2fe90ca,0x85dbfde2d28f9a90d80d0b9128f60f91,0xaead13f81dadde2dafdea81d85d264d1,0xea17dcb26ac90c78dea81dea817d44a6,0xb57d85d61f26ad36deabddcb26a0dd0e,0xdbfd9a871fe2d9a823fdb9a91dd90c2e,0x1f9a829d6ae2d09c0f81f6ad33fe2d94,0xa17d892bb9a29d9a9a13f0929a1b57d7,0xe90c29cb9abdd624ab0dd2fcdd9a85d9,0xd60d60d13f09460d60d4460df4d60d0b,0x4f4d2a0c5b60db2f60d17d8929460dcb,0xf9ddd9b95b0f8d39db90e8d60dbdd629,0x6dfd490d90d190d0e092bd80d5940991,0xb0909d909471fd9d909d94d94dfd80d,0xfd69405d05d42e094bdd980d89d95b09,0xf2d09443f62d80d60f6d9cbd43f405dc,0xa1f69405d33f09405d05d42ddd9d960f,0xd09d9d9cbd0ed909d9481fd909d9d944,0xcdd09d9a1fd962dd960fd9d901dcbd29,0x2d890d90d9a53f4980d05bd0d941d62d,0xc95ea6ac926d7a0c8a3dd1916ad6a0c7,0xcb2a9ea80f0eeab8da3dadd8beaa4dea,0xeaeaaddeacb281dea63faddaa0ceab1f,0xefd8881ddab1fadd17defdcb2a9dac2f,0x2d78dc8dfaefdba1b81da9a3dba0ca3d,0xd9aa3d4987950d26d9aa3d26df6d26de,0x1f94d1be2d71d9a4ae2d0919a9a14ae2,0xa00f9ab1f626dbb2ffd0e9a29dfa4ddc,0xda73f89173f90d8b29d73fefd60b4a29,0x72da3da3d26d9aa3d497926d9aa3d00f,0xd6ad6ad116ad6a0c00fa9a3d49183f7b,0xc0e60de0d1bc1f6adaa0c691fd6ad94,0x3f93f93f82f93f834d34db1f6ba829f7,0xf0b53f89d0d69d0d93f82f05d82f05da,0xd490b0cefd6babb2960d2a0c60d93f82,0xd8989d905dd905dd909f2d7bd05dd92f,0x1a82b34d0b0c43dd905d34dc1f69d905,0x18fffdfbd918f2ed901d70b0cd982b0c,0x991f05dd985b0c00f49895b0c1ed944d,0xb0cd991f91f83f69d9d949fbd991f0ed,0xd9d90941d9d94d913a69fcd17]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append s15_l_6_0 (LevelNA_append s15_l_6_1 s15_l_6_2))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 701 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 169 [0x6b1401ad72b0,0x5523ac095ecd,0x6a75c8135000,0x6a55af11aa39,0x6b1401ad72b5,0x5523ac095ed2,0x6a75c813534d,0x6a55af11ad86,0x6b1401b9a5d8,0x5523ac1591f5,0x6a75d0211568,0x6a55b71f6fa1,0x55253508fdf4,0xb86c3bc56e,0xa1407ce6f6,0xa233896659,0x6a7382643323,0x80f7f3faae,0xa1406e15b8,0xa14061e2cb,0xa147dcd151,0xa1173dc132,0x80fe3c1b6d,0x6b1401bcb2cf,0x5523ac189eec,0x6a75d224a477,0x6a55b922feb0,0x6a8b0e4c7532,0xa2338c7350,0x80f7f707a5,0xa1407122af,0xa14061e2df,0x6a738aafe2eb,0xa149e06060,0xa119415041,0x6b13ff665622,0x12174f61dad,0xa233834c6f,0xa2337d3349,0xa236f103d8,0x121773d3a3c,0x6a7b1a0e86f1,0x6c54f976cffc,0x6a73825e1939,0x6a7382580013,0x6a7384a535c2,0x6a7447217642,0x6a542e1fd07b,0x5523ac095ed6,0x5523ac246337,0x80f802cbf0,0x888f9e4e7c,0x2626f069787,0x80f7ede0c4,0x80f7e7c79e,0x5523ac095ecc,0x80fa34fd4d,0x81bcb13dcd,0x61a3af9806,0x6a7384a53862,0xa143d5b5d7,0xa11336a5b8,0x80fa34fff3,0x6a73809e9e4c,0xa13fcf1bc1,0xa10f300ba2,0x80f62e65dd,0x55252cfb353f,0xa1507e5aff,0xa356a4ba17,0x82720388e4f,0xa356a4ba09,0x833da31444,0x6324a16fcd,0xb49fcd3427,0x6b1404d79ca3,0x5523af3388c0,0x6a77dee9016b,0x6a57c5e75ba4,0xa1408bb838,0xa2338817a6,0x6a738262e470,0x80f7f2abfb,0xa1406cc705,0xa14061e2c6,0xa146ffdd26,0xa11660cd07,0x80fd5f2742,0xb49fc2c684,0xa1407e35a9,0xa2337d333a,0x80f7e7c78f,0xa140625f4f,0xa13fcf11da,0xa10f3001bb,0x404d6a9af64,0x80fe85c225,0x403e2fb881c,0x403b25c77fd,0xa234a3ce15,0x1b79b9128,0xa2337d334d,0xa2337d3a6d,0xa2337daa03,0x121733692f2,0x6a7629e6e3a2,0xa14469df23,0x6a75f94536c4,0x6a73825876cd,0x6a73809e8e78,0x5532aad22334,0x56e44556f97f,0x839f76ab2d,0x56c42c5553b6,0x836ed4fe4f,0x80f7e7c7a2,0x80f7e7cec2,0x80f7e83e58,0x5523a802b782,0x80f62e5603,0xa140626bda,0xa13fcf1e65,0xa10f300e46,0xa140671ffa,0xa13fd3d285,0xa10f34c266,0xa1401d7c8b,0xa10f7e6c6c,0x80f67cc6a7,0x80953ea46a,0x607c3cfff3,0x80fc823316,0x8bfacad421,0xf1ac5e66,0xa15e4e7c22,0xa1511286e8,0xa151128796,0xa14061e2cc,0x94c8105e62,0xe1463f35,0xd40a49fb,0xd40a4aa9,0x8bfacad45c,0xc359a5df,0x87fdbe840c,0xf4433be9,0x87fdbef6ea,0x87fdc81729,0x6a81bfd9102e,0x6b1406db2bb7,0x6a793342759f,0x6a591a40cfd8,0xa1408c27c9,0x6a8b6f8946c1,0xa2338b249d,0x80f7f5b8f2,0xa1406fd3fc,0xa14061e2e2,0x6a7389d2eec0,0xa149036c35,0xa118645c16,0xa249110b69,0x8f36818136,0x6a81bfcb98e1,0xa23aae7b47,0x89e3f522b6,0x6a7840b9f872,0x6a7840ba02d9,0x12174f00478,0xa2337d3353,0xa2337d3dba,0xa2337dad50,0xa232ea5fdb,0x56e44556f984,0x839f76ab32,0x836ed4fe54,0x2626f007e52,0x80f7e7c7a8,0x80f7e7d20f,0x80f7e841a5,0x80f62e5950,0x81b8aa99d0,0x619fa8f409,0xa14061e2b0,0xa140626fd0,0x6a73809ea4e6,0xa13fcf225b,0xa10f30123c,0xa140694dcf,0x6a7380a582e5,0xa13fd6005a,0xa10f36f03b,0x6a7380ef2ceb,0xa1401faa60,0xa10f809a41,0x6a7380aff5e3,0xa14061fce9,0x6a7386157765,0xa10f2fff25,0x6a732b2c2520,0xa13fe0734e,0x6a732bbf7292,0x6a76bb2ea3f2,0xa0ae427812,0xa0ae427804,0xad6825ead1,0xf4433b8a,0xc359d528,0xa23aae7b3b,0xf5be61b1,0x1bda63e56,0x6a86ee184ca2,0x6a7c6e655b1f,0xa14de85cf5,0xa14061e2c2,0x89e3f52326,0x9463a8142d,0x89e3f522aa,0xd0e02008,0x89e3f522e7,0xc359a5d5,0x584556afa302,0xf4433b6a,0x85b649c280,0xca8bdaa4,0x1b68198fd,0x404d6a9af5d,0x6167a3003,0x61679518c,0x80fe85c260,0x8b07bc2630,0x1025ba62c9,0x80fe85c21e,0xc366485c,0x80fe85c245,0xc359a5bf,0xcb1e3b1d,0x9a7f2afe,0x2a69138fc8780,0x403e2fb837d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 701) (nx := s15_x_6) (decHints s15_P 4024 [0x89196b8f979398ab0ce4d110fe4d003d,0x970db3ff939ab0c1935df910f35df949,0x46d0ec946df93a2ec9b9c9c9c0db9c9c,0x9c90986de9e99b2ac950ac90a5c976d8,0xd03d0ef9cbf9f939003d03d09865d09c,0xb0996df9f9e5d03dd5df9875df94986,0xf9b2df90f97a0b2db2d75deb0c0babb9,0x9867db2d2bc5df9f946db9b946d00b8b,0x191bd5d1c95a5ac9c933531950e7bf9f,0xc90b1b6b2a2ac919c950a0a08806dc93,0xdf9f97bf913d1988a9dc9c9191be5d2e,0x6d198965db9b946d013df901a013d13,0xcbf9390b4db4d82a82ae9c9df9a9d13d,0x4da7df997db4d77d7bf949b5db4df9f9,0xa76d4954d16970d8154d54d1c0c09595,0xcd8a191915df9881ed54d2cd1996d3a3,0xd80b15d3915d1cdbb3a95d1909d9d090,0xd84cd95d3cd1cde9de91cd00d9d86d15,0xbb9000909001909441b1922d59115d1c,0x5ac92c9353195191986cd090942be9da,0x1b6b2a02ed50a0a5918f9dc93191b3cd,0xd142d8cd00987cdc9c919094cd0ec919,0xf3df3d1a8a1a898f3d89cd00bb7d065,0x394942d42d2ae9f3d3b7cdd1ff9d9bb9,0xd2b3ed42dd7d19c7d0b5d42d42d390cd,0x9f921df9e4d21d21d3afb75d30d86d0c,0xbf9f98e7d21d0ad0f90c5df935d84edf,0xcd5ac3f30dd5da0d8a0d30d3930d30dc,0x3930df7dc3f2ad30da0d39c3f0ad30d3,0xba0de1fa930d4930de930d030d40d30d,0x9032d08de1f3ada0d30d39e1fe7da0d0,0xbdbf1db7d0f932df9f932d32df9cbf9f,0x3fba23d0e15d4923dccdf93ad32d2adc,0xdb3f808d23df7dbb3ab3f696db3f23db,0xb09c919c3f15cd19c93a094ad095904a,0xd39ab0c896cd8a65d189093b19c9e1f0,0x904469aa7a14aa10faa10f49c7d11db5,0x59b6db1daa8dcd090949b4edabb9b90,0x910fc4d4c4d28daa8c6db1daab90a6d,0x6910f46d8fcdc4d38d0bb910f046db6d,0xa6a22d0ad38daa2aaf5daa5ed6a69aa1,0xcd6a3baab900aa6ed091aa69aa8858da,0x51d3bc6d8bf91098887ed3baa22de7df,0x8d22d1ad80d6699d451d1dd1f3d099ed,0xdb902bdcd0e01df91f9f9084b7ed51d5,0xecd0e41df9f90b9f93b9ad01d68d7b46,0xa06d1a919c9f93b8ed41dd6d22d0f92b,0x58af9d8a2da1a8a8a1a8bad8a2fb2ad8,0x11d77da939a97939a9795a8e6d6bda1a,0xd811811171d0be6da9a9395d6d11dd7d,0xca9c908dad70d71d15f7d70d26d70d2c,0xb9010d8a1a8a8aeda9d09ad3ad08aec0,0x39a9a92ae98b0fda8a2b19dada5b898a,0xb0fa9a93b198ed0e4b4911d011d7911d,0xd3a9b670d170d6970dec0c71d09590b,0xba70d6f3d51d8ead71d70d11908d71d7,0x1989c0fb900f943d43d8af9f9ccd6c9d,0x3dacd0e44df9f90f9f90fadf98a43d8a,0x3df3d34d34df9f905baed44dbadcbf93,0xb9f9f3df9a0f34dcad1f989f3db90f,0x88d4bb0f74de6d81a73dbcd0e74df9f9,0xf0ddad18b80d6f0df0d8fad6f3d89f0d,0x8d1396a7d0eba493a0cd0cd7bba3bead,0xf911e900c911c9c9555050552bbedba9,0x146d1ded0003d03d10d0c46dc9c9546d,0x9150a10a510793bf9013d0b13d3ded0,0x390f9003d03d18e0f09c9109d0f6b2a8,0x1bdf949d0f5bf939cbf9f903d03d2ef9,0xc0b09309b2d303bdf9f9eed03d2bdf98,0x61d8bf9b2db2df922d0f90b2d11bd0d0,0x553f9f9801fb2d2ba8df9f946db900f9,0xc9018fedc9351b2bd115ac9319333553,0xdc9c951beed3ec90b1b6b2a0b195c90a,0x9013d13d1a0f9013d13d0ef90f93885b,0xb4d3b82ae9c8df95bd13dfed889e0fb,0x4d0fd5f949e2fcbf9b4db4df9f9390f9,0x49691c0c54d6e1594dd54d1f6df93ddb,0x29c92d0c0ec9c0dc988b8d54d153bd3a,0xc911c950a55a4d49dd8dc9c90d8debc9,0x91fd39182fdc9c9541fd0a0a116b2a0a,0x114d99996bd40d40d999914d999940d9,0x39c90ac999990941199094091b9b9104,0x99910d99487bdc9c9546bdc9c0dc0dc9,0xd997bd10d10d53b10db9b910d02fd1a9,0x8bd797959939d793fd7b4b2a4b2ae959,0xdd14d77714d77703d4914d03d3939d99,0x11f1f1f3a11591b2d114d7703dcaca75,0xd1a77373777f2fb2d115dd77d4d77171,0x3d90d90d359d713d8959d6d0c7d4d713,0x9d77b4d4939db4d397739739c0d59d71,0x914dca3a3a14d1bd39d7b4d72d72d373,0xbdcaca0014d7b09bd14dca06dd30dca4,0xdcae4da2dca02d6fdca3bdedca14d08a,0x836da2d07dcaebdca00088dd7b00087d,0xd40d8bca9dd240d30d40d8b39040d008,0x40dca22fbd40d02ebdca2ca2240d240,0xd0207dca2ca2250d40d2bd5b2030d03d,0x92d6bd03d49d03d03d3903dca2209d40,0x4919d49d298fbd049d7babd2949d2929,0x916619dcaca02e6ca3bd0b6667fd14d,0xb3119020d20d0331d1931116dd27db2d,0x9d869424d3c9309bd569412d351cb193,0x6fdb920d27d15fd895b80d051959abd4,0xb2d8fdb2d21f27d0917dd0b2daa155d1,0xd420d03f20d889fd0bbd20d20daa027d,0xd4d761d4b2d698ddd4d121f12d61d161,0x728f7b2d8afddbd7717751f77b2d12d7,0x2264dafd1219fd1b9001aa10b0916901,0xd211d1d14bd10011b2d01228bfd10ebd,0xb2db2d69b2d22817d1007d2264d61f91,0x36d2929d8d0e2931f24d29d8d2925d4,0xd80d41f80d8909011095929290b0bbfd,0x6900c80d680d62dd46159d838f0989e8,0xc0d3939c932ec90ac96680b13f0f8d2e,0x2228a2a4d8cfdc935cbfbdc9eac9694,0x90d2cfd20590d210d8990db900210d1a,0x279794b72d11d79793900e4b2a0b79e9,0xdc2dc9c93c93c92e372d233f7905272d,0x22198a190a4d881fc935db09d81dc9c2,0xf20590d4a10d87d210d2fed10d013d02,0x790fd79079b4d0797952d0e79090d281,0xa13d292932932972d229d7905272db0d,0xbcfd0329d0d7bd92f29d8d2913d13d1,0xbdb4db4d39b4d2949d392939c0dcdd29,0x54d48f46948fdfd290b33f030e29f4d8,0x4d1319da4d60da4d56d56da4dba54d69,0xc8df0d670d670d643f59d8968cdda4da,0xa1f39d9b6cdd90d90d10690d80d680d6,0x6dfd72d72d106672df6d0b669b6493a6,0x53f54dd91d92e1ddd3a110914dd54d11,0x19199593199bb900133843f354d117fd,0xf4771e374777e1d594be373339909993,0x3740a0a30036b2a7470592e3195977b1,0x63f230125a79122511e319195fb47473,0x2942930294c0d392942929693e30a312,0x9609640970d0901b6b2a00b090b19594,0x4733b90747047433193330966463f060,0x24e35e1977efd4771e3741e75949e374,0x2941e297a4ce3228c1f22330193e2d1d,0x70dabb9001093191292900f429293303,0x959683f094092e0c664c1f6096609409,0x4ffd70d0091e646470d670d670d40960,0x71d70d71de0d70d1170d2e1e0d1e600f,0x35e29ce39a70d9ae0d1570d26d9a70d,0xf4694e0c694e0c4e0ca3f3e0c1e2933,0xde0d1356dba60d60da4d69a3f60d20f2,0x69d920f20f6920f69d9d920fd9110e60,0xd3f103c930ed9320fe0d3afbd90969d9,0xc950ac90a5c949798910d3a99d3f4b34,0x4858f0ec948b1c0a0ac91be9e9c92ac9,0xc15d15d30f0b15d30fbb3a4b378f7c95,0xd98f30f88f393915d1cde930f001b8b1,0x4b9004343094322d59115d30f8eb1c95,0x98f333195ac92c9331e58e3f4442b88f,0xb19c96b2a05c1c5c90a5918c8fc9351b,0x58f142dd8f0486c1cc9c954eb1c1ec90,0x3db900ef3d1a895bf3d8e8f00ba8f1a0,0x942d2ae9f3d3b6c1cd1fc8f51a1af3df,0x4f5f3f39390b1cd068f42d2b0cd39497,0x999ca40d99099d3f40d0cd2b7c1c42d0,0x1109409004ca999924f40d40d0e99ca9,0x999909900999995d393424fc99999094,0x82d999995d834f0e9995d95d9982d82d,0x9444f099959489bb900019090090940b,0x988f21d802f252190934f508f8f99099,0x99993d1c99ca2d1c30d0990999900999,0x964f088d1c40d8b394940d999988809f,0x3a64f09f50d64f34f50d40d40d30dfbe,0xd98f4b4930d84f4940d50d64f829f40d,0x40d3a84f54f50d84f02f5a40d2240d40,0x2924f6bd95d12f95d3995d50d84f894f,0xb0b29f3a12f19f92d92d12fc0d12f29,0xd99099a8f32d9949998849f99092d12f,0xe1c4191f1d9980b74f3a99f1d99f1df1,0x7444698869f094092d1c094309819092,0x979f47e1c46e1c43d1c5941912d43434,0x89f0902d44092e1c0090090900090940,0x91b9008ae1c1009113b59199f5ad094,0x192191b8f11195918c4f09415909f094,0x434469488822f15954f1b6e1c91d1211,0x190909842f422f45919f44324d429443,0xf09597d1c80d0960909409090b098198,0x999e3f01d99598985f1c9904f1c894a9,0xb92b890b2bc4f595ad2b69f8ab90009,0x591b5e1c11d09999009999f3f41d9999,0x1ce9e98f1c2a7f1c0a0599980b2bde1c,0x9be1c1fb9d1ce50c8d1c1f8f551b199f,0xc9c0d39c9af1c69c9c90ac9188af1c59,0xfb74f0b9f1795048e4fc935429f4c93,0xa4a10d8a10db9010d1a8910d4ac9f10d,0xcf1c793949794b2aab4a1be4f10d8954,0x3b0d0bf4f79495de1cb0db0d7911d790,0x1d862fc93522f94fc2dc9eac9698691e,0x8910d4a8402c2d4f39f210d179302c58,0xe8b4a3b62f10d8954a87d2c8f10d895b,0xd2b72f7949532fb0d27904f794979491,0xd8802c2942fa4f297bd6942dd9fc9b0,0xd7b2be4f893d0dd0d92f29d1f1ad1fd,0x352ff4df4d298bd42d3942d42d39c0dd,0x10d0595f1c49f594910df4d6b2bf4f49,0x4b995959990b6b2a2a1b510dd8f0ad3d,0xd8f54b9999d9f5bb6f1c4b9959f9999,0x9990e4907942d39493a49492ab4f5949,0xd0891e99b02c2b899999499942d79794,0xbb9f402c99d3d009999b90099e8f1ad3,0x9990999908999e8f10db02c89994b99b,0xb99933d2b4bc9f49990e33dac1c44d9,0x3973d2b4b05f49890e73d14f74d99990,0x549499942d797949990e492a4907942d,0x922be0cc9051112122791e12c922c97e,0x91e654d54d11015e6ae1c02c54d4e127,0xa0d2d2d02f1e2a0da982dd2d0202a0d3,0x20b510cd2d3e2a0da955f22a0d222a0d,0x82d82d65f3b1e2a0da9397e20ea0d5b2,0xa855f39ae623d0b3e675f23d82d82dba,0x63d44f1955b095196905b09091e623db,0x6a0225a792223163d6a63d363d00d519,0x9f9f0901b6b2a0a0b090b19563d2e9f2,0xb909000090945b09664e9f0609609640,0x9b1d0900d99099940af0999140900db9,0x2c20db1d00db9020d061d8b1d61db1d6,0xaf226a6ab90312c09026a6920d00d21,0xe2512c00d226a6a2412c26a216a2200d,0x812c228612c226a6a04e2d1d2220e6a1,0x612c6096609409212cabb9005b095b09,0x641e651d40960959651d09409912c664,0xe0d18e0d185f1e651d41b412c0091e64,0x12cee0c1e2330195e24e35e1955f70d1,0x1b12c9a8e0d63d163d163d1af71d63db,0xc690e9a71d693a1d26d65f9a9a71d71d,0x96961dd96969d96bd9c02cd911ed9d12,0xb85fd97bba75f0ed96bd96961d5961d5,0xa7775dd78e12c21d21dd96b1ed90a690,0x2da0d3973a7782af21d21d895f3a5e73,0x50de3de3dd2dcaa0d4b4950dc0de3d7d,0xa0da950de3db5fa0de3d95fe3da0d50d,0xe3de3da9a0da0da950d50d0ee3dcad2d,0xe3de3dc5ffaa0da9391ee3d50da5f50d,0xdf1d77732d32d777397732d1e750d50d,0xf3a1141f1df1d7732d32d8b5f394e7f1,0x1d11f3af4184af4411e12c4443af41f1,0xd3a49f12ce1d596afb1d7ab1d69b1db,0x43af1f7d4d6af4c4d48af00d87afb1d0,0xc4d48d22c02d3a02d3af1f4c4d7412d4,0xd16a1149100d14169f1f3ad4d7f22c4,0xd16a88032c6a95fd22c6a6a00d100d10,0x91a5ffafae22c7bfa5e6a100d100d100,0x45959446941632cfabaffa8332c6a6a5,0x8732c894fb2aff22cb9d2e47af43a749,0x2d53df2f51d44932c62d59898951d444,0x32c594322cb9d62d51d451d51d4b9d6,0x77759898901d1e7a32cb9d898951d42b,0x1d01d2b9af5989d4d6e72b4af01d01d,0xaf41d41d7493a7493a493a493a778989,0x113771b732c41d41d2baaf593b5e72b5,0xb32cc1d90d90d7bbb5ffa90d7c1d1a93,0xda34a4ac1d90ddada894a6d0c7da1a4a,0x4ad5f]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 169 [0x403b25c735e,0x403e38e615e,0x615091293,0x614bf6bdc,0x403e30dcea3,0x6142c8f5b,0x6142c8f4d,0x6a73902742bd,0x552cc5d5b915,0x6a7390274561,0x8105b70cdb,0x6b13ff603cf1,0x6b16a6ef2084,0xa237852fbd,0x6b1676501063,0xa2373b8904,0x6b13ff603ce1,0xa2337fcfe7,0xa2337fd095,0x6b13ff603ce7,0xa2337d3330,0x12174f0047c,0x1241c7ee80f,0x123ebdfd7ee,0x1ba334c17,0x12174f0046c,0x1b67792fa,0x1b67793a8,0x12174f00472,0x1b674f643,0xa233888737,0xa2337d3346,0xa2337d3343,0xa2337da564,0xa232ea57ef,0x12173368e53,0xa23388873b,0xa2337d35ea,0xa2337d35e7,0xf5b37fda,0xf5b2a0b5,0x1b674f8e9,0xf5b31393,0x1b6756bc7,0xf5bae525,0x1b5e21c5a,0x1b67e8c06,0xa14469df2c,0xa419b3d484,0x6a74431ad4e9,0x6a542a192f22,0x6a75fd4d3350,0x6a7629e7088f,0x6c57a0ff9a5e,0xa41dbbd107,0x56ef483ca2c7,0x6a7629e6e39b,0x6a7629e6e449,0x6a7629e446e4,0x6a762b0ae1c4,0x6a7382580023,0x6c14c76d6b2d,0x839f76ab22,0xa1446900a5,0xa3b875b436,0xa41d722a4e,0x6a75f947d37a,0x6a75fa6bd1a3,0x6bf4ae6bc564,0x6a7b1dca4012,0x6a75f94536bd,0xa144203863,0xa1441f59ec,0xa14061e298,0xa387d6a415,0x6c54f970b6bb,0xa419b67131,0xa419b671df,0xa419b3d47a,0x6a7382580010,0x80f7e7c798,0x6a738258722e,0x6a73809e89d9,0x6a74431aca59,0x6a542a192492,0x6a73825802c5,0x6a73825802b4,0x80f7e7ca3c,0xa140648294,0x6a738258029e,0xa14061e52f,0xa14188800f,0xa110e96ff0,0xa14062580d,0xa14188f2ed,0xa110e9e2ce,0x6a542a192888,0x6a73809e8de6,0xa1406a992c,0xa10f2ffb4b,0x80f7e7c785,0xa10f2ffb21,0x80f8041aa3,0x14d0caf2b0c1,0x56e44556f988,0x839f740e79,0x839f76ab36,0x836ed4fe58,0x2626f007e56,0x80f7e7c7d1,0x80f7e7d4b3,0x80f7e84449,0x80f62e5bf4,0x81b8aa9c74,0x619fa8f6ad,0x56c6d3e43752,0x8372dcfadb,0x839f76d01a,0x265168f61e9,0x56e45c140948,0x839f76ab26,0x839f76abd4,0x56e44556f97e,0x839f740e6f,0x83a09aa94f,0x80f7e7c7ae,0x2223cfd32b8,0x80f7e7c7a7,0x5a294671a364,0x264e5f051c8,0x3a069ed61,0x56c42c5553af,0x836ed79b05,0x836ed4fe4e,0x836ffb992e,0x80f7e7c792,0x20223fb8cef,0x836ed4fe70,0x88935a079d,0x836ed4fe48,0xc717fb76,0xc7171cff,0x836ed4fe5b,0xc359a5ab,0x30ace6728,0x2626f007e46,0x39cae3444,0x39cae34f2,0x2626f007e4c,0x39cab978d,0x80f7f31b8c,0x80f7e7c7ac,0x8982b99f21,0x80f7e7c79b,0x80f7e839b9,0x5523a802b2e3,0x80f62e5164,0x81b8aa91e4,0x619fa8ec1d,0x80f7f31b90,0x80f7e7ca50,0x8982b99f25,0x80f7e7ca3f,0x80f7e7c77f,0xc35c45a7,0x80f7e7ca29,0xc359a842,0xc4804322,0x93e13303,0x80f7e83d07,0xc35a1b20,0xc480b600,0x93e1a5e1,0x5523a802b6f0,0x80f7e7c79c,0x80f7e7edc5,0x80f7f07e26,0x619fa8f03d,0x81b8aa95da,0x619fa8f013,0x80f62e5571,0x80f647959a,0x80fbeee5a3,0xc3625c3f,0x9227be5e,0xc2c6ce53,0x9227be34,0x6a738819066a,0xa1474983df,0xa116aa73c0,0xa13fcf19c6,0xa10f3009a7,0x80f62e63e2,0x6a73809e9a56,0xa13fcf17cb,0xa10f3007ac,0x6a7380e9f21f,0xa1401a6f94,0xa10f7b5f75,0x80f679b9b0,0x6a7386157759,0xa10f2ff739,0x55228493b86e,0xa13fe15514,0x6a76bb2e9c06,0xa0ae3d3d46,0x8271c31e266,0xa0ae3d3d38,0x80953b9773,0xad6825eac5,0x607c39f2fc,0x80fc82330f,0x6a738819090e,0xa147498683,0xa116aa7664,0xa13fd0d80a,0xa10f31c7eb,0x80f6302226,0xe99e222e,0xa15766de20,0x80f630471e,0x6a7380a0589a,0xa13fd0d60f,0xa10f31c5f0,0xa13fcf074a,0xa14064164d,0xf444903a,0xf3fae983,0xc35bd966,0xa1406a299f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 701) (nx := s15_x_6) (decHints s15_P 4406 [0xdfa72da94b49b0d704da9390ea939c0d,0xae3da9a9fada313b0dd5fa93aafb0db0,0xa4abaf4afac5f0efadada90dc1d114a4,0xdada0e4afad32cfadada90dfa4afada1,0x5ffadada1ada3da4a4adada4a4a90dfa,0x632cb0da9a9b0db0d72d04d8ea94a4ae,0x7743d77b0db0de5ffaa9a939a93a9b0d,0xd743dc1dc1d389d3d1e743d1ad3d743d,0xd44d0bb32c3977733d33d44d44dbe7d3,0xd5f3971a773d73d74d74dde733d33d44,0x1a3d11970d1149b92a73d73d74d74d0b,0xda3d4979a1da1da3d71d170d1f0c1f0c,0xd30d3a03a21d2d1c6ddcafcafa1d9a26,0xad2d20d30d3930d3920d2f0c30d20d20,0xdd2d30d20d490030de90e20d03a30d3,0xc730d40d9bd3a0021d21d2f0c20d30d2,0x7007e91e7397bb3a782d21d77782d3d1,0xaeaf040d30d82d7142c721ddaf773939,0xfa950dfaf2240d30d50d54fca30d40d3,0x921d3921d50d2280bf01e250d7ad22da,0xbf01e2992d19f29abdd2d6bd21d21d2,0xd49f1d742c3930d40d8494992d29290b,0xf02e6f1d16d66f1d7d1c65fd06494933,0x88c42c99995bf99ca88842c21d66681b,0x2c21d20df5f20dbbd20d7dd83bf99998,0xd8806f020d002d9bf02d20da6d21d15,0x77721d21d7a6dbbf8dd3b5bf20d652c2,0xdbd721d21d7ebf7dbf21dcbf0707002d,0x78f52c7721d21d816f2e702d8e78fbf7,0x7d2ca4b6bf0ad7ad02002288162c21d7,0xbf7ad3e288662c7ad22836f2216f2220,0x1e2921d292e21d1e28846f7ad04e24bc,0x8e62c1e2981b3b36f02e2936d294b7bf,0x6e8d4b8bf272c6172c3aebf1d072c21d,0xf1d68572c16d8372c660b0cf66dbf16d,0x4b562c08e6f8d61ad16d872c6772c6eb,0xdd0d2d2ea0d40da93930dfb1e62cf16d,0xdcaedd3cf39a0d40dedd162c8bcae9e,0xd0222d2d22230d30dd2d4930dd2d3903,0xd69de930d030dca394930d4cf22d2d30,0x9d5cfd2d30d3a69deaf50d6bd2d30d30,0xdc2d29d2da0dc2da0da9a0d39a0d50d6,0xac2d36fd2d94fc2dc2dea09d92dd2dc0,0xcf023cf32d2792e72c222056fc2d6cf5,0x7cf26cf5a2b5f270f39f222ad8adf1d5,0x7dca3aa1d64cfcaba50d50d8cf0efb49,0xa930da1d0b56f5aa1d55fa1da1d9acaf,0xdedd662c40dca5aedd40dd2d2ea0dedd,0xd30d50d30dd2d30dcaedd9cf40da0d40,0xa30dacf22d2d30d30d222d2d2230d230,0x9dfaf50d6bd2d50d30d30d5a30d230dc,0xa9a0da0da9a0d50d69dbcfd2d30d30d6,0xff7feb0ec2dead2da9a0da0da9c2da0d,0xc2dc2d66fea39a0d5aa90ec2dea46f0b,0xcf2229cf8ad22252d22682c1e276ff7f,0x70f2266f8ad025a1e2c5f88ad22270fb,0xea1dcaacfca89d3e50d882c1e50d86f,0xf9a76f89dcb50d5a50d0ea1d65f5b89d,0xe32d0e2932d32d0e29394e29a1da1d86,0xc29296b6cf029391e29280ca4f0e290,0xdba23d23dba23d5e92dba92d92dccf28,0x6b56f3aba3992d0e56d60d19dba56d23,0xf0fb4f0008a82c0e32d56d56dccf60d,0xbe72c000d82cf0fc82c3944d00e32d00,0xc4e6dcf1ef1d666e82cf0f00390e32d6,0x6ccf4fd6b7cf3a604e6ccd4fd9b66e82,0xdba3addddddd97fd092c47d23d23d0b6,0xddddddd9192c47d3a23dba75fd923d23,0xf0941ddd3adcfd93923d23dba6b8cf3a,0xd4ca0e09994414d4fb188ecf410909ca,0x419181fcf7905adecfb91d3d095f0c5a,0x92e1c827d3a040909694592c443b1d69,0xca55d30d03a2f0c55d4adc0d592cc0d0,0x2f0c55d892c27d8692c55d490027de90,0x694792c44992c12692c6a81927d40909,0x92c89027d01d69fecf1890940920d519,0x9041d5e1cfcf20d892c4e1c392c5905a,0xdaab9020d05955daa7aaa69b1dbb0914,0x1a6f0c8a20d20d8908a20daa20d0dfb1,0xc20d8ac1d8a1989008ab90c1d8a1a8a,0x4d11d3911d397f0c11d20d2ae920d6f,0x47f0c11d20d04d11d19490011d20d849,0xdc0d4004e90474707b40944482d44ad,0x1d01d81296f6a6a412d4d4d496f82d4c,0x56945196943b1d449041d41d7890d4d0,0x3163d63d6a6a63d00d5193263d6e1c19,0x6f6a6963dfa3363d22ab5a7963d6adaf,0x1d01d8f0c7e1c8a10d777890763d88a,0x58f0c70a2c01da6f69771a1a7007b907,0x9f4142c1e4f9f40a4046b2a0a0b09419,0x9f11d79772ae97480a2c4e92c69f9f4f,0x92c1b3939700777393b741d41d79f0c7,0xd89f692cca3a09ca099f0c1a2c741df,0xd2250d45d91d96f45d50d1dfca2a2c5,0x2c44424dc0d450d91d64d82df050ddb5,0xd09ca4fbd8d42df092d44292992d479,0x90960964094f1d0909b2a009490909c,0x9164d190babb91b195b80d9b43df080d,0xf094159eaf094095b9001090050913b5,0x93b79195519c2d81d22f3c9694c938b6,0x1d87b4ad4f8a10d89b6f10d8a14aa9f8,0x91d5192a2c13bb0d32f11d7949c6f791,0xfaf1df00d151aa11aa515aa1aabb51aa,0x2dfa981d00dc936a6a36a888a2c00d11,0x2181d88e6f8181dea81d81d0bfc2dc2d,0xa2c29a5a52d79fa2c14aea2c35193df2,0xf4ae6f091bb9a4a4a0b2c1bf4ae2d4a8,0x24a78da6fda4a4df10d8a11222124a7d,0x1d22252d2795a4a24a5df012287d264d,0xd22b6df0122b0d0ddf92ca9b0dd6f791,0x442b42bf2b2e4c0d393946943c90a4b0,0xa01d69690e29692948dfd0de6f09692b,0x92992f29d8d29d0d42fc1d7bd01d01d1,0x3941d0e29392939c0dbb29d0d5df0692,0x293b6df0692929f4d52f04d8bd41d41d,0x94d9f2d819543b7909890989b6b9f4d,0xcf2d09f2d09742c091b6b2a2a095b094,0x94909092b3b796096093b2cf2d694ea2,0x95b0910964fa2c060960940933d0900,0xb2c680d609094090dfabb90009590b09,0x973d3b2c3911d796662a2b80de968940,0x2d116687df00966673d62d73d4f1c064,0x4444b2c842c4b900461d4409440900d2,0x2c455df6f5ad09411990940914185b2c,0x9099dfaa07f00d113bf1aaaa11100d7b,0x14aa12d12d4446988adf094094bf0940,0xdf099944097b2c409ddf4cdf417f45bf,0x4091b90018ae1c10911811f6f5ad094e,0xf91d91d114b2c2e181c2c09411c42c09,0x4400d24d24d44469488827f116bf1b17,0xd80d09094090913e098fdf427f417bf,0x1d991996f1cbc2c99867f437f0918bf8,0xb2b1c2c15ad2b0b07fb9b95ad05b2c0,0x2c2c11b1b1b6b2c41d99990990b9990b,0xd69b1ddc2c4121faa4cc2c44990b0b2b,0xd00d12d7b1d7a4b1df5fe1d761db1db1,0xcaa81d2c0eb1d8fd4aa8fc2c00d77fb1,0x7d097b2c5d2caa83d2cb1daaaa62d152,0x2cb9020d002d55db6dc4d1d2c4cc2c82,0x1099bf6b55d2d2c20d55d9d2c27d886d,0xaa206faad1d6d2caa3baa6a00d09aaaa,0x69dd2c00db1db1dcd2caa8ad2c00de1d,0xc00de1d24d29452c2925d7d2c31f400d,0xc1e2c0918d2c4095b110987f00d8ed2,0x6abf689c6d51d3d2c441f3e2c197f16f,0x7f20d890120d20d884b2bad2ce1d80d,0xbbd2ce1db9027d18d01d4d2c01d77f0b,0xb900591aa8e2c00daa5b09aa20d1b3b2,0x5e2c00daae1d652c9d2c00d03fbb2caa,0x5d2c41d0d2c20d1b9df0b920d20d0b0b,0x11419e2c20d4b2bcd2ce1d0b3d28d41d,0xc4411bbf1e41dc2c414b9b91000117a4,0xe2cb9070444094b6d4cc2c4ce2c48ae2,0x4d412d12dce2c47d4dc4d412d4d4d44d,0xc4d48b7f12d047712d702d412d12d47c,0xfaa100d17f141f2c412d12d0f2c4d4d7,0xd1dfe2c50fde2cfa0e6a1aa2f2c00db7,0x6948f2c40969488883f2c6a491d2cbf2,0xc49f2c43f2c49b4dbf644c6d44774694,0x4d701d01d18dae2cebcdf78906977af2,0x596940944170b9f2c01dc7f4b90d4d7d,0xf2c445f2c4ebf0f2ce7f3e4fc2c4b900,0x40b3d741d41d28dbe2cfbddf0b92e78b,0x12d12d447a7a44469cf2c7af2c41dd7f,0x3c4ff2c4ef2c4fbf14df2c400d51f4,0xb1d00d12d7c52c761db1db1ddf2c400d,0x6a812d7403c4700d6a69303c00d8103c,0xa88503c6a16f16a4bfa00def2c00d61f,0xafa6ad1d3e6a50f00d803c4bfa00d6a6,0xc03cfa88903cfa6a6a61d6a50ffa26ff,0x2b503c61d4e70bff2c01d01d777894e7,0xc44769698f2c444f03c778d03c01d01d,0x3c4481bd03c4a03ce7f4f52c51d44203,0x4e7f62d53d28f51d4862d459f9f51d21,0xd43b603c61d4062c53d62d51d451d51d,0xb003c7741d41d6e7313c62de03c53d51,0x1b013c7741d41d3b703c61d77b3d1e71,0xd2cedf38d45db991d064d513c09413c4,0x45d91d64d8613c291db7f91d91d264d6,0x91d264d0bde2c45d91d91d264d88813c,0x44c4d91d91d64d288b13c45d091d221e,0x290e24d29d8d7d2c4424dc4d4c4d4c4d,0x409f13c24dfbd8d29e13c43b613c0429,0xd9b4c13c644098d2c09007b3a3a0909,0x80d48d4066ebf1d80d123c09409023c8,0xd6e13c44b713c009660e9b46480d80d6,0x6a1162c413cb90000d1090e6a1e10e80,0x262c094091b9b9090469e1d0988223c1,0x62c059513c1691f2c2e18523c094aa09,0x9aa00b0900d690aaa23c188723c1b903,0x2b23c00daa02264d200d2aa1aa00db9b,0x7d00d27f24d292900d723c40e6a696a2,0x921aa11aa88c23c136f613c00deaea1,0x3c14a88f23c095e2c713cad2c37f823c,0x2c85d9a9abdd58de2d80d667b223c423,0x8db902b0b323c01d211e2085bc23c156,0x20b924bd23c164d503c22bd2c47f68d7,0x3c22cd2c57fd6d0dd022b0b423c41d1e,0x62c813c12100d100d1e6a124be23c170,0xd833c191d91daaaa00daa88533c16a16,0x2c2b833c188933c00d09aa762c913c00,0xa043c188d33c112862c1d1da13c16a2f,0xd200daa21c33caa91d2aaaad1daa00da,0xaa1b900aa10916922143c00daaaa2264,0x3c00d6e6a22243c6a291d3baa1aa1aa1,0x1d6a46feaeab13ca2feaa2feaea00dd3,0xa743c6a1aa643cea543cea8343c7a6ad,0xdc13c9a3f2ce2d3b933c91d22843c114,0x4a4a8d43ce2d8884b343c090cfd13c85,0xa9ae2d85d9a9aab533ce2d85df43c9a1,0x9a443cdb89243cd1d0b2c1cf9a9a85d9,0x8d223b2b633c78d22213e2153c9a053c,0x25b2b543c78d02d1d264d1e2903cc7f7,0x2d1d222c03cd7f0dd223b2b733c0dd9e,0x29294696944253c694225b2b643c0dd0,0x1d48eb343c09c62ce13cb2f44ed2c1e4,0x1d451d451d4653c60d69d0d2b4553c45,0x23c8947a42cf60d60db2f60d60d23f45,0x1d0e29693e29853c60d753c60d443cc,0xcd23c0297a29d8d1e29fd2cfdf29292e,0xa0e2987f8c2c29292e41d9e292bcb543,0x9953c1090df29292bcb643ce23c0297,0x2cf13c7f2c111b90059e1d1a53c1023c,0x91109109095b09098b53c97f253c11e6,0x2c0909148d53c09409aaf62c094b9000,0xabb90009695b095b094d98f2c094091e,0xd0968f53c09094743c072c123c60f09,0x4843c64093e2c0949490909409953c68,0xd4e2c67fb9006f53c01d0bb53c60e896,0xe60b93bb968b943c5b80d680d69f2ccb,0xc62da7fac2c494973d063c41d0bc53c2,0xd8263c5b80d6689163c468ba43c09af2,0x98eb553cf23c1823c372c38f463c190,0x72c0966098763c0909409d3d0909263c,0xf2d0951d40909363c8963c409033c094,0x966098d63c094d909c63c409b63cd909,0x9173c51d51d48f63c094d43c09572c0,0xd9698273c51d51d4d951d460fd9d971f,0xd97a0951d4e43c133c672cd9d909473c,0x3d6b63c09409463c1e6466673cd9573c,0x6e6653c4f43c233c0096664661dd4493,0xe891e688dcbd6664bf63ccbd2b563c,0x2d2b663c5e680d666753ccbd053c333c,0x3c433c06892e6aad62d4973d64b073c6,0x23c3cf0c1dda17950773c66853c62d15,0x90dada10d1a8a10d90d973c10d0873c3,0x97b0e4b2ae990da73c1ada10d88990db,0x72da73c39a9795423c4b72d004d0ea97,0x2c1d898ab9b98a0c1d1a08a22c1d5252,0x11d211d2a11d2ae9b73c2c1d8a05c1d,0x204d11d05204d211d7904d4911d04d39,0xd113a3a70d49e0d8170d1e0d159c73c,0xf08a1d73c108b73ce0d170d54cfe0d17,0xa8a8ab9090d1a898a4ae73c90d0b6f5c,0x2d394911d083c2aab4af73cc1d5b8954,0xb0df73c04d11d495c6fb0d11d79011d7,0xfd29d23c6cfea81f29c1d81da93c9c93,0xead0dc1d92f290eda1ada8183cc1deac,0xea9391ea939c0d8383c8a3c1d62fc1d,0x83c793e23c04d72fea29df4d04d2904d,0xbaa4de0d71d71d6971d0e0b46981d0b3,0x519773c8483c1356fe0da4de0da4d56d,0x2797b795a1e4b2ae72c1792195dac1d,0x3c683c2a9792a957d79279a97949d73c,0xd8a07cf9a2b6b73c683c70d1170d4a24,0x19c1d8a783c8a228a6bda08a08a22c1,0xa28a10dda10d8a873cc1d0883c2c1d8a,0x57d15fbadab33d3b973c44d1e201e204,0xd894ab9090d34d1e206b183c792b32c,0x74d1e20220b924a2283c121e4a22cad9,0xb383c798ad5fd2f25fe6d0b73d3ba73c,0x90df0d8883c90d2b6b83c0e4a89333c5,0x279394b483c18a7a0c90ddad90d80d6,0xa9792a9cf0c0e79279a97949083c2a79,0xca1da1d492bb0dd83c0eb0d49c83c792,0x93b583c1799a72d98d3b6c73c1bbac83,0x5fe0d1e0d1e0d171d1e1491e0d181116,0x1dda179530b0bb83c371d8cfe83c71d8,0xd20eda8a90d193c10d2093c633c9cf2c,0x1ea91e7990d293c10dda10d510d90d10,0x4b5272d293c79a9795733c7972d7904d,0xb5c1d8a8a4a8a87d28a8ac1d8a22c1d5,0xd11d04d5b2252d11d795a393c2c1d8a4,0xe0d11493c204d11d5b5204d227911db0,0x5acfe0d70d1170da1da1d70d8e0d70d1,0x2791d1d12c91112c95e58393ce0d170d,0x8c9c9a9eaea2e32791122593cc905112,0x9a8e0d70d1e0d11a4deac9ea35c9593c,0x1693c11ba1d9ae0d170d5a1da1d1170d,0x8a87d8a90d8a4a793c90d8a4dfbcf28a,0xd72da9993c795a4a893cc1d8a4b54a4a,0x20b0d893c04d11d5b5d6fb0db0d79211,0xda8a10d8a28a10d898ab9010d1a228a2,0xa81d81deaeac2da9a9eac933da4a2da5,0x93cea1a2ea543c5dfea66f1eeac1d0ed,0x4edad93caddeaeac93ceab93c4bdadaa,0x93cea1ada2da3daaddeaaddc1d150c4b,0xa643c6dfba0c04dea04ddea9f93cadde,0xd7e81d0a3cba0ce93cea39a95aa93a9e,0x1d381d76f580ca3da4de0da4de0d3e71,0xdac1d519f83c0a3ca3d3ba93c6981d18,0xda02682c221181a3c5a52d7923dada22,0x3a3c223]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 169 [0xf3f8b86f,0x80f63010fc,0xa13fe00661,0xa14545f774,0xf3679a24,0xc598a26d4,0xf3679a16,0xc2c889f9,0x106ace92b,0x92297b2a,0xc3633b65,0x80f67be58a,0xa14c2e0baa,0xf3b36eb2,0xc598a99b2,0xf3b36ea4,0xc3145e87,0x92754fb8,0xa140621bf0,0x80f6409c8c,0x6a73861577a2,0x6a739156249e,0x6a738637e46b,0xa140844f97,0x7466dc17c38,0x80fba53eec,0x9227c624,0xc359a59e,0x80fc823311,0xa145461084,0x6a732be55249,0xa13ff4eeed,0x80a14f3389,0x6a76bb2ecc37,0xa13fcf377b,0x6a7e28e0fe93,0x6a76d1e89ce8,0xa15689082c,0x746729d476d,0x8430be64e9,0x3135ea01,0x3135e0c3,0xc91aac0e,0xceb1dade0,0x987b9bef,0x810e1882ed,0xc359be01,0x9a6a0d33aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 701) (nx := s15_x_6) (decHints s15_P 957 [0x79693c79279a952d52d795a0e52d0e79,0x9a4a14a3c8b22a9a92a795a792222ea9,0xa1d4a3c26d9a3a3c71d170d1e4a85a3c,0xc228a29aa93c89286f1e9a73f90d393c,0x90d2b93c22590d10d90d1e210dda2df0,0xada024a4a87a3c1e2da210d8a093c3e2,0x2d32c57d80f57d4b193c80fbe29a3c2d,0x290daa0c4e2aa3c57dc93c80f0252d22,0x24a4a22d93caa0c0211e21e4a224a4a2,0xcc2f025a222e5f8c2fd2f4b293cc2fde,0x9a4a4aca3c1e4a053c4a4aba3cd2fe93,0xc9a90d9a90d73f9aaa3c9a9a3c9a90d,0x79279a9ba3c9af93c73f894a14a24a7a,0x7952d52d2220ea97952da9a979993c0e,0xea3c3eb0dda3ccf0c52d7922a9a90b79,0xb9aa3d72d493c72da3dda3c3e7b0eb0d,0xd1171dba3c9a0a3ca3d49b0d1b0d5ad,0x8fa3c6ad0e71d1af71d71d1e0d1e0d1e,0xd4b6a3c30e71d591882c08fa3d08fa3d,0xde0da4d69f0d2ed0d51d60d469ea3ca3,0x3c891accf1e60dcddf0df0d56dbaba60,0x3d0d1b3c2e2943d1a43d43d2e2960da9,0xe29f70c35f2e44dbe292b3c29c1dc1d0,0x34d34d4e293b3cf70cc93c183c029390,0x1e29d0dbb2929d0d4b3cd0d34dbb2929,0xf2e74dde29d0dbb2929d93c283c02969,0xb3c2a0ce93c383c02939291a292a0c45,0x60d2b3c60df0df0d4ed0d753cd0dd0d5,0xd0d69d0dfbd0d250c60d1ef0d60d3b3c,0xfd8eba2ef4d2eba5b3c60df93c483c89,0x95b3c60d0a3c583c7bba69ba39ba60dd,0x90b0999993119099936b2a59530b1905,0x63a494970d170d70d69670d8e0d6e0d0,0xc43da82c1796b3cf2d01a66e0d170d06,0xb1954c82cf2dfddb82c013d7b3cf96b3,0xfddf2d6941a3c09fdd6b2a80a44fdd00,0x2c773a493b76934d7734d77b3c134d09,0xc0959f0df2d776934d2a3c701df2d7d8,0x3a499b669f0d66f0d670d1f0d651d8b3,0xba3a6e7bba4e9b6669f0d3a3c0e82c66,0x997f66baba4a3c683c49492a9b1e6ba,0xb091e64641e651d4096659898951d094,0xd6969f0de0d166898951d45a3c243c0,0xf0df0dd943ff0d3abafbd951d09d969f,0x1af0d6a3cdcf1ed99b3cd905df0dd9d9,0x3d0001a1a43d1a43d0ab3c10d0e43dd9,0x890e9901b99cb3c0343dc1dc1dbb3c04,0xb991b3ceb3c783c19d3db90db3c1a8a0,0x1e6fadf0d62b0c6cb3c66fb3c8b8964,0xc0c3cf2d1aab3c1a62b3cb73c883c70d,0x1a90dff0c10dff0c1a10d1a090dff0,0xc001c10d10d590d001c898910d10db9,0xd1a0fddf2dfdd01c3cf90c3c43d90dff,0x7a3cabb90f2dfdd01a8a10d101cf2dfd,0x71c3c90d34d1e7bb3cf2dfdd2c3c101c,0x73c3c3cf2d89f0d6f2d734d34d8a3c4e,0xf0df0d9a3c602e6fad90df0d1e6cb3c5,0x983c9b66606ced18f5e64c3c1e33d4e6,0xbd5b0c8e65c3c1e73d2e63b3c18faa3c,0xdfb3cd95b3c5b0cba3ca83c9b6896060,0x3c05d0ef0dd94c3cd9573c6c3cd90ef0,0xdca3cb83c596b350cd90ef0d350cd97c,0x499b66baba3e7bba1e495c3cd91a0ef0,0x3a493a499b66babada3cc83ce90e9b66,0xba6bd9a1f8c3c91f1eba493a493a4949,0xcd9390ebaea3cd83c59fbd99c3c91fd9,0xd092c3a4909ac3c6969d12c698115c3,0x590e69450cd9d953f2e6987c3c09869e,0x1e69fa3ce83c192cd9d90e69d93e3b59,0xd90e6961d09bc3c091699c3cd99b3cd9,0xd909d969690b3c3afb]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (s15_d_7_0 ++ (s15_d_7_1 ++ s15_d_7_2))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append s15_l_7_0 (LevelNA_append s15_l_7_1 s15_l_7_2))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 518 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 169 [0x6a7384a535c3,0x6a7384a535c8,0x6a7384b168eb,0xa1406e15b4,0x6a7384b475e2,0xa1407122ab,0xa233834c6b,0x6a73825e1935,0x80f7ede0c0,0xa14067fbca,0xa14061e2a4,0x6a7384a535be,0xa143d5b333,0xa11336a314,0x80fa34fd4f,0x6a7387cf5fb6,0xa1406cc701,0xb49fc24fb2,0xa14061e295,0xa14b06fb49,0x403e38e5ebf,0xa2337d3331,0x6a738257fffb,0x80f7e7c786,0xa14061e2a8,0xa14061e9c8,0xa14062595e,0xa13fcf0be9,0xa10f2ffbca,0x80f62e5605,0x6a7a882eb9e1,0x403ee3455ea,0xa1511286e4,0xd40a49f7,0xa14b07d9bb,0xa14b07da69,0x87fdbe8168,0xa1406204d9,0x80f62e7116,0x6a7389d2eeca,0xa1406fd3f8,0x6a81bfcb1ec7,0x6a7840b9f855,0x6a73902742b0,0xa2337d3336,0x80f7e7c78b,0xa14061e2ae,0xa14061ed15,0xa140625cab,0x6a73809e91c1,0xa13fcf0f36,0xa10f2fff17,0xa14061e2c9,0xf4433b2f,0xf5be61ad,0xa14de85cf1,0xd0e02004,0x6a7840b9f849,0xa14794090f,0x85b649bfdc,0x6167a2fff,0xc3664858,0x403e38e5eb8,0x61509ee66,0x403e38e5eba,0x615090fef,0x614bf6938,0x6a73902742a4,0xa140796a72,0x8105b70a37,0xa2337fcfe3,0x1b67792f6,0xa2337d332a,0xf5b37c88,0xf5b37d36,0xf5b29e11,0x1b674f645,0x6a7382580004,0x6a7629e6e397,0xa14469df18,0x6a75f947d376,0xa14420385f,0xa419b6712d,0x6a738257fff4,0xa140647f42,0xa140647ff0,0x6a738257fffa,0xa14061e28b,0xa141887d6b,0xa110e96d4c,0x80f7e7c78f,0x839f76ab22,0x836ed79b01,0xc717fb72,0x39cae3440,0x80f7e7c77f,0xc35c4255,0xc35c4303,0x80f7e7c785,0xc359a59e,0xc480407e,0x93e1305f,0xc035f3acb6,0x6a87726f0299,0xa15e9822df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 518) (nx := s15_x_7) (decHints s15_P 4263 [0x4d191b900c935191e51566dc0d53930a,0x9c9319555c0dcbf9530a1876d193558e,0xa53191875d19355865d591b19119491,0x19c919c90e191c966dc0dc9393330b19,0xb190c91931d31d38896d19c93198d5d,0x1d331d31d331dc90a319c919c91919c9,0x1c0c06dc9e9e999deb0c2ac931d31d33,0xedc931d397d19eb0cf9f98877df9f959,0xc9330b190a5319d9d1c0ca7df9c9df91,0x84cd19c93198e9d1e19c919c9c0dcbf9,0x2dc90a3191911911910b19591191322d,0xde91cd2a090bb06d0922d1384d384d32,0x8d7d0984d3f9d191091c7d096cd1cd42,0xc0d66d66df9e4d3983d3922d13ed1cd8,0x5d83d83d39c0d66d3983d83d3915d65d,0x988cd3a15d3be9de9c0d66d66d0f95bd,0xd4edf9bcd30d83d39acdbbc0d66d66df,0xc95b7a7a0a22db5d19581a6d15d66dc0,0x5922dc7d093cdb9002cd190ad1906d09,0xad7a1ad22df9122d8cd66dc0de7d0b59,0x4ad4e7aaaf9f935daaccd0e7a22d8882,0x9f9ecd10f0bb9aa0f90f96be5ddcdaa8,0x19fcdf938df988c6daa7a7ab6daa9cdf,0xd0e1997d194e35195195190b1919550b,0xa51a918b4bacdc3fa91919f9d0e1952,0x19519190b1919d6d168da9848d191933,0xfa94e34e19319191b0e0be98b2a1900e,0x86ed3319190b19e1fa9ec0c8b4bbcde1,0xbf9197bf90c900b0b1958edec0c9ada9,0xf996d0ebbf976d1a1a22d1f9f9c0d39c,0xdf99b3adf94ed0ef9892edb9000f9c9d,0xddf99ed8a0f91a1a8af990ff96ed1a48,0xa0f92e1a8a75d8af90e1a88df3df9f91,0x8a1a1a58d8a0a1af3df9898a6b4cdb98,0x986d5edb2a5be92e39badf3daadf97ed,0x8d490cd6bb7d0f98bf5d2e390cdc5df,0xcdaadf99ad11d393968d11d0acbf99b,0x1122d122d22d122d22d591c3d8111cad,0x7b0b670d8b67dc3d69c3d6970d170d18,0x88ed70dc3d69d6d10a1a6db3fba3a70d,0xc95f95505055515e6d0d0c2e5cadba3b,0x539b5518aedc9c9558dad11b900c911,0x1d131d331d331d31d335353350a3031d,0x9f9591b0fc9e90d0c2ac90a31d31dc93,0xedf90bdf9cedc931d3fad51f9188eadf,0x90b9550eb90b905551555e6d555d0f1d,0xeb90e0fc91e5b9b90b9b900b9111b9b,0x15f0cc999c96e5e9e9552a5e2f50a511,0xd79eed992bdc91e5111a8d11bd997911,0x331e54e03332e055001e5b900355113b,0x333135911140ffb1139131d10a3111e0,0x1d3132e101f14bd7731d331d33113117,0x3a14d1bd40d3bdad3903d11fed72dd73,0x4bd14d03d3e014d40d3e0e4d03d03d,0xd14d1e0c8d03db8d40d3dd40d1e080fd,0x5159591a8d11b90b9059591515bed1f6,0xe00fd00b90b901b2d2fd31100084dd19,0xb9000597bda8d14b98d7a110083fd111,0xe0b93e0811fb2d3e088bd135db2d1b90,0x1e50a50551e088abdb2d9bd16dd15bd1,0x701cc92c92e523e559515e952a2a5519,0xd79bbd27ddc955051116dd13dd279111,0x5555a5a1e5fad3e50501e59b5055118d,0xdbd355051119bd1b8d279113801c3231,0x331d331d31d330a331dc91107d79ebd2,0x948f2bdc979dc0de0f49d39c9331d31d,0x9d2948f7b3bc8d49d293c9329c929386,0x900f8d48fe8d49d36d29dbd37ddc9034,0xed10db90b90006baed1a13d5e0190001,0xd59d13d003b10d00076d13d13d8959de,0x9dd59d0036d13debd10dbbd10d1e02d,0x794939d3bd796ba0f7b797e02a02a0e9,0xdd792e0fed39db4d0039d7900086db4d,0x5e109d3e1591fbd39d00e8db4d07d798,0xf6d66b01c6654d11162e137d3a1e1d0f,0x319555b900535fbd69dd6f8d54d1e101,0x19993555919d1191949999931984d193,0x1e339317e1d7771e30a30a5e371e3199,0x100193e1d17733771e31e1d5937fde1d,0x1d1330021f40a300191919d100191959,0x31f09009fd38fd191e0e902a7e0590e,0x93e059000841f31e01919d00193e1d10,0x1951e1955191951900861f00afd351f1,0x1e1952d1912e22e3191993d193193335,0x3f5e3bfd12219192233051219193b8fd,0x929333b9fd1e33933e291e3294e30a31,0x1bdde1d11117d4e0c292933292933032,0x161170d1e1d1e1de1d59e1d591e1de1d,0xfbfd1013a70d9b4e670dc3d6691e670d,0x5a92e5e91e52555e95566670d6617d20,0x55e95111215a5a791135a3a931555255,0x94e16111ba5e1ba3e1591115a7922a93,0x23f1e5499b66baba1e1e9137d1e9b664,0x55438f5959113a4999c91115559530f5,0x4d384d333535350a35953551871fc9c9,0xd122dc9e930f2ac90833fc922d122d38,0xc984d3dfd5141cdd429d30f42d0a0a22,0x9155595b9055523f522d1b1f42d8843f,0x555919d1993a49efd19963f999919939,0x3b939001b51b500999984d0a10e99c1f,0x9993a4999ffd99990e84d86931951b5,0x94b2a2a542d3961d0e9984d883f5900f,0x49a5d59494942d349491956b2a05bb9b,0xbd40d3b38f3940d4949994942d797999,0xda5d9940d65dfb4b3aa5da5d0063f991,0x3a02d3aa5da5dffd9995d3a02d3a3aa5,0xd58f40d8b1c40d3aa5d3a3ad3f02d02d,0x9a8d1cdd47a102d3aa5d3a78f9968f95,0x988f1b5d1b999f010efd99a8d10019d0,0x8f99f0999f4994eb1c40999f199198f1,0x9904f99c8f09f3f4e3f1b8f1d3f9999a,0xe51955e952a5056c1c5550a559555c1c,0x5111b8f18b1c64f7911164fc983fc916,0x555596e5595511ac1c79887c1cc95559,0x158f84f7911384f3a3f35a5552555dfd,0xa384dc91102f798814f355595111e3f,0x2f39c929c1f2bdc9384d69384d384d33,0x69469f3f468f12f42d69333c93c9c0d1,0x905025d691d1c42d82b14f37c1cc9598,0xf85959897b3a54f499909f319582d1c9,0x999d1f89899910db900099eed9910da1,0xf02b89991b2bd8f8904f899978f0e2b8,0xf1a10d0e899929f999d1c998d1c99819,0xc2b0e89e01c9975d10db9e01c0997b71,0x74f99f8fd1f34f10de8f10d593e89e01,0x9494994f493a493a490b2a494b3a8989,0x49b3d499979c5d790993bd797bcfd7b7,0xac1c795949495c1cb3db3d49b3d9942d,0xa1e09b50a5b3d4974f991d1c42d02f79,0xe015556e09b55559555e97bb902a00a0,0xe015b92e09b5111e031d31e55e011132,0x9a4f11e031d31d39f55e031d131d31d2,0x9849f6e00e83d39003982dffd3e083d3,0x900192e1c509007a69b4f82d1e083d3,0x59061d697a690061d40a690061d6900f,0x5e1c09007a69869f1e0e902a5e00a0,0xf3e0590000e7a1e086e1c007a7a61d69,0x390051931901e30a008ae1c007a7a879,0x9f222e3a3f3a919319525333238693b9,0xde1c219321e3c4f222313b69f25a7924,0x259f222a90e93d393d393d3363d32352,0xe293d30a32a9123b4e1c225a252d5b22,0x1d69a9fc3d61d696961d6922f63d25b1,0x1e6c3d6961d6961d61d5961d596961d6,0x3a69b6b4f1e6c3d69c3d69691e6a4f61,0x40f40f74bd83d393e6c3d690bc4f0aeb,0x3ad4f02dc0d40f3983d83dbb3a02dc0d,0x2d3a40fc0d52f783d39832fc0d40f3a,0xf776f1cf1f75e7af1f7701f84f1c7a7a,0x9312e30a3cf1c7b9f789f1c7a7a85bd4,0x132fe3da93e31333133312e359333133,0x93d31313133311c9fa98e4f331117f1c,0xf93d30a31d1d18f1cd1d42fe3da993d3,0xd73939771a0b0a1a3717d1d172fa9805,0xf2e73e1a89891e72dd71a859591e9bc0,0x2c78989771a1a1be4f1e89b9f8978952,0xa1a89896d0c71a1a0e897402c71a1a30,0xed8e39898915f71a1a1bf4f0a1a89891,0x9391bc9f0a3949cf1cb3d393949b3d7f,0xf6b2a02b9b952a2a2b7939b3d4915f73,0xa931f0c0e792792b79195795a9794925,0x25792b7979a9d9f792795b2795a179a9,0x2d790ea95a790ea952d37979802c0e79,0x92252d79a9a90b795a792220e5a152d5,0x917bbaba4e49597bba1e4935f1f0c5a7,0xfe9494937d0e9b66ba49690e9b6680d4,0x2c1bd45f8cd21d499b66497bbaba0bd9,0xe0855f3921d02d3ad3f02d1e00fd08b0,0x3a1e0880af21d875f4e002d3a21d02d3,0x3e08612c21d1e05bd08412c9cd21d02d,0x2c30dd12c8b3930d1e08885f21d8812c,0xda0d40d3a40df12c30de90e5a040de1,0xd50d30d58f40d1e5a230db8d40dacd3,0xfa0d0e5a27b75f32f50da0d0e5a49f2a,0xc5f0e5a28322ca0d2af50d5a5aa5f295,0xe5a27be9f42f50da0d0e5a59f2a0d50d,0xd83d3983d5af50d5a5a4af23afa0de91,0xd79d79d29c8d3983d83d3979dc0d3983,0xb95fe939c0d79d79d297b0af92d68fc0,0x2a00b22c1e07af92d79dc0d6af294,0xe91e052ff1d32d000f1d78f0004ed32d,0xd22c02d3a02d3a8afcb006af32d4ba5f,0xa37d37d6f6da6d23d3a02d3a02d02d3a,0x67af23d4b2af4b3a3a37d37db4f623d3,0x910940911e22c091b9b9104137d3a8af,0x9118032c094111091145ff22c5f0c090,0xd7a332c69aaf3e1d98f0988f4dde22c0,0x1e1db02c059baf55d432c20de1db1d0a,0x1d88888732ce1d9b5959e1d00632cb90,0x319190b190b193319e1d2e191fd0e19e,0xb2a191d32ce1dc02c20d20d0191b192e,0x1919e5f3b3319191e1d1b1900190be98,0xa09447a096961d40ad1aaf4e1d1cafcb,0x59594004b906961d55f059daf12d4447,0x90bf5472fd7a694faf4eaf44142c61d4,0x1d7a697a6961d7a6961d69eb1c412d71,0x2d5b461d697a465f770a61d59461d696,0x7a6981bf61d69740a0a61d69007a4e91,0x83bf22c09e7d461d693bf7842c4742c7,0xeb90b9daf4c0d0902d3aa8fabb9b90b9,0xf09c42c484bf2eb91e0b902d3ac4dab0,0x11b9007bf5151981916902d1b0eb906b,0xf1191d12119732c195151ad1595918bf,0x5f121175f5a5a4bf7916a1bf3d1d11e3,0xad1d1652c1121abf5119452c16a1888f,0xf91d52d2d1d16ad1d91d226a3b142c36,0xbbf6a591d1d12d1d1d1d1e9f225a5a5b,0x97a697a0a697a4697ad1d1fbf2ebf288,0xf3f424d29293fd3832c2bd47a697a696,0x5d690af292979dc0dc42c24d39425d69,0x2916f29c52c45bf5f596925d69294692,0x900abb90009590b09095b09125d6926f,0x989212c6bf80d09094094098909932c0,0xc090a419095062c09f52c894cbf89090,0xbdf7d4061be99b2a2a262c6598989162,0x2c6689451d5b9b4648989c8f5b80d666,0x2c46b152c0b0989896090e89362c0931,0x3ad01d59594e0593e0890936f68989c5,0xeaf1a01d898904f89002ba32ceed032c,0xd6b9bf592e0b90b9000898901d89003b,0x41d4e02a02a0e92e0898900898916f01,0x941db3d495c1cb3d001bd5f3bd9af08d,0x41d6b06f591e0b3d4941db3d004bfaf3,0xb9662cf6f01562c47a1b3d49003b826f,0xf6f49940cf409f6f199188762cccd1b9,0x9e62c42cf1c62c1412c99991cff6f09,0xaa88bd88762c8b1d172c99072c99f62c,0xaa7a472c7ab1d20db1d8272cb1daa20d,0xc20d20d0aa598572c55d20d55db1ddcd,0x5cf20d88872cb1d772caab9aa020d512,0xd8e72c4711f86b0cf47a456f20d6cfaa,0xcf12d8cf12d747a47a7a47a7a412d7dc,0x766f47a48acfb912d04612c7707a5949,0xe7a12d78882c7f2f7a7a86f7682c476f,0x788c82c77a7a8a82c12d7712c777a593,0x90b988cfc4db9b90b98b1cfecdc4ddcf,0x592c17aaa0eb9088ecfc4d8092c001eb,0x6daa6a1b910aa01892caa792c1692caa,0x6bacf6a91daa212aa9bd1772caa2cf1b,0x6f288992c6a812c22092c91d291d226a,0x1d226a6bbcf6a91d22888e92c6aa6f29,0xb6f2881df6a592a2c912c22192c91d29,0xecf24d2924d2929abd8be62c6e7ac6f2,0x88e6f29d6f2983b8b992c597a85f2929,0x9000b2c659598989fa2c097a4ea2c09,0x66f451d5b80d665fd88bf62c0918d4b9,0xba92cb12c66fcf80d392c80d65b9b464,0xc659898985b2c51d888df67df68a2c48,0xaf6680d6651d80d666fd28d51d80d7b2,0x593e09df607f64df51d8b0df59362c1,0x590b91e05b76f01d009b072c38d01d00,0xab172cfcd41d9e05b5bd6f01d8b96f,0x39005b5be6f41d8ba6f590006b86f41d,0x2a2e1b0adb2a2a393b6b3a8b0e2a0039,0x93b19191b0be98b2a2a6b2abb2a5e02a,0x6b2a5152a2a19021bb3a1198b2a2a003,0x25a2791a93117912b791951521a91591,0x79a9a911179512b79121a9179792a911,0x5a5a79252d52d79d1d1d1d5a79a952d3,0xd1d15a7952d7922a9a9e9115a112d1d]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 169 [0xa1406d3692,0xa14061e2a1,0xa14061e29e,0xa1406254bf,0x6a73809e89d5,0xa13fcf074a,0xa10f2ff72b,0x80f62e5166,0xa1406d3696,0xa14061e545,0xa15766dace,0xa14061e57d,0xa14061e542,0xa14061e285,0xf4433e3d,0xa14061e52b,0xf4425f18,0xf3f8b861,0xc359a844,0xa140625809,0xf442d1f6,0xf3f92b3f,0xc35a1b22,0xa14061fe3b,0xa1406a299b,0xf3f8b5cb,0x80f62e52b8,0xa13fe15270,0xa14545f4d0,0xf365dbe0,0xc598a2430,0xf365dbd2,0xc2c6cbb5,0x106ace927,0x9227bce6,0xc3633b61]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 518) (nx := s15_x_7) (decHints s15_P 1361 [0xcedd7959535e952a505356e34e50a2e5,0x91911bdf798adf0a53355111592c1d12,0x519351b0e0be9e9198b2a193190b1901,0x9121892c7bfe12c225e3195192519195,0x3190b191b1919ddf1cdf217f23319501,0xf4e3191955195195195e98b2a1900e19,0x69d8edf331951b191118bf1f12c69d25,0x3dbd869333db339329be30a333112c2c,0xa981d992cf5f95fc2da93314f333a933,0x92552552019057f81d47fa9827f53c2d,0x217f28aadf1a11225a8c2c792fdf3191,0x4a24f1e28aebd210d48dda89edfb9000,0xd08a67f227f296f9bf2a5f222e4f2da,0x8adc2c4a22cc2c2bc2c2ac2c8a22bbd1,0xa10d8910d1c2c8ab910d08abb2c10d1a,0xf4ada87d24a8a34f10d87d8a2258d6bd,0x4b2a790b79fc2c4a77f237fda524a2f4,0xdbdf7939a9795a0d2c795a795a5a795a,0xd7968d11da97949792c2c11d079cdf11,0xf06fc9fb0d5b2a9b0d11d02f79211d07,0x2d2c5e15911d2cb0d77f247fa95792a6,0x1d111bfd111d6d2e149111ddf11183e1,0x1b57f71d512afa1dd9fa1d71dc4f71da,0x795535553555356e33e53551d2ca1d4b,0x5d2c7983d2c553355111e92c1322cedd,0x19192555191910e195a5a1e1930e1911,0x23319519191211a2cabfb5f225e35195,0x113235535231e521e58d2c17d2c26d2c,0x22ad2c30511559d2c11e552d51212279,0x555191951910e1920e1930e191127955,0x922332a519191791225a5a795e35195a,0x51951951910e1910e1930e19bd2c15a7,0x31951919111652c1c5f69d802c4e3155,0x5e952a505195550a511ed2c69d8cd2c3,0x5a794e31955519555195551955559519,0x93d393d33115a79fd2c2331112a2c15a,0xbbf3afc2da981d3c2d3ad2c3393d93d3,0x2c81d97fa9887f0a393d3c2da981d1df,0x1d11e25a25e2c52d224e2c232521923e,0xf4ada1e2da24acd2c1e26d2c23d2cdad,0xa7f4a2287fda02e2b6febf224af2e205,0x7d24d2cdaae2c4a229e2c28e2c27e2c2,0xda0fd2c93d24a262f4ada87d24add2c8,0xd2ca95a5ade2c3e5ace2c4abe2c21e2c,0xd5a2c6ffbf72fb0d5b2a9b0ded2c20b5,0xfe2cd1d111b7fb0dbe2c297fa9e95a93,0xd22f71d1bd2c18d2c171dd1d1d1dd1d1,0x4b1b3e2c71d59193d15afa1d35fa1d71,0x29c0d293939292930e290a0e1ab7fa1d,0xaf2e29d0d44f1e2936d298e1a25d691e,0x2cbb292987f27f01a1e29d6f16f29296,0x4e1a3f2cbb29292f2c291f2c291a1a0f,0xf291e2c37f00b0afbbb29d0df8f92f29,0x9e6f26ff4d1d1c29e8dde395f2cd0dc7,0x925d69d7ff4dc7f2997f47fe91b0a392,0xc3d69c3d69c3d25d6925d25d6925d696,0x57f594b0a697af56dba56dba17df8d69,0x190b0e192e019019319d7fba3bbb3e2c,0x3332e01b197f2c0be902a2a00019019,0x9af2c59f2c0e1a8f2cd3d1e0331e195e,0x2a2a000a1a00e1a2e01a0f2d09f2e01,0xcfdf2e0b22c1e05959df2cf2d8bf2ce9,0x9db0e2a6b3e2aef2cf2d1e00a0e1a4e2,0x39395e2c8c2c6b2a0002e394954f003,0x5e89103c1e89003c689895989ff2c490,0x90ff0d3a6ff2c9b66ef2c66968f2c616,0xf2cf0da7f67f0898af6e6f0d2e69dd6,0x43d8a8d1c0008a43d43d3e0203c2e066,0x302cd3d43d00898a8303c3e09ed8a1a,0xc00503cd3d001f2c43d17f8aac2c8a1e,0xa000f2d9d1c009ed88603c0e1a7e0203,0xe2cbc2c1e08989b03cf2d8903c3e00e1,0x44d33d29f1dd44dbe0c03cf2d001e1a8,0x3c33d2f2c44d9e2ccc2c2a000402c33d,0xdc2c591e01e890089890088d34d4e0d0,0x73d74faad74dde08989003f2c34dae2c,0x3c73dc7f74dbe2c77fe900015f73d74d,0x6c03c6503c68989f03c1e8907f8989e0,0x2cfc2c598908980d680d6badf0d6d03c,0x9394994f2a2a003939e03c65f2cf0dce,0x2a003939de2c0d2c0e2a0000edb2a2a3,0xb3db3d49113cb3d49b3d0e49013c492a,0xe99b60b6fbdcadba013c493a493a493a,0xc69c3dc3d69e03c6d7fbab7f1d2c5949,0xc69c3dc3d69a9fc3d69dddbaeb09d213,0x9c3d69fe2c2d2cd22cdddbaddd698313,0x113cbacb103c0a6]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 141 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 169 [0xa14067fbc6,0xa14061e28c,0xa14b07d9b7,0xa14061e2b5,0xa14061e291,0xa14794090b,0x61509ee62,0xa140796a6e,0xf5b37c84,0xa140647f3e,0xc35c4251,0xa15e9822db,0xa14061e285,0xf4433aeb,0xf4433b99,0xa14061e287,0xf4425c74,0xf3f8b5bd,0xc359a5a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 141) (nx := s15_x_8) (decHints s15_P 748 [0xa39019876d4e0b1935d193b19e4d0e0a,0x966d3922d8875d66d0b1b19865de98b2,0x77d0a506d22d99d398896d190a0ae5d1,0x1ed0e4d9b559197d5e9e9a9db92a08,0xd5b90088a7d00c9d131db90031d15b90,0x1ed0193c7d16cd05cd0b7d31d4cd53c,0x902a4e0d7de1d31e00a00a1e019f9d00,0x2a9cde1d3e08cd33ed190059082ed00e,0x39150ee9000390bbb0e2a00e2adb2aab,0x939acd52a2ae9e90000ee90e5be9e939,0xa5d2a500ad97d584ed0a5bcd1e9e9003,0xe598b84de7d84d0e59a5d5f9d535d5e9,0xcd84d08d53ad50e59f7d592ada5d1ad0,0x3900b6d0ecd1e00a0a5959dcda5d88c,0x8d00e902a39000c6d0001b6e0a61de7d,0xa0a48d61d0391e00a0a838d00b59081,0x968d5958d40f1b1e0a595940f399bc9d,0xe2a390b59598ed3987ed0a0a8d6d0e5,0xa0e5be9e90edb2aab2a491ade9e900b9,0xe9002a2a3939890fe9e90000ee9bb0e2,0xc6d083d02d2ad0ee90dbfb83d1dd49e9,0xe6d83d8bad0ee9088b58d02d83d0ee9,0xd9d8a0f97daedc5d7a98d02de9e9dad,0x597acbb9007a8ead0a7a5959f7dcbb90,0x8fad595901e5988d00e9e9c0fb92a059,0xe9d81bdd5d7a5959e2f0e0f0880bd7a,0x7a84bdaad003bdb90b9007a82bd7ab90,0x3be9e9b8d0e2a0039393dd05bd0882dd,0xb0ee900e2a0e3be9e9db2aab2a390b59,0x19593be96b2a2a0039398c8d0ee95903,0x93d55952fd0be952a19051fd194dd50b,0x3d1d1908d55a19acd53ed194cd5e5d19,0x83fd31c8d1ab9bbad5a3bd6d135a338d,0xcd93dd1dabd5a88811f93d5dd18bd5a8,0xf6dd1dab9bcad5a3b6edd1d93d5a93df,0x7d6e0adbdd1d8dd5a886fd93d0a5fd5a,0xd3925dab9be6d79d3925dccd79d397bb,0xf8d000e8d25d36d3983b9b3fd0a0a79,0x5cd0f5d859591e0e90fbd2a009dd00a,0xbe0f00dad2e07ed891a1e01a0894ad1e,0x1f07fd019d009d8900ebd1a9b6bd1e0a,0x9ad89dbb90895edb9067d1a8fd89002,0x941f3ee931f899fd007d1a9b7bd0a0b9,0xbe2f8edb3d39039b3ddcd0db99d5be9e,0x1f1e5903fb3d9fd036d399b8bd2be90a,0xd3bc3d48dc3d37d0b5bdb06dc3d2e595,0x3f37d4b2be8dc3d9b5dd0a5998d37d1d,0]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 19 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 169 [0xf4433ae7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 19) (nx := s15_x_9) (decHints s15_P 33 [0x9875d82be90ab5d0a5965de9888e4d0a,0xd59a9de98806d0a867de9f5d5988d5de,0x97]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 12006708759557531391
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,26,30),(3,0,8),(4,14,30),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (17361641481138401520,11,[0,4,3,5,1]) := mkSliceA (w := 4) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(17361641481138401520,11,[0,4,3,5,1])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,3,5,9,10,14,17,22,26,45,53,63],[8,11,24,30,32,35,37,47,49,52,59,62])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,8,32,512,1024,16384,131072,4194304,67108864,35184372088832,9007199254740992,9223372036854775808]
def s16_QM : List Nat := [256,2048,16777216,1073741824,4294967296,34359738368,137438953472,140737488355328,562949953421312,4503599627370496,576460752303423488,4611686018427387904]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 169 [0x15115d5806cf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1dfe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 12006708759557531391
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.L_lib_25179

theorem PEqualNP.Outside.L_lib_25179 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12006708759557531391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25179.lower 11 h
  omega
