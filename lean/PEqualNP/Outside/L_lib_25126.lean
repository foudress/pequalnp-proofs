import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25126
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0x3333333333333333,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xffff0000ffff,0x5555555555555555,0xc0c0c0c0c0c0c0c0,0xf0f00000f0f00000,0xcc00cc00cc00cc00,0xff000000ff000000,0xcccc0000cccc0000,0xff33ff33ff33ff33],[0xc0c0c0c0c0c0c0c,0xf000f000f000f000,0xffccffccffccffcc,0xff330000ff330000,0xfcfcfcfcfcfcfcfc,0xaa00aa00aa00aa00,0xcc00cc00cc00cc,0x8888888888888888,0xf3f3f3f3f3f3f3f3,0xffaaaaaaffaaaaaa,0xf000f000f000f0,0xffffccccffffcccc,0xfff0fff0fff0fff0,0x3333000033330000,0xffbbaaaaffbbaaaa,0xffcc0000ffcc0000],[0xffffff00ffffff00,0xeeaaeeaaeeaaeeaa,0xbbbbaaaabbbbaaaa,0xfcfcccccfcfccccc,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0a0a,0xf5f5f5f5f5f5f5f5,0xf0fff0fff0fff0ff,0x3030303030303030,0xf000f000f000f00,0xf0c0f0c0f0c0f0c0,0xff000000ff0000,0xfafafafafafafafa,0xf500f500f500f500,0xff333333ff333333,0xffc0ffc0ffc0ffc0],[0xccffff00ccffff,0xc0c00000c0c00000,0xffccccccffcccccc,0xfcf0fcf0fcf0fcf0,0xffaaffaaffaaffaa,0xffccff00ffccff00,0x3333ffff3333ffff,0xfff0ff00fff0ff00,0xff00ffffff00ffff,0xfaf0faf0faf0faf0,0xff0f0f0fff0f0f0f,0x3f3f3f3f3f3f3f3f,0xccccffffccccffff,0xffff00ccffff00cc,0xf0fffff0f0fffff,0xc000c000c000c0],[0xfaaafaaafaaafaaa,0xf8f8f8f8f8f8f8f8,0x55ff55ff55ff55ff,0xcc88cc88cc88cc88,0x1155115511551155,0xf3f33333f3f33333,0x55555500555555,0x33003300330033,0x8800880088008800,0xffff3333ffff3333,0xf8f0f8f0f8f0f8f0,0xff33ff00ff33ff00,0xf555f555f555f555,0xcccccc00cccccc00,0xf0f0c0c0f0f0c0c0,0xccfcccfcccfcccfc],[0xff30ff30ff30ff30,0xf030f030f030f030,0xaaa0aaa0aaa0aaa0,0xf0a0f0a0f0a0f0a,0xf333f333f333f333,0x33ff33ff33ff33ff,0xccc0ccc0ccc0ccc0,0xfa00fa00fa00fa00,0xfcccfcccfcccfccc,0xcf0fcf0fcf0fcf0f,0xf0000000f00000,0xc0c0f0f0c0c0f0f0,0xff0aff0aff0aff0a,0xff55ff55ff55ff55,0xaaffaaffaaffaaff,0xc000c000c000c000],[0xfc00cc00fc00cc,0xf0a0a0a0f0a0a0a0,0xcc000000cc0000,0xf0f0f000f0f0f000,0xfcf8fcf8fcf8fcf8,0x3377337733773377,0x7777777777777777,0xe0a0e0a0e0a0e0a0,0xeaeaeaeaeaeaeaea,0xff00cc00ff00cc,0x33333300333333,0xff300000ff300000,0xffffc0c0ffffc0c0,0xff00cc00ff00cc00,0xf0000000f0000000,0x3300330033003300],[0xeeeeeeeeeeeeeeee,0xaff0aff0aff0aff,0xeaaaeaaaeaaaeaaa,0xaeaeaeaeaeaeaeae,0xff0cff0cff0cff0c,0x808080808080808,0xc8c8c8c8c8c8c8c8,0xc000c000c000c00,0xf3f0f3f0f3f0f3f,0x1050105010501050,0x50505000505050,0xffafafafffafafaf,0xf0b0a0a0f0b0a0a0,0x44555500445555,0xffc00000ffc00000,0xff3fff3fff3fff3f],[0xc0c0ffffc0c0ffff,0xf0c00000f0c00000,0xffeeeeeeffeeeeee,0xf0c0c0c0f0c0c0c0,0xb3b3b3b3b3b3b3b3,0xa000a000a000a00,0xc080c080c080c08,0xff88ff88ff88ff88,0x3f003f003f003f,0xffc0ff00ffc0ff00,0xc0ccccc0c0ccccc,0xf0f3f3f0f0f3f3f,0xfaaaaaaafaaaaaaa,0xf3f7f3f7f3f7f3f7,0xf080f080f080f080,0x50f050f050f050f],[0xfca8fca8fca8fca8,0xfc00fc00fc00fc00,0xfff3fff3fff3fff3,0xa2a2a2a2a2a2a2a2,0xfbfbfbfbfbfbfbfb,0xff08ff08ff08ff08,0xae00ae00ae00ae00,0x8080808080808080,0x88ff88ff88ff88ff,0xa0ffa0ffa0ffa0ff,0xa000a000a000a000,0xf0a0f0a0f0a0f0a0,0xd5d5d5d5d5d5d5d5,0xc0ffc0ffc0ffc0ff,0xdd55dd55dd55dd55,0xc4c4c4c4c4c4c4c4],[0xa0aaa0aaa0aaa0aa,0xc0ccc0ccc0ccc0cc,0xfff0fff0fff0fff,0xfaeafaeafaeafaea,0xefafefafefafefaf,0x3333cccc3333cccc,0xff0fff3fff0fff3f,0xbabaaaaababaaaaa,0xfabaaaaafabaaaaa,0xffcfcfcfffcfcfcf,0xffbaaaaaffbaaaaa,0xffc0c0c0ffc0c0c0,0xffff00c0ffff00c0,0xfcf0cc00fcf0cc00,0x33ffff0033ffff,0xffccffffffccffff],[0xf0c0f000f0c0f000,0x3300ff003300ff,0x3030f0f03030f0f0,0xfc00cc00fc00cc00,0xf00ff000f00ff,0x3030000030300000,0xf0300000f0300000,0xff0fffffff0fffff,0xffbbbbbbffbbbbbb,0xf0f0fff0f0f0fff,0xff330000ff33,0x33f333f333f333f3,0xff33ffffff33ffff,0xf0f03030f0f03030,0xcc000000cc000000,0xfcccccccfccccccc],[0xe0e0e0e0e0e0e0e0,0xecececececececec,0xa8a8a8a8a8a8a8a8,0x70f070f070f070f,0xf700f700f700f700,0x55f055f055f055f0,0x357035703570357,0x307030703070307,0xf3a2f3a2f3a2f3a2,0xaaa2aaa2aaa2aaa2,0xf800f800f800f800,0x707070707070707,0x77ff77ff77ff77ff,0xf888f888f888f888,0x8880888088808880,0xf7f7f7f7f7f7f7f7],[0x7700770077007700,0xeca0eca0eca0eca0,0xc800c800c800c800,0x3737373737373737,0x5ff05ff05ff05ff,0xc8c0c8c0c8c0c8c0,0xeac0eac0eac0eac0,0x44cc44cc44cc44cc,0xf5fff5fff5fff5ff,0xc080c080c080c080,0xa8a0a8a0a8a0a8a0,0x30f030f030f030f,0x22aa22aa22aa22aa,0xf3fff3fff3fff3ff,0x555f555f555f555f,0x333f333f333f333f],[0xcc44cc44cc44cc44,0xf300f300f300f300,0x88cc88cc88cc88cc,0x1515151515151515,0xf0c0f0c0f0c0f0c,0xfeeefeeefeeefeee,0x555055505550555,0xcfcfcfcfcfcfcfcf,0xff0fff0fff0fff0f,0xccffccffccffccff,0xfbbbaaaafbbbaaaa,0xffbb0000ffbb0000,0xeeaeaeaeeeaeaeae,0xcfffff00cfffff,0xbfbfafafbfbfafaf,0x1555155515551555],[0xff00c000ff00c0,0xeeeaeeeaeeeaeeea,0xffeaeaeaffeaeaea,0xff3f0000ff3f0000,0xbfbfaaaabfbfaaaa,0xeeeeeeaaeeeeeeaa,0xfefaeeaafefaeeaa,0xf0c0f0f0f0c0f0f0,0x1155555511555555,0xffeeaaaaffeeaaaa,0xccfc00f0ccfc00f0,0xff33cc00ff33cc00,0xf3330000f3330000,0xf333f000f333f000,0x555555505555555,0x333333303333333],[0xf3333333f3333333,0xfffaaaaafffaaaaa,0xf3f03300f3f03300,0xff0cffccff0cffcc,0xf0fc00ccf0fc00cc,0xf0e0e0e0f0e0e0e0,0x11111100111111,0xcc0c0c0ccc0c0c0c,0xf030f000f030f000,0xcc00ff00cc00ff,0xffc0fff0ffc0fff0,0x3f3f0f0f3f3f0f0f,0x3f3fffff3f3fffff,0xff00c000ff00c000,0xc0c0c000c0c0c000,0x3f3f00003f3f0000],[0xeeaaaaaaeeaaaaaa,0xfcccf000fcccf000,0xfff0ffc0fff0ffc0,0xfccc0000fccc0000,0xccc0cc00ccc0cc00,0x333333ff333333ff,0xffffffff00000000]]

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
def s0_d_2 : List (List Nat) := decSt W_tab 280 [0xd31c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 280 [0x2e01c,0x26905,0x268ea,0x2659e,0x4ca20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,5,1,4,11,8,2,10,12,13,6,7]]
def s1_d_3 : List (List Nat) := decSt W_tab 280 [0x2e030,0x338b1,0x269a3,0x268e1,0x26f76,0x138d8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 6 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 280 [0x2a2b630,0x3251ea1,0x2a2b63d,0x3ae3a6e1,0x2a2b61e,0x2659e,0x2a2b620,0x4ca20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 6) (nx := s1_x_3) (decHints s1_P 10 [0x2518816800]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 8 = s1_d_4.length := by decide +kernel
def s1_d_5 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelNA s1_T 5 s1_d_5 := levelStepA_fast (nl := 8) (nx := s1_x_4) (decHints s1_P 12 [0x88848885b8880]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 6 := lowSearchA s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 1953184666628070171
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,16]
def s2_QM : List Nat := [4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_3 : List (List Nat) := decSt W_tab 280 [0x2e019,0x4ca3d,0x268ea,0x2659e,0x4ca20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 5 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 5) (nx := s2_x_3) (decHints s2_P 5 [0x88880]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,4,1,2]]
def s3_d_2 : List (List Nat) := decSt W_tab 280 [0x1725]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelNA s3_T 2 s3_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := decSt W_tab 280 [0x192171,0x2659e,0x4ca20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 1) (nx := s3_x_2) (decHints s3_P 1 [0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 3 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 5 [0x83201]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 477951803420444322
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (1085102592571150095,5,[3,0,1]) := mkSliceA (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (14757395258967641292,6,[0,2,3]) := mkSliceA (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (12297829382473034410,5,[2,1,3]) := mkSliceA (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SlicePropA s4_R s4_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(1085102592571150095,5,[3,0,1]),(14757395258967641292,6,[0,2,3]),(12297829382473034410,5,[2,1,3]),(18374966859414961920,5,[0,1,2])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,0),(0,2,3)]),(1,[(2,1,0)]),(2,[(1,1,0)]),(1,[(0,0,2),(1,3,1)]),(2,[]),(1,[]),(1,[(2,0,0)]),(0,[]),(1,[(2,2,0)]),(3,[]),(2,[(0,0,2)]),(2,[(2,1,0)]),(3,[(2,2,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(1,[(2,0,0),(2,2,0)]),(0,[(2,2,0)]),(0,[(2,0,0)]),(3,[(1,0,2),(1,1,2)]),(1,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,1,0)]),(0,[(1,1,0)]),(0,[(2,1,0)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,1,0),(2,2,0)]),(0,[(0,2,0)]),(3,[(2,0,0)]),(1,[(0,0,1)]),(1,[(0,1,2)]),(1,[(1,0,1)]),(1,[(0,0,2)]),(3,[(1,0,2)]),(1,[(1,0,2),(0,1,3)]),(1,[(1,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(1,1,2),(0,0,3)])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,5,7,9,10],[0,2,3,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,32,128,512,1024]
def s4_QM : List Nat := [1,4,8,16,64,256,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 37 2047 5 11 2048 17600780175361 36028797018963967 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[7,4,5,9,6,1,8,23,17,12,16,11,27,13,2,14],[3,10,31,21,30,34,22,26,0,20,53,19,29,24,25,38],[41,54,105,113,37,39,42,43,45,15,47,52,64,76,95,103],[111,112,40,51,57,65,74,75,77,79,82,84,85,87,88,93],[96,97,104,123,127,128,44,46,48,49,50,55,59,60,61,63],[66,67,68,69,73,78,90,94,99,101,102,106,107,119,121,122],[58,62,72,80,83,86,91,92,98,100,108,28,109,114,115,116],[117,118,120,32,129,130,135,140,141,142,145,148,153,154,56,70],[71,81,89,110,124,125,131,132,133,134,136,137,139,146,147,149],[150,151,155,158,159,160,161,126,138,143,152,156,157,162,163,165],[178,181,193,199,201,202,205,206,207,208,209,226,232,233,237,239],[241,249,250,253,261,262,264,270,273,274,275,279,293,294,295,296],[300,304,305,313,319,322,323,336,337,144,167,169,173,176,177,179],[180,182,183,185,186,190,192,195,197,198,200,203,204,210,211,212],[214,217,218,220,221,222,224,225,227,230,231,236,238,240,242,243],[245,248,252,255,256,257,258,260,263,269,271,272,276,277,278,281],[286,287,288,290,291,292,297,298,299,301,302,303,306,308,314,315],[316,317,318,320,321,324,325,326,328,329,334,335,338,341,342,343],[344,345,346,351,353,354,355,356,18,164,166,168,170,171,172,174],[175,33,184,187,188,189,191,194,196,213,215,216,219,223,228,229],[234,235,35,244,246,247,251,36,254,259,265,266,267,268,280,282],[283,284,285,289,307,309,310,311,312,327,330,331,332,333,339,340],[347,348,349,350,352,357,358,359,360,361]]
def s4_d_3 : List (List Nat) := decSt W_tab 280 [0xa9f331,0x3eb11,0x3722d9,0x3708a9,0x3722e2,0x371281,0x1454a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 7 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 280 [0x42b5f31,0x43bd7a9,0x4469f2a,0x3f1acdc,0x6226dc1f,0xbb2af870,0x101c5b6e1,0x3efd802,0x40af2c2,0x33d085f,0x20b760bf,0x40632cb,0x40640ba,0x40602e8,0x1bbf919f,0x2a2b6de,0x3ee275e,0x1697581,0x49a5960,0x3ef485f,0x40602ac,0x84d5b8b1,0x465b660,0x3ef4860,0x2b375fe,0x496c3b1,0x3ee83d8,0x3ef481f,0x3ee1d87,0x4576e9f1,0x4dd5871,0x3ee1b24,0x455c977e,0x3ee7031,0x3ee70a7,0x3c350909,0x3c350912,0x1bb137b1,0x1bb137ba,0x1b862d47,0x446bff4,0x42b94cc,0x42b5e1c,0x42b1829,0x64c266ed,0x550ee117,0x64f707b4,0x4490176,0x64c266e7,0x452937a,0x40addfa,0x6f3a139f,0xc0753df1,0x20cb8f9f,0x3c32999e,0x3c34fe20,0x2a2b68a,0x41ba519,0x41b8ae9,0x79b431f8,0x3f8eb3e,0x3c32a376,0x3c3507f8,0x2a2c062,0x41ba522,0x41b94c1,0x40ad538,0x20b87577,0xd1cd247,0x2a9f51f,0x3f90681,0xd1f409f,0x49f2404,0x40acd3a,0x40acb7e,0x40acb82,0x20b74107,0x40af601,0x20e5e11f,0x79b096d8,0xc44689a9,0x35290e9,0x41cbd29,0x3457b4df,0x79b0a2fe,0x477b9be,0x16375d7,0x53d1372,0xc4455f11,0xc5945511,0x9917ce41,0x181471f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 7) (nx := s4_x_3) (decHints s4_P 16 [0xfa888a888da887a7a80acaca]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 92 = s4_d_4.length := by decide +kernel
def s4_d_5_0 : List (List Nat) := decSt W_tab 280 [0x4a17766b0,0x4a177663d,0x4a1750eb9,0x2984c6aae1,0x554b6aae1,0x4a17504ea,0x4a1776620,0x44db9e6e4,0x5e76a0d61f,0x4ad3e0c30,0xc2a4133661,0x4ad3e0c61,0x4ad3baae1,0x4469f21,0x44db9e6e5,0x44dba34e2,0x450548a20,0x2e1f77a1f,0xc2a41dfa70,0x506376430,0x2edbde868,0x44dddd6d0,0x48f238db0,0x2f456fa70,0x44dc4aabf,0x44dc4c38a,0x44db668d6,0x45c1afa88,0x2edbdea87,0x558a38ce1,0x44db9e6e7,0x44e1d30f0,0x55b4178e1,0x44db9e6e9,0x45054aaf0,0x2e1f79aef,0x4506fc8f8,0x2e212b8f7,0x44db9e68e,0x44db66891,0x450544376,0x44c82e4d1,0x5badff4c7,0x44db9e6b1,0x2e1f7d19f,0x496ffb63d,0x44eb058e1,0x44de16a36,0x2e2224637,0x3efd7f9,0x40acb7d,0x2de355fd7,0x44db9e6b2,0x47f726a3d,0x2e1f7d2b7,0x3943c7b2bf,0x2984910279,0x466faa631,0x1e4885f39f,0x44dbacbc9,0x44dc52b69,0x44db9e6ec,0x450e164e0,0x2e28454df,0x48f5701a1,0x7df2a04339,0x485fad733,0x29f3b1c8e1,0x496fd54e1,0x4be3e259e,0x4be408a20,0x44db9e6ed,0x7df2a0361f,0x486165871,0x485f9a6d8,0x4068faf4d7,0x406b98e307,0x4ad3e0c2e,0x496ffb6b3,0x466d6c1ae,0x466d6c2b1,0x40640b1,0x44dbacf11,0x4971078e1,0x496fd54ea,0x496fd519e,0x496ffb620,0x44db9e6a8,0x5303b8561f,0x44eb65421,0x299c0763ae,0x46693c3db,0x46693da9a,0x46692a858,0x1e10418657,0x3093ba34e,0x4a6d89f62e,0x2e205869b,0x2e2059d5a,0x2e1f742a6,0x5ca780858,0x2e25e0cee,0x29832d865b,0x29832d9d1a,0x29832a0656,0x2985c7f258,0x44db9e6f0,0x567081ee1,0x44dba2e52,0x44db6978e,0x450548390,0x2e1f7738f,0x44dcf7876,0x4506d6478,0x2e2105477,0x46bcf9bae,0x44c807e18,0x2de236e17,0x44db9e69e,0x44db66661,0x2e1f7427a,0x450544386,0x44c808051,0x5badd906a,0x5badd9047,0x39412d362e,0x44e068109,0x49a5a71,0x4bdd4a5260,0x4cf40a6e1,0x2f44c7f61,0x44db9e67e,0x450a46220,0x44e076371,0x4cf40ece1,0x465b771,0x2b3bee1,0x44e06767e,0x3ef47fe,0x44e067620,0x43e3c20,0x4bdbf7c59e,0x4a7821e,0x4bdd4f1c71,0x4bdd326ad8,0x4bdd339b06,0x4bdd3397a9,0x44db9e66c,0x4bdd3603e6,0x4bdd326d11,0x450544354,0x3f1ac6c,0x44e70f1a1,0x47e237f09,0x44e70f1aa,0x47e237f12,0x2e2032bb7,0x44dba91d1,0x47f727509,0x2e2b2fc9f,0x3943d381df,0x46693c3eb,0x298490d37a,0x466c007f1,0x466929b38,0x1e10417937,0x466c007fa,0x868a31e37a,0x4060c38,0x46693cd77,0x1b7c9d77,0x466929907,0x1b7b6907,0x466c13a31,0x1e10b1e2df,0x1e41fb259f,0x4ad3e1939,0x44dddcd29,0x4d32ff739,0x44e3eb32d,0x48f265a01,0x4a82796339,0x44db9e6f3,0x48f36b4e1,0x48f2390ea,0x48f25f220,0x44db9e6f4,0x4a6d89f61f,0x4a0260eed,0x2f44c4342,0x2f44c366e,0x44e735621,0x44e73562a,0x8688cea342,0x44db9f046,0x45062a038,0x2e2059037,0x44db9e6f5,0x56d92ece1,0x450549858,0x44db9e690,0x44dc4aa69,0x450544378,0x45c1ae911,0x5ca77f907,0x43aa676,0x550edee7,0x4afd996e1,0x47e3436e1,0x4afd996ea,0x4490174,0x47e3436ea,0x44dcaaf76,0x2f44c3ff7,0x4529371,0x40addf1,0x2f448a4d7,0x44db9e6f7,0x44dba3fd2,0x44db6a90e,0x450549510,0x44dba4432,0x44db9e6f8,0x450bb1ce0,0x29847a2176,0x29847c85f8,0x2984959c71,0x298478ead8,0x44dba9401,0x380c600ce1,0x48749cce1,0x3c329ce1,0x47e210f9e,0x47e237420,0x37d2d0261f,0x46bcf9ba2,0x44c722318,0x2de151317,0x44db9f016,0x44db65941]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_0 : LevelNA s4_T 5 s4_d_5_0 := levelStepA_fast (nl := 92) (nx := s4_x_4) (decHints s4_P 316 [0xda08a0d89da89289807a48988869ca69,0xa8890813b386b14b283269ca81ea88a0,0xf1d7b0e1d9b210d8e1d812890197a13f,0xd28918891cb8908988f1d20d000d2929,0x8989b0d89812d8989db89898b06b8902,0xa082a2a104b9930d51b0d012d028812d,0x10a28132dc0d1a832d693a0a1e0b0a19,0x62d8b0e0a0e991a842d6983d0a693a0a,0xd0d0a42d340db972d5b162d3993d0a0a,0x2d2982d3b3b5b1392982d1972d7b1819,0x9d0d82bd0db2de9c0d340d0e940d0589,0xe0d02d898a3d19a2d7b181985d1975d1,0xd806b098b10d50d6410d50dfb845a878,0x1d650b3d4411d892d2d801d01d096a50,0x921d1090921d39ab1397b0f9b3d840b1,0x31d8841d078c3d795d77994b19999790,0xd02951da5d82d292961d029d3d2810d8,0xe3d888e3d990ba3d99992921d0b61de2,0x760d4900df2d3f3d2b]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5_1 : List (List Nat) := decSt W_tab 280 [0x4505f0766,0x44c722551,0x5bacf3547,0x44db9e65b,0x868a476bf4,0x44dba940a,0x380c600cea,0x48749ccea,0x3c329cea,0x47e211976,0x47e237df8,0x37d2d02ff7,0x44dbadb22,0x868a1b3176,0x868a1d95f8,0x40acc7a,0x44dc11918,0x3f8df18,0x44dc11917,0x2a9e917,0x44db9f001,0x3ef5181,0x44db9f01a,0x2e201f747,0x4505f0751,0x3f8e151,0x4505f076a,0x4505f0747,0x547d747,0x47f7008ea,0x2e24629b7,0x39412d3ff7,0x46bcf9c2c,0x50e2a4871,0x46cdb94b1,0xd2637afc71,0x40acb60,0x46bcf9ba9,0x46bcf9b9f,0x20b86b9f,0x44db654f6,0x44db654fa,0x2de104c47,0x44c6d5c66,0x44c6d5c6a,0x44c6d5c47,0x1562c47,0x47f70059e,0x35908a2d7,0x394129a4d7,0x851a71863e,0x2e1f753d7,0x2e1f73cdf,0x44db6614e,0x44e3fe229,0x44db66150,0xa7747797a9,0x44db660df,0x29f30df,0x2e1f75837,0x47f726a20,0x3943c79307,0x851d0be326,0x79b42820,0x450544cfe,0x3ee26fe,0x450546856,0x5baccf197,0x450546841,0x5baccda9f,0x44c6fcb0e,0x4e2dfe311,0x44c6fcb10,0xa774766d11,0x3ee4241,0x46bce7111,0x44c6fca9f,0x1589a9f,0x5baccf5f7,0x635c2c507,0x44db9e6b9,0x44dba9631,0x2e1f8228f,0x2e1f7da5f,0x2e2b7c59f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5_1 : LevelNA s4_T 5 s4_d_5_1 := levelStepA_fast (nl := 92) (nx := s4_x_4) (decHints s4_P 163 [0xd2b04d88804d990bc2dc3d7791d0881d,0xa1daa5745a70d4a1d770d251d13d4903,0xd43d750d33d33d784723d45a5aaa6494,0xb5d4a44d44d34daa192b7843d24d0770,0x220d64de2d54d2ba070d290d2580da5d,0x71d87baa2b656a1bba6880d2b097ba1d,0x807b66aa4d0953d0f9b3d94d084dbb6a,0x63d2a551974d81d31919e98853d0933d,0x73dd5d9b5b1dc5d19b1d91deb60db2d8,0xd09d1d05d1d43d5b90d82ac1d558f6d5,0xd1d24d09ba0b1]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_d_5 : List (List Nat) := (s4_d_5_0 ++ s4_d_5_1)
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := (LevelNA_append s4_l_5_0 s4_l_5_1)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 325 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 280 [0x4b50353c518,0x51097fd5630,0x4a17504e1,0x4b50353c4c9,0x44db9e661,0xd4e4e0c5e630,0x4b50353d2d0,0x4b50353c268,0x44dc4aa70,0x4b515a8b630,0x2d68e58d6630,0x4b50353c4e7,0x44db9e67f,0x44db9ff4a,0x4b50353c488,0x450545488,0x4b50353c487,0x2e1f74487,0x4b50353c275,0x4b50362067d,0x44dba0d82,0x44db676be,0x4b50353d2bf,0x2e1f752bf,0x466c73571,0x44dba6729,0x4f28a5b1339,0x2d691dce56e1,0x4be3e28e1,0x485fad39e,0x485fd3820,0x4f28a5b061f,0x4068fe861f,0x4b50353c299,0x4b50353c2eb,0x5052514d62e,0x496fd54e1,0x4b5035fa1ee,0x46693c3ae,0x4b50362066e,0x2e205866e,0x4b515a8b62e,0x29832d862e,0x4b50353c293,0x44db9e65b,0x44db9fd1a,0x44db66656,0x4b50353c258,0x450545258,0x2e1f74257,0x52f9f0717109,0x4bdd4a5371,0x44dba2f61,0x3ef90e1,0x4bdbf7c8e1,0x4a78561,0x4bdd33979e,0x52f9f0716620,0x4bdd35fc20,0x4b5035fa1e2,0x44db9f112,0x4b5035fa1df,0x2e20321df,0x298490d371,0x46693c3a2,0x406037a,0x4060260,0x46693c39f,0x1b7c939f,0x4b5036206a1,0x4b52a982339,0x4b503626e41,0x4fc8ee68339,0x48f2390e1,0x4b515a8c339,0x2f44c4339,0x4b503620662,0x44db9f342,0x4b5036206ae,0x44db9e66e,0x4b503620660,0x450629660,0x2e205865f,0x43aa674,0x4b515a8b622,0x44dcaa8ea,0x44dcaa59e,0x2f44c361f,0x44db9e66b,0x44dba4429,0x2d68e58d6622,0x29847a1aea,0x29847a179e,0x29847c7c20,0x47e2112e1,0x44db65936,0x4b50353b538,0x450544538,0x4b50353b537,0x2e1f73537,0x47e2112ea,0x868a1b2aea,0x3ef5176,0x44db9eff8,0x3f1b5f8,0x44db9eff7,0x2a2bff7,0x40acc71,0x44db654d8,0x3ee1ad8,0x44db654d7,0x29f24d7,0x44db9e63e,0x44db9e629,0x3ef47a9,0x44db9e642,0x4b50353b307,0x2e1f73307,0x450544326,0x450544311,0x3ee1d11,0x45054432a,0x450544307,0x53d1307,0x47f7008e1,0x2e2679edf,0x39412d361f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 325) (nx := s4_x_5) (decHints s4_P 1641 [0x8bbc9ea388da2c981c9c9126bc92caca,0xa2065d16b20d82aa98b0da98802d0888,0x88880bc0d183d13ebda131c0d232a927,0xd014b2412a2d392da0d52d813082d088,0x93d4498bea78181885d48262d44438b2,0x40d55192ad2d001d5fa050d088c2d482,0x600d7b695d3d0d39a2b3d311d50b85d2,0x71f90f92c3d021d3a93011d60ba3d266,0x4dd3d2934d241d731d717772b7447771,0x8a5d061d2931dab1293b393b2951d293,0x91b41dbb10e1b4b6609098e3d36b37b6,0x260dc969069c969f2d2c971d69c90000,0x81d13d1803dc904d191dc9381dc98111,0x1a1daa023d20bf2d5e189b71d83b91d1,0x90d3980d5b13933d393b39c92888833d,0x3b4dba5980d7b11943d503d594b00059,0x79890d8b163b60d1b793b3b4d344d8b1,0xd28884d89b4d1321d3864d64da9a954d,0x1d1a692a98874d030f6d0888863d01a4,0xdf5d1f92a92813122a9e5da988d1da9c,0x9bc1d10a91a4d1036da98816da906dc0,0x3b4bd1dbb8b1791ad0217d3491338888,0x82b25d13b4b6b63d7430d313188825d1,0x882b1b56d105d8b3973d29a927da928,0x6d136d19ab52a8c6d0ebab5bb1d0837d,0xb1b35d14bd5d7b69a57d313136b1b1b6,0x693afb6906900b1a69690e967d1015b1,0xd333a67d3220f01e126983a77d69210f,0x70f1134ad3338840f4e133ad3a30f12a,0x4e13e9e987d8334ad32ad4ebb33888,0x8b3939cb2cb28ad33007ad90f1100330,0xb1a0f389ad39b997d5b1397ad392987d,0xad194b0c0f19b0f198bad3b0e99b77d7,0xb78e0f17178d0f1191997d7b156ad193,0x1b7909801f36b3098f0f0a7d74727442,0xb7d2d9d900691bdc1d71d7b609a7d266,0x4c7d469c4d446971a69242bd01a1ad90,0x8f7d44e7d721e4b7d74bd69443bd7d7d,0x1a818d552bc7d2055577dd4d550051e0,0x96bdab60bf7d661b091ae5d265bd069,0xd811f6628d093bd7d266660d7b6667bd,0xf13d42d2abd29bd831f221f3f5d83d8b,0xd9cbd022d9bbdf9d92d923d9d906d141,0xa2f9abd24a20ef952d832bbd20888dbd,0x1f1e4d93d130d3261f1f9f94a838d0e4,0xfb181f23848d42cd238d444cbd71cd47,0x68d63cd62cd20cd66626d72d2691f03,0x5536d40d592af95cd078df95dbd034cd,0x8d26ebd09d0d799a32323388d52b48d2,0x6cda1f1100111b4dfbd1100088d665,0x998d1f7c1f1499717998b1f17cdb4d11,0x94ae1f294a2a8d7798d02b738d774747,0x292998d03b2987d296cd3b39294aacd2,0x97b67b609097cd1b79096b36b3399b8d,0xf31bd370df1f01aa1292d09091ba8d00,0x98ecd3fb3d902d9207da2d192d388802,0xd02b74ecdb7d491491bcdf4d3133fcdd,0x91bc8d03b3b39ccd05dd920dd49498c8,0x19190bd8d05fcd19dcd15d3b003b0b9b,0x2dd081dd138832f8cd222f8bdad17117,0x1809d13976d3931d8b391dd393dd4482,0xb5596dd75dd059c7d597f8d04dd129d0,0x96d38b14962f14b09d15986d59c2d19a,0x1d7d7941d79e0d2dd7b679794935d349,0xdd1498882f9cd472f9bead7dd113b19d,0x8bdd12b7494b2f1cd4bd117ddbb29d88,0xd2414ab98dbdd398dd3b44ddd1e44949,0xd8d7e7d7879dd770ed48edd77188849,0x75a48dcdd599b5973ed781ed7595b49d,0x8df7dbb794ed744925d188b59dfb07b1,0x8795edab10d49c2f497b69d349a8d495,0xd293b2b79d4b38b14908d10da7dadd79,0xddd3dd8f2f9bacd298ad27d8d2fb5d51,0xb9ddb5529aed399ed522587ed08b9d29,0xe529ced29bed555c9d49d0e8d2980d29,0xded3b39bb628d9d59d09d052597d45d1,0xdb9eedbb66d9d69d3b9b8db955d667ed,0xf0d2bc9d79d19d862690d61d8ed1e6fe,0xfd09ed29d10009ad4b03313fa6d16b2,0xfd05edd2054cd50500550d368d251f0d,0xfdd4dd26ed000aad37d000843f250881,0xed0ed33b00047d005b268d1a6d82fd00,0x4fd196b3190918d30b2fd0ad003f9d0a,0x9d89d028d096b09ba7b64b1fd09090fd,0xd0f8dbad885fd00073f1963fb6d501dc,0xcd5d2d9fd005fd1978d5901d8fdbed5d,0xfcadc6d0bfd006fd08888afd51ed0555,0xfd07fd578d59b6d8cfd2ed6dd00b9dc3,0xfd51983b019efdced3ed00add6d004b9,0x9ffd193b19d9d99d31988d19e6d190bc,0xa9d39d38b0196a11d096bafd098fdbb1,0xed06b3ab2e3fdbfad57d1d3fe2de9d6a,0xffdeed798b16bd797b6f3f1e30bbded4,0xf9dabfed5ed8614fdb0bd7904ff3d333]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 127 = s4_d_6.length := by decide +kernel
def s4_d_7 : List (List Nat) := decSt W_tab 280 [0x44db9e630,0x44db9e63d,0x485fad6e1,0x44db9e62e,0x4bdd339ae1,0x44db9f109,0x4060371,0x44db9f339,0x44dcaa8e1,0x29847a1ae1,0x44db9e622,0x3ef4aea,0x3ef479e,0x44db9e620,0x3f1ac20,0x44db9e61f,0x2a2b61f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelNA s4_T 7 s4_d_7 := levelStepA_fast (nl := 127) (nx := s4_x_6) (decHints s4_P 497 [0x88f1d200d1e81e1d1fa222388887a0ca,0x132d0111fa3000221e0888b0d2222d18,0x1e1842d0083d34dc0d12e034d65d1e0,0x91e1d0d140d0c972d8193d162dc90111,0x1e1d8a3d085d2a98a88a2d1192d082dc,0x921d18811d3d2d388f0da9e0d311132d,0xe2d1a5d13361d3a51d34e1d3d388c3da,0x8100011338871ddb1e1f3d1013e3d381,0x4d002200881d0002e23000bbe0d0002,0xa1d2270d0813d22214d0bbf0d2262d08,0xe2844d024d38bb5b65d200d8143d8a88,0xd010004af1d53d3884d22888ba3880d3,0x63d3003880d1e0202000e3d3d2d000a4,0x3d5d3311d340d0d920dc5d31e0b1d4a8,0x3d4d0c4dd98c1d30023f6d33314dd901,0x21d111c0d11122d13111e5d11181111e,0x136d1418888f5d44b63d4ab13d481d11,0xd1e2888846d8814b73d4ab23d491d07d,0xd08884b5bf5d224bb1d8bfb6b83d221a,0x8bfb92d0005b0d0027d020886d001076,0x7d0886b25d55b1bd4d0005cb70d05000,0xb56d55b16d20594d8b41d530d0b6d083,0x4d33d3d37b42d62ae6d303233313338b,0xd34b4b66d65be4d33c5d33353d3a1d60,0x5d65b26d23aa603d7b52d69a67d86357,0x4b4b3]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
def s4_x_7 := toC16 s4_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_7 : 17 = s4_d_7.length := by decide +kernel
def s4_d_8 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_8 : LevelNA s4_T 8 s4_d_8 := levelStepA_fast (nl := 17) (nx := s4_x_7) (decHints s4_P 21 [0x888812d288800d28fa288887a2ca]) s4_cfg s4_l_7 s4_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 9 := lowSearchA s4_B s4_l_8 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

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
def s6_d_3 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,5,2]]
def s7_d_3 : List (List Nat) := decSt W_tab 280 [0x268f8,0x268ea,0x4ca20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 5 [0x43210]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 12605767705760411376
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(3689348814741910323,4,[0,2,3]),(14757395258967641292,5,[0,2,3])]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[]),(2,[(2,1,0)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(2,[(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,64,128,512,1024,2048,8192,32768]
def s8_QM : List Nat := [1,2,4,8,256,4096,16384]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 8 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,2,8,0,1,9,10,4,13,6,7,11,12,5,14,15]]
def s8_d_3 : List (List Nat) := decSt W_tab 280 [0x415a8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 280 [0x42b1931,0x3fc7060,0x2ad7a5f,0x44db9e6bb,0x3ee1d11,0x53d1307,0x3ef4b3f,0x2a31cef]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 1 [2]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 8 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 280 [0x3ef54b9,0x44dcaa8e1,0x29847a1ae1,0x44db9e620,0x3f1ac20,0x44db9e61f,0x2a2b61f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 8) (nx := s8_x_4) (decHints s8_P 33 [0x3b62b187b70b05876b74407b18583233,0x4b81b081929]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 7 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 7) (nx := s8_x_5) (decHints s8_P 16 [0x8887b110085121e15e0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 795741901218843403
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,2,8]
def s9_QM : List Nat := [4,16,32,64,128]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := decSt W_tab 280 [0x268e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 4 := lowSearchA s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 52918103087775932
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(14757395258967641292,4,[0,2,3]),(17361641481138401520,4,[0,1,3]),(71777214294589695,5,[0,1,2])]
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
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,2,0)]),(0,[(2,1,0)]),(3,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[1]],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,128]
def s10_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 6 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,5,3,1,2,4,6,9,7]]
def s10_d_4 : List (List Nat) := decSt W_tab 280 [0x3ee1ad8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 1 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 280 [0x44db9f109,0x3f1ac20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 1) (nx := s10_x_4) (decHints s10_P 11 [0x26502288880]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 2 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 2) (nx := s10_x_5) (decHints s10_P 15 [0x113b478003e13815e0]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 16918593107414149834
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_4 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 623758066183571624
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,32,128,2048]
def s12_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 858511778817641450
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,6,[1,2,3]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s13_B s9_B s9_L (by decide +kernel)
def s13_Z : List SliceDA := [(6148914691236517205,6,[1,2,3]),(3689348814741910323,4,[0,3,2]),(14757395258967641292,4,[0,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2),(0,1,3)]),(0,[(0,1,2),(1,0,3)]),(0,[]),(0,[(1,1,2),(0,0,3)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,1,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,2,0)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,0,0)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s13_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 19 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,1,3,6,9,12,18,20,22,23,28,30,16,0,19,21],[25,26,29,33,37,24,27,31,34,35,36,38,14,32,7,8],[10,11,39,41,42,17,44,45,46,47,48,49,50,51,53,58],[59,4,5,13,15,40,43,52,54,55,56,57,60,61,62]]
def s13_d_4 : List (List Nat) := decSt W_tab 280 [0x40603d9,0x402dd5c,0x3ef4bc4,0x46a82a8,0x31b8ca7,0x4b11534,0x4b1420c,0x3f1ac91,0x3f1acfd,0x457a15a,0x5004e9a,0x43aa676,0x43aa8a8,0x3ef4bc7,0x550edee7,0x4575b60,0x7475eb9f,0x454f6e0,0x1562c47,0x991b3820]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 20 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := decSt W_tab 280 [0x3efb95c,0x46693ce89,0x462a95109,0x4506031e0,0x2e20321df,0x50a21e4e1,0x466962820,0x1e1045061f,0x48f2390e1,0x450629660,0x2e205865f,0x1b339ba8e1,0x44de89121,0x4205721,0x1b34d9dc20,0x4a0261e34,0x43aa674,0x4bf8d2e31,0x4575c71,0x29833e48e1,0x44dcaa59e,0x44db9e6bb,0x462a94620,0x2f44c361f,0x3efa5a9,0x29847a179e,0x29847c7c20,0x4505440d8,0x2e1f730d7,0x44db654d8,0x3ee1ad8,0x44db654d7,0x29f24d7,0x44db9e642,0x2e1f73307,0x450544311,0x57aaaea20,0x45054432a,0x14d76a53c20,0x450544307,0x53d1307,0x47f7008e1,0x40eebc61f,0x39412d361f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 20) (nx := s13_x_4) (decHints s13_P 73 [0x9088089000d910809086988791716959,0xb91bf9133911a00a1b0029888888e929,0xa8c95b218ac97a417a2a022a12b26a0b,0x5c96b249]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 44 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := decSt W_tab 280 [0x44db9f109,0x46693c6e1,0x44db9f339,0x1b34d77ae1,0x44dcaa8e1,0x29847a1ae1,0x44db9e61e,0x3ef479e,0x44db9e620,0x3f1ac20,0x44db9e61f,0x2a2b61f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := levelStepA_fast (nl := 44) (nx := s13_x_5) (decHints s13_P 194 [0xb0d90710308091859791712859698593,0x9210030829119b211e914a6b39908909,0x7982a81494980a8b3cb02b90bb05a083,0x228eacb23a0e0d2123da888aabb26b7b,0x13baa1e61810610800d6818181181813,0x20d42beb1bbb4442f0d814388820d663,0x15387b1b00d44343b292e488801d443b,0xe561d251d2526b40d52ca2a925541d88,0x4b0b2b10d55321b9b2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 12 = s13_d_6.length := by decide +kernel
def s13_d_7 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := levelStepA_fast (nl := 12) (nx := s13_x_6) (decHints s13_P 16 [0x88888893388888bb4e3]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 8 := lowSearchA s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 863296926437280763
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceDA := [(6148914691236517205,5,[2,1,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,3,4,5,6,7,8,9,11],[2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,8,16,32,64,128,256,512,2048]
def s14_QM : List Nat := [4,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 280 [0x3ef4ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x6e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 53177519112514732
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (6148914691236517205,9,[1,2,3,4]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (71777214294589695,7,[0,4,1,2]) := mkSliceA (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (281470681808895,5,[1,0,2,3]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (3689348814741910323,5,[2,0,4,3]) := mkSliceA (w := 0) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (1095216660735,4,[0,1,2]) := mkSliceA (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (4919131752989213764,5,[3,2,4]) := mkSliceA (w := 2) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (23925738098196565,5,[4,1,2]) := mkSliceA (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (17361376567555522560,4,[0,1,3]) := mkSliceA (w := 20) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (14757170082422194176,4,[0,2,3]) := mkSliceA (w := 18) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (5787213827046133840,6,[1,3,4]) := mkSliceA (w := 4) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceDA := [(6148914691236517205,9,[1,2,3,4]),(3472328296227680304,4,[0,4,3]),(71777214294589695,7,[0,4,1,2]),(71776119077928960,5,[0,1,2]),(18446462603027742720,7,[0,1,2,3]),(281470681808895,5,[1,0,2,3]),(3689348814741910323,5,[2,0,4,3]),(1095216660735,4,[0,1,2]),(4919131752989213764,5,[3,2,4]),(13889313184910721216,4,[0,3,4]),(23925738098196565,5,[4,1,2]),(17361641481138401520,8,[0,1,3,4]),(14757395258967641292,6,[0,2,3,4]),(6148820867675914240,5,[1,2,3]),(17361376567555522560,4,[0,1,3]),(14757170082422194176,4,[0,2,3]),(5787213827046133840,6,[1,3,4])]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3),(0,1,4),(0,2,3),(2,5,0),(1,7,2)]),(0,[(2,0,0),(1,4,2),(0,5,3),(2,2,0),(0,7,1)]),(0,[(2,2,0),(0,4,0),(0,4,1),(2,3,0),(1,7,5)]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,2,3),(2,4,0)]),(5,[]),(0,[(0,0,1),(2,4,0),(1,5,2),(0,6,3)]),(6,[]),(7,[]),(8,[]),(0,[(0,0,1),(2,3,0),(1,5,4)]),(9,[]),(3,[(2,1,0)]),(0,[(2,0,0),(2,3,0)]),(10,[(2,1,0)]),(10,[]),(3,[(0,0,2)]),(10,[(2,0,0)]),(11,[(0,1,2),(1,0,4),(2,3,0)]),(2,[(0,3,1),(1,0,4)]),(2,[(0,3,1),(2,2,0)]),(2,[(0,3,1),(2,0,0)]),(2,[(2,2,0),(2,3,0)]),(11,[(0,1,2),(1,0,4),(2,5,0)]),(10,[(2,2,0)]),(3,[(2,0,0)]),(3,[(2,2,0)]),(12,[]),(0,[(0,0,2),(2,0,0),(2,1,0),(1,6,4)]),(2,[(2,3,0),(1,0,4)]),(0,[(0,0,2),(2,1,0),(1,5,4),(2,3,0)]),(2,[(2,3,0)]),(0,[(2,1,0),(2,3,0)]),(13,[]),(0,[(0,0,3),(1,0,3),(0,1,5),(2,2,0)]),(0,[(0,0,3),(1,0,3),(2,4,0),(0,6,5)]),(12,[(2,2,0)]),(11,[(2,2,0)]),(0,[(0,0,3),(2,2,0),(0,5,4),(0,5,1)]),(0,[(1,0,3),(0,1,4),(0,2,3),(2,0,0)]),(0,[(1,0,3),(0,1,4),(0,2,3),(2,5,0)]),(0,[(1,0,3),(0,1,4),(2,0,0),(2,2,0)]),(0,[(1,0,3),(0,1,4),(2,5,0),(1,6,2)]),(0,[(1,0,3),(0,1,4),(2,5,0),(2,2,0)]),(0,[(1,0,3),(0,2,3),(2,0,0),(1,6,5)]),(0,[(1,0,3),(0,2,4),(2,0,0),(2,1,0)]),(4,[(2,1,0),(2,2,0)]),(2,[(2,2,0),(0,4,1)]),(0,[(1,0,3),(2,0,0),(1,5,2),(0,6,3)]),(0,[(1,0,3),(2,0,0),(2,2,0),(0,6,4)]),(11,[(1,1,3),(2,2,0),(0,5,4)]),(0,[(1,0,3),(2,1,0),(2,2,0),(0,6,4)]),(0,[(0,1,2),(2,0,0),(1,5,2),(0,6,3)]),(2,[(2,2,0),(0,4,1),(1,5,0)]),(2,[(0,3,1),(1,2,4)]),(0,[(0,1,3),(1,0,4),(2,2,0),(0,6,5)]),(11,[(2,1,0),(2,2,0)]),(12,[(0,2,3)]),(0,[(0,1,3),(0,2,3),(2,0,0),(1,6,5)]),(2,[(2,2,0)]),(0,[(0,2,3),(2,0,0),(1,5,2)]),(11,[(0,2,3),(1,0,4),(2,1,0)]),(11,[(0,2,3),(1,0,4),(2,3,0)]),(0,[(2,0,0),(1,4,2),(0,5,3)]),(11,[(0,2,3),(1,0,4),(2,5,0)]),(11,[(0,2,3),(1,0,4)]),(14,[]),(0,[(0,2,3),(1,0,4),(2,1,0),(2,5,0)]),(11,[(0,2,3),(1,1,4),(2,3,0)]),(0,[(0,2,3),(1,0,4),(2,1,0),(2,3,0)]),(15,[]),(0,[(0,2,3),(1,0,4),(2,5,0),(2,3,0)]),(8,[(0,0,2)]),(0,[(0,2,3),(2,3,0),(1,5,0)]),(0,[(0,2,3),(2,0,0),(1,5,4),(0,6,3)]),(0,[(0,2,3),(2,0,0),(1,5,4),(2,1,0)]),(0,[(0,2,3),(2,0,0),(1,5,4),(2,3,0)]),(11,[(0,2,3)]),(0,[(0,2,3),(2,0,0),(2,1,0),(1,6,4)]),(0,[(0,2,3),(2,1,0),(1,5,4),(2,3,0)]),(0,[(2,0,0),(1,4,2),(0,5,3),(2,1,0)]),(0,[(2,0,0),(1,4,2),(0,5,3),(2,2,0)]),(0,[(2,0,0),(1,4,2),(0,5,3),(2,6,0)]),(0,[(2,0,0),(1,4,2),(2,2,0),(0,6,1)]),(0,[(2,1,0),(2,3,0),(1,5,0)]),(8,[(2,0,0)]),(0,[(2,2,0),(2,3,0),(1,5,0)]),(8,[(2,2,0)]),(0,[(2,0,0),(2,1,0),(2,3,0)]),(0,[(2,0,0),(2,2,0),(0,5,0),(1,6,3)]),(0,[(2,0,0),(2,2,0),(0,5,0),(0,5,1)]),(0,[(2,0,0),(2,2,0),(2,3,0)]),(8,[(2,1,0)]),(0,[(2,0,0),(2,3,0),(1,5,0)]),(11,[(2,1,0),(2,2,0),(2,3,0)]),(11,[(2,1,0),(2,3,0)]),(0,[(2,0,0),(2,1,0),(2,2,0),(2,3,0)]),(0,[(2,0,0),(2,2,0),(0,5,1),(2,3,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,0,0),(2,2,0),(0,5,1),(0,5,3)]),(11,[(2,2,0),(0,4,1),(1,5,3)]),(0,[(2,1,0),(2,2,0),(0,5,0),(1,6,3)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,1,0),(2,2,0),(2,3,0)]),(0,[(2,2,0),(0,4,0),(1,5,3),(0,4,1)]),(0,[(2,2,0),(0,4,0),(0,4,1),(1,6,0)]),(11,[(2,2,0),(2,3,0)]),(0,[(2,2,0),(0,4,0),(0,4,1),(2,3,0)]),(0,[(2,2,0),(0,4,0),(2,3,0),(1,6,5)]),(0,[(2,2,0),(2,3,0)]),(0,[(0,0,1),(0,4,2)]),(2,[(0,2,3)]),(0,[(0,0,1),(0,4,2),(1,4,2)]),(11,[]),(0,[(0,0,1),(1,4,2),(0,0,2)]),(11,[(1,1,2),(0,4,3)]),(0,[]),(0,[(0,0,1),(1,4,2),(0,5,3)]),(0,[(0,0,1),(1,4,2),(2,0,0)]),(11,[(1,1,2),(2,2,0)]),(0,[(0,0,1),(1,4,2),(2,2,0)]),(0,[(0,0,1),(1,4,2),(2,5,0)]),(11,[(1,1,2),(2,3,0)]),(0,[(0,0,1),(1,4,2),(2,3,0)]),(11,[(2,3,0)]),(0,[(0,0,1),(0,4,3),(1,4,3)]),(11,[(0,1,3),(1,4,2)]),(0,[(0,0,1),(0,4,3),(1,5,2)]),(0,[(0,0,1),(0,4,3),(2,5,0)]),(0,[(0,0,1),(0,4,3),(2,0,0)]),(0,[(0,0,1),(0,4,3),(2,2,0)]),(11,[(0,1,3),(2,2,0)]),(0,[(0,0,1),(0,4,3),(2,3,0)]),(11,[(0,1,3),(2,3,0)]),(0,[(0,0,1),(1,4,3),(0,2,5)]),(4,[(0,1,2)]),(11,[(1,1,3),(0,2,3)]),(0,[(0,0,1),(0,2,3),(1,4,5)]),(4,[(2,1,0)]),(0,[(0,0,1),(1,2,3),(0,4,5)]),(0,[(0,0,1),(2,4,0),(0,5,1)]),(0,[(0,0,1),(2,4,0),(1,5,2)]),(0,[(0,0,1),(2,4,0),(0,5,3)]),(0,[(0,0,1),(2,4,0),(2,2,0)]),(0,[(0,0,1),(2,4,0),(2,3,0)]),(0,[(0,0,1),(2,0,0),(2,2,0)]),(0,[(0,0,1),(2,0,0),(2,3,0)]),(0,[(0,0,1),(2,2,0),(0,5,4)]),(11,[(2,2,0),(0,4,1)]),(0,[(0,0,1),(2,2,0),(2,3,0)]),(0,[(0,0,1),(2,3,0)]),(11,[(2,3,0),(1,4,1)]),(11,[(0,1,2),(1,0,4)]),(2,[(0,3,1)]),(0,[(0,0,2),(2,1,0)]),(0,[(0,0,2),(2,3,0)]),(0,[(0,0,2),(1,0,2),(2,1,0)]),(0,[(0,0,2),(1,0,2),(2,3,0)]),(0,[(0,0,2),(0,0,3),(1,5,2)]),(0,[(0,0,2),(0,1,3),(1,4,5)]),(11,[(2,1,0)]),(0,[(2,3,0),(2,0,0),(1,5,2)]),(0,[(0,0,2),(2,0,0),(2,1,0)]),(0,[(0,0,2),(2,0,0),(2,3,0)]),(0,[(0,0,2),(2,1,0),(1,5,4)]),(11,[(0,1,2)]),(11,[(0,1,2),(2,3,0)]),(0,[(0,0,2),(2,1,0),(2,3,0)]),(0,[(1,0,2),(1,0,3),(2,1,0)]),(0,[(1,0,2),(0,1,4),(0,5,3)]),(0,[(1,0,2),(0,1,4),(2,5,0)]),(0,[(1,0,2),(0,1,4),(2,2,0)]),(0,[(1,0,2),(0,1,4),(2,3,0)]),(0,[(1,0,2),(0,1,3),(0,4,3)]),(0,[(1,0,2),(1,2,3),(0,0,5)]),(0,[(1,0,2),(1,2,3),(0,4,3)]),(16,[]),(0,[(1,0,2),(0,4,3),(2,1,0)]),(0,[(1,0,2),(0,4,3),(2,2,0)]),(0,[(1,0,2),(0,4,3),(2,5,0)]),(0,[(1,0,2),(0,4,3),(2,3,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(1,0,2),(2,0,0),(2,1,0)]),(0,[(1,0,2),(2,0,0),(2,2,0)]),(0,[(1,0,2),(2,0,0),(2,3,0)]),(0,[(1,0,2),(2,1,0),(2,2,0)]),(0,[(1,0,2),(2,1,0),(2,4,0)]),(0,[(1,0,2),(2,1,0),(2,3,0)]),(0,[(1,0,2),(2,2,0),(0,5,0)]),(0,[(1,0,2),(2,2,0),(2,4,0)]),(0,[(1,0,2),(2,2,0),(2,3,0)]),(0,[(1,0,2),(2,4,0),(2,3,0)]),(0,[(1,0,2),(2,3,0),(1,5,4)]),(0,[(0,0,3),(0,4,2)]),(0,[(0,0,3),(0,4,2),(1,4,2)]),(0,[(0,0,3),(1,4,2),(0,1,5)]),(0,[(0,0,3),(1,4,2),(0,2,3)]),(0,[(0,0,3),(1,4,2),(2,0,0)]),(0,[(0,0,3),(1,4,2),(2,1,0)]),(0,[(0,0,3),(1,4,2),(2,2,0)]),(0,[(0,0,3),(1,4,2),(2,5,0)]),(0,[(0,0,3),(1,4,2),(2,3,0)]),(0,[(0,0,3),(1,0,3),(2,4,0)]),(0,[(0,0,3),(1,0,3),(2,1,0)]),(0,[(0,0,3),(1,0,3),(2,2,0)]),(0,[(0,0,3),(0,1,2),(1,4,5)]),(0,[(0,0,3),(0,1,3),(1,0,5)]),(0,[(0,0,3),(0,1,3),(2,4,0)]),(0,[(0,0,3),(0,1,3),(2,0,0)]),(0,[(0,0,3),(0,1,3),(2,5,0)]),(0,[(0,0,3),(0,1,3),(2,2,0)]),(0,[(0,0,3),(2,4,0),(0,5,1)]),(0,[(0,0,3),(2,4,0),(1,5,2)]),(0,[(0,0,3),(2,4,0),(0,5,3)]),(0,[(0,0,3),(2,4,0),(2,0,0)]),(0,[(0,0,3),(2,4,0),(2,1,0)]),(0,[(0,0,3),(2,4,0),(2,2,0)]),(0,[(0,0,3),(2,4,0),(2,3,0)]),(0,[(0,0,3),(2,0,0),(2,1,0)]),(0,[(0,0,3),(2,0,0),(2,2,0)]),(0,[(0,0,3),(2,0,0),(2,3,0)]),(0,[(0,0,3),(2,1,0),(2,2,0)]),(4,[(2,2,0)]),(0,[(0,0,3),(2,1,0),(2,3,0)]),(0,[(0,0,3),(2,2,0),(0,5,4)]),(0,[(0,0,3),(2,2,0),(0,5,1)]),(0,[(0,0,3),(2,2,0),(2,3,0)]),(0,[(1,0,3),(0,1,4),(1,5,2)]),(0,[(1,0,3),(0,1,4),(0,2,3)]),(0,[(1,0,3),(0,1,4),(2,5,0)]),(0,[(1,0,3),(0,1,4),(2,2,0)]),(11,[(1,1,3),(2,2,0)]),(0,[(1,0,3),(0,2,3),(2,0,0)]),(0,[(1,0,3),(0,2,3),(2,1,0)]),(11,[(1,1,3),(0,2,4)]),(0,[(1,0,3),(0,2,4),(2,1,0)]),(0,[(1,0,3),(2,0,0),(2,1,0)]),(0,[(1,0,3),(2,0,0),(2,2,0)]),(0,[(1,0,3),(2,1,0),(2,2,0)]),(0,[(1,0,3),(2,2,0),(0,5,4)]),(0,[(0,1,2),(1,0,4),(2,3,0)]),(0,[(0,1,2),(2,0,0),(1,5,4)]),(0,[(0,1,2),(2,0,0),(1,5,2)]),(0,[(0,1,2),(2,0,0),(2,3,0)]),(0,[(0,1,3),(0,0,4),(1,0,4)]),(0,[(0,1,3),(1,0,4),(0,5,2)]),(0,[(0,1,3),(1,0,4),(0,2,3)]),(0,[(0,1,3),(1,0,4),(2,2,0)]),(0,[(0,1,3),(1,0,4),(2,3,0)]),(0,[(0,1,3),(0,4,2)]),(0,[(0,1,3),(0,4,2),(1,0,5)]),(11,[(0,2,3),(1,1,4)]),(0,[(0,1,3),(0,4,2),(1,4,2)]),(0,[(0,1,3),(1,4,2),(0,2,3)]),(0,[(0,1,3),(1,4,2),(0,0,5)]),(11,[(1,2,3),(2,1,0)]),(0,[(0,1,3),(1,4,2),(2,0,0)]),(11,[(1,2,3),(2,2,0)]),(0,[(0,1,3),(1,4,2),(2,2,0)]),(0,[(0,1,3),(1,4,2),(2,5,0)]),(0,[(0,1,3),(1,4,2),(2,3,0)]),(0,[(0,1,3),(0,2,3),(1,0,5)]),(0,[(0,1,3),(0,2,3),(2,0,0)]),(11,[(0,2,3),(2,1,0)]),(11,[(0,2,3),(2,3,0)]),(0,[(0,1,3),(0,2,3),(2,4,0)]),(0,[(0,1,3),(2,0,0),(1,5,4)]),(0,[(0,1,3),(2,0,0),(1,5,3)]),(0,[(0,1,3),(2,0,0),(2,4,0)]),(0,[(0,1,3),(2,0,0),(2,2,0)]),(0,[(0,1,3),(2,0,0),(2,3,0)]),(0,[(0,1,3),(2,4,0),(0,5,0)]),(11,[(2,3,0),(1,4,2)]),(0,[(0,1,3),(2,4,0),(1,5,2)]),(0,[(0,1,3),(2,4,0),(2,2,0)]),(0,[(0,1,3),(2,2,0),(0,5,4)]),(11,[(2,2,0),(0,4,3)]),(0,[(0,1,3),(2,2,0),(2,3,0)]),(11,[(0,2,3),(1,0,4),(1,1,5)]),(0,[(0,2,3),(2,0,0)]),(0,[(0,2,3),(2,1,0)]),(0,[(0,2,3),(1,0,4),(2,1,0)]),(0,[(0,2,3),(1,0,4),(2,3,0)]),(0,[(0,2,3),(2,0,0),(1,5,4)]),(0,[(0,2,3),(2,0,0),(0,5,3)]),(0,[(0,2,3),(2,0,0),(2,1,0)]),(0,[(0,2,3),(2,0,0),(2,3,0)]),(0,[(0,2,3),(2,1,0),(1,5,4)]),(0,[(0,2,3),(2,1,0),(2,3,0)]),(0,[(1,2,3),(0,0,4),(2,5,0)]),(0,[(1,2,3),(0,0,4),(2,0,0)]),(0,[(1,2,3),(0,0,4),(2,1,0)]),(0,[(1,2,3),(0,0,4),(2,2,0)]),(11,[(1,2,3),(0,1,4),(2,2,0)]),(0,[(1,2,3),(0,1,4),(2,0,0)]),(0,[(1,2,3),(0,1,4),(2,5,0)]),(0,[(1,2,3),(0,1,4),(2,2,0)]),(0,[(1,2,3),(2,0,0),(2,1,0)]),(0,[(1,2,3),(2,0,0),(2,2,0)]),(0,[(1,2,3),(2,1,0),(2,2,0)]),(0,[(2,0,0),(0,4,1),(2,2,0)]),(0,[(2,0,0),(0,4,1),(2,3,0)]),(0,[(2,0,0),(1,4,2),(0,1,5)]),(0,[(2,0,0),(1,4,2),(2,1,0)]),(0,[(2,0,0),(1,4,2),(2,2,0)]),(0,[(2,0,0),(0,4,3),(2,1,0)]),(0,[(2,0,0),(0,4,3),(2,2,0)]),(0,[(2,0,0),(0,4,3),(2,3,0)]),(0,[(2,0,0),(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,2,0),(0,5,0)]),(0,[(2,0,0),(2,2,0),(0,5,1)]),(0,[(2,0,0),(0,4,2),(2,1,0)]),(0,[(2,0,0),(0,4,2),(2,3,0)]),(0,[(2,0,0),(1,4,2),(1,4,3)]),(0,[(2,0,0),(1,4,3),(0,1,5)]),(0,[(2,0,0),(1,4,3),(2,1,0)]),(0,[(2,0,0),(1,4,3),(2,2,0)]),(0,[(2,0,0),(2,2,0),(0,5,3)]),(0,[(2,0,0),(2,2,0),(0,5,4)]),(0,[(2,0,0),(2,3,0),(1,5,2)]),(0,[(2,0,0),(2,3,0),(1,5,4)]),(0,[(2,1,0),(2,2,0),(0,5,0)]),(0,[(2,1,0),(2,2,0),(0,5,3)]),(0,[(2,1,0),(2,3,0),(1,5,2)]),(0,[(2,2,0),(0,4,0),(1,5,3)]),(0,[(2,2,0),(0,4,0),(2,3,0)]),(0,[(2,2,0),(0,4,1),(0,5,0)]),(0,[(2,2,0),(0,4,1),(1,5,0)]),(0,[(2,2,0),(0,4,1),(0,5,3)]),(0,[(2,2,0),(0,4,1),(2,3,0)]),(0,[(2,2,0),(0,4,0),(0,4,1)]),(0,[(2,2,0),(0,4,0),(0,4,3)]),(2,[(1,3,2)]),(11,[(2,2,0),(1,4,1)]),(0,[(2,2,0),(0,4,1),(0,4,3)]),(0,[(2,3,0),(1,4,0),(0,5,1)]),(0,[(0,0,1),(1,4,2)]),(11,[(1,1,2)]),(0,[(0,0,1),(0,4,3)]),(11,[(0,1,3)]),(0,[(0,0,1),(1,4,3)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(0,0,1),(0,2,3)]),(0,[(0,0,1),(1,2,3)]),(11,[(1,2,3)]),(0,[(0,0,1),(2,4,0)]),(0,[(0,0,1),(2,0,0)]),(0,[(0,0,1),(2,2,0)]),(0,[(0,0,2)]),(0,[(0,0,2),(0,0,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(2,0,0),(1,4,2)]),(0,[(0,0,2),(2,0,0)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(1,2,3)]),(0,[(0,0,3),(1,4,2)]),(0,[(1,0,2),(0,4,3)]),(0,[(1,0,2),(2,1,0)]),(0,[(1,0,2),(2,2,0)]),(0,[(1,0,2),(2,3,0)]),(0,[(0,0,3),(0,4,1)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,0,3),(0,2,3)]),(0,[(0,0,3),(2,4,0)]),(0,[(0,0,3),(2,0,0)]),(0,[(0,0,3),(2,1,0)]),(0,[(0,0,3),(2,2,0)]),(0,[(0,0,3),(2,3,0)]),(0,[(1,0,3),(0,1,4)]),(11,[(1,1,3)]),(0,[(1,0,3),(0,2,3)]),(0,[(1,0,3),(0,2,4)]),(0,[(1,0,3),(2,1,0)]),(0,[(1,0,3),(2,2,0)]),(0,[(0,1,2),(2,0,0)]),(0,[(0,1,2),(2,3,0)]),(0,[(0,1,3),(0,0,4)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(2,0,0)]),(0,[(0,1,3),(2,4,0)]),(0,[(0,1,3),(2,2,0)]),(0,[(0,1,3),(2,3,0)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,3,0)]),(0,[(1,2,3),(0,0,4)]),(11,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(2,0,0)]),(0,[(1,2,3),(2,1,0)]),(0,[(1,2,3),(2,2,0)]),(0,[(2,0,0),(1,4,3)]),(0,[(2,0,0)]),(0,[(2,2,0),(0,4,0)]),(0,[(2,2,0),(0,4,1)]),(0,[(2,2,0),(0,4,3)]),(0,[(2,3,0),(1,4,2)]),(0,[(2,3,0),(1,4,0)]),(0,[(2,3,0)]),(0,[(0,0,1)]),(0,[(1,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,1,0)]),(0,[(2,2,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[2,3,5,7,10,11,13,14,15,18,19,20,21,23],[0,1,4,6,8,9,12,16,17,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128,1024,2048,8192,16384,32768,262144,524288,1048576,2097152,8388608]
def s15_QM : List Nat := [1,2,16,64,256,512,4096,65536,131072,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 416 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[5,30,3,4,10,6,12,14,73,8,62,11,116,15,18,69],[34,29,40,163,36,39,119,141,127,98,59,179,225,114,80,101],[16,66,60,109,25,138,112,340,342,49,184,17,68,50,94,399],[156,348,35,105,27,282,125,405,139,153,355,20,91,118,279,386],[415,23,122,151,364,372,428,129,258,311,327,351,360,408,429,441],[442,456,477,106,164,266,275,403,420,422,423,56,450,453,476,480],[134,155,168,375,380,385,395,400,418,419,449,457,474,483,484,497],[158,339,388,401,19,421,424,425,426,438,63,439,440,447,451,452],[466,472,475,489,493,496,498,136,154,508,509,522,260,283,341,361],[367,402,417,28,427,431,432,434,437,443,444,445,446,448,454,460],[461,462,463,464,465,469,473,478,479,482,486,488,490,492,494,495],[499,500,501,503,504,505,506,519,521,528,533,535,536,539,540,541],[267,287,313,322,349,362,369,371,416,57,433,435,436,75,455,458],[467,470,471,85,157,507,512,513,514,515,518,523,524,530,534,537],[538,542,545,547,234,557,252,254,616,727,384,387,391,412,26,430],[64,459,468,481,485,487,491,97,502,517,520,529,532,544,551,556],[242,562,567,580,599,607,611,613,614,615,639,675,687,710,307,723],[309,310,725,726,743,744,772,782,788,791,792,326,328,332,352,363],[379,404,406,407,21,32,65,87,89,103,169,510,516,526,527,531],[227,543,546,549,552,553,558,559,561,563,564,565,581,584,586,587],[588,589,590,592,594,595,602,603,604,605,608,609,610,620,622,623],[627,628,629,637,641,645,285,648,286,657,667,668,669,670,671,672],[673,289,682,683,685,689,690,693,698,712,713,714,718,719,724,312],[729,732,733,735,740,741,745,760,765,767,768,769,770,773,776,781],[783,784,787,790,320,799,800,805,806,807,811,812,813,814,815,821],[822,346,368,370,373,376,381,396,411,413,53,67,76,84,113,150],[196,511,525,222,231,232,548,233,550,554,560,566,570,572,574,575],[577,583,585,591,593,596,598,600,606,612,618,278,625,626,631,632],[633,634,635,638,640,643,646,647,649,650,651,652,653,654,655,656],[658,659,661,662,663,664,666,288,677,678,291,680,684,686,688,303],[304,695,696,697,702,705,707,708,711,715,716,720,308,722,730,731],[736,739,742,749,753,759,761,764,766,771,774,775,778,779,785,786],[789,793,795,796,801,324,802,804]]
def s15_d_5 : List (List Nat) := decSt W_tab 280 [0x44e318c99,0x72bc09d8a,0x72bc5ab00,0x44dbc9501,0x4779b1249,0x44dba6a79,0x450a59c09,0x4c0dae4d9,0x72c29e15a,0x523676ce9,0x2e1f7dfd7,0xef11094ce1,0x282c5c8fe0,0x729277caa,0x72cd754f6,0x2c7772a036,0x2f448a501,0x58bd2c9679,0x2e1f79461,0x43470537d7,0x72c11f258,0x72c11f1d3,0x72c886076,0x44e2a5f19,0x151dfd354f6,0x72bc56887,0x253967b849,0x72bc09d8b,0x44dbc9731,0x4505ce7b1,0x44dba6b91,0x44c702d11,0x2c724511b4,0x73d074921,0x45d6d9350,0x765541313,0x75099570a,0x2c9adc0a4a,0x43470537c9,0x4347040d09,0x2c724511b6,0x73d0745de,0x45d928958,0x7ca57100e,0x547360cad9,0x806d5064c,0x775079d9b,0xb1c24a0d29,0x775089bfc,0x72bc11f3c,0x75064b528,0x72bc09b5e,0x1ca3350f3c,0x2c7773c328,0x1ca3348b5e,0x1ca4825307,0x450544331,0x1ca1e7f633,0x72d370f87,0x4507cef89,0x58bbe00c47,0x2de104b59,0x807933af6,0xf5457d10f6,0x9a91e1e4d7,0x44db655be,0x72bc11f3e,0x75064b758,0x750638517,0x72bc09d8e,0x2c61343d19,0x1ca3350f3e,0x2c7773c558,0x2c77729317,0x2c61343d41,0x1ca3348d8e,0x1ca3fc5076,0x1ca09b6c47,0x44c6d5c71,0x1ca1e464eb,0x755a42847,0x478ea0849,0x30a8cf731,0x5bacccfd9,0x2e1f747f9,0x44dbaea71]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 4 [0x8100c8000c]) s15_cfg (LevelNA_nil s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 86 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 280 [0x7d7daa971f8,0x4b59493f711,0x4b24f830d121,0x4b24f7cd8661,0x8895109b79e,0x8184101a4d7,0x4b26637e54d9,0x7d66ee6b271,0x4b24f7bf31f1,0x4b503544021,0xaaa048fd499f,0x8990f09679e,0x7d6ab16e4d7,0x4b53f83e4d9,0x7d66ef2a2c9,0x7d7dbc641b4,0x7d7daa9714d,0x4b52a982111,0x7d66ef2a242,0x92f714e44f4,0x7f8c6526b1c,0x7f8c652728e,0x7d7daa9714f,0x28b6c430f111,0x10d3e711be621,0x4fd884e6c5e1,0x88acdcb5ce1,0x7d947faa9df,0x4b7dc67a9e1,0x15d34a28ae1,0x88abe1a361f,0xc85f3279e621,0x72bc09bd5,0x327269e04b1,0x7d66affcb68,0x3312ae8db31,0x4b5a6e1ced9,0x4b50353f049,0x10ecdbb2ea1df,0x10ecdbb22b228,0x7d66ee6daa0,0x327265edbc9,0x610ee8d021df,0x7d7dbcb0ab4,0x7d7daa975ad,0x72bc10846,0x44e318a69,0x7d91b3893b4,0x7d7dab31c36,0x7d7dab2fba5,0x7d7daa96bd5,0x4b52a981b99,0x72bc09d55,0x72be6e518,0x44dddcf19,0x72bc09b5a,0x72bc34680,0x44dba3081,0x47798adc9,0x35efa801661,0x8015ddce660,0x1dc3486c7909,0x7d8bbb4499e,0x72c29dd9e,0x4c4bd6c7c49,0x72c83f7b4,0x4c0de7621,0x7d7db40219e,0x7d6a1ee2ad7,0x4b5365b2ad9,0x7d66ee72e9f,0x4b503542ea1,0x35efa71c1f1,0x321b06f3781e,0x7eec21851b1,0x7eec1c6f823,0x7eec221e2a0,0x33d53e8d2c20,0x8015b34362f,0x81cb35c07e0,0x8015c7f9ad8,0x8015b30a4d7,0x8015dce9307,0x7d7dd43c3af,0x321b09844309,0x7eebf2ddc47,0x1dc1ca61dc49,0x1dc05c04cb31,0x7d947bc4ff0,0x1dc338c14fb1,0x4b7dc2996c9,0x113814adc4309,0x1dc05febc371,0x327265ee489,0x4b64299ba21,0x7d7daa97661,0x7d7db785b5e,0x820e6e71e20,0x820d87efad8,0x820d73004d7,0x820d9cdf307,0x7d7dd43c3b2,0x548aa8d54309,0x3927f98badf,0x44db9e6be,0x2bd6c401666f,0x2bd9af1fe507,0x4b511b8430f,0x332ab9162d7,0x93975d9b4f4,0x7d7db19dcef,0x7f8c65276ee,0x7f8c654db70,0x7d7daa975af,0x81c8d7884e0,0x8280053eb69,0x7d66ee76e0f,0x7d66b3a6857,0x7d947f48a87,0x4b7dc618a89,0x7e905b99c47,0x4c79a269c49,0x7d66affcb8b,0x336e45d1b31,0x7d947bc500b,0x6584ff27fb1,0x7d66ee6c82b,0x7d7b2199c1f,0x7d6d26872df,0x4c62d6fcede,0x4c62d1616a4,0x7d6d108c2d7,0x8c28f943ae1,0x7d66ee74367,0x284fb082f1,0x2bd83f73dcd8,0x7b7c03cd8,0x2beae209d0f1,0x282c5c90f1,0x7ebbc7e40f1,0x2bdb1ece47e0,0x2bdb0b317c47,0x72a70753a,0x72d0e636a,0x52bc8e58621,0x1ca1f8b8e1,0x190e50e43621,0x7d92312339e,0x52bc8e1f4d9,0x7f02ee8359e,0x1ca1f8b59e,0x190e50e0a4d9,0x7d7daba4ace,0x7d92461299e,0x8405343b59e,0x7d807c9f774,0x8d5290b081e,0x7d67961f279,0x7f8c67b1534,0x7d80723adaf,0x7d7daa96679,0x80714a4e5ff,0x7d66ee6b249,0x72a740679,0x385c724d31f1,0x7d890869fa6,0x7d7dab2fc5f,0x7d7dab2f918,0x823b46db6de,0x7d9284e17a1,0x57bbcfd7281e,0x823c39ed99e,0x823b3ea24d7,0x7d7daa5d585,0x57ac11ca54d9,0x944e8c234f4,0x7f8c65273a6,0x7d7dab2fba7,0x7d7dab2f883,0x816d3f4c3a1,0x191f685b2b61,0x43470543a1,0x191f685b281e,0x4c62d12850f,0x837bd04961f,0x7d7dab3aec6,0x7d833a05a4e,0x7d833a059b6,0x837bd0104d7,0x516516e04d9,0x7d92aebf79e,0x7d7db7f88de,0x1f528181781e,0x7d7dab31d4e,0x73d8d9f5550f,0x73d778ade0d7,0x8dae3c2479e,0x7d66b00086f,0x7d7daa5d52b,0x7d66affcb83,0x3329945eb31,0x947a7630ae1,0x7d66ee7424f,0x9491473861f,0x7d66ee70ddf,0x7f8c6538514,0x88f289744f6,0x88f28974728,0x7f8c6526be7,0xcd323f7f6ae9,0x7d7db19dce6,0x72bc101b6,0x44e2a5ce9,0x7f8c6526b09,0x8dc7038a4f4,0x7f8c654d198,0x7d7daa96bd7,0x28b6c430eb99,0x7f8c6526d39,0x8dc7038a4f6,0x7f8c6526d2e,0x749d9e958,0x72bc09d57,0x253962ed19,0x72bc30407,0x25396553c9,0x72bc09b5b,0x44dba32b1,0x4b5aad24221,0x4fd88778c309,0x4fd885778621,0x72bbf6d6b,0x4900784d09,0x44db6c351,0x8478ab56ce1,0x4995adb86621,0x7e7990668e1,0x19280e311ce1,0x7ea8516be20,0x191f68519621]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 86) (nx := s15_x_5) (decHints s15_P 354 [0x5b1939783b19651b196b2883b2880882,0xad69c4d8c4d0adcb230d8cb224b0198,0x4d30d04d4b630da6d88610c23c4d831d,0x2699b59814d060ad5903dca04d26ca21,0x4db6d13dc0d04d26986cdd4d696cda6d,0x2ca2214990b03d02cfd8b6d1b14d069d,0x9f4ddfde4d22dfd203d23d23ddb4f10c,0x4620c52884b99893899023d120c2f4d9,0xcc6d88b20cc6da20c2a988d905d05d2,0x30c710e9b728b0ab2f20c194ab222e2,0x8e1dca18b039e1d330c391b198810dca,0x962d630c0727fcb5962d430c01430c59,0xd730c2d6d2227cd4026b2730c396b29,0xc127f2ad01ad51ad32b32b8233de6d25,0x1d23add30c222aa192af6df6dcbd9a30,0x9296969d90d907d42415d484ad83ad09,0x9c4d31d35d30d8cd30d830d30dc925d8,0x72dca89298cd9a45d19c4defd31d35d6,0xd27d5982dc92935d27d30d72d692988,0x37f37d9982d0b89efd37dc0d72d695bc,0x777790b6d827dc96947d47d6937f17d8,0x180955d99840c0799740c55dca640c1,0x95724daa57d15955da40c]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 280 [0x45d6b0d03,0x4c62fb08b18,0x8280053dc1e,0x8478ab5699e,0x816d3f4b7b6,0x4995adb4d4d9,0x816ea3440f1,0x435d44c0f1,0x7655411e0,0x43470537a1,0x7e79906659e,0x19280e31199e,0x7ea85132cd8,0x191f684e04d9,0x7d7ea5aaece,0x84062e4199e,0x45d6b2ece,0x4c62bc9a458,0x7750799de,0x4c62bc98c49,0x7ca57100c,0x8280054fbc1,0x8c723f26d21,0x5473645c21,0x4c67a48c820,0x4c62d1679a1,0x7d6cfb9ccd7,0x7d9ac73ef07,0x7d7daa5d58a,0x7d6ec82f0d7,0x33c4122e079e,0x33ae9820fc47,0x9a93320ae1,0x8477b04461f,0x7ecdd27b6621,0x7d7dd43e733,0x7d947e3ca03,0x327268749f1,0x7ffee23bae6,0x30a2a69b0ae6,0x1f5115b530d7,0x4b50353b101,0x7d6d4f9361f,0x4b569663621,0x7ffff2768f4,0x309d036650f4,0x1927fe7ff61f,0x190faa51e649,0x75064b2f4,0x7f030266c20,0x2c7773c0f4,0x1ca336ec20,0x1ca1e7f61f,0x44db9e649,0x7ea77fd9307,0x190facec4309,0x7ea75633633,0x7ea75633644,0x190e3e8f31f1,0x7eabd57aee1,0x195cf1f34621,0x190faa51e6d3,0x72bc32150,0x72a742b4f,0x44dba0b51,0x8405481ec20,0x7d947d6a247,0x4b7dc43a249,0x7d5032fedbf,0x6444d666db1,0x5096edf7c49,0x4b4ff6cdcb1,0x610ee8c430d7,0x610ee4dd4b3f,0x58bd2904d7,0x7d66affe11f,0x7d66afff3b7,0x322e1d24cf1,0x7d66ee777e7,0x378b915fb31,0x4b5767840d9,0x86e2021879e,0x9a9332079e,0x8477b00b4d7,0x7ecdd277d4d9,0x7d7d95d0073,0x7d503576803,0x322e1fae7f1,0x4b3981958c9,0x7d6d4f5a4d7,0x4b56962a4d9,0x7ffff2768f6,0x309d036650f6,0x1927fe7c64d7,0x190faa4e5501,0x800046340f6,0x75064b2f6,0x7f03022dad8,0x7f02ed3e4d7,0x7d7daa5d501,0x1f52817454d9,0x2c7773c0f6,0x1f52824e08de,0x77129b06879e,0x1ca3335ad8,0x1ca1e464d7,0x1f5281745501,0x44db65501,0x7ea7416ac47,0x190fa9055c49,0x7ea755fa4eb,0x7ea755fa4fc,0x190e3aa84b31,0x7eabd57ab9e,0x195cf1efb4d9,0x190faa4e558b,0x127da8379d4d9,0x72be81758,0x7d7dace8157,0x72a992157,0x44ddf0159,0x7d7dbe1a15e,0x840547e5ad8,0x840532f64d7,0x7d7daa5d5da,0x76fa458854d9,0x7d5034a4047,0x4b397b74049,0x322e1edbf31,0x7d762456cd7,0x73dbb5667c47,0x7d7d95cdc6c,0x4b3979cedb1,0x7d5032fedf0,0x7d5032fedd4,0x7d5032fedb1,0x176406db1,0x82523962ad8,0x4b3d7b7a049,0x593cc64adc49,0x4b4ff6ce111,0x322e1d28289,0x7d66bd98397,0x7d66afff3bb,0x322e1d25151,0x32321ee1f31,0x4b7dc296131,0x6111c199cfbf,0x58bfc6f307,0x7d947bc7837,0x644500338f1,0x82ade596307,0x5f810bd04fb1,0x4b50353dfef,0x7d7db045158,0x610ee8c43228,0x610ee8c447df,0x6122ef40b61f,0x7d6d257cfdf,0x32726769bf1,0x1f5115b531ff,0x327265ecb6f,0x2e1f73219,0x7d6d257ba28,0x393ede511f1,0x7d66f53881f,0x3279d68e1f1,0x1a1f1e6e26621,0x4b50354cf69]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 86) (nx := s15_x_5) (decHints s15_P 367 [0x243d1b1943daa47f1b191b195ad195ad,0x2467d50d2d40c2253d275d5965dca24d,0x96adf40c459f40c59596ad2cae40c41e,0x3d33d5ad33ddb2b33d79a65d09892d05,0xd29ca86a0b34d27ad33d33d7ad5ad193,0xd8897ddfddfd9cd87ddfd82d6ad77d77,0x225ad3b2193b209977d0b6a99a7d8987,0x3985d9a1919c7d557d1957d3351b196b,0x9ad1939d7d9a19acd1b19e1d85d198ad,0xd57f4393957f88aad2350c4e1dd7d22,0x7dfb79aad095dbadbad40bad01b0aad5,0x44dd900f1850c39844d7ffd143d7580e,0xc59bad41d8844d239a5d094b1fb0939,0x8a60d369a2d59d50cd95963dc50c04c5,0x2d2940973d873d25ad3b2208d222f7d4,0x954d288854d198b33d18d75d0992d9a9,0x88838d1933ddcdd6d53d28d591b664d2,0x4b5d57f50d88c5d350c2438d22258d24,0x4e6dbadbad048d67d9a59a2dc5d57f8,0x717ad70915978d650c10deba2d68dbad,0xbd5d850c391850c33d33d098d5df50c,0x91a2afcd88d5d50d2874d060c191fb09,0xc0210f9995d460c660c592988360ccb5,0xa98dc60c392b10f8b0d88d999963d860,0xea69ba88da2df60c039f60c98d04b08b,0xa8dc95]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (s15_d_6_0 ++ s15_d_6_1)
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append s15_l_6_0 s15_l_6_1)
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 409 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 280 [0x7d7db2e332b,0x81841059e01,0x525fbb10aab21,0x8da8889761bb1,0x95630a2a47109,0x8da871dbf21df,0x5231fcd61fa1e1,0x81841054339,0x8da888975f569,0x388739a335cae1,0x8db39ffd63ae1,0x8895109bae1,0x8184251c79e,0x8184105361f,0x7d7daa966a1,0x8da888975e621,0x4b266381e621,0x96768724cf109,0xaaa1b4859bb1,0x89289599ba39f,0x525fbb0d3a3a1,0x8990f096ae1,0x8ad23f1a29bb1,0x7d7daa96725,0x7d7dae06d9e,0x7d66f21499f,0x4b5038e49a1,0xbaa0ee9baa2109,0x955f5b92109,0xbaa3fedd86a1df,0x7d7dacd4ceb,0x525fbb342e7e1,0x8c17d2cddf109,0x8ad2285eba1df,0x208bf6c6cba1e1,0x8e3eccc2ef109,0x892895ea8d3df,0x525fbb5e0d3e1,0x2ff48568062109,0x870fb8f2109,0x2ff795a9e2a1df,0x7f8c6526aeb,0x8c9b7658ae1,0x81c8d690289,0x89428530a1654,0x89428531275de,0x538c1503421e1,0x7d7daaa8d69,0x3886f93b8d6654,0x3886f93b95c5de,0x3886f7cfd6a1df,0x89289596145e7,0x525fbb09945e9,0x7d7dd43fc09,0x88abf66cae1,0x7d7daa96728,0x894172947ebe7,0x7d66ee6ebe7,0x894172947ebe9,0x4b50353ebe9,0x8928959610ad7,0x525fbb0990ad9,0x8941732706ad7,0x7d6780f6ad7,0x8941732706ad9,0x4b50c7c6ad9,0x7d7daa96658,0x894172953a204,0x525fbb0990bf1,0x8928959610c28,0x7d66ee6b228,0x8928959610bff,0x8928959610c14,0x8928959610bf1,0x327336d0bf1,0x7d7daa9f219,0x8e89eed8b7109,0x525fc4b0a5fe1,0x4b503eccb61,0x5264d3a34d1e1,0x619a7a4da3a1e1,0x7d7dacd4cef,0x72bc10844,0x7d7dab31c34,0x7d7dacd4ce6,0x72bc0bbb6,0x72bc09b25,0x72be6e2e8,0x44dddcce9,0x7d6a1f1c939,0x8ad22905aff39,0x8015b344339,0x7eec3231660,0x1dc05ffa0661,0x820d733a339,0x7d8bbb44ce1,0x8941733cdb65e,0x525fbb336f6d9,0x7d7e90a66d8,0x4b50f1a56d9,0x72c29e0e1,0x4b7ebd47909,0x894175c52cb69,0x208bf6d13b0169,0x8ad23f44d7ae0,0x8ad2285f06adf,0x2bdb22bb29e0,0x8ad23f23924e1,0x8c17d2d0c9121,0x8ad22b8eabc1f,0x208bf6f9cabc21,0x894175ce97ae1,0x7d7db4024e1,0x3886f93bbc1121,0x7d7dad80dde,0x7d7daa96691,0x7d6a1f1bc1f,0x894175c52bc21,0x4b5365ebc21,0x8ad241e1cb9a1,0x8e7251edf7ae1,0x20b95cca5f7b61,0x321b06f37b61,0x8ad23f1abf81e,0x8ad23f1a26657,0x8ad22905af21f,0x8941733c2f260,0x208bf6d13af221,0x7eec1c74bd1,0x8ad23f2154161,0x33d53e8acae1,0x38871022ad5c20,0x8ad4d737c2c20,0x8ad4d722d361f,0x81cb35c08f1,0x8015c80c79e,0x8015c832c20,0x8015b34361f,0x7d7daa966c7,0x321b06e9e621,0x7eec1c5cad8,0x7eec076d4d7,0x1dc1cbaad4d9,0x7eec314c307,0x7d7dd43c348,0x8ad23f43cc309,0x1dc1ce48c309,0x7eec07a662f,0x7d66ee6b230,0x1dc05febb1f1,0x4b50353f909,0x113814841e621,0x7d7dbeb36af,0x820d73465e9,0x8e3ecced9fae0,0x7d7db785ea1,0x820e6e4bce1,0x820d880279e,0x820d8828c20,0x820d733961f,0x7d7daa966ca,0x548aa63ae621,0x4b565796369,0x2bd82fc3e64f,0x2bd8326efae0,0x2bd6c411eadf,0x7d93e8c64e1,0x894173ba9dede,0x7d80723bce9,0x8941733d01ade,0x55b30f9f48169,0x4e5a91f1769,0x4b50dcef24f,0x4b50ddc1ade,0x4b503646b17,0x3329d3d8adf,0x7f8c6526aef,0x81c8d6906e9,0x8942853173ede,0x8942855b52ae0,0x7d7daa966cb,0x8e20b939ae1,0x4b50353e686,0x7d7daa60a6e,0x7d7dd43f670,0x7d66ee6e66f,0x4b50353e671,0x892895e9ce2d7,0x7d7eba852d8,0x8941737ac42d7,0x7d67d4b42d7,0x4b511b842d9,0x8941a14666507,0x7d95a056507,0x4b7ee726509,0x7d7daa9667b,0x8941729586af3,0x7d66ee6b24b,0x892895e9ce3ff,0x892895e9ce403,0x32738a8e3f1,0x95d1ed6fae1,0x4c62d6fd221,0x7d7db031ede,0x7d7daa966a4,0x7d6d10c541f,0x2bd83f75099e,0x2bd83f776e20,0x7b7c1699e,0x7b7c3ce20,0x2bdb1ece48f1,0x2bdb0dc96ad8,0x2bdb0c7a74d7,0x2bdb0f186307,0x72a740682,0x7d9412a50e1,0x5318259c621,0x7d84740c6e1,0x7ea7573f8e1,0x5260fb08730d9,0x7d84740c39e,0x7ea7573f59e,0x894173b9924ee,0x4b515a524d9,0x89447cf09abb1,0x7d80723e331,0x8941733f9f99e,0x89447cf897a21,0x8d5290b0b61,0x538f1f5f38b61,0x89447cf13081e,0x8c7bea2bc721f,0x894287f8460e1,0x4c6599060e1,0x89447cf09761f,0x80714a8761f,0x4e5a9157621,0x7d890869fa4,0x895270fc8cb61,0x7d8d341a1a1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 409) (nx := s15_x_6) (decHints s15_P 2867 [0xc6b24a6d5a20ad445a224045a367f69,0x134442404d4491774398a6d04d724437,0x70c8851d7775394b04714d7244570c39,0x3d870c395b3194919491939732b34398,0x4d7970c7703d217767414719193951d0,0x5b35a3a9a1db70c69a1d45aa1d413d7d,0x7519474913493be9823da1dd4db70c70,0xde70cc9e0d0b55190b50b23d77c70c2e,0x448e4de0d13de70c70e0de0d00a14de0,0x3449be939f1d1905d705d244080c7027,0x821e4e90e39f1dc6d280c3191949395b,0x80c4c6d42480c644196b24380c421944,0x3983de1d39580c48580ccb3398e1d244,0xb0039f5d62d19780c44b08780cc91919,0x6905d7cdda5a777980c2e7539735a77b,0x4d0a02ad2ad5a2e6d445a226045a3d6d,0xa66601d00951919a9004b044910040a1,0x93ad695a3d9f6dda5a71767111539735,0x373491e7e97815d5a40d84ad0e40dc91,0x7366645d75a77c80c519737374974917,0xd42b274ad1982d4372d15a7761149019,0x82e80ce90a72d045d035d3b2f9297407,0xb79d9a90397457396b244e80c6b2345b,0x7d19482d421e4e92817d4f80c122e422,0x49154957d190c19e955d447d24090c53,0xccb323d47d337193977190c0e19475b3,0x4d2a2a290ca940e2a039d917da92a290,0xe1a55d00927d791a390cc90b5519452,0x4d2974092b79d9d9a924d1a1a390c0a4,0x90c8b159e1d2a490c7a8d9a92a2943dd,0xc8a792b791a75d090962d7465d2a2a4,0x447477fe965d1a1a590c0a113d591a59,0xa67de4d0053d30453d5a2477f45a4255,0x43d77f447db1db1d92d006ad3977f695,0x4d4b00394b092d05b37ada935a34db1d,0x9198bba0b24d890c0aa90eba890cea03,0x193977193b0e194192b3491549719e,0x1b05da50a06d19c919c939dadadbda1b,0x6288249cd8b1b0011d3906d75d193b19,0x93d4e69eb269db220ebb00277d440220,0x7ddb26497d8696993d2696987d20edb2,0x64346460093d398b7d80d2e833993da,0x7d5b464646468ad29285d29264646464,0x7d2acdbb360e292b7d2295930d292928,0xd69696cde6d2e69aad0e699ad592929d,0x995d6cd0b85d31e696cdc7d6969b6d77,0x892cad293d293d293d93d222e7d8b696,0x898995dc0dd7d2820e3b0bc0d893b992,0xe0cfd97ddb00cfd2ad84d84d6e044d99,0x128391822620044dcfde7d31d1b8ad32,0xe200963d1083939130006603939a5d27,0x900a0c3a5d00a0c00a2d722f90c363d1,0x1479e9790092401a0c123002009a2d0,0x979f7d2a0c0834949798330004904952,0x1e2091a8ad0c2d91d292b9f7d4b7d007,0x73dca25a0c21ca10d2d7d25a0c3e208d,0x596a0c9ad596a0c59590959c2d595909,0xd7a0c27a0c25973d596a0c01591a1a59,0xd0e3b992a3d2992892220bc0d8989bc,0xf7920f99997918d9989898208d27a0cc,0x9aa0c02991b44d99aa0c9920f18d9920,0xb799ba0c18977db773bdb717049973d9,0xb32b3451dca0ce97109a1d270019137d,0x7b96661e151b193951d1954dca0c5b35,0xe751944917349da0ce9864d77617754d,0x1d3a9a1dea0c695a35a2828d77da0c11,0xcc90b55190b538da1d0b64dea0c1039a,0xd0bccdfa0c1e0de0d0a5d0900be0dfa0,0xb19151d0b0c1117391391b1b01938de0,0x193951d19b5d0b0c51949491491b0b51,0x1579139d939d9191790bb5d154d048d,0x914b009058d091b0c52331b0c0919098,0x7f1d858d0090c5d092b0c3391002b0c3,0x1011b078d6110183197191e608368d1e,0xd09098d5d61099b29b5d254d1e601011,0xd6adb78978d7263d4b0c83a51d0b4951,0xb0c695b0c83068d880bd5d4b0c1c5df1,0x1919e9039874d5b0c139a94b08383005,0x96b0c10919190e096b0c11943490935,0x91b0008009c97b0c10001019193988d,0x7d5d720ddb77277271b098d097b0c105,0x4dd97aab0c8329429430dd7a8d9b0c71,0x909009090b8d29a8dab0c315974dd96,0x2898920980ddbb0c0109ccd098abb0c0,0xba8dcb0c3799e5d99cb0cb0da1da9a1d,0xbc8d7db0c1779b7779727778b3a74981,0xca0de0d79e0ddad79997998ddb779990,0xfb0c168d202481b0ddeb0c0799a2deb0,0x590c0c29d90398d93290c0c6916dd924,0xcea1c0c16d0016d0003bc8d290c0c13,0x92c0cc9090b52b0bb8d1c0c83ba38d1c,0x1be8d092c0c0159092c0cc2d2b790900,0xb0dad093c0c11930f019c919c93c0c00,0xc0c3b202000297f443b200882487f8b1,0xc395b3193949234f1d6c0ce920092405,0x194b0080000907c0c3939f1d39ead6c0,0x1092ead0968c0c04140090fad097c0c3,0xb7229c0c3abb49f1d090980bd8c0c009,0xc69ac0c0404880b0bd9c0c07951dfadd,0x93539e903981bdac0c830a94b830ac0,0x80009391dd09bc0c00e09bc0c3140949,0x6660902bd09cc0c0094b08009c9cc0c0,0x4dc0c509222dd094054f8d2712611022,0xc5f8dfc0c00736d22ec0c572220909d2,0x904b0494b083509e9f1d036dd909dfc0,0x1909196620940009f1d090d0c8310494,0xd0c79191793910914541939179196511,0x2d0c53b2204919490b51939797919191,0x94bd23bd23d0c52221b91221526b23b2,0x39f5d3bd194d0c5197919f5d51911911,0x3d394bd395d0c539d9a939a9393983d0,0x3dd0860f191950fc90a7fbb8340d198,0xd70f2091460f40105bd1965183719666,0xd0c23b2422491234952e9fbfad51d219,0xb247d0c9a194492219404e92094dd226,0x94246446b248d0c13b209441940e1b06,0x22892223a222490929d29d0c14221440,0xe394dd03939cb33986bd2ad0c2410d27,0xc909191939829dbd0c04393909dbd0c0,0x4b03939d09cd0c54cd0c1b0190951919,0x1bd29094849d2dd0c210bd2dd0c6e2d9,0xb7f014bd2ae1db7fb7f7a0d9059298bd,0x590962dfd0c098b50909109151b1b29d,0x983d8969d40f898920b7bd09fd0c5109,0x3b0b6bd0e0c029936d0e0cb0d83d83da,0xc522bd992e0ca0df5d79f5d77974af5d,0x4002480f40020449480fe92b0b39d2e0,0x80f04b080f9bda93980fcb3a94e0c109,0x4b04b0a94e0c9bd890f5b383000b8bd,0xe0c0b59d395e0c80ba395e0c5e0c4b00,0x776e0c54949700498014977e96e0c76,0xabdc7f5e001d01dc7f0c7f01dc9c7f07,0x9f9bbd7765abd77b97292e61e10001d8,0x7f5a0f777d7f7d7f549e7f357149d7fe,0xf8dd9d9a9f7f8f7ff7fbb83079b0f77d,0xc19aa59aa08f3b40cbd0bbbdf7f8000,0x9596ddbe0c5f9f9abd5959f9be0c59be,0xc54a4a0e9924ace0c994a01d9901df95,0x92972966292e611293e14a99996ddce0,0x7de0cde0c7f99b2929c0f766319b297f,0x98974a89789794a0e897c0d797898977,0x291290e1b64a798989c0f7ee0cc0d377,0xd77277dd72718b0597dd61818f19d0f,0x9e0f1e8710ddbdfe0c717c0f7ca6dd72,0x9dbd0f0c0159bbd597a0f0c39d92b392,0xc079936d99b0d99a9cbd89f0f1ecb595,0xe0d9f6d000e8ddd98dd6e09999dbd1f0,0x11313566e9600f0f27fe0fd98dd8dd82,0xd09c9e0d09080001951d160831949191,0xe924f0c009e0d093f0c32e009e0d00e0,0x1228f298244f0c295191494923b44344,0xb28f09dd822925f0c01f6b24929ab23,0x424f0c429411f1b91246242924590959,0x2c18add22295f0c2831f222922121f29,0x9591a1a6f0c591b21f0959590950d893,0xc19791939797f0c1939591a596f0c0b,0xb014b0797962b31b32c419397979197f,0x9d32cb958f100700797958f8f0c2e834,0x201d9f0c1adaa01daa52b3137168f0e3,0xf1ad1adaa01daa9f0caaaa1e01d50eaa,0xd91ad3342cd9888f1ad39d93d9093878,0xdd9af0c10a939d9a9039d9cbdd969cbd,0x90952b7909c97909093b253b2bddd9cb,0xebd8b19b32c19bdd2b7909bf0c109000,0xb01191911b00642c40d1941f000ebd83,0x98ffbd19df0c01b1e831198df0c61]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 280 [0x823b46dba21,0x894173442f2de,0x57bbcfd72b61,0x8e70e37cb781e,0x7d7daaa93f9,0x823c39edce1,0x8e70e37c1e61e,0x823b53a479e,0x823b3edb61f,0x7d7daa966cd,0x57ac11cde621,0x7f8c65273a4,0x8df3aaadbfb61,0x81c8d6903a1,0x894285313a81e,0x538c15aa3721e,0x4c62d1fa81e,0x4c62d161657,0x7d833a05ce1,0x8a871d04f7b61,0x894172947b10f,0x89294c320d0d7,0x526071a58d0d9,0x8941733bf6186,0x89478776f281e,0x7d833a0599e,0x8941733bf6140,0x8a871d04f781e,0x8941733bf60ee,0x73d8da02781e,0x8941733bf610f,0x7d7daa5d50f,0x8941733bf60d7,0x7d6795e60d7,0x4b50dcb60d9,0x7d7daa966a3,0x8dae3c24ae1,0x7d66ee6ef2f,0x8941733c2f22f,0x7d7daa96673,0x89294c320d1ff,0x7d66ee6b243,0x3329d2cd1f1,0x88f289744f4,0x72bc101b4,0x7f8c6526ae6,0x749d9e4f6,0x749d9e728,0x72bc09b27,0x253962eae9,0x7d7db428961,0x81c8d6b5c20,0x4fd884de6621,0x81c8d6986e1,0x76a8fe9e0,0x72bc09803,0x49007977a1,0x89428530a1641,0x816d3f4bae1,0x8a8818e45961e,0x7ea85145ce1,0x4c62d161636,0x8942855a470d8,0x538c1502830d9,0x89428530684f9,0x816d3f4b79e,0x7655412f1,0x7ea8514599e,0x89428530684ee,0x4c62d1284ee,0x7d7ea595cd8,0x4c62d1284d9,0x775079d21,0x4c62fb07309,0x4c62d5a49a1,0x7d7daa9672e,0x7d7db01ec9e,0x7d7dd9fd8a0,0x7d66f42c89f,0x89417a6e7821e,0x7d7db1c3e1e,0x7d7daa966d2,0x7d6ec86821f,0x38870bd793cae1,0x3886f93e27c0d8,0x3886f7cfcab0d7,0x38870bd793c79e,0x33ae9ab8ead8,0x33ae9969f4d7,0x33ae9c07e307,0x8477c50dae1,0x894172947d71f,0x7d66ee6d71f,0x4b50353d721,0x8aeb4a76be61e,0x1f528177e61e,0x8a870648330d7,0x1b69224993b0d9,0x7d7db06b8e1,0x8a88a25c08ae1,0x1927ffcc8ae1,0x7f030240ae1,0x1ca3348ae1,0x7ea76b22c20,0x7ea7563361f,0x8a871d045e621,0x190faa51e621,0x72bc09b03,0x840547f8ae1,0x7d7dd43db18,0x7d66ee6cb17,0x4b50353cb19,0x7eb84fd3ceb0d7,0x8941a021aec47,0x7d947b9ec47,0x8941a021aec49,0x4b7dc26ec49,0x7d7daa5d4e7,0x894172947b0eb,0x894172947b0fc,0x525fba3896b31,0x892894c516b3f,0x7d66affcb3f,0x892894c516b43,0x892894c516b54,0x892894c516b31,0x327265d6b31,0x8e89eed8b661e,0x4b54de876d9,0x619a7a4d97b0d9,0x8477c50d79e,0x894172560f05f,0x7d66afff05f,0x4b4ff6cf061,0x7d7d95d4e08,0x4b4ff6d3e09,0x73dbc90348f1,0x7d7db06b59e,0x8a88a25c0879e,0x1927ffcc879e,0x7f03024079e,0x1ca334879e,0x7ea76ae9ad8,0x7ea755fa4d7,0x8a871d04254d9,0x190faa4e54d9,0x72bc0bcce,0x840547f879e,0x7d7d95cf458,0x894172560e457,0x7d66affe457,0x4b4ff6ce459,0x7d7db87e89e,0x73dbb7fe6ad8,0x73dbb6af74d7,0x7d7d95cdc47,0x729277c47,0x7d7d95cdc49,0x44c6d5c49,0x7d7daa5d4eb,0x7d7daa5d4fc,0x4b4ff6ccb31,0x7d66affcb70,0x7d66affcb43,0x7d66affcb54,0x7d66affcb31,0x2de104b31,0x8252397579e,0x4b4ffa76859,0x593cc793d4d9,0x7d7dd43c317,0x7d7dd43c32c,0x4b7dc294fb1,0x7d947bc4fbf,0x7d947bc4fd4,0x7d947bc4fb1,0x5bacccfb1,0x7d827dc1820,0x8252399bc20,0x50972c66309,0x593cca31c309,0x61105486e62f,0x4b50353c371,0x894172947c808,0x894178cbc4a33,0x894172947c823,0x4b50353c7d1,0x892894c52af28,0x892894c52af4b,0x610ee8c431ff,0x58bd2c961f,0x7d66ee6c7df,0x7d66ee6da77,0x8a870648331ff,0x327265eaef1,0x892894c52b388,0x892f613d91203,0x7d6d25b4a1f,0x892894c52b3a3,0x7d66ee6da7b,0x327265eb351,0x7d6b97f081f,0x378bcfce1f1,0x7d7daa9c9a1,0x5264d3a95b821,0x4b503c08821]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 409) (nx := s15_x_6) (decHints s15_P 3310 [0x9791b41fa8f07979051fff0c194b0790,0x51f7919791961f001c519191b1979197,0x101c6b26b2345b34949442101ce9b90b,0x71f001c31b00b8004b0079079396b244,0xf6bab2f902d301c602d4121441079079,0x1b046d8881f02d301c009b9b902d71,0x6d81f501c83a904b830d939501c6946d,0xc079390e793794919794951439e90394,0x80093979c97900800079397991f601,0xc90ebdb8fbb831968f1979079a1f701c,0xbd801c60b511911b0c8f040d19b1f1b0,0x9b1fd1f0c1f0fbd19801c1b1e011b83f,0x52c91d2aa291d2aad8f219f9b971fb92,0xdd2d291d61fb9d2db9901c91d8901c85,0x989d1e0b50e1991d91dd2dcdd901c5d2,0x1b1989dcddc01c51b19791b1919c01c1,0xf8f424d01c54943495448d1e4e92d01c,0x9e1d0f8f393bd79144119d8f41929179,0x2f1f4242e1f8952c0962d793b2194bdd,0xd2924f909f1802f42d01c41b94291246,0x42fe01c591d2221f1fb9b9188be8f4dd,0xa42f21a19f290910df01c6412092edd2,0x1f29f9290ed1afdd1af01c19b9cdd0e1,0x9592a2a011c7a5b02feb91d291ed91d8,0x1c8a12f09f92092f920cd2afdd011c0b,0x495211ce90cd1a1a111c5b9a1f591a11,0x2d7929f24211c44ecd42211c549962c3,0x31b1b039e2d19f411c2e1b0141b19e9e,0x11c01939ba39ba394b0393929f395b5b,0x61d0191439fe980d378f579439bafdd5,0xf6988f52f0b62c4b0061d0ed39f1b000,0x4b1e061d1ed39f04b061d052fd93939,0x1cba390cd811c80bdd39ba811c4b004b,0x6969862fc919cb3cb3640dd62c0e6991,0xebd4e69c4d50f696940d40d0e698072c,0xd892f8696940d40d6969859f696940d,0xf62f30d29298cd07dc919672c692934,0x9598a9f30d29298cd8879f293b59f596,0x8cd32959d0d1e2959b1f8cd82f30d292,0xe40d898940d40d2ed59b9f30d2929b2f,0x9f33b9956d1e3b9919d72fc0d893b991,0x5d2e69282c0e69c2f99c9fc0d89894b6,0x79f30e69b6dc8f6969b6d3dd696937f1,0x35d0c90c90c90c9d9f8b6969c9f37f4b,0xfd4b89f3c900efd92fdb0049fdb00efd,0x7716519731113134966e9d9fdb00c2fe,0x78978975bd789773a7bb749777482c5a,0xd09c9e2f09db0800d2f7897c11c3751d,0x666090d2f09e2f3080509482c0000972,0xdb777897fbdfbd7e9f15a77611101973,0x1cc0d37778d89897893b0bbb7c0d893b,0x9b297c1f7294e66e1f2f99f9f78989c1,0xdb00e2fe2fdb5e00af9b2929f9f76631,0xaf0900f2f740ce2feb31e009e9f0009,0xf3b4443294244e9203f421a2f191af23,0x291aa12af3292403f59a194182492208,0xfd8f3af292959aa293129125d8291baa,0xe0b5197af99d196af3295af2925d54a,0x13faa99d51b191b19499d1999d1b199a,0xb2af0aa56dd9b7269f1b5af278af1b19,0x429424cb299f2aa9af211a59095989f2,0xaf429203f419a9a412924224624492c4,0xbd1f4222929595b430d2929203f30da,0x2c9b342929daf203f5b48baf29294292,0x923fe8feaf292925d82925d59aa29199,0xaa7c72c492c63f9a1843f292933f8290,0x50d99d8b50d450daaeb50daaaa73f99d,0xd2d2d2d50d50d83f99d198b50d50d99d,0xfcafaf20d3b2bdafca27d2dd2d2a2cca,0x93ff93edcacafaf6abb10dcafaffafb2,0x993f5993f2b992c59aaf09590959f9f9,0xab59593ed93f529591a591a5993f2ed5,0x80bf0e3b0bc0d4a2c221cc0d8989221c,0x30e89eb8af221cc0d6a6a890e6a9970f,0x989d7989d9979994a3bf2bf89d7a2c99,0x9f2f99d2f992bfc2f992bf9989d7a2c9,0x9a2c00047f047f191999993ed2bf56a9,0xe09223143492544e9003bf19aa47f3e0,0x50909109124209654454096b24421c50,0x58d792f1d2621c3a2249209a3f24521c,0x39721c721cbb08304ab3f22621c54a79,0x921c641144108a3f39721c80821c30a9,0x2d4bf921c5f991d0902d09b902db902d,0xc579390e7934919495791439e9f9c3f0,0x30d93946db21cbb008307939794bfa21,0x159a3f03972275184046d39c3fb21c88,0x21c790910dca10d20d2702d202d415bf,0x3f597ad21c59d95929295910d10d4edc,0x99a946d99893bcb59594edd21c30959c,0x49316e9699994ede21c37999b3f99b0d,0xf33b2c31e3f2d3f21656bf3b21af4922,0xb1d9d92a2a0398d97bf694b2c3d92ad3,0x91a1ae3f009098bfc90b5f3f2ad97bf8,0xaa4146b2c41941f3f1a098bf0911a090,0xabf29a2aa4aa4249bf2aa441948424aa,0xaf25191494498222e9590e09abf29118,0x449adb2c244af29d0f18804f222131c3,0xc2c199ae99a48cbf249a4af42244d0f4,0x1b191821949193918f19aa40b539a190,0x2c2c9a199a6b29a4baa41b039dbf9a9a,0x29a49a9a1b3b23b201f3918faa4aa424,0xf25af7dd2e23a249225c2c19fbf39ebf,0xed24f12914f1290cf25ed2231c120bdb,0xd296ed10fbf39cbfa904f592936ed696,0xb5dc2c52cf7b5196af3b451cf434f35e,0xc2dc2d179bb2c9dd8b00959c2dc9c2d0,0x71166097af197197393e14e61101b0cf,0xb193949393915316e963cf1954f3944f,0x7744f4cf73a77494b0391d2c1639a191,0x8ed395b5b33985cf74cf7113f721d2c7,0x419395cfd98ed0139398eda94b03954f,0xed519ed4b0790b5193cf9ed19c909419,0x91ba8dca5ed897227b7f59d9397ed099,0x49d12d12d995cf12db0d1e2adbca64f8,0x39d7910d7bd797ed7227aed12d292dbd,0x73d41d41d0cf9941da0d1e1a79bed10d,0x2834f90944142474f643aed41d0920dd,0x1b2aa9d14f3b2c14411cd29274f31292,0x98d2c3b8d5934f0091cd09b2924f1401,0xcf3d96cf5984f8bd2a43d74f7a29329d,0xcf3d943ded2cd97b64f74f342974f087,0x39d92b4b094f3598bd0392aa9d4b2c7,0xbaf3f60dea59a4f026db4f2b4b05959d,0x95143b411cfaed60d9b29fcd65d0e60d,0x9060c510959098cf060c098a098b50e0,0xc29af22266611109595b1b02cf7bbed0,0xf29d92a9cf29d4f21c4f29cf261281e2,0x9ced2a7bfd97b10e2ad959d97bfd9ac,0x772ced1a8bf090911e1a09c4f098bf0e,0xb31c0e09dedcaa31c771ca210d7a31c7,0x29ab22259dedb31c0091b31c59091a09,0xddd1b9222644148b0ab2c31c29443b44,0x50d4423f29be2c448e4f22131c2eaf22,0xa29baf4148bcf29a423f42249ace2c24,0x129222f2ddd31f9a9a8fe2c9a69a3b4a,0x9acaf4aa4aa424aa888ccf9a195bf50d,0x9a4dcf50d26f2c238f50d5f2c1e9a29a,0xbccf233f220d2ca2e288ecf50df4f20e,0x6ed5915f1290df29105f2fcf231c2125,0x5f29fcf6ed291595b3bbcf2ae4f6ed7a,0xdf91df0945f59094f2c43f3b40935f12,0x5fc2dc2d11aae2caddc2d8ac2d5909ee,0x6611090b53f732f7832c4e65e11cd1b0,0x3f50d2903c48f6665911165f098855f7,0x4df755f4cf1e728884df615b9a9adcf6,0xd5df292df9b2918fed4cf77183f10d2,0x7b18ed59d92ad93df8edd9d950d29d95,0x91a0965f9ed0e094094090bfed8ed39,0x21b92292226441885f9ed190919ed75f,0xe31c212ca220d10d3e2f96df22d31c52,0x96dfedd597af31c59d92959ab210d7df,0x8b10da5fca20d272a259597dff31c015,0xf2a2a0fd12da9294edca12dcafcfca0e,0x12d2bfed12d12d4e2acab5fca12dca8d,0xd271a281fd12d12da92a1b2ab92a12d,0x10d3ed10d41d10d85f0e1a9df10d41d2,0xdf10d41d10da13c10d1a1a1fd41d7909,0xaf91ab95b41d41d05fded41d41d4e1aa,0xfd4f090ed22aa9d6412b0fd41d41d0a1,0x1bdf1b2aa9d3b929592a29a9d2a30d0d,0x5f3f9592929c5fc5f15f09ab20ed1b64,0xd25f5959bdf59859090e59095929a5fc,0x92ad9141cd90fd60d029fcd5960d5960,0x13cd96b8df141c29129141c59292959d,0xa59a9d2a30dacfd5f0e29591eda9d7ae,0xd5f2929591ed597a59d9e5f2aa9d31b2,0xd5929d59295959b5fc5f32959c5f2929,0xd009590cd5960d60d5995f59592a5960,0x960d59d13cfcd5960d59cdf0e591fd60,0xdf95929590e60dfcdced60d60d59e5f5,0x959b9d6b9db9d4135f2fd1b60d60d060,0x9341c1e09f929599dfb9d5295909ab25,0xff9095ba13c341c09194341ceed091a0,0xdfb9d5f91a5959b9d59b9db9deed0945,0xdf823b991e24a792272ddf3a2495959a,0x9541c61d61d79db72993a9949edf892d,0x94b99790e99799989a5f541c34a99898,0x90fdb2d0a9d8d99b2d99ba99ba99edf9,0xb1df5f0e89fdf99323c69dddfb0db1da,0x3b9969d99b0d99a906f64fddf825ed99,0x4b3b9999b5f541c33b9961d8989f5f89,0x9979d99b2d99baba999916f99b2d99ba,0x2d99ba823c99b2d99ba0e991fdb2d079,0xb2d0ba0a999b99b2db2d2eba9906f99b,0xfd53bf277897773a73a74972fdaedb2d,0xb72993fd3a3fde2d49e2de2d4a16f77f,0xd7906d4a4a794a3b999df3fd56a9979d,0x3c7edbedffd57dad99ffda0dffda0d06,0xdad99993fd993fde2d79e2de2d4a7982,0x22d4000402042422d5b9999adf3fd54a,0xfd016d7953d4fdc9005c2c923c080024,0x941ca23c0a1d0edf1cd4fdc2d3016d04,0xd5fdc9000580db41c046d3a9a41ca23c,0xbabdf5fd0a3ba00ba5fdbadb0ba0953,0x6f022d036f0010f26f22d22d026fb1d0,0x82e010f7ad002e22d7e0323c84f22d04,0xa9b1da9a9b1d00fdf10f0b8d2c22d22d,0xc214f00b1dd41cb1d6952fd90b36f9bd,0xe41c52f1e092de41c00066fb1d7cfd41,0x133c00033c3d946f0f5f94fe41c024f0,0xa4f4fd034f34fd66f00ba34d4fdea008,0x9f41ca9a41ca956f333c941c333c006f,0xa41c1039a935dd4ba41cd969d938d98d,0x9bd0092d151c000b41c0433c051cd9d9,0x2e061dd5f151c061d061d151c61dbb00,0xfd0ba3ba5fdbadb0066f433c34d5fdea,0x80393976f03900f395b39bb830bae5f5,0xf803986f00f39ea39ea3e016f39d900f,0xc197114947354966e96e9823c39b4f00,0xcc9da19da0b519251cc9da76f71769a2,0x3c251c106d09733c050a06d251cc9251,0x86f06d8cf83]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (s15_d_7_0 ++ s15_d_7_1)
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append s15_l_7_0 s15_l_7_1)
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 446 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 280 [0x89417295409c1,0x8da888975f109,0x8184251cae1,0x894172953d771,0x7d7daa99bb1,0xbaa400493d7109,0x8941729561149,0x8ad23f1a27109,0x89417295875c9,0x2ff79715997109,0x89428530a2109,0x3886f93b8d7109,0x894172953a214,0x7d7daa96654,0x894172953a1de,0x7d7dab1c5de,0x894172953a1df,0x7d66ef2a1df,0x894172953a1e1,0x4b5035fa1e1,0x72bc0bbb4,0x7eec07a7339,0x89417295877f9,0x8941733c2ff39,0x894172956065e,0x7d7dab42a5e,0x7d7dd521660,0x4b503620661,0x8ad23f1a27569,0x2bdb22bb2af1,0x8ad23f1d11121,0x7d7dad81121,0x8ad23f1abfb61,0x38871022aafae1,0x8ad4d7379cae1,0x8015c80cae1,0x7eec1c6f79e,0x7eec1c95c20,0x7eec07a661f,0x7d7daa96660,0x8ad23f1a26621,0x1dc1cbae6621,0x894172958a071,0x8941729593aa9,0x8e3eccc2ef569,0x820d8802ae1,0x2bd82fc3f569,0x894173b9cc569,0x8941733c30169,0x4b50dcf0169,0x89428530a2569,0x8941729586b0f,0x7d7daa9664f,0x8941729586ade,0x7d7dab68ede,0x7d7dd547ae0,0x8941729586adf,0x7d66ef76adf,0x4b503646ae1,0x7d7db032221,0x2bd83f750ce1,0x7b7c16ce1,0x2bdb0dca979e,0x2bdb0dccfc20,0x2bdb0c7e061f,0x7d84c7c9ee1,0x894173b9cb61e,0x7d7daba259e,0x4b515a8b621,0x8941733c327b1,0x89447cf130b61,0x7d80723b0e1,0x894173442f621,0x8e70e37cb7b61,0x823b53a4ae1,0x894285313ab61,0x4c62d1fab61,0x8941733c2f21e,0x7d7dab2f81e,0x8941733c2f257,0x7d7daa96657,0x8941733c2f21f,0x7d67961f21f,0x4b50dcef221,0x749d9e4f4,0x81c8d68fae1,0x76a8feaf1,0x89428530a161e,0x7d7ea5a899e,0x7d7ea5cee20,0x4c62d161621,0x7d7daa9ba51,0x7d7db1c4161,0x3886f93b8d661e,0x33ae9aba179e,0x33ae9abc7c20,0x33ae996d861f,0x7d7daa96641,0x8a871d045e61e,0x7ea76afcae1,0x7d7daa96636,0x7eb8513f91661e,0x7d7dd43c0d8,0x894172947b0d7,0x7d66ee6b0d7,0x894172947b0d9,0x4b50353b0d9,0x7d7daa5d4f9,0x7d7daa5d540]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 446) (nx := s15_x_7) (decHints s15_P 4427 [0x7f5a2404a6d5a4da4267f690ad467f3a,0x4947770ba6d5a473a7794d04d5a24446,0xa7fafa794d13d7d4d77794d703d49771,0x4d37497723d5afa770e94d7e994d94d5,0x794d94d5788f4d5a7fa497fa77fafa7e,0x42ad4266d466d3a887cd762d5afa7e1d,0x466d66de9483ad244466d24f6dda414d,0xa415d42407d5b34da1966d6b200d866d,0xd3900d245d435d466d66d1b3b23b239d,0x4977149477f6dda47073a77c982d1972,0x1c3a851c67da37d777751c727d75a17d,0xa44949440423d5a4349449334247d485,0x5d7313a66655d5a2444851c5a25a121d,0xa951c643d124d7176157d49715a11101,0xd44949445544e4d04954900d442951c3,0x15da7013a666875d2444951c2da12165,0x96f691da92d717616ad15a67d497da2e,0xa335a7ad5a733496f96f34d5a96f3a6a,0x496a496a67d5a9cd5a146a6a5517d195,0xa8b51c6997d5a5a6a877d96fda5a6a6a,0xa5a4990d147909557a7d84539f4d3da3,0x471144949443adada85d90d8b7db51cd,0x49b94c9d4e9788ad24c9d24747427447,0x9241ec9d2b9b97454aad79ad4371d7d2,0x92b94c9dc9d4942b77d2b92b97474b9b,0x474616664141491114949163a88895db,0x641414941149b9461863d24614141117,0x745d4e1d7294e51c6e51c62b96e51c76,0x88f7db92b94e51c64912b87d2b92b9f9,0xa932d69da54d498b1437318d45a5a3a8,0x9a924d5aa9a903962d5ad4d335a32d5a,0xd35a8ccd5a32d64da94b95d32d85d5aa,0x2d32d0ea91e32d6932d5a38da9a95adc,0xad32d32d490ea92b75d0ea902b4b3ad3,0xa14ecd70b54511d3a8b5da9a91b1b4b8,0xa82d193bd6d0da11d0a11dc958dda490,0x5d0a4b44ddbda97d0a0ada53d790955d,0xdc911dd5d9b0a0a78dda8c5d5dadbdab,0x1b55d0e0a8b13d004d11d11d0e0a1e11,0x694b64d0a0a2b0b5bacd11d11d490e0a,0x8d330cb3393de5dbb074d3393d47d6fd,0x611333c8d833b8d93d0dd69898d33308,0x21133661dad10e8d1d8d2e12e3661166,0x5883882161c674d0161c626d01116d,0x2440161c0200101230f04824580000d2,0x90097f798383a3d261c688d0261c3a00,0xad0261c80d3e833020e8d14580d00494,0x61698d4660143314121d416100a3d39e,0x921d461fad29246292141e14094b9244,0x2962461c6a8d29461c29664129411412,0x92ead22929f929294b9b9292294461c6,0x3da3d21bd5929290bd2294461c6310e2,0xd893a2a3d2a3da3d22240f89a3d2492a,0x6d894a89892cadcad8989cad2b8d89ca,0xd9989890bd2892cadcad820e3b992891,0xd0a0a3e02e84dc8d084d0c97e080001d,0x1dd20f0bfad0084d84d32e026d020f55,0xd1096519f8d12bd1101093715d11e600,0x1e131000110011001166112e609182d,0x315a113111e61100110036d766131311,0x1c7e961650f1a7f771614bd111703bd7,0xbd1d8d5a11731497561c6561c67fa656,0x61c63dd5a7fafa7fa57860ffa749fa12,0x661c3afa661c6884dd5afa770f75bd15,0xa11793b3bd1949d30f8d0e8d139d115d,0x8879dfa859d661c58bd197bd80d0749f,0x9330abd093dd15dd009833060969761c,0x1e600093bbd09761c55142d0095a0f00,0x16111090937bd14bd73bd11131310161,0x676d09e9676d676d76d616091098e7f,0x1951d00112b308f315191dad0157d76d,0xdd176d6a0f0042d093008bd19490919d,0x1131e132e1b22c018f19d0f0c0f51d6,0x116dd19b29759d115bd17296611612e6,0x97fa777fafa7e0f0911dbd297dd76631,0x16d890ed9d73ad9dd9d897d9dfa7fa74,0x7dd7d9dd9d374a72b8bbd8936d72dd89,0x697fdcb3311f3e311f3338828f7f0f89,0x7f0009da1d24d0697fd7fd69697fd7fd,0xddbdd97fdcb33002bb0f079da9a1d5ba,0x21d114911131161e9131f021fd9f0fa1,0x66319b2979bd7291e1291e14e6115111,0x80883701000c1d638f0921f2928f711,0x900090f0929d00009000c1d09c9c1d11,0xe0d00900c1d009001f09c1d580b22c00,0x1d09c9c1dc1d00ec1d09c1dadd098000,0xc1dc1d300a096b50fe0d0026d00943dc,0x2d61c4d61c638f0931f09dde0de0f09,0xc087f6196b2444d61c191948400d244b,0x87f1b000932c042400d200287f69832,0xb009154932c04093909642d094b00244,0x2d0942d09093948f090942d519196b24,0x90930f00965d03942d09e93942d00e4,0x9058f00394909b32c39f1d000093095,0x42c0978f068ff1dd32c0942d42d3076d,0xe5242c5201e1090024552e6116688f00,0xde61c6e61c3a5541f0bdd211342c4661,0xc04b0281e01083304939642c00933000,0x19451900d86d686d3a0000d098f39e61,0x4b05551f19144b04949191949491900d,0x1986d286d0b53900d19a8f1986d50b55,0xd219494900d191986d6b200d00d86d,0xd2391b19f8d22271f161f193980d1949,0x6f69b8f3900d2a1f1991f281f1986d86,0x2b376d02b3306a0b5a6fb1f0a6f6a6fa,0xc1f19a6f551b000d020580c8f01058f0,0x9d191940942420941144042554468008,0x2c4309494d8f25f94e9d4e909196b24e,0x94240919e9d6b2e9de9d0941e8f1955,0xd4e9de9d54093b281f3b239f9342c094,0x665111414155161e1f19952c39f8f2cd,0x1415f946109f1f24621e141409424616,0x4b9245d4096b6f62b6f6b6f096654114,0xcdd4b6f65109c1f22ba8f28bd32c9b29,0x200d22200d249200d00d2ddd098802f2,0x22b48f8924a1ef9d2f9df9d3a200d00d,0xb02f2f8f2f9df9d524ad1f4abdd4a2dd,0x1dd1dab80019f14383edd400642f4a82,0x3983d00009d078f05b330a939d1d0d,0x1ed00ed30fdd4b0d1d01b12f39d1d,0x41f083d75da983d72d4b0394ed1d5b4b,0x32f83d1b0b952c39d1dd1d800b8f4b0,0xc6fc909c9c6f09c9c92e5155511e50cd,0x900953d88f09000a0982d19c6fc9c6f,0x60cd042ff5dddd09e1f19c6fc955f5d0,0x71149755671c67671cb3d66671c7e961,0x6529f1e57055495962c7305242c51011,0xfc9d6fc955d62c0b3d752f7b62c1671c,0x529f8be001d67d555d6f0c900c9d6fd6,0x1c971c616581e072f01d62faad6fc92e,0x72c1971c633553335533316ad5533397,0x975911614e64e159f3e1553349fde0c0,0xf7665111072c12910962ff911b62c17f,0x497797b3d777b3db3d711f90992f5982,0x4a36d7994a73a4a794aa71cdb71bb3d7,0x1ca71c574a749f4a894a7972f4a4abdd,0xd98fd30672cae04a74a79a2f9982f7a7,0x8000d62c1e041f0d992d00bb0000e8fd,0x311e916661111e0a2fcbd92fd98fd8fd,0x334949330fa333491fa1e11e31fa1663,0x4331c3d3a79f83311fa71166335169f1,0x4b9c3d6c3dc3d03999f292349b989f29,0xd29b929b295998f0e292b9b912912929,0x29b9b9c72c29129c3dc3da9f29b929c3,0xe2959c3d29290eb9c3d29629598b2f29,0x929b9b92929c3dc3d49b90e292eb9f90,0xe00e0ae6f0c90e6fe6f4e082e02ed592,0xa002ba9fe6fe6f49000a1e00a0a79f2,0x19c2f19c9f4b000de71c19e71c3a000a,0xf71c193900d19282c19e71c193b21b19,0x9f71f1961f39d79c2f19c9f793a79796,0xf71cd2f549497979482c07909749579d,0xe1b3d11e611e9166611179f9f0e79e9f,0x2f5149491e133117797b3d49151151f3,0x4af0ebd3a3af0981af11b3d71166098f,0x7af0191b0d9f196af05af06aebd69,0x979397939793a79794b006a1b013febd,0x2cd54949798af194b079495797af0193,0x92cd07990d90d2cd2cd79793979799af,0x39179492c3949d07990d0392cd79e93,0x4990d790aaf80d0007949795797990d0,0xaf0992c79daf090d798baf2cd2cd3049,0x33f0f2f0b519d3d23f0d3d3a6ad3d69e,0xe80490490aaf02b34904933051b043f0,0xe6ad3dd3d19d3dd3d8006a1953fd3d2,0xe80d06a6a2bd2f19d3d80d080d80d0,0x6a496a080d8af4b0496a491b080d80d,0xa80d080d06a6a83f19863fd3dd3d6a6a,0xd71d552193ed049b92a2c794119171d3,0x259deadb9b91e9f145d282c4b971d671,0xd80bfb94a2c71d63f092baf29f92ba8f,0x671dc3ff988a3fb9b983bf17a2c71d71,0xf2eb92b9af2913ff90e71d0eb971d71d,0x3ff986bfb9b985bf71d71d49b9f90b53,0x79197979194949191b055191979193ae,0xcd19e9791939795bf3cd191979791919,0xcd490a194b2c2b37954a791193b2c793,0x1f1969d39790a79193cd39790a0a3cd3,0x3cd3cd49197983f190a0a7919793979a,0xbf1b006b2c03a0a19f3f390a799b4a2c,0x79d01af39a4d0a9a4dab580049a93839,0xa9396bfa4d080d1e0a90daf05b33039,0xb39a4da4d80d000a930bbf4b0abf0a4d,0x8f39a9a92bf9f72d4b0390ea9a4da4d5,0x4f0a9a9f3f39ab0bfa4da4d4900a900b,0xc9581c79c9c9581cc955549555494e50,0x790090f0790a3af7982d19581cc9790a,0x4f00a790a19ab1bf581cc9495790eaf,0x23f40dcb2ccb330b1fbb2ccb3340d34d,0x1dbf00c2ccb33fb2c40d8db2c0cb1e30,0x3311c8f12e3119cd16611e9133666116,0x133ebf711665176d15e3033f4912c2c1,0x3043f15c2c33061633681c681c6fbf01,0xd0d6914f00cf1335edfbd681c6108f2e,0x5dc2c19aa2cf291cf334f2943316a24f,0x29294d2d87dd0dd0ddb2c29d0d60ed0d,0x2963f29b92922962ff9aac1f1e291291,0x29129d2d3cfd0dd0d54f292944fd0d9b,0xd296290ed0df9887ed29295cf291d2c,0x9b929b90e29d0df9d0dd0d2929cbf29d,0x9bedd2dd0dd0d329f92929f90b53f0e2,0xd56d3e6a8d2c896a6a493e6a1cdf91e2,0x56d4a56d56d8989fb2c8956d893a8956,0x6a4a898972f4ad1f0e895ed89ebf0e89,0x56cf554cd5584f4a1e896b44f56d56d3,0xdbf04cd0c9c94cd4cdc94cdc9055802e,0xa00a3e014f0fbf00089d97d4cd0c9,0x881c09e9c91e084f89d6b54f4cdc9380,0x2d0930492a7d455881cc92881cc909c9,0x4881cc92e5205555dd090981c2435554,0x1c79e9c9a81cc955ed2c0a4f294f47cf,0xd07990d179a7d3b55a81cc97990dc9a8,0x95580d1e590d7983549590d7949055ab,0xe3dab552e2c090d791e2c798b4fa81cc,0xc7d096e3d09e3d55410915099cf37909,0xc4fe3d9b292b4f109194f0940e9b2909,0xee3df90910e09acf0902d09e3d0e098,0x98cff909f902d29f9096f909f9e3d29,0xf909ded29ced02de3de3d309f92929b9,0xd79490e7990d7990d7990d90d79f909,0x94abbd894a793a4a794af6f89f6ff6f9,0x891bc4ff6ff6f3794a89894a79a4f4a7,0xcd81c69d81cbb81e384e34a794a79e4f,0x2e2c2e0ed2c00046d85d0069bb069d81,0x91161e911e0e4f46d1bd4fd81ccb3300,0x924f2b9b92b95e15e6115111ae2c1314,0x61641e14161bcf098be2cb9211664910,0xf2c2648ee2c41cf422142941e141466,0x12941421d621d4e9621d6221d616ccf4,0xcf2923ed4942f2c2299f2959f1429341,0xcf34f4f29dcf221d121d654888eb9cf2,0x14e611fcf13149111511bf2c611e918e,0x90df3905f711665109dc2c197197395e,0x22b6f41e1414146661611141416115f1,0xb92b92b92b9b92b9249240925f264294,0x20d720d24a205f7dcf289720d23a7b92,0x20d20d12c4f44f82f702f27dd70bd22e,0xdf22df112955f429296343112988835f,0xe7a039f4f290f2c3329a9be2c7a69093,0x1b2a295912fdbd29d90e1b2af7d7a290,0xf29298903c297a32921fd95b35f7ad4f,0xdfd9a92ace2cd97a7a69d929c03c295d,0x2fd91bf1f2ad91b63d3e7ad97a7a00b0,0xb6e9d40b51589b45f2a7a7a11b2a0bf9,0x9ecf079098ac985f092091109f94092,0xdd0e09590973d098a8a098b550915f19,0xe1f095098b1df8a0954f091bff90909d,0x98a8ac9096df091a0995f09f9098a09,0x92ba2d3e8a098a8a7bccf0090a1abcf,0xb2beed1a8a8a1091aa9fe0f090bfad1a,0xb92b95e61e1b91e1f91117df11161114,0x11161118df098a5fb92661e1093cf2b9,0x31119b297a3f7294e611293e1f9111b9,0x1fd9b2929b5f766]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 280 [0x7ea76afc79e,0x7d7daa5d4ee,0x73dbb7ff979e,0x72bbf6ad8,0x7d7daa5d4d7,0x72a7074d7,0x7d7daa5d4d9,0x44db654d9,0x7d7dd43c307,0x72d0e6307,0x7d7dd43c309,0x450544309,0x7d7daa9662f,0x7d7daa96633,0x7d7daa96644,0x4b50353b1f1,0x7d66ee6b1ff,0x7d66ee6b203,0x7d66ee6b214,0x7d66ee6b1f1,0x2e1f731f1,0x7d7daed99a1,0x82523975ae1,0x4b54dec0821,0x593cc7976621]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 446) (nx := s15_x_7) (decHints s15_P 1016 [0x21d621d46621d6221d62fd4129114161,0x888a13cacf7ed292b3fb949df22b2f29,0x1e18e5f55f4d5f29e13c221d621d1f94,0x74bf7b9f4e6f95e1323c111b9111edf6,0x12fd41416116f0988fdf7661e109864f,0x22c3ff9259f9466096e81c62e81c6f91,0x59923c2e81c651f9429f909f9b94823c,0xd3b4b6bb5f20d20d6eb9f94f909a23c,0x12988826f20d20d49b970db9fbbed1e2,0x5f7a7a2929033c29b92966f0e2960e29,0xe29597a7a0e290e7a594bd5f0e1b2aa,0x133c5926f2a7a7a329ded0e29596bf2a,0xb06f2a0fd7a7a29433c29333c297a298,0x987b36f2a7a7a37a70d1b2ad3f2e7a2,0x9733cf92909b9f9f9098af9609cdd091,0x8af98590e8af90916f09e5f091a098a0,0xa8b509f9091cdf9f909e3ff91a59f909,0xa933cf91af98af9833cf976f5946f1a8,0x8b58a70df91a2ed2e8a8b1fd1a8df8a8,0x9a33c0e893a89a9a949a93b1b56f1a8a,0x9b0db0d0e89b0db0d8e4b8989b33c0e8,0x35fb0db0d3a9e4f0e3b9922ff0f0e3b9,0x4b89e33c89d33c89b0da9a9c33c9926f,0x36f45fb0db0d3a949a9a2f32f1eb0d4e,0x143c4a4a79a0d4a3a790a7949798f33c,0xa790a790a790a790a0a79243c4a8979,0xa7942f4a01f994a79a0d4a4b99a0da0d,0xaf33c9946f1dfa0da0d5794a7984f4a4,0x1dd1ea0d4e0a443c4a343c4aa0d4a0a0,0x3de9692bcb56feeda0da0d59b490a9dd,0xf3dab55543c0edd4311f349218d4f3df,0x3306b2c33300411f338240cb382f3d69,0x4de969643c833a33c255f4f3d6921d43,0xab809bf943c49a931843c18d743cb4db,0x33019f3330ea90cb33a9b4da96969b4d,0x833a9a966f2dfb4d6949a933300a9a93,0x996dcb3834909bf010edd000e969a43c,0x3083330833361d54d06996d3396d96d6,0xe0800833b33c61d033c3df96dab80833,0xa64dea0002eea00a43c000643c000c9a,0x9c33cba133c65feaea30ba00031f000b,0x43c0fddc43ca9b1d28db43cf3df3d696,0x3df3d69f3dcb3053c33f43c3e3e43c0d,0x3dcb33f4f153c0abf000edb1ddcd069f,0x353cb4db4d6969253c0d33cb1d8903cf,0xdcb3753c2e3f43c33300bbf88453c28d,0xa9a900a901ed0ea9069a9b4da96969b4,0xdd0006969853c0a9a9333c5dfb4dcb33,0x6996dcb1e3753c33053c1e300bbf000f,0x33cc03c96dcb333e061d38d06996d96d,0xe0a9000953c000ea0bb832e0e33c61d4,0xaea800004f0000cd0bab5d00ea02eea7,0x53c01bba0a53c0ea000f33cba76f75fe,0xba86ffedeaea8830ba48d2eea0853c02,0x1b53c155151e1552e611e91e9111043c,0x53c0143c71e16656cf55570515113149,0x55f2d0e9c9f2d0c9f2df2dc9f2dc9559,0xff2dc9305580555493e05513e0e2d58d,0x89fdc9c909c99e53000243ce2d733c85,0x98c53c0900978d9fdc99fd9fdc99fd19,0xd15f1995f099fdc95506d0add1b000a1,0x2d0c9f2df2dc9f2dc96e5a53c0343c06,0x2dc9550a3e0add3e0e2dd5df2d0c9c9f,0x1e0443ce2d933c6dff]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (s15_d_8_0 ++ s15_d_8_1)
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append s15_l_8_0 s15_l_8_1)
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 134 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 280 [0x7d7daa97109,0x7d7daa97339,0x7eec1c6fae1,0x7d7daa97569,0x2bdb0dca9ae1,0x7d7daba28e1,0x7d7dab2fb61,0x7d7ea5a8ce1,0x33ae9aba1ae1,0x7d7daa9661e,0x72bc0979e,0x72bc2fc20,0x7d7daa9661f,0x72a74061f,0x7d7daa96621,0x44db9e621]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 134) (nx := s15_x_8) (decHints s15_P 675 [0x38bafd3aafd3a0e49afd3aafdafde93a,0xdafd3a805d1e4988813d0e4958888a6d,0x96fd694ad36fd3e93888e6d4949888e1,0x7d3a3d13d533349491e30cb336fd6fd6,0x2da3d845d336fdcb333035d333015d30,0xbbfd6bfd1e96bfd3bfdbfd61617d8338,0x4d3fa57d491847dfa337d127d307d31e,0x952d886ad167d353dfa75d1bfd651882,0xde4d877d39cd4900d03d7ad57e52de,0xd52d52d585d58b7d00da7d597d54b15d,0x91c6991c991c61644d588aad00d8888a,0xa5d555b3d0597d537d101f4d55e95559,0x8db3df7d1991c655a2d535563d5495,0x33303a330e49a91c3e93a91c3a1e573d,0xda91c3a3332e4953330a7d3334949bcd,0x4907f07fe93a07f3a64d833494933818,0x8eb7b35d4949828d03dccd53a07f3a0e,0x949888c5d07f3a58ecd2e498b5d338d5,0x8d35cd3e935cd5cd695cd6988d5874d4,0x85d3330dd3a8d3336acb5cd5695cd339,0x8b8d5cdab53358ecd3334934933363d5,0x55517f317f17fc917fc9e8d51e3d8d6a,0x16d55590d355dad55524d390dc6d55e9,0x6e911e5ead397f90d826d17fc9533495,0x670d170d65840f180bd3149b9fad170d,0x8fb75d1845db9187cd70d670d670d70d,0xd88882bdb970d64bb8db9c5db92bf7d1,0xdb968db954d4e70d8884bdb93bd70d70,0x1c3a6e49888819db970d70de970d4bc8,0xb494bd8d6baad9b82de91c3ae91c3ae9,0x8bd3337bd333e938883b8b2bde91c3a1,0xd06981d33381d81d6981dcb3359d3493,0xd69ead333074da9333095d67d333a9e6,0x390f39bd379d381d69d029da98bf8d81,0x2dd81d81de93a9e5d5be7da92ad4e81d,0xd53549555a0f555f0d5e9588b6bda98b,0xaf6d55f0d5f0dc9f0df0dc9f0dc9bb,0x9df0dc955e8d55588d50a05544d592d,0xd4ef0db0f50a5e7f5f0d55dd039d0a8b,0x9d0a8b36df0df0de950a64dcb17d0a3a,0x3b2b4]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 16 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 280 [0x72bc09ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 16) (nx := s15_x_9) (decHints s15_P 24 [0xde9e9823d4913d498888a6d490ad6ee9,0x8888c6d498f4]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 3940696345848490
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,16,24),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (1085102592571150095,11,[1,0,4,5,3]) := mkSliceA (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(1085102592571150095,11,[1,0,4,5,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[1,15,19,20,22,24,30,31,33,49,50],[0,14,16,17,29,34,37,41,47,48,53,54,57,58])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32768,524288,1048576,4194304,16777216,1073741824,2147483648,8589934592,562949953421312,1125899906842624]
def s16_QM : List Nat := [1,16384,65536,131072,536870912,17179869184,137438953472,2199023255552,140737488355328,281474976710656,9007199254740992,18014398509481984,144115188075855872,288230376151711744]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 280 [0x1b4bd4a5b1ae1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1cfe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 3940696345848490
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.L_lib_25126

theorem PEqualNP.Outside.L_lib_25126 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3940696345848490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25126.lower 11 h
  omega
