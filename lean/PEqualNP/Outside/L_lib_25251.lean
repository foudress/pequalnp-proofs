import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25251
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0x3333333333333333,0xaa00aa00aa00aa00,0x5555555555555555,0xffff0000ffff,0xaaaa0000aaaa0000,0xf0f0f0f0f0f0f0f,0xf000f000f000f000,0xcccc0000cccc0000,0xa0a0a0a0a0a0a0a0,0xa000a000a000a000,0xeeeecccceeeecccc],[0xff00ff00ff00ff,0x55ff55ff55ff55ff,0x3030303030303030,0xeeeeeeeeeeeeeeee,0x5555ffff5555ffff,0xffffccccffffcccc,0xeecceecceecceecc,0xfff0fff0fff0fff,0x8888888888888888,0xeeee0000eeee0000,0xf0f00000f0f00000,0xee00ee00ee00ee00,0x1111333311113333,0xc0c0c0c0c0c0c0c0,0xecececececececec,0x2222222222222222],[0xaaaa8888aaaa8888,0xa0a00000a0a00000,0xcc00cc00cc00cc00,0xffff3333ffff3333,0xdddddddddddddddd,0x1111ffff1111ffff,0xececccccececcccc,0x50f050f050f050f0,0xfcccfcccfcccfccc,0x5f5f5f5f5f5f5f5f,0xfafafafafafafafa,0xffffaa00ffffaa00,0x4444cccc4444cccc,0xe0e0e0e0e0e0e0e0,0xf555f555f555f555,0xaaaaffffaaaaffff],[0x3333000033330000,0xccccffffccccffff,0xbbbb3333bbbb3333,0x3333ffff3333ffff,0xffff3030ffff3030,0xec00ec00ec00ec00,0x11ff11ff11ff11ff,0xffccffccffccffcc,0xfcfcfcfcfcfcfcfc,0x5fff5fff5fff5fff,0xeecc0000eecc0000,0xeccceccceccceccc,0xaa000000aa000000,0xeaeaeaeaeaeaeaea,0xfaaafaaafaaafaaa,0xaaa0aaa0aaa0aaa],[0xecec0000ecec0000,0xaaaa2222aaaa2222,0xf0f03030f0f03030,0xaa00ffffaa00ffff,0x8080808080808080,0x1133113311331133,0xffaaffaaffaaffaa,0x55ff000055ff0000,0xf0000000f0000000,0xbabababababababa,0xbaba3030baba3030,0xeecccccceecccccc,0x5050f0f05050f0f0,0x8888000088880000,0xe000e000e000e000,0xeeccaa00eeccaa00],[0x8800880088008800,0x7777777777777777,0x5050505050505050,0xfcfcccccfcfccccc,0xfffff000fffff000,0xf0fffff0f0fffff,0xaaaaa000aaaaa000,0x33ff33ff33ff33ff,0xfff0fff0fff0fff0,0xffffa0a0ffffa0a0,0xe0e0c0c0e0e0c0c0,0xbb33bb33bb33bb33,0xaaa0aaa0aaa0aaa0,0xaaffaaffaaffaaff,0x5500550055005500,0x1313333313133333],[0xe0e00000e0e00000,0xc000c000c000c000,0x2020202020202020,0xa0a0ffffa0a0ffff,0xffffaaaaffffaaaa,0xb0b0b0b0b0b0b0b0,0x44cc44cc44cc44cc,0xafafafafafafafaf,0xcccc8800cccc8800,0x5555777755557777,0xffff5555ffff5555,0xbbbbbbbbbbbbbbbb,0xf5f5f5f5f5f5f5f5,0xe0c0e0c0e0c0e0c0,0xcfcfcfcfcfcfcfcf,0x3300330033003300],[0xa000ffffa000ffff,0xf0f0c0c0f0f0c0c0,0xeeeeaaaaeeeeaaaa,0xdddd0000dddd0000,0xd5d5d5d5d5d5d5d5,0xcf00cf00cf00cf00,0x1111111111111111,0xccffccffccffccff,0xffffa000ffffa000,0x3030ffff3030ffff,0xfccc0000fccc0000,0x4f4f4f4f4f4f4f4f,0xfa00fa00fa00fa00,0xeac0eac0eac0eac0,0xd0d0d0d0d0d0d0d0,0x1133333311333333],[0xee00aa00ee00aa00,0xececa0a0ececa0a0,0x2222000022220000,0x2200220022002200,0x3030000030300000,0xdddd5555dddd5555,0xff33ff33ff33ff33,0x3f3f3f3f3f3f3f3f,0xfc00fc00fc00fc00,0xeeaaeeaaeeaaeeaa,0xcccc0000cccc,0xeccc0000eccc0000,0xeccca000eccca000,0xb030b030b030b030,0xa000ff00a000ff00,0x7070707070707070],[0xf333f333f333f333,0xff003300ff003300,0xaa00ff00aa00ff00,0xeaeac0c0eaeac0c0,0xcccc8888cccc8888,0xc0c00000c0c00000,0x1515151515151515,0xf0c0f0c0f0c0f0c0,0xf0a0f0a0f0a0f0a0,0xff55ff55ff55ff55,0x4444444444444444,0x1010f0f01010f0f0,0xaa002200aa002200,0xff55ff00ff55ff,0x3030f0f03030f0f0,0xd555d555d555d555],[0xf0003000f0003000,0xb000b000b000b000,0xddddffffddddffff,0xb3b3b3b3b3b3b3b3,0x5f5f00005f5f0000,0xff00aa00ff00aa00,0xfaaa0000faaa0000,0xfcccccccfccccccc,0xf000fffff000ffff,0x2a2a2a2a2a2a2a2a,0x555f555f555f555f,0xf050f050f050f050,0xff30ff30ff30ff30,0x30ff30ff30ff30ff,0xea00ea00ea00ea00,0xa8a8a8a8a8a8a8a8],[0xaa88aa88aa88aa88,0xff0fff0fff0fff0f,0xf0fff0fff0fff0ff,0x10f010f010f010f0,0xb3b33333b3b33333,0xb333b333b333b333,0x7575757575757575,0xf0fcfcf0f0fcfcf,0x55555fff55555fff,0x5555dddd5555dddd,0xa000f000a000f000,0x55ff00ff55ff00ff,0x1f1f1f1f1f1f1f1f,0x1313131313131313,0xcccc8080cccc8080,0x5f5fffff5f5fffff],[0xa0a02020a0a02020,0xf0f0a000f0f0a000,0xdcfcdcfcdcfcdcfc,0xccccc000ccccc000,0xeaaaeaaaeaaaeaaa,0xa888a888a888a888,0xcccc4444cccc4444,0x3000300030003000,0xa0a0f0f0a0a0f0f0,0x5550555055505550,0xf4f4f4f4f4f4f4f4,0xdcdcdcdcdcdcdcdc,0xf500f500f500f500,0xc0ccc0ccc0ccc0cc,0x88ff88ff88ff88ff,0xa0ffa0ffa0ffa0ff],[0xfaf0faf0faf0faf0,0xc0ffc0ffc0ffc0ff,0xdd00dd00dd00dd00,0xaf00af00af00af00,0x55ff113355ff1133,0xffff2020ffff2020,0xcccc8000cccc8000,0xec00a000ec00a000,0x2020ffff2020ffff,0x1133ffff1133ffff,0xbb333333bb333333,0xeeee8800eeee8800,0xf4f4fcfcf4f4fcfc,0xa0002000a0002000,0xe000a000e000a000,0x11ff55ff11ff55ff],[0xffff3000ffff3000,0xba00ba00ba00ba00,0xffffee00ffffee00,0x1333133313331333,0xff00a000ff00a000,0xa0a08080a0a08080,0xdfdf0000dfdf0000,0xdfdfdfdfdfdfdfdf,0xeeeeeecceeeeeecc,0xfaf0aa00faf0aa00,0xddffccccddffcccc,0xe0e0a0a0e0e0a0a0,0xf000a000f000a000,0x2222aaaa2222aaaa,0xc444c444c444c444,0xf5550000f5550000],[0xa8a88888a8a88888,0xf5f55555f5f55555,0xcfcfffffcfcfffff,0xf0f05050f0f05050,0xbb00bb00bb00bb00,0xf0f0a0a0f0f0a0a0,0xcc00cc00cc00cc,0xfaf0faf0faf0faf,0xff11ff11ff11ff11,0x3033303330333033,0xefccefccefccefcc,0xf888f888f888f888,0xfef0fef0fef0fef0,0xeee0eee0eee0eee0,0xee00ee00ee00ee,0xeeffeeffeeffeeff],[0xeca0eca0eca0eca0,0x5f005f005f005f00,0xfac8fac8fac8fac8,0x5ff05ff05ff05ff,0xfca8fca8fca8fca8,0x3ff03ff03ff03ff,0xeeeceeeceeeceeec,0xddccddccddccddcc,0xbbaabbaabbaabbaa,0x8a8a8a8a8a8a8a8a,0xaa0aaa0aaa0aaa0a,0xa0f0a0f0a0f0a0f0,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0,0xa0aaa0aaa0aaa0aa,0xffa0ffa0ffa0ffa0],[0x9933993399339933,0xeeeeaa00eeeeaa00,0xee44eeccee44eecc,0x4fcf4fcf4fcf4fcf,0x9999333399993333,0xb0b03030b0b03030,0xbb003300bb003300,0x3000ffff3000ffff,0x4fff4fff4fff4fff,0x55ffddff55ffddff,0xfffcfff0fffcfff,0x50f000f050f000f0,0xe0e0ffffe0e0ffff,0xee00ffffee00ffff,0x1f1fffff1f1fffff,0xe0000000e0000000],[0xfeeef000feeef000,0xeeeee000eeeee000,0x1313ffff1313ffff,0xececffffececffff,0xb300b300b300b300,0xeeccffffeeccffff,0xffff50f0ffff50f0,0xba30ba30ba30ba30,0xa000f0f0a000f0f0,0xfccca888fccca888,0x333ffff0333ffff,0xeeeeeccceeeeeccc,0xa222a222a222a222,0xa000aaaaa000aaaa,0xececfcfcececfcfc,0x5f5f0f0f5f5f0f0f],[0xeeccffcceeccffcc,0xfcccf000fcccf000,0xc888c888c888c888,0xffffffff00000000]]

def s0_T : Nat := 1953184666628070171
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8,16]
def s0_QM : List Nat := [4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_3 : List (List Nat) := decSt W_tab 309 [0x18d1f,0x46163,0x178a0,0x17769,0x46160]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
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
def s1_d_3 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2008354603889794015
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SlicePropA s2_R s2_T (17361641481138401520,5,[1,0,3]) := mkSliceA (w := 4) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SlicePropA s2_R s2_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SlicePropA s2_R s2_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_3 : SlicePropA s2_R s2_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceDA := [(17361641481138401520,5,[1,0,3]),(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3]),(18374966859414961920,5,[0,1,2])]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_3
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,1,0)]),(3,[]),(3,[(0,0,2)]),(3,[(2,1,0)]),(0,[(2,0,0)]),(0,[(2,2,0)]),(3,[(2,0,0)]),(3,[(2,2,0)])]
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[0,2]],[0,1,2,3,4,6,7,8,9,11,12],[5,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [1,2,4,8,16,64,128,256,512,2048,4096]
def s2_QM : List Nat := [32,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 11 31 11 5 32 1162219258676257 36028797018963967 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[4,2,0,1,11,13,5,6,12,14,17,15,16,18,22,19],[35,41,7,8,20,53,24,26,28,23,31,33,40,47,49,51],[54,58,65,27,32,29,39,34,30,42,94,52,55,59,63,3],[25,71,66,74,75,76,37,36,38,44,43,46,48,50,60,21],[72,78,79,80,84,85,45,92,91,93,9,10,61,62,67,68],[69,70,77,86,87,88,73,95,97,98,100,101,56,106,57]]
def s2_d_2 : List (List Nat) := decSt W_tab 309 [0x249f5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 309 [0x4ebd85,0x330f43,0x148423,0x19fe2,0x7b7f7,0x549aea3,0xc531b9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 2 [0x44]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 7 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 309 [0x1f53147,0x3d8f9e38,0x1f53f97,0x8f82de7,0x330f0a,0x8cf62e4,0x1c53904,0x8df7692,0x55b1583,0x90dfb25,0x1c69219,0x50e91abc,0x5799833,0x3d8f9e64,0x5efa9f21,0x9225f95,0x8ec7798,0x8ec7da1,0x1ede87d,0x1f5318a,0x8d5367c,0x5498cd7,0x3d8f9e25,0x8ce0f6b,0x1c584bd,0x549ae5c,0x8df620d,0x55b00fe,0x9685cb9,0xed6a9539,0x398ce07,0x8ccb296,0x21c888b,0x8cc6c03,0x8ccd6c8,0x1c6923a,0xed6991b2,0x95f9067,0xed691902,0xbfb314ad,0x1cddfa4,0x38d2c48]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 7) (nx := s2_x_3) (decHints s2_P 16 [0xb8192981b581b480956b84]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 42 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 309 [0xa9ebd951c,0xaa2408f8d,0xa9ebda36c,0x8cf62ab,0xa9ebd9529,0xa9ebc3ba7,0x224ae3408,0xa9ed65a9c,0xa9efc3be1,0x90dfb20,0x24294c69b,0xa9ebd94e6,0xa9ebd9aee,0xaa2694c42,0x224de2c5b,0xab215aaf4,0xa9ebd952f,0xa9eec33fd,0xa9ebc2e60,0x224ae26c1,0xaa2408fb9,0xad37f456b,0xaa2408f83,0xaa240870f,0x8cf5a2d,0x579922a,0x224de2ca5,0x1c6923a,0x1f53108,0xaa2408f7a,0x8cded9f,0x5498c90,0xa9edab852,0x8cc837f,0xa9ebd955f,0xa9ee4eb20,0xa9ebc25ed,0x224d6e381,0xa9ecab19e,0xa9ebd94ef,0xa9ebc2722,0x224ae1f83,0x224ae1d19,0xa9f568efe,0xed6911c4,0x8cc7168,0x1c69931,0x1c521ce,0x54988f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 42) (nx := s2_x_4) (decHints s2_P 157 [0x83388599a4985950d83988a19d925284,0x9e900aa54aa82169870d6960d831c982,0x98a09a0de962a890d1a0ad9628880d21,0x3a101191d89d0d0dadbbb0708ca8b0d3,0x2cb662b1bfa22a84bdbbb63b1d89a1d0,0x1bab00d11d70dd1d1c1d1ba0a1b0bf0d,0x6a0774a5a7bea5a76b01db9e0da9ab2a,0xb8920d7a0351d22d7a12d8302d6a7f1d,0x30d20d02b932d87a014]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 49 = s2_d_5.length := by decide +kernel
def s2_d_6 : List (List Nat) := decSt W_tab 309 [0xa9ebd94f0,0xa9ed65a97,0xa9ebd94e5,0x8cf5424,0xa9ebd94de,0xa9ecab2cf,0xa9ebd94dd,0x8cc6a2a,0x1c691f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelNA s2_T 6 s2_d_6 := levelStepA_fast (nl := 49) (nx := s2_x_5) (decHints s2_P 169 [0x338329a0d49aa398842d888b83061d24,0x691471d92d3830872d8287931162dfb,0xa30b5b688800d2da8d0d2880d281a225,0x121d61d10d684ad2d38b2d6f0db0d38f,0x369003d5a820de2d00ab1aeb5926911d,0x1ab001128310286a13d22c0d2190d0f9,0xabda40d713b18a1d9823d19b0a114b4a,0x7b2bbb4e09a753da93b7a21a96a75aa9,0x50db93bd93b30d20b941db9ab]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 9 = s2_d_6.length := by decide +kernel
def s2_d_7 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_7 : LevelNA s2_T 7 s2_d_7 := levelStepA_fast (nl := 9) (nx := s2_x_6) (decHints s2_P 22 [0xdb00a28298f92ab08692e90db28884]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 8 := lowSearchA s2_B s2_l_7 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_2 : List (List Nat) := decSt W_tab 309 [0x3789]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 309 [0x18d20,0x178a6,0x178a0,0x17769,0x46160]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_2 : List (List Nat) := decSt W_tab 309 [0x173]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelNA s6_T 2 s6_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := decSt W_tab 309 [0x18d1f,0x19931,0x178a0,0x17769,0x46160]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 1 [0]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 5 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 5) (nx := s6_x_3) (decHints s6_P 5 [0x88880]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 1935451472508230364
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,5,[3,2,0]) := mkSliceA (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (17361641481138401520,5,[1,0,3]) := mkSliceA (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SlicePropA s7_R s7_T (6148914691236517205,4,[2,1,3]) := mkSliceA (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SlicePropA s7_R s7_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SlicePropA s7_R s7_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,5,[3,2,0]),(14757395258967641292,4,[0,2,3]),(17361641481138401520,5,[1,0,3]),(18374966859414961920,5,[0,1,2]),(6148914691236517205,4,[2,1,3]),(12297829382473034410,4,[1,3,2]),(1085102592571150095,4,[0,1,3])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,0)]),(1,[]),(2,[(1,1,0)]),(3,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(2,[]),(3,[(2,0,0)]),(3,[(2,1,0)]),(3,[(2,2,0)]),(6,[]),(0,[(2,1,0)]),(0,[(2,2,0)]),(3,[(0,1,2),(1,0,3)]),(0,[(1,1,0),(0,2,3)]),(2,[(0,0,2)]),(2,[(2,1,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(0,[(0,2,0)]),(3,[(0,1,2)]),(0,[(1,1,0)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[2,3,4,6,7,9,11,12],[0,1,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,128,512,2048,4096]
def s7_QM : List Nat := [1,2,32,256,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 24 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,8,5,6,7,2,12,1,18,9,14,20,10,13,11,19],[4,21,38,3,24,25,28,29,33,39,27,36,37,43,46,48],[17,26,31,32,34,35,41,42,45,50,51,61,62,67,30,40],[47,49,52,53,56,59,60,66,69,73,74,77,78,94,95,96],[171,44,54,55,57,58,63,65,68,70,71,72,79,80,87,97],[98,99,100,102,103,105,106,113,114,118,119,128,129,137,151,162],[163,174,176,177,181,182,190,191,64,75,76,81,84,88,90,91],[101,104,107,110,111,112,115,116,117,121,124,125,126,130,131,133],[135,136,138,141,142,143,147,148,150,152,153,154,159,160,161,169],[170,172,173,175,178,183,184,185,188,189,192,195,200,203,204,309],[15,16,82,83,85,86,89,92,93,109,120,122,123,127,132,134],[139,140,144,145,146,149,156,157,158,165,166,167,168,180,186,193],[194,196,197,199,201,202,22,206,207,208,213,214,216,221,222,223],[229,23,231,232,233,239,240,241,250,252,253,256,257,258,259,266],[274,276,277,279,312,313,317,318,319,320,322,326,327,336,338,350],[353,354,108,155,164,179,187,198,205,211,212,215,217,218,220,224],[225,226,227,228,230,234,235,236,237,238,242,243,244,245,246,247],[248,249,251,254,255,260,263,264,268,269,270,271,272,273,275,278],[280,282,283,284,287,288,289,291,292,293,294,296,297,299,300,301],[304,305,306,307,308,310,311,315,316,321,324,325,328,330,331,332],[333,334,335,337,339,340,341,344,345,347,348,349,351,352,355,356],[357,359,362,364,368,370,371,373,374,209,210,219,261,262,265,267],[281,285,286,290,295,298,302,303,314,323,329,342,343,346,358,360],[361,363,365,366,367,369,372,375,376,377,378,379]]
def s7_d_4 : List (List Nat) := decSt W_tab 309 [0x8ec7795,0x1eaffc5,0x1e3d4c0,0x1e3b58d,0x289b2a5c,0x1eb0577,0x1c69957,0x3141b80a,0x1c521f4,0x314040a7,0x1c55dd9,0x549be07,0x1c69219,0x2199d64,0x8cc83bb,0x3141b0cc,0x926bd54,0x8cc71a8,0x8ec7ed3,0x1e3bca5,0x8ce313c,0x1c56f0e,0x287553f5,0x6281e981,0x62823296,0x8d007fa,0x1c745cc,0x6d0c2e69,0x9756c38,0x26caa0a,0x1c6ba62,0x8cd3627,0x8cd5b92,0x16500e873,0x8cf5bd0,0x96ab705,0x9f5a218,0x96a24fb,0xbfb36f34,0x9c593bb,0x8cf5c4c,0x1b5e2b7cc,0x1303c4df0,0xe1a4f96,0x26e1efa,0xcf86c99c,0x1ce54b9,0x2ee5aa4,0x1c69290,0xcf855239,0x1303dc084,0x1c5226b,0x1c64852,0xa38a559,0x54a4daa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 55 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := decSt W_tab 309 [0xac025d623,0x242936d65,0xc5820465b,0xaa2620aa0,0x224cfa1e2,0x661d6a956,0xa9ebd95a6,0x224af0fb6,0x250a64b00,0x76e70b5495,0xae8a6be77,0xb78ca44ee,0xae896b7c7,0x5b47c53dec,0x250a64af9,0xa9ed672c0,0xa9efc3be6,0x242b93417,0xa9ed65aa7,0xa9ed65f6f,0xa9ebd9b57,0xac0273562,0x24294cca4,0x76e6ce59fa,0x8cc837f,0x76e6ce3a9e,0x76e6e9d362,0x250e4f1fc,0xa9efc3be7,0xa9efc3ab0,0x2704db4ed,0xa9ed65a9c,0x24294c6c1,0x2aa51dbca0,0xa9edad7af,0x234a7afaa,0xbcebe49a73,0xa9ee20265,0xa9ee2012e,0xa9ebd950e,0xace38b3c1,0x250a64b03,0x1e3d4ba,0x251150615,0x219085761d7,0x1eaff70,0x1eafe39,0x250a64b29,0x1c69219,0x250a64afd,0x3141b0cc,0xa9ed65af2,0xaa02b4631,0xa9ed660a4,0xac0273697,0x24294cdd9,0xac025bf34,0x242935676,0xaa2410e3c,0x224aea57e,0x2a792594c5,0x2429535a7,0x24294c789,0x3e1998897,0xa9ee6614f,0xa9f07e3a9,0xa9ee66150,0xad37f4568,0x255ecdcaa,0x8ccb028,0xb013833be,0xa9ebc2f95,0x224ae27f6,0xae8982582,0x5b4b2f72cb,0xb013839c6,0x224de3264,0xa9ec3773d,0xaa247d85c,0x224b56f9e,0xb013833d9,0xb01384233,0xb0136cd38,0x7902afe179,0xaa02fa51c,0xa9ebd95d9,0xa9ebc502c,0x224ae488d,0xa9ebda3b2,0xa9ecda2ce,0xaa25203ed,0x224bf9b2f,0xaa08fd0fe,0xaa08fd0f6,0x222fd6838,0x661c6a2a3,0xa9ebd95a7,0xa9ebe03f1,0x224af10eb,0x22534303d,0xae896bb62,0x10955e603a6,0xae972a21d,0xc646f9a36,0xae8a6a9f7,0xae8a6a8c0,0xae8998c11,0x5b5b048e3d,0xb78ca306e,0xb78ca2f37,0xa9ebd95db,0x10955e5dbe0,0xae896cc49,0xae896a94b,0x5b47ac7f6c,0xae896a35c,0xae896a6fb,0x5b47ab0809,0x24809f758,0xc0c8236d0,0x247ffc489,0xa9ebc262d,0xac56c5210,0x247d9e952,0xa9edada19,0xa9edae022,0xa9ee2025f,0x1eaff6a,0xa9edab988,0xac56dc100,0x247db5842,0xa9edb3aa9,0xa9ecacaf3,0x8cc8385,0x8cc6a6a,0xa9edab856,0x8ec7795,0x1e3b567,0x96b6abe68f,0x96ba3047ae,0xa9f70c9b1,0xa9f138b76,0x122ce9d1622,0xa9f824562,0x224de2c5f,0x224de325e,0x69bbd644a,0xb0bc26e47,0xa9ebc3334,0xaa2409453,0x224ae2b95,0xa9ebd9b33,0xa9ec36fff,0xaa247d11e,0x224b56860,0xa9f3f3f6f,0xa9ec36daf,0xaa0859e27,0x222f33569,0xa9ebe0ffc,0xaa2d52242,0x661bc6fd4,0xb0212becc,0xc67f3fb50,0xa9f981ffa,0xa9f981ec3,0x96bdb334ff,0x96bdb61ef6,0x96bdb4a793,0x76e6ce6d4a,0xa9fb82d5a,0xb0a03267b,0x28c70bdbd,0x6281e928,0xa9f145b0e,0x8cc6bf0,0x9254ab9,0xa9f138b80,0x21c888b,0x76e6ce46b0,0x76e6f8651c,0x8ccf4f6,0xaa269537d,0x224d6eabf,0x692f27663,0xa9ebe8fe9,0x225dd2295,0xa9ebcf1ea,0x224aeea4b,0xb014551ad,0xb01455076,0xb013833c7,0x791284fceb,0xb8de4770a,0xb8de475d3,0xa9ebd95dd,0x122ce9d162c,0xb01355101,0x78ff2cee1a,0x78ff2b76b7,0xb8fa99057,0x312172799,0xae51268c4,0x224de2caa,0x1c6ba14,0xbcebc054c8,0x146e44b7b39,0xaa2709c5a,0x224de339c,0x69bbd6924,0xa9ebcf31f,0xaa241543e,0xa9f96ab01,0xa9f96a9ca,0x76e6ce2cb5,0x76e6ce2c20,0x76e6d11617,0x76e6cf9eb4,0x76e76e67e5,0xb0bc26d11,0xb0bc55708,0x85bb888402,0xae512422a,0xae5152aea,0x5708e343cc,0xab215b277,0xa9ecab8dc,0xa9ebd9c2d,0xab215b22f,0x234834971,0xab2143ad4,0xa9ebc24ca,0xab2143acc,0x23481d20e,0x224ae32d3,0x197e00c33d,0xa9ebc8dbb,0xaa038634d,0x8cc6c04,0xa9ebe02b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelNA s7_T 5 s7_d_5_0 := levelStepA_fast (nl := 55) (nx := s7_x_4) (decHints s7_P 193 [0x152804c9389c9535088982b00b988800,0xf948988f948d954e9589a8989c9893fb,0xf941d90b0baa4e91b0b60d45b2a8981b,0x3510213b24a04a65382693a8490a190b,0xbea3588ea39a0ba9891a41b3a5453a90,0x9b581a415a93080b5a3890b0bfa3e981,0xcb07ba987d87d880d306a17bb08fabb7,0xd029297a810d807db00b90dbb07a890d,0xdd903315b897d97ddb1a8020d8a0d8a0,0x9b21909b1d1a1]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := decSt W_tab 309 [0x8ccd801,0x8cc6c23,0xbcf2c60c71,0xa9feca05e,0xade0c68b6,0x26079fff8,0xa9ebc81a9,0x224ae7a0a,0xa9ebc9025,0xaa240f144,0x224ae8886,0xa9ec4e2a8,0xaa0871320,0x222f4aa62,0xaa2d52377,0x661bde4cd,0x2253428ff,0x9f2b7db,0xaa249f786,0x224b78ec8,0xa9eef1f7d,0xa9f723eb0,0xa9feca064,0xa9eef252d,0xade0c6ff4,0x2607a0736,0xa9fe26d95,0x969c4b8,0xa9ec53f7f,0xaa249a09e,0x224b737e0,0xc05795c7e,0xb5ca72da5,0xe75f9c400e,0xaa039d7f1,0xa9ec54dfb,0xaa249af1a,0x224b7465c,0xa9fb3ce75,0x9c58db4,0x146eb5132e2,0x146eb541cd9,0xa9ebc2722,0xaa2408841,0x224ae1f83,0x8cc6b61,0xa9ebd9c28,0xa9ebd9c85,0xaa24943ad,0x224b6daef,0xa9ec4e2ff,0xa9ec4e29b,0xa9ec4e2f8,0xa9ec4e293,0x8d6a1d2,0xa9ec4e299,0x1cddfa4,0xa9f5aef20,0x224b6e0f8,0xaa27acf29,0xb602e78b6,0x179dcc29171,0xaa24949bc,0x55246c7,0xa9f680be1,0x224c56f13,0x2f26fc4ed,0x17bf51e6974,0xaa240a539,0x224ae3c7b,0x224ae2cca,0xaa24105c9,0x224ae9d0b,0xb602d0153,0x661bafadb,0x2f26e4d8a,0xaa0844890,0x222f1dfd2,0xa9f2505ec,0x1303c46b2,0xaa08438df,0x222f1d021,0xaa03b4bb3,0xaa084a920,0x222f24062,0xa9f50bb1a,0x222f1c679,0xb53ddad78,0x179dcc11a0e,0xaa0842f3d,0x38d2c48,0xa9f422960,0x2c4b55f38,0x17bf51cf211,0xa9ebe9253,0x22542b37b,0xa9f6521e9,0x26e1ef4,0x2e29c08ba,0xaa3727545,0x715147f25,0xaa241bfab,0xb6c7dc553,0xcf86c25e,0xeba1e86430,0xaa241c0e0,0xaa2c68a7f,0xb7002266d,0x661d5345d,0x7037e99a3,0xfebc71cfe9,0x224af5957,0x224af5a8c,0x226348cf1,0x224af5cf6,0x2ee5366]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelNA s7_T 5 s7_d_5_1 := levelStepA_fast (nl := 55) (nx := s7_x_4) (decHints s7_P 103 [0x1d2bcb029c0d1909c0d1194979b1d149,0x988e0d830d40d330d18d0dd0d33c1d8c,0x592b298f1d19192bcb009e1d198e1d21,0x498b08881b50d0b19098850d7192950d,0xd502d5157b50d8b75979821d496bf0d2,0x39722d0772693b2b01d57b13931d2632]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5 : List (List Nat) := (s7_d_5_0 ++ s7_d_5_1)
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := (LevelNA_append s7_l_5_0 s7_l_5_1)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 356 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 309 [0xa9ed65979,0xd2abdd309ef,0xb5f2f947aa33,0xcd1aaa9d3f4,0xe4110905b6cd,0xa9ebdb0a2,0xcd19ad4c5bb,0xaa2409cc6,0xcd19ad4c5c1,0x224ae3408,0xcd1b8bb5851,0xae896b7c4,0xcd1b8bb584a,0xa9ed65a9c,0x76e6ce3a98,0xcd1b8f9ff4d,0xa9efc3be1,0xcd1b8dfc5cb,0x242b93412,0xa9ee2025f,0x1eaff6a,0xcd1aac2999b,0xe411091e7c74,0xa9ed65a9d,0xa9ed65966,0xa9ebd954e,0xcd1b8bb584e,0xac0272f59,0xcd1b8bb5854,0x24294c69b,0xcd1cc136e60,0xa9ee6614a,0xa9ebd94e6,0x2b8ed53bc8c35,0xae8998c07,0xa9ebd9aee,0xb5f2f947aa28,0xb013833bd,0xcd19b04be14,0x8f8496d3f4fd,0xa9ebd9501,0xa9ebda35b,0xcd19ad4b86f,0xa9ebc2e60,0xaa2408f7f,0xcd19ad4b87a,0x224ae26c1,0xd2abdd309dd,0xd2abdd331ad,0x8f84e0ad0356,0xae8a6a9f1,0xb78ca3068,0xae896a344,0xd2abdd309dc,0xae896a20d,0xd2abdd309e7,0x5b47ac782e,0xcd1be01e9f1,0xa9edab852,0xa9edab982,0x8cc837f,0xe8b190f05a3,0x96b6ad5580,0xcd19afd7530,0xd487553788b,0xcd19b04be0d,0x224de2c54,0xcd1aaa9d3e2,0xa9ebd94e9,0xa9ebd9ae8,0xcd19ad4affc,0xa9ebc25ed,0xcd19ad4b001,0xaa240870c,0x224ae1e4e,0xb5f2f947cbe8,0xb5f35bbf6037,0xa9f981ff4,0x96bdb32ef8,0xb5f2f947aa20,0x96bdb32dc1,0xb5f2f947aa25,0x96bdb617b8,0xa9f138b71,0x8ccb293,0x76e6ce46aa,0xcd19afd7531,0xa9ebdb6ab,0xaa2694c3f,0xcd19afd753a,0x224d6e381,0xa9ebd9587,0xb014551a7,0xb8de47704,0xd487553788c,0xb01354afa,0xb013549c3,0xd4875537895,0x78ff2ce6dc,0xa9f82455d,0xcd1aaa9fbb2,0xbcebc054c2,0xcd19b04be0e,0xa9ebdbcb4,0xcd19b04be11,0xaa270951c,0x224de2c5e,0xa9ebd9588,0xa9f96aafb,0x8f8496d3f4f7,0x76e6ce2619,0x76e6ce24e2,0x8f8496d3f4fa,0x76e6d10ed9,0xd5531bc33a2,0xb0bc26e42,0xd267f16f36c,0xae5124224,0xcd1aaa9d3e3,0xa9ecab2d5,0xcd1aaa9d3e1,0xa9ecab19e,0xa9ebd94ef,0xab215aaf1,0x234834233,0xa9ebd9534,0x8cc6bb6,0xe4110905b6bc,0xbcf2c6066a,0xe4110905b6ba,0xbcf2c60533,0xa9eef1f20,0xa9ebd952a,0xa9ebd9536,0xcd19ad4b131,0xa9ebc2722,0xcd19ad4b136,0xaa2408841,0xcd19ad4b13c,0x224ae1f83,0xa9ebd9cb0,0xa9eef1f26,0xa9ebd9c68,0xb5ca7279e,0xa9ebd9c74,0x146eb512cdb,0xa9ebd94df,0x8cc6b5b,0xa9ebd9c1b,0x8cc7168,0xa9ebd9c20,0x8cf5b5f,0xa9ebd9c26,0x1c69931,0xa9ebd94f7,0xa9ebd94ea,0xa9ebd9547,0xcd19ad4aecc,0xaa24085d7,0xcd19ad4aed2,0x224ae1d19,0xa9ebc24d2,0xa9ebc24c5,0xa9ebc2522,0xa9ebc24bd,0x8cde3fc,0xa9ebc24c3,0x1c521ce,0xa9ebe0ff7,0xa9f5aef1a,0xcd19ad4b4db,0x224ae2322,0xaa2d51c39,0xb602e7178,0x179dcc28a33,0xaa2408be6,0x54988f1,0xa9ebe03e5,0xa9f680bdb,0x2253421c1,0x2f26fbdaf,0x17bf51e6236]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 356) (nx := s7_x_5) (decHints s7_P 2101 [0x8bb6b301b3ab3e310219a08fb830489,0x97aa22760d0eb59cbbb059bb69861166,0x4b9488ca4040640a40ba1f97e98073b3,0xd53890a8888fa2870d8999b91a0a954a,0x70d64060120d44058910d587a550b580,0x20d54ea54455ea8a1d668a0d2680d550,0xd0d160b5997ad1d504a902c1d4c0d544,0x1d4850d599f0d5cb4ba4a9499888888,0x1b08301ebe0debd0d8465ca4888812d5,0x5b3a03003841d431d046b30d441b90d4,0x4542244883404852d531d056b40d558b,0xd59ab61b911d16b941b98a7d540591d,0xf1d896a42040b0b0b41d0698b5b5b3b0,0x80b0b42d039fb4a7d962d2d7d889c7d2,0x8d530874d5564d2e7d065654d1b01313,0xd12182d172d331313371d661d3351d30,0xd1883b92d151d08884d33892d1382354,0x194d368218d83301382351a2d2acd0a4,0x88f2d31d2d1b364d3d4d1313c4d6b4d3,0x1bb4d184d7972d4961df4d05e2d50603,0x828d20b1b03d61b2d69674d66484182b,0x81b2bc4d1a4d394bf7d7838d2c2d271d,0xa65d18833d113ca1845d00a35d10833b,0x3d45b48348878d1868d11135d504421d,0xd7972d0598d503a058a5d40953d842b3,0xbdb2db22b65d121b5d797953d1492b43,0x5d3a9c5deb1a339391ba5d13973982df,0x165d8d55f5d025388b8d33a8d89331ad,0xbd1d5bcd89325d353826d5516d0806d5,0x3db8233d5d66d898809d5f8d389e8d56,0x6d029d392d1351d5fbf5dccd02873d3,0x9849da2d99cb4db5c5d63d99a939dd8d,0xd1b33fa831630082381d113e8d86d999,0x8276dab33b16d3823b6d8238896d8249,0xd7961d9959d0dcd05995a50230388a3d,0xd61b2d1646dd6d6183b2b96d24973d84,0x2b2b2ba6d286d6983d00d5b5bc8d59e6,0xb2b2b93d2c2d6a3971d5b5be5d724242,0x834266807d22169d5024411869d02041,0x4917d4973d0550054198e3d2407d45b4,0x698f3d2690b6983d61162149490be3d2,0xd3e0837d404289d1679d00419d460069,0x10a9d079d8847d6b9d400b964fcd46a9,0x2b3b19290dd6b348330e9de9d67d057d,0xd067d69647d637d651518f9d29cb057d,0xd9d799d7723f2fb27c9d013f01ad86f9,0x1d2dd11dd333152301501ad770ad0397,0x33f184dd10155029d834ad1882ad1015,0x9095ad0092b2ad2b6b349b83d2d8418,0x217ad5795ad052b3ad51dde2d50056ad,0x393986ad0397392dda4ddb2db22b4ad1,0x89dd11087dd4042806d4162b0039d440,0x9cdd3476d8823028a9ad9ad8ad26bdd2,0x93b617b163b608aad29cb08ad19292b2,0xdd7db52522cad5959aad0695986d7dd5,0xdd33eb235302137a530cad77bad03978,0x1ed8390d2402668fdd20155045d8828d,0xddd50055019198dad009fdd192957d34,0xdd10d612ed1667d2155490bdad050ed5,0xed421124081d641869698ead0690b69e,0x348ed57ed56ed01029dd6835165ed483,0x58880bd119092ad6ed299ed3433d836,0x883b0bd1497943d3ed61dbed053ad506,0x121665bd62baed16963dd55d16265083,0x65d5ed71d12126bd62b1bd17ed64ed62,0xadd221114d8221150882b2bd14ad8ed7,0x118853f3112bdd211221143f821ded33,0x19097bd119092b298ad363f9b4838422,0x1497b49fed49ded056b509adeed0527b,0x8480fd058273f16395d30334949797bd,0x283d4d48450243fd62fd416b6d882450,0x4fd792fd296fd0531dab508304884fd4,0xb610903d16833189bd3cba3d53df2d49,0x3821b9bd3cbb3d41deb693b0fd597fd4,0x42d6b390b1fd78fd1993d219c6d28bd8,0xcb041ed6b30b483f9b440babd3a5de4d,0xb4b3f48dfd3cfd33a3f38bfd36b389fd,0x3f32909ffdab338800f449ed4ffdab30,0x850f441b34bfd9b4d3f440f30930f13c,0x248830319880f23f3f3e3f329cdd1b38,0x22110077d3111e022110088a0f838388,0x8cbd0dad295ad29cfd3b19e0f09d0f34,0x77d29eb0bd3b1b2b00f2901f29f0f298,0xd09f9d0910f190911fab34888ebd0a0f,0xab4b9fd31f0921f0914f093bebd1091b,0x941f1b3486b4bcbd1b0f77d097baad3b,0xf1924f195b0cd2192bd19bad1970f7b1,0xbd2c0f77d19db0ad1b3b4bafd61f1951,0x550583871f033388d302313033b0b5bd,0xa1f0e0f25015058391f60d0f16550622,0x52d5959a1f5971fb1f8614b3b1650018,0x81fc1f7727b725cd50026cdcbd0fad59,0xd98d006b5fb56cddbd07ad734d7791f7,0x5bedf4d00044f6b5534f58d1f6fd0559,0x2f7905812f01f0500fb554f58f1ff0f0,0xb59797cdebd1793bd7905d59f1f49793,0xbd1bb0799bc3d5912f59d1f52f7942f4,0x94bd49d3d722f7b4962f8b0588cdfbd9,0x13d702f7e1f82f4972f7b7498cd0cd24,0x264f8440d6d842b7cd1cdabd28049b5d,0xf10511f62874f50551568392f132f446,0xda2f792f397b695bd2696bd2ab1661a2,0xfd1694f659e6d1e17cd2cd1391ad3923,0x2f6bb21f168b4f62ed6a4f1e1bb42f67,0x9e2f59d2f696186952f31f1686d4f11c,0x69f2f69e4f698cd3cd269cad69f6d693,0x9b4cdbbd2ab16944df9c2f39b2f3903f,0x1f051625882db62f442416402415d4eb,0xf8bd8fd239f4f62d748dc7d222e2f054,0x22203f5cd7b51f23915f62d05f22fb72,0x393982f61f13935f397393925fdb]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 182 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 309 [0xa9ebd94f0,0xa9ed65a97,0xa9ebd94e5,0xae896a33e,0xa9ebd94de,0x96bdb32ef2,0xa9ebdb6a5,0xb01354af4,0xa9ebdbcae,0x76e6ce2613,0xa9ecab2cf,0xbcf2c60664,0xa9ebd94df,0x8cc6b61,0xa9ebd94dd,0x8cc6a2a,0xa9ebd94e2,0x8cf5421,0xa9ebd94e8,0x1c691f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 182) (nx := s7_x_6) (decHints s7_P 596 [0xd00f930082a1e09a3d930c9020001000,0x888ea8488a95050488da4ca0c9088860,0x8c0d38a1d03888890d47a080d4800d24,0x8f1d304d3168830d168d0d31d1d1ca82,0x1832d110118422d1d1d1da4d98802d18,0x388834d03842d1e18824d41114d1121d,0x74d288862d2d7d2abd0d383a31c7dc0d,0x92d2d7d24e0d49a82d2888808d3f7d82,0xd0a4d0001e28888b2d41284d2e202228,0x1e08b4d1618d001002000ab62d1600ac,0x4d150100ab54d11e4d1130d15088d4d1,0xd0048d000815d1e128d0813d1105d11f,0x833d1e08835d225d21e0100028fb8b40,0xd1e200518d02265d2228be1da95055d2,0x168a5dc0d600d2a1e28885d0875d1268,0x8d6888c5d21126bf4d16898d062fb21d,0x35d21e106d1d8d122116ae9f5d2e5d1c,0x413e8d4bcd30411221188863d21e1012,0x6b6bb2d408d324d4f1d380d4f9823f8d,0x7b5b6b6bc4d888888888885b7b7b5b6b,0xa2e059d000dcd000c6d0888888886d7b,0x7bcb3b7b7b85d00028d0007bfb9bf0d7,0xd81d07bb8d7bfb9b50d0ecd069d08888,0x110d60d211179d10127d111888dbcb46,0xcb56d11e5d16b33d11d4d17b71d1102d,0x43d7b72d20daafcd1a9d199d184b5b5b,0x22d9d202c9d22288b5b5bcb66d81d16b,0xf5d22255d26bf2d2282d28bfba0dba12,0xb0d0a0dd267d257d23b2b5b5bcb73d22,0x3b2b5b5bcb83d81d26b03d8bfb]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 20 = s7_d_7.length := by decide +kernel
def s7_d_8 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelNA s7_T 8 s7_d_8 := levelStepA_fast (nl := 20) (nx := s7_x_7) (decHints s7_P 20 [0x8888888888888888888c9]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 9 := lowSearchA s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 7957419012188434030
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64]
def s8_QM : List Nat := [1,16,128]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,1,2]]
def s8_d_3 : List (List Nat) := decSt W_tab 309 [0x46163,0x17769,0x46160]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 309 [0x1789a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x83810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 3386195639074172670
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s9_B s3_B s3_L (by decide +kernel)
def s9_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s9_QM : List Nat := [1,256,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 3 31 11 5 32 1162219258676257 36028797018963967 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3,4,5,6,8,9,12,13,7,10,11,15,16],[17,19,20,21,14,18]]
def s9_d_4 : List (List Nat) := decSt W_tab 309 [0x8cc7ffc,0x8cc8001,0x1d3c460,0x8cc7fe4,0x8cc6bd0,0x8e819df,0x1df57b1,0x8ccb293,0x8cd0e4f,0x1d3afe0,0x1d3aea9,0x1c691fa,0x8cc7168,0x8cf5b5f,0x1c69931,0x8cc6f18,0x8cde3fc,0x1c521ce,0x54988f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 19 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 309 [0xa9ed65a97,0x8cc7fe1,0xa9ebdb6a5,0xa9ebdbcae,0xa9ecab2cf,0x1d3afda,0x8cc6b61,0xa9ebd94dd,0x8cc6a2a,0x8cf5421,0x1c691f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 19) (nx := s9_x_4) (decHints s9_P 44 [0xab6088cb09b8188ab11846b388888883,0x81beb05b20b1bdb07182bcb029]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 11 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 11) (nx := s9_x_5) (decHints s9_P 22 [0x9b2ab1886b8183b26158810830]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 7 := lowSearchA s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 1925881177268951738
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,5,[0,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(2,[]),(1,[]),(2,[(2,0,0)]),(1,[(2,0,0)]),(0,[(2,0,0)]),(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s10_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[4,9,5,10,0,12,2,6,11,13,16,7,8,1,14,15],[3]]
def s10_d_4 : List (List Nat) := decSt W_tab 309 [0x1df5672,0x1df75cf,0x8cc7fe6,0x8cc6a9b,0x1e3b55d,0x1c691f4,0x1c697f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 7 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 309 [0x8cc7fe0,0x1c691e9,0xa9ebd94df,0x8cc6b61]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 7) (nx := s10_x_4) (decHints s10_P 28 [0x700b7872b5806898bb636bb848549b43,0x390b]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 4 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 4) (nx := s10_x_5) (decHints s10_P 21 [0x221100851112e024b211300]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 3237011625050123500
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s11_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3098242344080583423
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[0,1,2,3,4,5,6,7,9,11,13],[8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,8192]
def s12_QM : List Nat := [256,1024,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 12609145457021333244
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(3689348814741910323,4,[0,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,256,4096,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 2 31 11 5 32 1162219258676257 36028797018963967 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,1,3,4]]
def s13_d_4 : List (List Nat) := decSt W_tab 309 [0x91dff69,0x8cf5421,0x1c691f3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 3 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := decSt W_tab 309 [0x8cc6b5b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 3) (nx := s13_x_4) (decHints s13_P 6 [0x838010]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 1926094765992631548
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (17361641481138401520,8,[0,1,3,4]) := mkSliceA (w := 4) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (2459565876494606882,4,[4,2,3]) := mkSliceA (w := 1) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SlicePropA s14_R s14_T (4222189076152335,4,[0,1,4]) := mkSliceA (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SlicePropA s14_R s14_T (17294086455919964160,5,[1,0,4]) := mkSliceA (w := 12) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SlicePropA s14_R s14_T (18374966859414961920,9,[0,1,2,4]) := mkSliceA (w := 8) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SlicePropA s14_R s14_T (23925738098196565,4,[2,1,4]) := mkSliceA (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SlicePropA s14_R s14_T (3674993371882992384,5,[4,2,0]) := mkSliceA (w := 8) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SlicePropA s14_R s14_T (3689292520605548544,5,[0,2,3]) := mkSliceA (w := 16) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SlicePropA s14_R s14_T (12297829382473034410,7,[1,4,2,3]) := mkSliceA (w := 1) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SlicePropA s14_R s14_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SlicePropA s14_R s14_T (3689348814741910323,6,[4,2,0,3]) := mkSliceA (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SlicePropA s14_R s14_T (11574427654092267680,4,[1,4,3]) := mkSliceA (w := 5) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SlicePropA s14_R s14_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SlicePropA s14_R s14_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SlicePropA s14_R s14_T (71777214294589695,6,[0,2,1,4]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SlicePropA s14_R s14_T (18374686483949813760,5,[0,1,2]) := mkSliceA (w := 24) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SlicePropA s14_R s14_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_18 : SlicePropA s14_R s14_T (12249977906276641280,4,[1,4,2]) := mkSliceA (w := 9) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_19 : SlicePropA s14_R s14_T (6124988953138320640,4,[2,1,4]) := mkSliceA (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_20 : SlicePropA s14_R s14_T (1080880403494997760,4,[0,1,4]) := mkSliceA (w := 8) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceDA := [(17361376567555522560,5,[0,1,3]),(17361641481138401520,8,[0,1,3,4]),(2459565876494606882,4,[4,2,3]),(4222189076152335,4,[0,1,4]),(17294086455919964160,5,[1,0,4]),(18374966859414961920,9,[0,1,2,4]),(23925738098196565,4,[2,1,4]),(3674993371882992384,5,[4,2,0]),(3689292520605548544,5,[0,2,3]),(12297829382473034410,7,[1,4,2,3]),(18446462603027742720,7,[0,1,2,3]),(3689348814741910323,6,[4,2,0,3]),(11574427654092267680,4,[1,4,3]),(14757395258967641292,5,[0,2,3,4]),(13889313184910721216,4,[0,3,4]),(71777214294589695,6,[0,2,1,4]),(18374686483949813760,5,[0,1,2]),(14699973487531969536,4,[0,2,4]),(12249977906276641280,4,[1,4,2]),(6124988953138320640,4,[2,1,4]),(1080880403494997760,4,[0,1,4])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_20
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(0,0,2),(0,0,3),(2,1,0),(1,6,5)]),(2,[]),(3,[]),(4,[(2,0,0)]),(1,[(0,0,2),(2,1,0)]),(1,[]),(5,[]),(6,[]),(7,[]),(8,[(0,1,2)]),(1,[(2,0,0),(2,1,0)]),(0,[(2,0,0)]),(4,[(2,2,0)]),(9,[]),(9,[(1,0,1)]),(10,[(1,0,1),(0,4,3)]),(11,[]),(8,[]),(1,[(1,0,1),(0,0,3),(0,4,2)]),(9,[(2,1,0)]),(8,[(0,0,2)]),(0,[]),(11,[(2,1,0)]),(12,[]),(13,[]),(14,[]),(5,[(0,0,2),(2,1,0)]),(15,[(2,2,0)]),(15,[]),(9,[(0,2,3),(2,0,0)]),(9,[(0,2,3),(2,1,0)]),(5,[(0,0,2),(2,3,0)]),(1,[(1,0,1),(0,4,2),(2,3,0)]),(15,[(2,3,0)]),(0,[(1,0,1)]),(16,[]),(5,[(1,0,1),(2,2,0)]),(17,[]),(9,[(2,3,0),(2,0,0)]),(9,[(2,0,0),(2,2,0)]),(9,[(2,0,0),(2,1,0)]),(18,[]),(4,[]),(9,[(2,3,0),(2,2,0)]),(9,[(2,3,0),(2,1,0)]),(9,[(2,2,0),(2,1,0)]),(9,[(0,2,1),(1,0,4)]),(10,[(1,0,1),(2,4,0)]),(9,[(1,0,1),(0,2,3)]),(9,[(1,1,0),(2,1,0)]),(5,[(1,0,1),(0,4,3),(1,1,5),(2,5,0)]),(9,[(1,1,0),(2,4,0)]),(9,[(1,0,1),(2,2,0)]),(5,[(1,0,1),(0,4,3),(1,1,5),(2,2,0)]),(1,[(1,0,1),(0,4,3),(0,1,2)]),(1,[(1,0,1),(0,4,3),(2,5,0)]),(9,[(0,2,3),(2,4,0)]),(5,[(1,0,1),(0,4,3),(2,2,0)]),(1,[(1,0,1),(0,4,3),(2,2,0)]),(5,[(1,0,1),(0,4,3),(2,1,0),(2,5,0)]),(5,[(1,0,1),(0,4,3),(2,1,0),(2,2,0)]),(5,[(1,0,1),(0,4,3),(2,5,0)]),(9,[(2,1,0),(0,4,0)]),(5,[(1,0,1),(0,4,3),(2,5,0),(0,6,1)]),(8,[(2,0,0)]),(5,[(1,0,1),(0,4,3),(2,5,0),(2,2,0)]),(4,[(1,1,0)]),(10,[(0,2,3),(2,4,0)]),(8,[(2,1,0)]),(1,[(0,0,2),(0,0,3)]),(1,[(0,0,2),(2,4,0)]),(10,[]),(1,[(0,0,2),(0,0,3),(1,5,1)]),(1,[(0,0,2),(0,1,3)]),(5,[(0,0,2),(2,4,0),(0,5,3)]),(9,[(0,2,3)]),(1,[(0,0,2),(0,0,3),(0,1,3)]),(1,[(0,0,2),(0,0,3),(2,4,0)]),(1,[(0,0,2),(0,0,3),(2,5,0)]),(1,[(0,0,2),(0,0,3),(2,1,0)]),(1,[(0,0,2),(2,4,0),(2,0,0)]),(1,[(0,0,2),(2,4,0),(2,1,0)]),(1,[(0,0,2),(2,4,0),(2,3,0)]),(1,[(0,0,2),(2,0,0),(2,1,0)]),(1,[(0,0,2),(2,0,0),(2,3,0)]),(1,[(0,0,2),(2,1,0),(2,3,0)]),(1,[(0,0,3),(1,4,1),(2,0,0)]),(5,[(0,0,2),(0,4,3),(1,5,1),(2,3,0)]),(5,[(0,0,2),(0,0,3),(0,1,3)]),(5,[(0,0,2),(0,0,3),(2,1,0)]),(5,[(0,0,2),(2,1,0),(2,3,0)]),(1,[(0,0,3),(2,1,0),(1,5,4)]),(5,[(2,1,0),(2,3,0)]),(5,[(2,0,0),(1,4,1),(2,2,0)]),(5,[(2,0,0),(1,4,1),(2,3,0)]),(5,[(1,0,1),(0,4,3),(1,1,5)]),(5,[(0,0,3),(1,4,1),(0,5,3)]),(10,[(0,0,3),(1,4,1)]),(5,[(0,0,3),(1,4,1),(0,1,3)]),(9,[(0,3,1),(1,4,0)]),(5,[(0,0,3),(1,4,1),(2,5,0)]),(5,[(0,0,3),(1,4,1),(2,2,0)]),(5,[(2,0,0),(1,4,3),(2,1,0)]),(16,[(2,2,0)]),(10,[(0,0,3),(1,0,1)]),(10,[(0,0,3),(2,0,0)]),(5,[(2,0,0),(2,1,0)]),(5,[(2,0,0),(2,2,0)]),(5,[(2,1,0),(2,2,0)]),(9,[(1,0,1),(2,3,0)]),(9,[(2,3,0)]),(9,[(2,0,0)]),(9,[(2,2,0)]),(5,[(2,0,0),(2,3,0)]),(5,[(2,0,0),(2,3,0),(1,5,4)]),(10,[(0,0,3),(2,4,0)]),(1,[(0,0,2),(0,0,3),(2,5,0),(0,6,1)]),(5,[(1,0,1),(0,0,3),(2,5,0)]),(5,[(0,0,3),(0,1,3),(2,4,0)]),(5,[(0,2,3),(2,0,0),(0,5,2)]),(15,[(1,1,2)]),(5,[(2,2,0),(2,3,0)]),(5,[(0,0,3),(2,0,0),(0,5,2)]),(5,[(2,0,0),(0,4,2),(2,1,0)]),(5,[(2,0,0),(0,4,2),(2,3,0)]),(5,[(2,0,0),(2,1,0),(2,2,0)]),(5,[(2,0,0),(2,1,0),(2,3,0)]),(5,[(2,0,0),(2,2,0),(2,3,0)]),(16,[(2,0,0)]),(5,[(0,0,3),(2,4,0),(2,1,0)]),(1,[(0,0,2),(0,1,3),(2,5,0)]),(1,[(0,0,2),(2,1,0),(1,5,3)]),(1,[(0,0,3),(1,4,1),(2,2,0)]),(19,[]),(5,[(0,0,3),(1,4,1),(2,0,0),(2,5,0)]),(5,[(0,0,3),(1,4,1),(2,0,0),(2,2,0)]),(5,[(0,0,3),(1,4,1),(2,0,0),(2,3,0)]),(5,[(0,0,3),(1,4,1),(2,5,0),(2,2,0)]),(5,[(0,0,3),(1,4,1),(2,5,0),(2,3,0)]),(5,[(0,0,3),(1,4,1),(2,2,0),(2,3,0)]),(1,[(0,1,3),(2,0,0)]),(1,[(0,1,3),(2,4,0)]),(4,[(0,0,2)]),(1,[(0,0,3),(2,4,0),(0,5,1)]),(0,[(2,1,0)]),(5,[(0,0,3),(2,4,0),(0,5,1),(2,2,0)]),(5,[(0,0,3),(2,0,0),(2,1,0),(1,6,4)]),(5,[(0,0,3),(2,1,0),(1,5,4),(2,2,0)]),(1,[(1,0,3),(0,1,4),(2,2,0)]),(16,[(2,1,0)]),(8,[(2,2,0)]),(5,[(0,1,2),(2,0,0),(1,5,4),(2,3,0)]),(4,[(2,1,0)]),(1,[(0,1,2),(1,0,4),(2,1,0)]),(1,[(0,1,2),(1,0,4),(2,3,0)]),(1,[(0,1,2),(2,0,0),(1,5,4)]),(1,[(2,0,0),(1,4,1),(1,4,2)]),(1,[(2,0,0),(1,4,2),(2,1,0)]),(1,[(2,0,0),(1,4,2),(2,3,0)]),(5,[(2,0,0)]),(1,[(2,0,0)]),(1,[(2,0,0),(2,1,0),(2,2,0)]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,2,0),(2,3,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,1,0),(2,2,0),(2,3,0)]),(1,[(2,1,0),(1,4,0),(0,5,2)]),(1,[(2,1,0),(2,3,0)]),(5,[(2,1,0),(2,2,0),(2,3,0)]),(1,[(2,0,0),(0,1,3),(2,5,0)]),(5,[(2,0,0),(2,1,0),(0,5,2),(1,6,3)]),(1,[(2,0,0),(2,1,0),(1,5,3)]),(5,[(2,0,0),(2,1,0),(1,5,3),(0,2,6)]),(7,[(2,2,0)]),(5,[(2,0,0),(2,1,0),(2,2,0),(2,3,0)]),(5,[(2,0,0),(2,3,0),(1,5,4),(0,6,1)]),(5,[(2,1,0),(1,4,0),(0,5,2),(2,6,0)]),(7,[(2,1,0)]),(1,[(2,1,0),(2,3,0),(1,5,4)]),(5,[(2,1,0),(0,4,2),(2,3,0),(1,6,5)]),(1,[(0,0,1),(2,0,0)]),(1,[(0,0,1),(0,4,3)]),(5,[(0,0,1),(0,4,3),(2,2,0)]),(5,[(0,0,1),(1,0,1),(2,2,0)]),(1,[(0,0,2)]),(1,[(0,0,1),(0,0,2)]),(1,[(2,1,0)]),(10,[(0,0,3)]),(5,[(2,1,0)]),(5,[(2,2,0)]),(5,[(2,3,0)]),(1,[(0,0,1),(2,4,0)]),(1,[(0,0,1),(2,1,0)]),(1,[(0,0,1),(2,2,0)]),(5,[(0,0,1),(2,2,0)]),(1,[(0,0,1),(2,3,0)]),(10,[(2,0,0)]),(1,[(0,0,1)]),(5,[(0,0,1),(2,4,0),(2,2,0)]),(5,[(0,0,1),(2,0,0),(2,1,0)]),(5,[(0,0,1),(2,0,0),(2,2,0)]),(5,[(0,0,1),(2,0,0),(2,3,0)]),(5,[(0,0,1),(2,1,0),(2,2,0)]),(5,[(0,0,1),(2,2,0),(2,3,0)]),(5,[(1,0,1),(0,0,3),(1,5,1)]),(10,[(1,0,1)]),(5,[(1,0,1),(0,0,3),(0,1,3)]),(1,[(1,0,1),(0,0,3)]),(5,[(1,0,1),(0,0,3),(0,4,2)]),(5,[(1,0,1),(0,0,3)]),(10,[(1,0,1),(2,0,0)]),(5,[(1,0,1),(0,0,3),(2,1,0)]),(5,[(1,0,1),(0,0,3),(2,2,0)]),(5,[(1,0,1),(0,0,3),(2,3,0)]),(5,[(1,0,1),(0,1,2),(0,4,3)]),(5,[(1,0,1),(0,1,3),(0,4,3)]),(5,[(1,0,1),(1,1,3),(0,4,2)]),(5,[(0,0,3),(1,4,1)]),(1,[(0,0,3),(1,4,1)]),(5,[(1,0,1),(1,1,3),(2,2,0)]),(1,[(1,0,1),(0,4,2)]),(1,[(1,0,1),(0,4,3)]),(9,[(0,2,1)]),(5,[(1,0,1),(0,4,2),(2,1,0)]),(1,[(1,0,1),(2,3,0)]),(5,[(1,0,1),(0,4,2),(2,3,0)]),(5,[(1,0,1)]),(1,[(1,0,1),(0,4,2),(2,5,0)]),(5,[(1,0,1),(2,3,0)]),(5,[(1,0,1),(0,4,3),(0,2,3)]),(5,[(1,0,1),(0,4,3),(2,1,0)]),(5,[(1,0,1),(0,4,3),(2,3,0)]),(5,[(1,0,1),(0,4,3),(0,5,2)]),(1,[(1,0,1),(0,1,2)]),(1,[(1,0,1),(2,2,0)]),(5,[(1,0,1),(2,1,0),(2,2,0)]),(5,[(1,0,1),(2,1,0),(2,3,0)]),(5,[(1,0,1),(2,2,0),(2,3,0)]),(5,[(0,0,2),(1,4,1),(0,0,3)]),(5,[(0,0,2),(1,4,1),(0,5,3)]),(5,[(0,0,2),(1,4,1),(2,0,0)]),(5,[(0,0,2),(1,4,1),(2,3,0)]),(1,[(0,0,2),(2,3,0)]),(1,[(0,0,2),(1,4,1)]),(1,[(0,0,2),(1,4,3)]),(1,[(0,0,2),(1,1,3)]),(1,[(0,0,2),(2,0,0)]),(5,[(0,0,2),(0,4,3),(1,5,1)]),(1,[(0,0,3),(2,4,0)]),(1,[(0,0,3),(2,0,0)]),(1,[(0,0,3),(2,1,0)]),(5,[(0,0,2),(0,4,3),(2,1,0)]),(5,[(0,0,2),(0,4,3),(2,3,0)]),(1,[(0,1,3)]),(5,[(0,0,2),(0,0,3)]),(5,[(0,0,2),(0,1,3)]),(5,[(0,0,2),(1,1,3)]),(1,[(0,0,3),(0,1,3)]),(5,[(0,0,2),(0,0,3),(2,3,0)]),(5,[(0,0,2),(0,1,3),(1,4,5)]),(5,[(0,0,2),(2,4,0),(2,1,0)]),(5,[(0,0,2),(2,4,0),(2,3,0)]),(1,[(2,0,0),(2,3,0)]),(5,[(0,0,2),(2,0,0),(2,1,0)]),(5,[(0,0,2),(2,0,0),(2,3,0)]),(5,[(0,0,2),(2,1,0),(0,5,2)]),(5,[(0,0,2),(2,3,0),(1,5,4)]),(5,[(0,0,2),(2,3,0),(1,5,0)]),(5,[(2,0,0),(1,4,1)]),(1,[(0,0,2),(1,4,1),(0,5,3)]),(5,[(2,1,0),(0,4,0)]),(5,[(0,0,2)]),(1,[(0,0,2),(0,4,3),(1,5,1)]),(5,[(1,0,1),(0,4,3)]),(5,[(0,0,3),(0,1,3)]),(9,[(0,3,1)]),(5,[(0,0,3),(2,1,0)]),(5,[(0,0,3),(2,2,0)]),(1,[(0,0,2),(0,0,3),(0,5,1)]),(5,[(0,2,3)]),(5,[(0,1,2),(2,0,0)]),(5,[(0,1,3),(2,0,0)]),(1,[(0,0,2),(0,1,3),(2,4,0)]),(1,[(0,0,2),(0,1,3),(2,0,0)]),(5,[(1,1,3),(2,0,0)]),(5,[(0,2,3),(2,0,0)]),(5,[(2,0,0),(0,4,2)]),(5,[(0,0,3),(2,4,0)]),(5,[(1,0,1),(2,1,0)]),(5,[(0,0,3),(1,4,1),(2,3,0)]),(5,[(0,0,3),(1,4,1),(0,1,2)]),(5,[(0,0,3),(1,4,1),(2,0,0)]),(5,[(0,0,3),(1,4,1),(0,5,2)]),(5,[(0,0,3),(1,4,1),(0,2,3)]),(5,[(0,0,3),(0,1,2),(1,4,5)]),(5,[(0,0,3),(0,1,3),(1,0,5)]),(5,[(0,0,3),(0,1,3),(2,0,0)]),(5,[(0,0,3),(0,1,3),(2,5,0)]),(5,[(0,0,3),(0,1,3),(2,1,0)]),(5,[(0,0,3),(0,1,3),(2,2,0)]),(1,[(0,0,3),(2,2,0)]),(5,[(0,0,3),(2,4,0),(2,2,0)]),(5,[(0,0,3),(2,4,0),(2,3,0)]),(5,[(0,0,3),(2,0,0),(2,1,0)]),(5,[(0,0,3),(2,0,0),(2,2,0)]),(5,[(0,0,3),(2,0,0),(2,3,0)]),(5,[(0,0,3),(2,1,0),(1,5,4)]),(5,[(0,0,3),(2,1,0),(0,5,0)]),(5,[(0,0,3),(2,1,0),(1,5,3)]),(5,[(0,0,3),(2,1,0),(2,2,0)]),(5,[(0,0,3),(2,1,0),(2,3,0)]),(5,[(0,0,3),(2,2,0),(2,3,0)]),(5,[(1,0,3),(0,1,4),(2,2,0)]),(1,[(1,0,3),(2,1,0)]),(5,[(1,0,3),(2,2,0)]),(1,[(1,0,3),(2,2,0)]),(5,[(1,0,3),(0,2,4),(2,1,0)]),(1,[(1,0,3),(0,2,4),(2,5,0)]),(5,[(1,0,3),(2,1,0),(2,2,0)]),(5,[(0,1,2),(0,4,3),(2,0,0)]),(5,[(0,1,2),(1,1,3),(2,0,0)]),(1,[(1,1,3),(2,0,0)]),(5,[(0,1,2),(2,3,0)]),(5,[(0,1,2),(2,0,0),(1,5,4)]),(1,[(2,0,0),(1,4,1)]),(5,[(0,1,2),(2,0,0),(2,4,0)]),(5,[(0,1,2),(2,0,0),(2,1,0)]),(5,[(0,1,2),(2,0,0),(2,3,0)]),(5,[(0,1,3),(1,1,3),(0,0,5)]),(5,[(0,1,3),(1,1,3),(2,0,0)]),(5,[(0,1,3),(1,1,3),(2,2,0)]),(1,[(0,1,3),(2,1,0)]),(5,[(0,1,3),(2,2,0)]),(1,[(0,1,3),(2,2,0)]),(5,[(0,1,3),(2,0,0),(1,5,3)]),(5,[(0,1,3),(2,0,0),(2,4,0)]),(5,[(0,1,3),(2,0,0),(2,1,0)]),(5,[(0,1,3),(2,0,0),(2,2,0)]),(5,[(0,1,3),(2,0,0),(2,3,0)]),(5,[(0,1,3),(2,4,0),(2,2,0)]),(5,[(0,1,3),(2,1,0),(2,2,0)]),(5,[(0,1,3),(2,2,0),(2,3,0)]),(5,[(1,1,3),(0,0,4),(2,1,0)]),(5,[(1,1,3),(0,0,4),(2,2,0)]),(5,[(1,1,3),(2,2,0)]),(1,[(1,1,3),(2,2,0)]),(5,[(1,1,3),(0,2,4),(2,0,0)]),(5,[(1,1,3),(0,2,4),(2,1,0)]),(5,[(1,1,3),(2,0,0),(2,1,0)]),(5,[(1,1,3),(2,0,0),(2,2,0)]),(5,[(1,1,3),(2,1,0),(2,2,0)]),(1,[(0,1,2),(1,0,4)]),(1,[(0,1,2),(2,0,0)]),(1,[(0,1,2),(2,1,0)]),(1,[(0,1,2),(2,3,0)]),(1,[(0,2,3),(2,0,0)]),(1,[(0,2,3),(2,1,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,0,0),(1,4,2)]),(1,[(2,1,0),(1,4,0)]),(5,[(2,1,0),(0,4,2)]),(1,[(2,2,0),(2,3,0)]),(5,[(0,2,3),(1,1,4),(2,0,0)]),(5,[(0,2,3),(2,1,0)]),(20,[]),(5,[(0,2,3),(2,0,0),(2,1,0)]),(5,[(0,2,3),(2,0,0),(2,4,0)]),(5,[(0,2,3),(2,0,0),(2,3,0)]),(5,[(0,2,3),(2,1,0),(0,5,2)]),(5,[(0,2,3),(2,1,0),(2,4,0)]),(5,[(0,2,3),(2,1,0),(2,3,0)]),(5,[(2,0,0),(1,4,1),(0,5,3)]),(5,[(2,0,0),(2,1,0),(0,5,0)]),(5,[(2,0,0),(1,4,1),(0,5,2)]),(1,[(2,0,0),(1,4,1),(0,5,3)]),(5,[(2,0,0),(1,4,1),(2,1,0)]),(5,[(2,0,0),(1,4,3),(0,1,5)]),(5,[(2,0,0),(1,4,3),(0,2,5)]),(5,[(2,0,0),(1,4,3),(2,2,0)]),(5,[(2,0,0),(2,1,0),(0,5,2)]),(5,[(2,0,0),(2,1,0),(0,5,3)]),(5,[(2,0,0),(2,1,0),(1,5,4)]),(5,[(2,0,0),(2,1,0),(1,5,3)]),(5,[(2,0,0),(2,3,0),(1,5,1)]),(5,[(2,1,0),(0,4,0),(2,2,0)]),(5,[(2,1,0),(0,4,0),(2,3,0)]),(5,[(2,1,0),(0,4,2),(2,3,0)]),(5,[(2,1,0),(0,4,3),(2,2,0)]),(5,[(2,1,0),(1,4,0),(2,2,0)]),(1,[(2,1,0),(1,4,3)]),(5,[(2,1,0),(0,4,2),(1,5,3)]),(5,[(2,1,0),(1,4,3),(2,2,0)]),(5,[(2,1,0),(2,3,0),(1,5,0)]),(5,[(2,2,0),(2,3,0),(1,5,1)]),(5,[(2,2,0),(2,3,0),(1,5,0)]),(5,[(2,3,0),(1,4,0),(0,5,2)]),(5,[(0,0,1),(0,2,3)]),(5,[(0,0,1),(2,0,0)]),(5,[(0,0,1),(2,3,0)]),(5,[(1,0,1),(1,1,3)]),(1,[(1,0,1)]),(5,[(1,0,1),(0,4,2)]),(5,[(1,0,1),(0,2,3)]),(5,[(0,0,2),(1,4,1)]),(1,[(0,0,3)]),(5,[(0,0,2),(0,4,3)]),(5,[(0,0,2),(1,4,3)]),(5,[(0,0,2),(2,4,0)]),(5,[(0,0,2),(2,0,0)]),(1,[(2,3,0)]),(1,[(0,0,2),(0,4,1)]),(5,[(0,0,3)]),(1,[(0,0,2),(0,4,3)]),(5,[(1,0,3)]),(5,[(0,0,3),(0,1,2)]),(5,[(0,0,3),(0,2,3)]),(5,[(0,0,3),(2,0,0)]),(5,[(0,0,3),(2,3,0)]),(5,[(1,0,3),(0,2,4)]),(5,[(1,0,3),(2,1,0)]),(5,[(0,1,2),(1,1,3)]),(5,[(0,1,3),(0,2,3)]),(5,[(0,1,3),(2,3,0)]),(5,[(1,1,3),(0,0,4)]),(5,[(1,1,3),(0,2,4)]),(5,[(1,1,3),(2,1,0)]),(1,[(0,1,2)]),(1,[(0,2,3)]),(1,[(2,2,0)]),(5,[(0,2,3),(1,1,4)]),(5,[(0,2,3),(2,4,0)]),(5,[(0,2,3),(2,3,0)]),(5,[(2,0,0),(1,4,3)]),(5,[(2,1,0),(0,4,3)]),(5,[(2,3,0),(1,4,1)]),(5,[(2,3,0),(1,4,0)]),(5,[(0,0,1)]),(5,[(0,1,2)]),(5,[(0,1,3)]),(5,[(1,1,3)])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[2,3,4,5,6,7,10,11,12,14,15,17,19,20,21,23,25,27,28],[0,1,8,9,13,16,18,22,24,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,16384,32768,131072,524288,1048576,2097152,8388608,33554432,134217728,268435456]
def s14_QM : List Nat := [1,2,256,512,8192,65536,262144,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 441 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[8,18,22,9,2,14,17,24,29,26,43,72,3,21,25,6],[36,65,20,42,0,10,7,15,12,187,112,28,161,188,69,197],[113,35,11,76,5,38,185,23,34,145,206,107,4,70,13,134],[114,30,31,160,219,189,223,41,109,27,46,40,198,93,108,218],[71,122,222,116,405,263,32,254,153,57,191,106,98,168,68,441],[73,243,401,247,48,410,444,251,445,126,127,141,277,442,274,322],[446,53,275,443,448,128,190,208,272,449,74,105,258,447,62,507],[101,225,278,282,412,501,518,102,169,210,246,271,286,453,456,483],[502,504,506,508,517,534,537,546,683,285,290,451,452,455,457,465],[49,467,468,476,58,481,495,499,509,510,514,519,528,82,83,535],[539,542,555,99,605,610,111,676,186,195,249,250,281,364,450,458],[460,461,462,52,474,56,478,479,480,67,485,488,496,500,516,520],[521,522,523,525,592,604,607,608,609,611,626,651,681,682,694,696],[704,713,229,244,280,325,333,454,459,464,466,469,472,482,487,489],[493,497,503,505,77,513,78,527,529,536,543,544,545,549,550,557],[593,595,596,597,603,624,625,627,648,665,684,685,687,688,689,692],[693,698,705,711,714,723,725,747,750,762,763,781,787,227,37,463],[47,470,473,475,477,486,490,492,494,498,512,79,526,532,540,548],[87,552,554,556,564,567,575,581,590,591,599,600,602,614,622,640],[643,646,647,652,660,664,666,675,686,691,709,712,717,722,726,728],[730,731,143,746,751,754,760,761,765,767,775,776,778,779,784,785],[798,803,810,818,181,221,19,33,471,484,511,515,80,524,538,541],[551,559,560,562,96,97,563,565,570,571,573,576,577,578,584,589],[594,598,601,613,621,632,637,639,641,642,644,645,649,650,653,654],[655,656,657,661,668,679,700,701,702,706,716,719,724,743,749,753],[756,758,759,764,766,768,769,770,771,774,777,780,782,783,165,790],[796,800,807,811,812,814,245,345,361,39,50,491,530,531,533,84],[85,86,547,553,92,558,566,574,580,582,588,606,612,615,617,634],[635,638,658,659,662,663,667,671,672,674,677,680,695,699,708,721],[729,732,734,142,737,738,739,745,755,163,772,786,788,789,791,792],[793,797,799,802,804,805,816,817,990,1003,1039,1052,1108,1117,1197,380],[434,45,561,569,572,579,583,585,586,587,616,619,620,623,628,629],[630,631,633,636,669,670,690,703]]
def s14_d_3 : List (List Nat) := decSt W_tab 309 [0x34cd9a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelNA s14_T 3 s14_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := by decide +kernel
def s14_d_4 : List (List Nat) := decSt W_tab 309 [0x224ba03c8,0x70d7bb5,0x7761948,0x3f5d77bc,0x5d9fef4c,0x3f567746,0x1d1c366,0x3f50a35b,0x3f60aa09]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 2 [0x2e72d]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 9 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := decSt W_tab 309 [0x23bb07df8,0x87f7d70bc,0x899de48ed,0x2aa56045a,0x250a6584e,0x224be28c6,0x3b745a6bc5,0x87fc7be40,0x2aa5600ba,0x87f7d7dec,0x8aed4307f,0x87f633280,0x8aede5133,0x87f590502,0x882e7ce93,0x224b9fffe,0x3b74560e0d,0x2eb9af8fc7,0x2aa5486ed,0x8811fca22,0x222f1fb8d,0x3b728e099c,0x224aeef17,0x662025e7c,0x234a4c60d,0xb30b068c2,0x2349632ed,0x23bad86cd,0xa9ebc4b6f,0xab91d23a0,0xa9ef20801,0x23481d223,0x24d2079cb,0x19a6748a8f,0x23481f928,0x197e00e45f,0x224ae43c0,0xaa0844fce,0xaa0b2ced7,0x87f71c443,0x242951169,0x291b7590a,0x291b75902,0x27e5f4695,0x292019e2d,0x87fa351ef,0x27e5f42f5,0x87fa34f85,0x27e5f408b,0x27e5dc928,0x27e5f70d3,0x87f5795be,0x263fcfbc2,0x8805c4fd7,0x8812b5fca,0x661c6c59c,0x1c63fde1196,0x3159b9259,0x225e47518,0x100d85db591,0x224be858f,0x87fd36c11,0x87f57957b,0x23b8a9f17,0x87f9ee965,0x23b9a9fc7,0x23bad906c,0x87f633d43,0x23b9646df,0x3175dc2e6,0x224be28c9,0x224be2ead,0x224b9cfe1,0x2364fb535,0x87f637113,0x224ba039d,0x87f6a8d47,0x224c11fd1,0x882e79e53,0x87f9ef30d,0x88f3e302e,0x4c6bf6834c,0x231106191,0x224ba4606,0x224be4461,0xa41b666d094,0x87f84bf8b,0x2eb9b0fe8a,0x87fa92369,0x224ffb5f3,0x8816b5199,0x2233d82fc,0x224f16093,0x882eedebd,0x897fef020,0x239d12183,0x661c8213c,0x9bda3e922,0x9774c530d,0x8ffca536e,0x70836e2f27,0x4c71316d38,0x45932e173,0x87fb4d3a4,0x8f36819be,0x273e3967f,0x87f578c16,0x263fcf21a,0x8865eda86,0xa9ef20f22,0xa9ebc915d,0x39b41ffcf,0x886621505,0x886cab164,0x4c72ff4458,0xa9ebd95b0,0x2257b8ca0,0xa9ebc258b,0x70890abfcc,0x223b959a9,0x87f58fbb7,0x2872a35bc,0x2872a35bf,0x2872a3223,0x2873464e3,0x224b9c6df,0x7d4184b52a,0x2872a5177,0x2482d141b,0x87f84b623,0x8a634e206,0x3159b9251,0x3175dc2de,0x224b9c676,0x224ba0fb5,0x87f5ed648,0x903430f22,0x2a515408d,0x881219738,0x222f3c8a3,0xa1556c67c5,0x9feb4e3d3,0x23c20a93b,0x3a24abe61,0x23cc83516,0x5d671b4b43,0x5d817c2374,0x22544321d,0x225442e81,0x716e252a0,0x5d671b5873,0x5d6a9fb992,0x5d6716fd27,0x5d6a9b5e46,0x5d76eaa006,0x87f84b5fa,0x899e58e2b,0x87f6beb73,0x87f57991a,0x899b8714b,0x23b8aa2b6,0x4c6bead1f3,0x881211fb9,0x222f35124,0x21f9d84449,0x87f9ee968,0x881213309,0x8d745074b,0x23bfc3cea,0x23b9a9fca,0x23b9a9c2e,0x23b963d62,0x2364faba4,0x220d34b471,0x23d16e19c,0x23bad906f,0x23bad8cd3,0x23b963d54,0x24d2c22cd,0x2224112b9a,0x87f6bf51b,0x87f6340e2,0x899c41913,0x23b964a7e,0x87f5ee596,0x899bfbdc7,0x23b91ef32,0x87f9eef7c,0x4c6bf679bb,0x88f32a421,0x23104d58c,0x2207e9c8b1,0x23b9686d6,0x2640cfc6a,0x26458befe,0x87f6333de,0x2640899e2,0x2ac182db4,0x2ac226074,0xa9d4c55b2f,0x224be28b7,0x224be324c,0x224b9d380,0x2364fb8d4,0x67518ed3b,0x2364b5daf,0x224b57834,0x2364b5d88,0x6751491ef,0x66fce25b3,0x1ba9bbf417,0x8ad11f2c8,0x231050970,0x66fce3dd7,0x87f5911bd,0x87f635b59,0x224b9ede3,0x231151023,0x66fde448a,0x87f6eec32,0x882f34d51,0x87f9ef310,0x4c6bf686eb,0x88f428f11,0x23114c07c,0x66fddfae7,0x88f32b771,0x87f9eef74,0x880e55a52,0xa02409ed2,0x88a008b68,0x22bd2bcd3,0x4c6bf22b9f,0x88a005c55,0x22bd28dc0,0x66a9bc82b,0x2250e4684,0x87f5952ca,0x8d750af13,0x87fc1e6bd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelNA s14_T 5 s14_d_5_0 := levelStepA_fast (nl := 9) (nx := s14_x_4) (decHints s14_P 24 [0xde2d03d2b72de2d8b3d100c872d72dc9,0xb3d4b53d54d448e2d1bb3d2b53]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decSt W_tab 309 [0x4c6bf679b1,0x4c7bc5ce7e,0x15464624eb,0x2315d9a50,0x67026ceb7,0x224be4464,0x224be255a,0x6753a6253,0x87f592039,0x87f84c32a,0x883092449,0x87f5f4c18,0x882e3ad37,0x8b7a4e509,0x8ad10a1e3,0x3954e5ef15,0x9774c56ac,0x22323497a,0x224f14ad9,0x7081991c64,0x87f588462,0x87fb4d743,0x8f3681d5d,0x45e796972,0x273e7f56a,0x6b2b12fd5,0x87f5fa909,0x7081a0592f,0xee9da86e5,0x8812249d7,0x708201f525,0x222f335d2,0x881fb8ddc,0x8f1ad2736,0x8f3691399,0x8812104a3,0x65ef350831,0x8865ed3fd,0x23c43a435,0x887f26472,0x880eb1737,0x87f661ec2,0x234963a0e,0x87f57a65c,0x23481edc9,0x23b8aa9f4,0x4c72f22063,0x886692659,0xa9ec4fe54,0xab925c0dd,0xaa0a5b194,0x3a79153aa,0x302437fef,0x224be296f,0x111d70b411a,0x105171cb124,0x892aff649,0x197e0112df,0x87f665294,0x892b168d4,0x87f9ee96e,0x89319f6c3,0x4c7f42eb97,0x8866939a9,0x886a7b2d3,0x4c72f27127,0x8811f9599,0x234835022,0x892b11892,0x2eb9bf87d1,0x2eb9b10363,0x8c5ae6575,0x87f66d623,0x235680015,0x8c5bdb4c0,0x571c39f95f,0x87f66f450,0x8d03db40f,0x8d03acefe,0x8d03c43ea,0x63c53d70c5,0x87f604897,0x224b720e9,0x8d03af44f,0x63c5706b31,0x8d03dbb4d,0x8d04501c0,0x63c5462e9b,0x7094f29b67,0x882e4b93a,0x197e098ab3,0x8937e851e,0x1dd993f3af8,0x97ca16e08,0x7094f9e1da,0x4c713ff67f,0x88bacc209,0x1986d19382,0x8803f3398,0x8f376a305,0x22d7ef970,0x2348abeef,0x197e09d0b5,0x7094f2eb00,0x882dbfb8c,0x661cdfb29,0x197e01493a,0x87f5d7e07,0x892b02f04,0x930f4b23a,0x23481d315,0x70955a052b,0x708361221c,0x4c71317211,0x8811f9ee3,0x44972232c,0x197c44ec91,0x87fb5cd7f,0x87f66f585,0x87fb4c8d9,0x8f3680ef3,0x222f2066a,0x223f97475,0xa9ec4e302,0x8f44fb7f2,0x886690b43,0x97e5dc83f,0xaab4a2472,0x930f5fe17,0x99a78a1a2,0x7082df62f4,0x87fb615eb,0x8f287b11c,0x8876c5fb8,0x8f3680ff6,0x54153e07f,0x223fae96e,0x662c423d9,0x224af6c9f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelNA s14_T 5 s14_d_5_1 := levelStepA_fast (nl := 9) (nx := s14_x_4) (decHints s14_P 15 [0xd4980b0be2d4bb3d5b53d03d1be2dc3d,0x40d03]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := (LevelNA_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 379 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := decSt W_tab 309 [0xa45f3753541,0xa4a3467b6c1,0xa41d44d56f9,0xcd1cc121525,0xa41b4b768a9,0x2964636459f,0xa706751011c,0x2c0ba06a9ab,0xa46018679b0,0xa45f3753a15,0xa41b666a8b3,0xa41b4c5f1f0,0xa45f38f2657,0x2964644cee6,0xa43dcf5706b,0x7b3f887594d,0xa4a3074b052,0xa4a4ad58883,0x892b11145,0xa41c65bcb60,0x2a962905f1a,0xa41b4c5e386,0x2964644d624,0xa4a3076b4d9,0xa4a346d8aa5,0xa4a5ab1e45f,0xcd60056d329,0xcd1b8ce5639,0xa41cd68e67a,0xa4a30892f36,0x87f6c0ab7,0xa41c6548c2f,0xa4a308edeef,0xa4a308ed7b9,0xa4a51f29e3a,0xa4a308efaa7,0xcd1e67453e6,0x250a65843,0x2a98055911b,0xcd1b8bb659f,0xcf9ef5c2bf6,0xa420274e49b,0x87fc7b5d1,0xa4a30b4b088,0xa4a30b4b8ec,0xa4a307613d0,0xcd1e6745046,0xa41e0c0fc89,0x87f7d6841,0x87f7d70a5,0x87f590485,0x8aed42338,0x250a654a3,0xa41c6547c89,0xa41c65484ed,0xa41d44d44de,0x2a980558d7b,0xa4a308ee510,0xa4a308ee4e9,0xa4a51dfbadc,0xa4a51e9db90,0xcf9ef57ce3e,0xcd19afd754f,0xa423c0e78e6,0xa41b67693b2,0xa7b0612d6b1,0xcd1b1d425b7,0x2a98ae2b461,0xcd19ae4b0c6,0xd06abb7bf74,0x87f7d684d,0xa4a308ecf93,0x38684034162b,0x386620e84075,0x2f213732ed4,0x87fc7b498,0xa423c0e6ba6,0x2aa55f712,0xa4a30fefcdf,0xcd24023f2b5,0xcd1e672d679,0xcd19ad58bad,0xcd38abf9a41,0x245a03c77f15f,0xa41e0c0fb50,0x2c9654c111a,0x87f578ab8,0x8aed2a96b,0x250a4dad6,0x87f58fb5a,0x882dc26cb,0xa41b666ccca,0x224ae5836,0xa7b0602dad9,0x3b744a6645,0x4ef281410ad,0xa4a30896cbd,0xa41c64ec455,0xcd1c51db9bd,0xa4a3088fa36,0xa4a30978be7,0xa4a4af86418,0xa4a3097b875,0x2a9ddab1491,0xd9c90d347301,0xa41c65d391b,0xa41c63bb6dc,0xa41deda5e84,0x2a98ae2a721,0xb30b08596,0xcd1c52c2e83,0xcd1c50aac44,0xcd1c3487be7,0xa4a3074996c,0xa4a5c6b5716,0xa4a33f9210b,0xd06aba7c39c,0xcd1b1b29635,0xcd1b1d48b1b,0x234964fc1,0xcd1b1d41894,0xa9ed085a2,0xa9edf1753,0xab93fef84,0xcd1c37d6142,0xa9edf43e1,0xcd1c3d16f05,0xcd1c3487cb0,0xcd24023f2d2,0x2a98ae31afa,0x2a98c81e184,0x2e47314f3ac7d,0x234a4c487,0x2a98ae2a73e,0x234834248,0x2a98ae2a730,0x24d21e9f0,0xcd19ad4aee7,0xcd1c3470b92,0xa9ebc24d8,0xacab2e282,0xcd1c3473297,0xcd1c3487c2d,0xd06aba7e435,0xcd19ad4d5ec,0xa9ebc4bdd,0xcd2b434772c,0xcd19ad4d5fd,0xaa240ac77,0xa41c6547ccb,0xa41c7dddb14,0xa41d44bcb11,0x2a9805413ae,0x87f71c0a4,0x2ba5d93c193,0xcf9ed8fc9cd,0xcd1cc124a41,0xa41b4b79dc5,0x29646367abb,0xa41e7a55ae4,0x386620f8471f,0xa42236fc3f6,0xa41e7a55167,0xa41e7a3ebeb,0x2d1b6e656d1,0xcd207ddeac2,0xa4210164761,0x30288f03003,0xa41e7a55adc,0x386620f84717,0xa42236fc3ee,0xa41e7a5513f,0xa41e7a3e243,0x2d1b6e64d29,0xcd207dde116,0xa4a30891d1b,0xcd1cc137ba3,0xa41e7efa007,0x87fa34980,0xcd1cc6dc3df,0xa4a309ed5f1,0xa4a309ede55,0xa4a307613d1,0xcd1cc137803,0xa421017bb21,0x386627d5771f,0xa4223ba12b9,0x2d210976830,0x87fa3497e,0x87fa34847,0xa421017ade1,0x27e5f394d,0xa4a30aac87c,0xa4a30d05ef6,0xa4a30d05dbf,0xa4a30760a8e,0xcd207dde115,0xa4a309edbeb,0xcd1cc137599,0xcd1cc11fe36,0xcd19ad58ce2,0xcd1cc13a5e1,0xcd3970eee1c,0xa41f5b6d5a4,0x87f8d6db9,0xa41b4d30b12,0x2964651e808,0xe69873745df8,0xa41b779e8ac,0xe69ece0f39e2,0xe69ece0dd466,0x29659870590,0xa41c2c76c06,0x296544648fc,0x882dbf56b,0xa41b4b61b85,0x2964634f87b,0xa41b4b77d2e,0x29646365a24,0xa41c9d19ac0,0x2965b5077b6,0xa41b4b75217,0xa42d187252c,0xa43e9363294,0x2943bebdb1b,0x29646b2103a,0x29697197dea,0xa421aa4dadd,0x386621228754,0xa42a753fd45,0xa421aa4e0df,0xa421aa36be4,0xa41b6669d5d,0x30f454bce5e,0x100d8537cc2,0x87f59614e,0x136051cc9e573,0xa41b79ce004,0x1360b7764d0dc,0x1360b77635be1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelNA s14_T 6 s14_d_6_0 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 577 [0x572d72d07b40d880b08049884bc9c9ca,0xb72d5e2d0853d60860010c853d005b00,0x14d9b0c3d0e2d9b0000b8e2d883d4481,0xb68d5c3d48a936d068d5003d5008c3d0,0xb36d52bb3de2f81b46d0583d0fad5980,0x14d2c3d803865d84b514dcb45590b0b0,0xb51b27883d7e2d66d255dfa36dfa68d0,0xbd193a809c3d8819078d059190fb009,0x90bd0bf2f00d0bd0b090ba0d8a0d14d7,0xeb7355dca19888d8b09346dda31beb18,0x9749fad8e9898df0dab30bd59590b88d,0x65db92b88dc20c70956d29497ed49dab,0xc9f2f21d66d71b98d9cf59097ed899cf,0x49199a76dfb6b116969190ba8d21d597,0x2bd5b1bb69192bd8ed8698ed29a9a290,0x119a6d1996d86d191986d10e9ac2d5b1,0x919b8d169330c83bd28f6996d28f1c2d,0xed630c199ed93d6993d19ab193bdb8d6,0x76d0b7730c703f11ab1903f698ed8698,0xbedd8d96dc8d7b1984bd4b7192b199b7,0xb30ca6db98dbb9d8d3b4bd5b7d8da0d8,0xb14bdf0d3bdc2d69c6d2baed12d7b30c,0xd28fd30ce8deb713b7b19c30ce8df0d0,0xf30c1c2dbeddb0ec2d4bd8da99ed9ac8,0x40ce8d21d7a921df8dd8db6d8040cf8d,0x78d19d0bdd9aed40d09d779092976d02,0xda8d6a60dd6d62dd6d8b12d09d712d49,0x1d5bd7c90b4981d319d2905bd005bd50,0x3f0813f075d569c9ca8075d0075d03b1,0x9d013f6bd3939ded029d6bd9b0ded001,0x19da39d1b19dedca7bd7039d3b777692,0x39d9a0f2f00d87bd09a0dc92b6bd7eed,0xbd88bd49fed0082d02982d00d38f8988,0xd00700bb09c97ca24dca0b40c72924d8,0x90d9bd7b40d89349d60d89e6d40d38e6,0x9b90b49719dcb091fd0901fd50dc990d,0x985d00d4d290290c9c959d00f6dc900c,0xb59d7c929f6dd4dc92]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decSt W_tab 309 [0xa41cd4478f9,0x87f6beb5a,0x296597b58f4,0xa41b4b013ba,0x296462ef0b0,0xa41cd4482a1,0x87f6bf502,0xa41b6769d32,0x224be289e,0x87f590488,0x87f590a6c,0xa41b6724447,0x87f633d2c,0x224b9cfb6,0xa42a9162dd2,0x385fc634a024,0xa41b67693b5,0xa41b676a334,0xa41b6669cad,0xa41c7fc8201,0x296597b5ef7,0x87f592020,0x386620cf7c0e,0x386620cf8b8d,0x386620ce1692,0x87f593e46,0xa41b666d066,0x87f57c94b,0xa41b666d069,0x224ae5bd5,0xa41b67984b1,0x87f6a7d96,0xa41b67984b4,0x224c11020,0xa41b76ccbeb,0xa45f3808629,0x882dbf68b,0xa41b6669caa,0x29646362eb0,0xa42f12e8f16,0xa41b4b751d4,0x8812cabc6,0xa41b4b751e5,0x5c449ed3ae98,0xa41b4b751bd,0x222fedd29,0xa41b66712d2,0xa42090eebb3,0x29646c500df,0x224f12cac,0x2fa0b5dc874,0xa4a3074a34e,0xcd1da238c46,0xe6a0ed728586,0xa4a31795e9b,0xa4a3074bb72,0xcd1da23a46a,0xa41f5b6d59c,0xa4a30aa89b8,0xa4a30aa7dac,0xcd1da24f2c3,0x87f8d6db1,0x8865eff99,0x8865ed348,0xa9ef207e4,0xa41b4abcbbe,0x296462aa8b4,0xa4a307579ce,0xcd19ad58f4c,0xa4a30a33ad6,0xcd19b035054,0xa4a31795eaf,0xa4a32656906,0xcd199411d5d,0xcd19be80f78,0xe6a0ed7e152a,0xc25a87b8dd4,0x2965986fd1c,0xa41c2bd3802,0x296543c14f8,0xa41b4abd566,0x296462ab25c,0xa41b4b5eb3d,0x2964634c833,0xa41b4abaa4f,0xa43dce569c0,0x2942f9b1247,0x296462af85e,0xa4a3074a30b,0xcd1b1b12f9b,0xa4a30bbf829,0xcd1b1c1317f,0xcd1b1d42224,0xa4a30804ad3,0xcd1b1bcd763,0xa4a312f1231,0xcd27a2c422a,0xcd19ae4ba72,0xcd19ae4bf31,0xcd19ae06065,0xcd1ac7645b9,0xa4a30806c88,0xcd19ae08206,0xa4a30862713,0xcd19ae63c91,0xa4a3404abe3,0xa4a30804171,0xa4a30bc01d1,0xa4a4059c9fa,0x5c46be43ef5c,0xcd1a7357e51,0xa432cfa745b,0xa4a312f10f8,0xcd27a2c34e2,0xcd19ae4d619,0xcd19ae4b145,0xcd19ae4b104,0xa4a3075a7ac,0xa4a30a1cd1b,0x386627d6d79e,0xa4a31c23866,0xaa009c3d2,0xcd32d8b8d10,0xa4a30755937,0xcd19ad56eb5,0xa4a327110ce,0xcd1994cc525,0xcd19b17defc,0xa4a340a7889,0xa4a307d577f,0xa4a4759ce58,0xcd1ae3582af,0xcd19b637886,0xcd19ad51f0b,0xcd5d7ed3dfc,0x2245392c88b4e,0xa4a31609a67,0xcd19918c262,0xa4b4f198cc8,0xa43b4619b04,0xa4ab0e5ed3a,0x87d4eb5bd9a7,0x5c44a5dc6fa4,0xcd3cd97429f,0xa4a30757b03,0xa4a30d1e134,0xa4aa485274e,0xb757add8ff1,0xa4a30750ac2,0xcd199a1458f,0xcd1ea08b33f,0x29646355f14,0x29646b2aaba,0x224aec26e,0xa41b666ec69,0xa70690c2c64,0xa460186bd48,0xa45fcaba37e,0x2964f614c0d,0xa43dd4706e3,0x7b3f8d8efc5,0xa41d993d67c,0x386620ec9f57,0xa4218e2a0a8,0xa41d993dc7e,0xa41d9926783,0xa41b6669cbf,0x2c0bbc18549,0xa41d9941404,0xa41d9929f09,0xa41b666d445,0xa70690c1440,0x2c0bbc1bccf,0xa41cd619c65,0x30d25e72e22,0xa41cd61a60d,0x2c0bbd185f1,0xa427292565f,0x2c11e3d930f,0xa4218e2aa48,0x2872a35b4,0xa41d993d67f,0xa41d993d2e3,0xa41d99e05a3,0xa41b6723adf,0xa7069177ada,0x2c0bbcd2369,0xa41d993f237,0x386028a0ad3a,0x87f76438c,0x3866216b5fee,0x385fe9a36fde,0x386620ec9f5a,0x386620eca559,0x386620ce0d2a,0x3866477e390d,0xa42729252c1,0xa427290ddc6,0x37966f1e248,0xa4237197075,0xa4218e2a0ab,0xa4218e2a6aa,0xa4218e131af,0xa41b66693ab,0xabcd33181f6,0x30d25e72a85,0xaf1e09ec205,0xa41d9926b22,0xa70690be059,0x2c0bbc188e8,0xa41d999a7ed,0xa7069131d24,0x2c0bbc8c5b3,0xa41b4abaa32,0xa706750ea2d,0x2c0ba0692bc,0xa45f3752b99,0x296462ad428,0x3af3e7a10e1f,0x2c0bbc1c542,0x2c0bc04805f,0x4fff740b580,0xa421aa4dad5,0x38662122874c,0xa42a753fd3d,0xa421aa4d737,0xa421aa3623c,0xa41b66693b5,0x30f454bc4b6,0xa41b6fc9d06,0x70c3c2460cbb,0x70c3c24497c0,0x2965986fd1d,0xa41c2bd3937,0x296543c162d,0xa42a9162dca,0xa423dd09c39,0xa41bd8246e5,0x2964f0123db,0xa41b6e9ac61]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelNA s14_T 6 s14_d_6_1 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 501 [0xbd24d795d82dabd0086d82d0072982d0,0xd0074d82d0004b50da5d82dc995d7cab,0x88823f0ecbda5dba7bd4d50d07d82db5,0x2969debd33f0023febd000ebd00cbd,0x84b27d43fc98e4d3fdc5d002fd3fd070,0x7dc9c97c98a9d43f0b33f043f59d85d8,0x4fd81d23fb9d2917dc93b0b69d0c9c90,0xc9fbd00b9dc91e029c9ca27dbbdbd497,0x8f150c0cd709150cb9012dfbd47d70c9,0x7d0cd11d0933f57d3a40d3a58f57d494,0xf1b0967d67d00d60d00dfb69d12d5fd5,0xf0cd1b790d40d90d77d78fd5d67d0b48,0x88f4b48f6b788f60da0de4da0d01cd78,0xde5dcad5d49497b37d4949290e490b49,0xb2b58f49ca89d2b63f8887d863f98fe5,0xfd3b11d2cdf5da9d90d83cd99d3a97d6,0xd18fedc9f5da0d68f7c9c953f798f2b5,0xa8f6cd08fd5cdfb007fd49a8f1e0610f,0x3850c9a86cd699a7fd83fab195cd6919,0x89c9759a50c59950c3b2866cd41697fd,0xd188abd89c9b50cca35949d89e6d3893,0xb27d1dbd12fd9fd007d1b5d1974d19a5,0xd199d1a7d89d8afdc8f79d1137db8f81,0xbfdfb00047d6fbd169b9d394b3a9fda9,0xe5d1bfd7cd877d499d5d551d89339019,0xd1bb97d673f93f16fd93f11dd8f19bd1,0x9e1df5da3f8b19b614cd63cd6619b62c,0xf09b3f8e50cc9c9acfc91b7cd3b090ec,0xb9b900d3f05c3fc3f0903b919dcb09b3,0x89f3f42d8e3fb98888e3fd3f45d3fb3f,0xf42d804f00bcf0832c832c8942db9dfd,0x988f3f009e3fd3f3b1b749804f0090bc,0x1b7c929c9ca709ccf090ccf05b0942d4,0x497b40d24f09e1d898f8f4b595924f59]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := decSt W_tab 309 [0xa4252e97d84,0xa43dce6deb9,0x2942f9c8740,0xa41b6669342,0xa41b666dc81,0x296462b080f,0x2964683711a,0x296970f4b1b,0xa4236d66bb7,0xa4236c7e007,0xa4236c66b0c,0xa41b6669351,0xae0e8dfbf37,0x3313b9567c6,0x87fc35bb8,0xa4236c66b86,0x87f578c36,0x9033bc510,0x2a50df67b,0xa423dd09c67,0xa41bdc54ba3,0xa45fc8e800a,0x2964f442899,0x88093acc5,0xa43dd29e36f,0x2942fdf8bfe,0x7b3f8bbcc51,0x70bd65e497da,0x70c1a4adcc41,0x70bd7e791061,0x5d67240ca2,0x225443212,0x5d67111c08,0x5d6711186c,0x5d671b4b2c,0x5d6a9fac4b,0xa41b6fc9d09,0xa46a88f1f6c,0xa43064a4105,0xa430648cc0a,0x70c3c2449b5f,0x70c3c5c8fc7e,0x70c3c24bd82a,0x70c3c5d03949,0x70c3c40e0652,0x2b1f1972d69,0xa41b4b00a29,0xa618b9512f6,0x2b1de4abb85,0xa41cd449e5c,0xa41cd6bcf34,0xa41cd530aab,0xa41cd4478fc,0xa41cd430a00,0xa41b66692ee,0xa618d4b9bbb,0x2b1e001444a,0xa434af2911b,0x87f6c10bd,0xa41cdc4ae89,0xa41e0af7fa5,0x87f6beb5d,0xa41cd430a17,0x87f578bd3,0x899b86404,0x23b8a956f,0xa42b56581a5,0x296597b58f7,0x296597b555b,0x7cb48f9273e,0xa41b6669698,0xa41b4b01759,0xa45f3794bc0,0x296462ef44f,0x87f578be3,0xa41b4abbc0d,0xa45f374f074,0xa41b4abaa6f,0xa420acfb0e7,0x87f9ee95d,0xa41c2bd2e74,0xa43e221c890,0x29434d7711f,0x7b3fdb3b172,0xa460186b9a9,0xa41cd6bd8dc,0x2b1e0114e9a,0xa41cd531453,0x23b9a9fbf,0xa425128bbe8,0x2b20875198b,0xa41cd4482a4,0xa41cd447f08,0xa41cd4eb1c8,0xa41b6723ab6,0xa618d574383,0x2b1e00cec12,0xa434af29ac3,0xa41cdc4b831,0xa41cd6604f8,0x23bad9064,0xa41e0af894d,0x87f6bf505,0x87f6bf169,0xa41cd4eb1df,0x87f63339b,0x899c40bcc,0x23b963d37,0xa41f5b6df44,0x87f8d7759,0x2965986fd30,0xa41c2bd5026,0x296543c2d1c,0xa428eb55f2f,0xa42b5658b4d,0xa41b68f61be,0xa41b68f5e22,0xa423dd0a5d9,0x2c93963eeb5,0xa41b6769d35,0xa41b6769999,0xa4606d15488,0x339b937dada,0x2ac183145,0x2c719ff5484,0x2965986fd20,0x224be28a1,0x2965986fd23,0x224be2505,0x224b9c639,0x2364fab8d,0x67518dff4,0xa41e09c98b3,0xa41e09c9517,0xa41e0a6c7d7,0xa41b6723ac1,0xa41b6723ae1,0x224b9c64d,0xa41c2bd3cd6,0xa460186713d,0x296543c19cc,0xa41b6724847,0xa41b6724808,0x87f590476,0xa41b6724828,0x224b9d394,0x87f590e0b,0xa41b67247e6,0x87f6340cb,0x882e7a1ea,0x224b9d355,0x87f6333ab,0xa41b6723ae6,0xa41c2bd4075,0xa46018674dc,0x296543c1d6b,0xa41b66decc1,0x87f5ee5a6,0xa41b66dece1,0xa41b66dec9a,0x87f5ee57f,0x882e3469e,0x224b57809,0xa41b6723aac,0xa46018662c1,0xa41c2bd2ed8,0xa41c2bd2ed7,0x87f9ef305,0xa41c2bd2e67,0x4c6bf679a4,0x88f32885e,0x23104b9c9,0x66fcdf434,0x224ba0fad,0x38662182af7e,0xa428eb3e696,0x39b5d3b8558,0x386620f6d229,0x386620f6d828,0xa41e5e1befd,0x29677609bf3,0x2967767d8be,0xa423dcf2d40,0xae9667227fb,0x339b927d08a,0x224be4459,0x385fc634a027,0x38641683b95a,0xa41b67693a3,0xa41b666a04c,0xa41c7fc85a0,0xa4606c5ba07,0x296597b6296,0xa4606ccf6d2,0x29659829f61,0xa45f37515df,0xa5b2d62e443,0x7cb48f4cd25,0xa41b4d18c71,0xa45f39ac0d8,0x87f592023,0x87f590119,0x87f84b5e3,0x883091702,0xa42799b14f5,0xa4279999ffa,0x386620ce1a92,0x386620cf7bfc,0x386620ce1a31,0x386624527b50,0x386620d556fc,0x38662459b81b,0x386620ce0cf7,0x386622978524,0xc3045728856,0xaf1e0819e9c,0xaf1e081a49b,0xaf1e0802fa0,0x8ad11e920,0xa41e09b2d56,0x2c93953f1ac,0xa41e0a26a21,0xa41b66ddd39,0x2c9395b2e77,0xa41b4abaa71,0xa78e4e352f9,0xa41b4abaa42,0x2c93798fb80,0xa45f375536e,0xa43080c6b88,0xa41b4abd2fc,0x296462aaff2,0xa434e640190,0xa41b4abf99c,0xa45f3752e03,0x296462ad692,0xa4252e98123,0xa43dceb3d9c,0x2942fa0e62b,0x7b3f87d267e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelNA s14_T 6 s14_d_6_2 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 765 [0x90460c00b7dc989c9efd7f8f509387d,0x4f4909f4d4981b34f3a0984d3a8834f0,0x8944f8760c480b54f3b0900d42d0b0b4,0x880bffd5919f5919f0943a3593a354f,0xb9000f44829fc9ecf64fb9b934d80df0,0x932d88cd08974f32d00b9810f08929f0,0xb29fc980bc9d891b1df590b0b10f8945,0xdf94b3f901d9cd7461dc9d30d10f1b70,0x8acd005b1e05b008947c9459459b90b7,0x8db8dacd4598820f00e60c0094f0034d,0x3d82dbcd82d8ccdb8d20f084dabd40fb,0x9d28fa4f034d95d434d0bccd93d30f09,0x8040333a4fb930f39f0094f7b90898d,0x359f9d3439f35943bbd3e9d84d59e9d4,0xd7db7d08888d7df9a5d2bc7d7594f9d4,0xff98934d8a8b4f895b34d8a91ad59e7d,0x8860f002df0c4f088882df74d59fc3,0x7df597b3df34d5988ecd0069f005b0bb,0xf04df1dff4d82d83b1b60f00dfb5d84d,0x82b1bdcd007d34d34df934d80b2b1b5d,0xf75979f75de4f82dbdf0089f1e075d0b,0x470fb9899fb94b90ad4c950d89d3f0e4,0x91ada94588815f4d7de7d05fb9b94b7d,0xf449fdbd89454883b15f42fd99f90fa,0xcbd3ad42b25f42a27df4f894455f42b8,0x9045890eb9e90b98882b35f450f8a70f,0xc9d61d75f2910f30d65f3865f00b900b,0x885f50d9b05f0c4fb9b9ebd80d894b89,0x85fb90008a9f00b90b900b9000a5febd,0xb00b95f30d8c9f25f8370c8c0f0015f0,0xb1bb5f8a035f5dfb9f61debd82bc0fb,0x5981dd370c890dcda5f80db1db9b1db9,0x9f4c5f84d059e9f0059570c0034bb059,0x3f30c8cdf90fa93fd670cfcd8a92ad7e,0xf0d31a2cecd0dd32d08f9f00c5f00400,0xf84f721df9f293fd8cbc0fbb08cdc5d4,0xf370c890e4d0af8932d80bbbb5f8a045,0x59100c5979dab3ab33adc937d890b8f0,0x499d4ad4489d4ad593af59d5f04bc9f4,0xf8a599cd01d1bd5f43f47b8bd9f8944,0xb6b8b1dddb59a9d59594592dd47b8bd,0xdf45efdb9b95b8be0f898ad4f0ec97c9,0xf0b01f5dd44801fb9d8f4f85b2af0b9a,0x8901f006dd0093d59855f770c880b05,0x34595932d87dd0894dd0058e9b1d8edf,0x95dd8abcd14f29c9590b0bedfdb59fbd,0x9096ad47df9748edf496dd0c980b11f8,0xa970c493484af7ad494af870c49b0f04,0x91d51d01d9b2c8975f2965f334b3]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := decSt W_tab 309 [0x296468374b9,0x296970f4eba,0xa41b4bc25ba,0xa45f3855a21,0x296463b02b0,0xa43080c6b93,0xa41b4bbd9af,0x296463ab6a5,0xa43080c6ba9,0x2f3d8ba3c9071,0xa41b666baac,0x87f57b391,0xa41b666baaf,0x224ae461b,0xa434e64019b,0xa41b4bc004f,0xa45f38534b6,0x296463add45,0xa41b666a049,0xa45f384e50c,0x296463a8d9b,0xa41b4bbb0e5,0xa41b4bbb0bf,0xa41b4bbb0b2,0xa41b4bbb0d0,0x5c449ed3b237,0x881310aa9,0xa41b4bbb0a8,0x223033c14,0xa45f384eb13,0x661cc767f,0xa42090eebb6,0x224f1304b,0x2fa0b5dcc13,0xa41b66ddcf6,0xa41b66ddd14,0xa45fc414613,0x2964ef6eea2,0xa41bd78122a,0xa41bd7811b9,0xa41bd7811d7,0x889ed6bb0,0xa41bd7811af,0x22bbf9d1b,0xa45fc414c1a,0x66a88d786,0xa42090ef1b5,0x296ba3b0dac,0x2fa0b6508de,0x883a7defa,0xa4691b2a843,0xa45f374fdbb,0x296462aa64a,0x296462a9699,0xa45f3751240,0x7b3f86baad2,0xa43dcda5a06,0x2942f900295,0xa42aad6ef66,0x9774c4965,0xb02dd6e7962,0xa43dcd9e152,0x2942f8f89e1,0xa43b9a82438,0xa42334951a7,0x87cc6dbf3e14,0x7081990f1d,0x5c449ed3a4fd,0x2942f8f7a30,0xa43dcd9f5d7,0x87f5840ca,0x87fb4c9fc,0xa4226f2b617,0x8f3681016,0x5c44a09d1d2a,0xa43dcd9c7f7,0x44b215363,0xa41b5048a7c,0x2949ad67111,0x273d7eeb7,0xa45f3cdbee3,0xaa9b8a8163d,0x7b463b2b164,0x6b2a12922,0x8020ff3e2106,0x296462be627,0xcd1b1d418bc,0xa4a3074f04b,0xa4a4ad5c87c,0xcd1b1c127eb,0xcd1b255d050,0x2a9795b535a,0xcd1b1c127de,0xcd1b1c13179,0xcd1b1b12af2,0xcd1ac6a9934,0xcf1834fa201,0xcd1b1d41890,0xa4a3074bb2f,0xcd1b1b147bf,0x2a9796e43ff,0xcd1b1d41883,0xcd1b1b12ae4,0xcd1c347105d,0xcf19a2c192a,0xa41c63a4b82,0x2a9794b564e,0xa4a3088fa5d,0xa4a3074ab7e,0xa4a4ad583af,0xcd1b1b1380e,0xa4a30804395,0xa4a4ae11bc6,0xcd1b1bcd025,0xa4a30bbf838,0x5c46be3842d7,0xa4a32428d69,0xcd1991e41c8,0xcf1700334ed,0xa4a30891be4,0xa41c64eb4a4,0xcd1c51daa0c,0xa4a3089075f,0xa4a30849b42,0xa4a4ae57373,0xa4a30f64040,0xcd23596cf67,0xa41c64ea898,0xa41cd447902,0x2a9794cc19f,0xa4a30890154,0xa4a307610c6,0xa4a4ad6e8f7,0xcd1b1b29d56,0xcd19ad4ca8d,0xcf171b9bdb2,0xa4a3074b9fa,0xa4a4ad5922b,0xa4a30896585,0xcd1b232cbb0,0x87f662855,0x87f661784,0x87f6beb63,0x2349632d0,0xa4a309911b1,0xa4a309900e0,0xa4a3089016b,0x8865eda43,0x88674b4c8,0xa9ed08cc3,0xcd1b1b141b6,0x4c72f21925,0x886606883,0xa9ebc407e,0xab91d0307,0xcd1da33847e,0xcd1da7f4712,0xa4a30749e7a,0xcd1da238772,0xa4a30bbf83d,0xa4a31494bb1,0xcd334945c8c,0x302437fe4,0x2aa2765956e,0xcd25fcb69f2,0xdc395b16425,0x2a9627ee5de,0x2a9627edc3c,0x2a9627ee5d7,0x2a9626edf50,0x2a97404c4a4,0x296597b58fd,0xcd1ac6aa68b,0xcd19ae4c797,0xcd19ad4c110,0xcd1ac6aa664,0xcd5eb33dacb,0xcd5eb3f72e2,0xcd5d7e791ef,0xceb11d56053,0xa41c68ec366,0xa969a9bc206,0xa41c645f93c,0x2a9627a8cf6,0x13b24f56b42f3,0x87f661794,0x892b11102,0xa41c63a58b2,0x2a9626eec6c,0xa41c645f0c9,0x2a9627a8483,0xa590fb9369e,0xa41c681a570,0x87f66528e,0xa41c645ee79,0xa590e02a905,0x5c3e53fdf00b,0xa41b4b008ef,0x2a960b8518c,0x296462efb8d,0xa4a3242a0b9,0xa4a30bbf830,0xa4bb35664ba,0xa4a3074ef26,0xa4a3252a76c,0xcd1992e5bcb,0x8865eda53,0x886607bd3,0xcd2b434770f,0xa4a307610f6,0xa4a3074eeff,0xcd19ad5047d,0xa4a30904a31,0xa4a3414ab50,0xa4a309047e1,0x5c46be385007,0xa4a32527859,0xcd1992e2cb8,0xcd5d7f76723,0xa4a312ab346,0xa4a30a79c2b,0xa4a6fc4e6f2,0xcd1d6a09b51,0xa4a307d579f,0xa4a30bc01cb,0x8865f0e15,0xa4a40510c1c,0xcd1a72cc07b,0xcd5e5f5fae6,0xa4a3404c195,0xa4a3076618a,0xa4a886219af,0x886a7ab95,0xa4a404e418c,0xa4a30deef79,0x5c46be3842cd,0x5c46c0061646,0xcd3c68e76c3,0xa969aa98681,0xa41b73cb7db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelNA s14_T 6 s14_d_6_3 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 589 [0xaf95fe6d30949b70cb967d4957d89b1d,0x967d1b7ada5f81db99dd57dc70cca094,0xdb9f61da9f30d067d9ddd70cc90949d8,0x930dd0f01d13d57d806fd9f8e5f18f80,0x5b30d9dd51d23dadd1dd18f8ad13d0b4,0x80d4991dd3d67d16fe0fc20c8ad23d59,0xd32d08add7b89b95af89180c8add3dc9,0x1f13dca7431d01d31d78f77d83c2c3d5,0xfd21f23d8a941cd51df0df0ff0d280c2,0x892af21fd3dc9a9791d21d88ff7d21d3,0x87d11de5da9380c29ab384b959594349,0xd6fdbdd34ca596c2c49b2c359487d334,0xad97d459480c6be5fdb0e59480c73fbd,0x93cd1e3599ad43a6b593a32cdf0d31f4,0xf4fdf35959bc2c594cd5b59cdd406f35,0x9ebca98f41f06d31dcdd5ad9adca5926,0x93dd741ff0dadd894f5d592dd43b8adc,0xd1936f69ec2c2be1d41f21d16fab7c9c,0x69f174d19c8f50f19b4f6949ff91ada5,0xd4fcd12adfaecd007d9ab5dfb383df18,0x9a0691989df18dffa7df6980d2c6dfc2,0xacd9ac2da9474429a9adb29580c778fd,0xb51f0abd1919ddd8fd051f086d8fd08,0x5d9a61ff4d46f00a6d580c70d00edd19,0x71ffb051fb8d7d2cb8d49a80bddd09a9,0x8f481f880c71f19093d93d8fd8af780c,0xdc2d19c2d40fc2d28f980c88af10ddd2,0x1fa80c71f869ccd19198bab197d2c1c2,0x119c7d9a9ab80c0b8af169eddd9d3bd9,0x9af0e4f1bdf689f696979f69c80c881f,0x9dbd833d72fd20b89af8aaf448bb36f5,0x3ad1955f788a0fa990fa1fc6d27d191,0x9090c00803330e2c29fb2b2d90e2c50d,0xfe4ddafd9c5dcaf19daf0caf028e9ebd,0xaf33bbd379dc8f37d194e2c0adddaaea,0xc99d1956f89d56f36e2c3d9c8f5e2c3e,0xbc5f69e9fbb60d61fa9d10d4b40d5e2,0x6e9dfafa090cfa9908e2c6401e48f9f0,0x191a2c698e2cb8d8caf06a290c8e2c4b,0xf99390cfaf46eaf1e4f7d6af0fc2d1af,0xffad5f4e2c39ab66a2cb8f39281f99fa,0xfafd1b1f6fa6a490cfafaf6faf9dfac8,0x29306d6a5ad56f4ada7d2b6e2c19b63a,0x590c]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := decSt W_tab 309 [0xcb81ea7a178,0x880ade646,0x102cd9ec90a32,0x9a180d56d,0x87f578b1f,0x882dbf242,0xcd2634fbdb9,0xcd2634fc4f7,0xa433949c836,0xa41b676945b,0xb5168c3ac06,0x2a9627edc48,0xcd19ae4b10a,0xcd5eb33e947,0x385fd5f9d09f,0x385fc634a02d,0x386843c71022,0xa41c704c627,0xd9c8fd4dcc3f,0x1abe03858528e,0xba42d9160a8,0x2a9627edc7e,0x234834fc0,0xd9c90d12fcba,0xaa356f762be,0xaa356f762c4,0x11226ae897de8,0xa41c63bbe28,0xa41c64a4fb4,0xa41b6769ad1,0x2a9627ee36e,0x892b11154,0xa41b666c93a,0xa41c7fc7736,0xa41b67693bb,0x296597b69d4,0xa4b1a5942b7,0xcd28134f716,0xa4b1a5949f5,0xcd28134fe54,0x1122f1c56bd6b,0xa4a30761148,0xa4a3401efc7,0xa4a45979dc3,0xcd5eb3c8c8d,0xa4a33fa1273,0xa41c63a672e,0xa4a30751200,0xa4a33f9731f,0xa4a30a1c5dd,0xa4a342626fc,0xa4a3263f405,0x386671b14c6f,0x386671b14c75,0x386620dc9fd9,0x386620cf832a,0x2eb9bf8093,0x386620ce0bc7,0x386620cf7c14,0xa4a3117c8a6,0x386627d55b67,0x386627df8bc4,0xa41c703512e,0xa41c68ec364,0x2a9c6ad19db,0xb44a8d51c10,0xa969a9bc808,0xa969a9a530d,0x690dba50d2db,0xa41b7813189,0xd9cf57e8b7a8,0xd9cf57e742ad,0xa41c64d39a6,0x2a96281cd60,0xb735b78f6f5,0xa590e09f1e2,0x2a960bf9a69,0xa41c63bb727,0x2a9626f5b78,0x2a962b1e9ec,0x3f6a321753b,0xba20e2cb934,0x1abe03858454e,0xac560990ea7,0xac54d4e1a3a,0xac560979e82,0xa16b6b9afe21,0x87f6702cc,0x2359de812,0xa969a9c2c37,0x87f66d620,0xa41c6c62661,0x2a962faba1b,0xa41c63b2e57,0x2a9626fc211,0xa969b01b5a2,0xa969b01b46b,0x690e356b7eb1,0xb44a8e239ff,0xb44a8e238c8,0xa41c63bb7e1,0x13b24f56b42f2,0xa969aa8dc54,0x690dca25f456,0x8c5bdad82,0x690dca247cf3,0xba42d91549c,0x1ae701cc66273,0xa41c6a1ba10,0x2a9dd899842,0xa598ad27858,0x2a9dd8820df,0xa41c63aa85c,0xa41c7ec6d23,0x87f661955,0x87f667e06,0xa41c63ca0e8,0xd9cf57f5cbf4,0xa41c6e059d6,0x2a99e3abd30,0xaa356f7557b,0x8d03aca10,0xaa356f7557e,0x63c53ee0ea,0xa590fb93434,0xa41c6430487,0xa590dffbf13,0xa41b4ad1efd,0x2a960b5679a,0x87f590224,0x296462c119b,0x8d03af44c,0xa41c6e059dc,0xa41c66d470c,0x2a99e3ac46e,0xa41c63cd4cf,0xc3d01dcb264,0xaa35704797a,0x786d24baa334,0xaa356f8738e,0xaa4fb3fc063,0xaa356f75cb9,0x8d03ad14e,0xaa356f75cbc,0x63c53ee828,0xa41c63ca487,0x1122cf96c4d22,0xa590fc1efa0,0x892b11806,0xa41c63bbe25,0xa41b66f4f8a,0x2a962779827,0xa41c6aed6d1,0xa41c643052f,0xb735b87803c,0x892b85e79,0xa41c6430498,0x5c449ee237df,0xa41c643047f,0x87f60486f,0xa41c6430470,0x2348a8fdc,0x2a96277ade1,0xa41b66f6535,0x224b6f0a1,0xa41c68031aa,0x2a9628a8b36,0x2a9b5173b97,0x3f6b2f696b6,0x2a9626ef9b3,0xa45f373791e,0xa59102212fe,0x7094f29429,0x882dbfb64,0x197e00ccdd,0xa41b666c59b,0xa41b66691dc,0x296462927a9,0xa41b4aa546d,0x2a960b29d0a,0x88040a153,0x893414d06,0xa426f0c7b89,0x1dd993f33ba,0x2a960b367d2,0x97ca166ca,0xa41c63baaaa,0xa598c94a8e5,0x7094f12404,0x4c713fef41,0xa590dfce4d7,0x8811f9ebb,0x197c447034,0xa41b4aa68f2,0xa41c63a8f03,0x87f6664ad,0x8803f2c5a,0x8f3769bc7,0x5c449ed3a3cd,0x2a960b29362,0x87f578ac1,0xa41b4aa4ab6,0x222f1d622,0x2a9b191631a,0x3f6b2f51f53,0xa41b666d7a7,0x224ae6313,0xa42090eebbc,0x29697080d1b,0x2fa0b5dd351,0x224aef78a,0x2a962703f99,0xa4a30992d74,0xa4a30990123,0xa4a3075b4f3,0xa4ac268e474,0xa4bd842db7a,0xa4a3076112e,0xa4a5e2eff0e,0xa4a307d57a1,0xa4a5e364581,0xa4a307d5772,0xcd1c511f9d8,0xa4a31d3b418,0xa4a323cadbe,0xcd274e5a33b,0xa4afab1d8cd,0xcd2618d8d2c,0xcd1d69f2184,0xd1e04fa63b7,0xa4a3401d7a3,0xcd19add8c02,0xa4a3cc9e072,0xcd1a3a594d1,0xa4a30756ef1,0x87d4e9882fcb,0xcd3c30a15a9,0xcd274e5aa79,0xa4afab1e00b,0xcd2618d946a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelNA s14_T 6 s14_d_6_4 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 586 [0x216aca10d40dd910d3a809d9fb2b7909,0xc2949790cfdd8b9b18690c36afdd31d,0xddb9d28aaf79af890c860cfdddb5b286,0x1fd9d9ce2c222d4dd4d2229d4d790984,0x66f2495b49498790a02daa66f702972a,0x3d87dd69fbd1966f60d2912d8495b493,0xdc1febd980ed21947d19190ed86d6ad9,0x29c90b497290e2c25b7719d79090ed78,0x3a883a3219c909311d3cb7b40d85d729,0xf2c0f2cb90c1ba0dd909a0dd9d9a90c,0x492e1d311d876fd1fc90c00976f0c90c,0x6f19490bffb1949490ecb8aa0bf28937,0xce2c2b0076d29085d1911d3327d986f8,0xd5f2c29d910d85dd9d90a2b05f2c290,0x11d40d8a6f40d90d96f090d0a7d910d4,0xd60de1d60da0df1f40d40d90d29340d,0x3a77d8a6fd5d96f60d60df1fa0d5b896,0xd2ed02d1ed3b702d49000091cdf1f1ed,0x8b6f02f0d90c0b6f0d90c0d90c2ed00,0x90d12f90de90cb6fc6f702d700702d77,0xd780df90ca0d02f4b1ede90c40d730d,0xed0bfc6fe6fb0d7aaaa72edf90cd6f6,0xd30d882bf1bf07f2a0cf6f8f6f0b34a,0xd852f90d32f827f3aaaa12f0b17f22f3,0xd6f42f3edfb01d030d27f30d13d0cd30,0x2b04a0c80dd3d48f80d1bf3edd90a30d,0x49cb21962f34962f40d847fd3d3ed91d,0xf4929494972f295b4919e6f24919eb5b,0xf2386fe5dcb210dd983bf67ff6f293c1,0xb11d34bf6a0c3bf40d09d72f03bfd907,0x7f40dd985bf90d33390d33d97a0c3a80,0x17f293d96bfd9193a503c09d9d90b197,0x19ebd9d973f0ed97bf36fd7bffb8340d,0x33d9a13c32f2338356f97dd9d98bf22f,0xf27f4967f388bfb13c40d01d40d01dfb,0x2f333cd3a387f42fd952d32cd0ed9887,0x4cd3d910d3a52f09d93a3d910d8abf38,0x351d84ba13c40dd910d123c37f3d9833,0xf51d05dbbfbbf40d1ed0940d40d5b4bf,0xd60dd6d8992ff5d05d3ed91dd901d87,0x2fa0d3b09c9e1d60d60dbbf2ed60deb6,0x21f05d6afda3c2c33d44e1dc99]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := decSt W_tab 309 [0xa4a6fcc2afb,0xcd1d6a7df5a,0xd1e0503218d,0xcd1d6a0a898,0xcd2b4347e4d,0xa4a35180072,0xa4a31d52f18,0x1122d006f390d,0x87d4e989a4d1,0xcd19add7c51,0xa4a3401ec28,0xcd5e26eafda,0xa4a31437dd4,0xa4abeeeb3c4,0xa4a317c4fc3,0x87d4e990eb44,0x7088a05d8d,0x5c44a5daf36d,0xcd1a3a58520,0xa4a3cc9f4f7,0xa4a30d34eef,0x886bf025e,0x97e5397d5,0x5c44a5e523ca,0xa4a3cc9c717,0xaab115283,0xcd1ba84d68a,0xa4a86a15bb1,0xcd5f94e10f5,0xd399d1ef60a,0xcd1ba85059d,0xa9ec511a4,0xcd19addc253,0xcd5d8076dd6,0x87d4e989f46a,0xcd19ad53ad8,0xcd3bfab95d9,0xa4265686ef5,0xa4a307527ba,0x931ddc8f4,0xa4ae2124f5b,0x88660db29,0xa2c6dd0f0,0x87d4e9f10e95,0xa433e8edc82,0xcd19918de2f,0xa9ebc252c,0xa4a3294081e,0xa4a30d2b943,0x87fb57f0a,0x8865fb106,0x886bd8b00,0xa4aa485ff5d,0x8f44fb0b4,0x886604d6d,0x97e550a69,0xd355c90a729,0xcd19a346bcc,0x223bf2d8d,0x6628867f8,0xcd3aa67042b,0x29647460613,0xcd19ad6167c,0x5175093fe97,0x224aef8bf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelNA s14_T 6 s14_d_6_5 := levelStepA_fast (nl := 379) (nx := s14_x_5) (decHints s14_P 191 [0xc10e99ca0c99ba0c1b807faa0ce6f99,0xc6499dbf437f99842fcbf32f99ba0cca,0xa7f31daa99ea0ca7f6452f499da0c623,0xf30c0e99823c8affa0c6a0a99aaab1bf,0xf31b62f491494957f0b0c823c199447f,0x731d1b0cfaa2f3d98923c90d390d335b,0xbdd93f6a2b0ceb76ca7a0c6a1b0c31d6,0xccbf1693b0c31f3b0c9bf3b7f7bfb7f1,0x9d23c4c7f35982f33182f689adfa83b0,0xcd7f26d23cfa10d99ea0cd7f64abf445,0xdd910d8bdbf3d9d9bc2c31bc2c66a2b0,0xca7f269ad10d6a2b0c623c2626f10d10,0x9ebff0dfbf89492f5992febf41f6a2b0,0x7b5b09333c890b00debf21db2fab7c9c,0x8fbf]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2)) ++ (s14_d_6_3 ++ (s14_d_6_4 ++ s14_d_6_5)))
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := (LevelNA_append (LevelNA_append s14_l_6_0 (LevelNA_append s14_l_6_1 s14_l_6_2)) (LevelNA_append s14_l_6_3 (LevelNA_append s14_l_6_4 s14_l_6_5)))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1265 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := decSt W_tab 309 [0xa41b6669316,0xa4a30765a52,0xa41b666931f,0xa41c63bb704,0xa4a3076652f,0xa4a33f95153,0xa41c6547c8d,0xa4a51dfbfb0,0xc6b8cafb8250f,0xa4a309ed4c0,0xa41b6669c92,0xc6b8c7cc8c779,0xf78ffe2c2b4f3,0xc617b9f663255,0xa41d9925dee,0xa41b6723ab2,0xc61841cf89b19,0xa41b6669323,0xa41b666a89d,0xa41b4abc0e1,0xa45f374f548,0x296462a9dd7,0xa4a3088fa29,0xc6b90bb8c27fc,0xcc7c8adcaa3cc,0xa41c63bb708,0xa41c63bd281,0xa41c63a5d86,0xa41b666a8a3,0x2a9626ef140,0xc6b8ca8af7e8d,0xc6b8c7e797caa,0xa4a307609fb,0xa4a30766a03,0xa4a33f95627,0xa4a30a793cb,0xa4a30961e15,0xa4a341a7f34,0xcd19af63393,0xa4a32584c3d,0xcd5d7fd3b07,0xc6b8c9c7300cb,0xa4a308edee4,0xc6b8c9c6018b1,0xcd1b8bb6594,0xa4a30b4b07d,0x87f7d6836,0xa41c6547c7e,0xc6b8ca8c8288a,0xc6b8c9c6018a4,0xa4a308ecf3e,0xa4a308ed7a2,0xa4a51dfad95,0xcd1b8bb61f4,0xa41e25ee154,0xcd1c3489d5f,0xc6b8cca190a82,0xa41e25ecccf,0xcd1c34888da,0xc616463fa47b7,0xc6bb4d300d8f2,0xa4a308ecf4a,0x386620f3e95c,0x38684055999b,0x386627d58934,0x386620dcae51,0x386627f1029c,0xa420274e493,0x87fc7b5c9,0xa4a30fefe10,0xa4a30b4af44,0xa4a30760a28,0xc6b8cca18fd42,0xcd1e674469e,0x245a00d213ffd,0xa41e0c0fc81,0xa41e25ebf8c,0x87f7d66fd,0x87f58fadd,0x8aed41990,0xa41e25ebf8f,0x250a64afb,0xc6b8c9578d049,0xa4a3089170a,0xc6b8ca77626da,0xa41c65d3a4c,0xc6b8ca8d0e658,0xcd1c52c2fb4,0xa4a30978bd0,0xc6b8ca6ed325b,0xa4a30760991,0xa4a5c6cc73b,0xcd1c3487b9a,0xcd1b1d419a5,0xa9ed0a276,0xcd1c3d17036,0x234a4c5b8,0xcd1c3487b97,0xa9edf173c,0xcd1c3487bb7,0xa9ebd94fd,0xacab452a7,0xc616463faae50,0xc6164c1470d5f,0x106e7452bc0a593,0xa41c6547b45,0xc616463fa3a86,0xa41d44d3b36,0xc616463fa3a77,0x2a9805583d3,0xa4ac268f2ec,0xc6b8ca8c82751,0xc6b8c9c600f3d,0xf7932f3c870ff,0xa4a51de33c8,0xcd1b8b9e827,0xc6bb4d2f0dd1a,0xcf9ef4c2676,0xc6b8cafb8253b,0xa4a309ed4ec,0xa41b6669cbe,0xc6b8c7cc8fc95,0xf78ffe2c2ea0f,0xa41e7a5513c,0xc6b8cafb82518,0xc6b8cafb82eac,0x44134e14a8c13b,0xa421017ade6,0xc6b8ceb8297be,0xc6b8cafb6be7f,0xf793b537439e9,0xa41e7a55134,0xc6b8cafb82500,0xa4a309ed5e6,0xc6b8cafb8323f,0x386627d57719,0xa41e7ef9fff,0x87fa34978,0xc6b8cb0127a7b,0xa4a30d05ef0,0xa4a309ed5e4,0xa4a309ed4ad,0xa4a30760a29,0xc6b8cafb824ff,0xcd1cc136e5b,0xc61ca28f083d3,0x1763bd71c9d3034,0xa41b666b377,0xe69ece0f39b7,0xa41b672431b,0xc61513d20146c,0x4413459a7087d9,0xa41b6669b7e,0xa41b6669ca3,0xa41b678182d,0xc615129d97b35,0xa41b4b5e79e,0xc615129d97b38,0x2964634c494,0xa421aa4d135,0x1360b7764c132,0xa41b666967f,0x87f59045d,0xa41b676938a,0x386620cf7be3,0x87f58fae0,0x87f590a5f,0xa41b6669c7f,0x87f579564,0xa41b6669c82,0x224ae27ee,0xc6b8cbdc9a96c,0xa4a30aa7c7d,0xe6a0ed73d3fb,0xc6b8c7cc8d256,0xf78ffe2c2bfd0,0xc6b8cbdc9a980,0xa4a30aa7c91,0xa4a30aa7da6,0x8865eff93,0xa41b66692f3,0xc6b8c7e896766,0xa4a30760a2b,0xa4a30763013,0xc6b8c7e798737,0xa4a3074bb18,0xcd19ad4d096,0xe6a0ed73dd8f,0x116603e9cdebe18,0xc6b8c7f8cbc74,0xc25a87cf459,0x1165db7326eb05e,0xc617b9f66324a,0x881c497e7a6beb,0xa41b6723aa7,0xc61513d200bf8,0x4413459a707f65,0xa41b66692fb,0xa41b6669b56,0xc615129cf4731,0xa41b4abb39a,0xc615129cf4734,0x296462a9090,0xc6b8c95574cc1,0xa4a3088fa1e,0xf78fff6093d40,0xc6b8c7cc2e64e,0xf78ffe2bcd3c8,0xc6b8c95575669,0xa4a308903c6,0xc6b8c7e8970fa,0xcd19ae4ba56,0xa4a3076133d,0xa4a307617fc,0xc6b8c7e8516db,0xa4a30804abc,0xcd19ae0603a,0xc6b8d5dd0f8c6,0xa4a312f1229,0x4415d57eee9d34,0xc6b8c7e89676e,0xc6b8c7e8975c8,0xc6b8c7e796f41,0xc6b8c900f5495,0xf78fff609420f,0xa4a30760a51,0xa4a30762ee4,0x44134e147ff61b,0x44134e14800475,0x44134e147e8f7a,0xc6b8c7cc8dbfe,0xf78ffe2c2c978,0xa4a31c3ad5f,0xa4a30760a10,0xc6b8c7e7990df,0xa4a3074c4c0,0xc6b8c7e7990e2,0xcd19ad4da3e,0xc6b8c7e8ae381,0xa4a30861762]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelNA s14_T 7 s14_d_7_0 := levelStepA_fast (nl := 1265) (nx := s14_x_6) (decHints s14_P 3618 [0xf4460499401e4594934038040893e909,0x933cb6b5972d34080480293e909990c2,0x99053d44600472e4d96b0c0803803797,0xd6a7b0cfa53d4b672dfa29496b0c4979,0xb7b5191bfaebd919b3dfb3319fb33319,0x9e2d0777077759a07056a8b0c191,0x6683d08d03d00008d008dba70c90ea29,0xb950042d0935b93090be2d22103d1a1a,0x8dbb1e03890050d05a2e0854db91e0b9,0xb3495343e9db51beac935914dbb00040,0xd081d036d0800905968d34050434003a,0xb3ca3d0d3533538846d0050e7de7d0b1,0x3d4908d08d49295956d446d3559403da,0xe5989856d8a1b68d514d8a754dc972de,0x165d8a9fad5b5a98a983dc3dc95922d0,0x914d78d226b0c10866d0105b0511016b,0xc0803808032b790bd49330938033cb0,0x398dc2f088d03c2f2b04a73e0700d90c,0x929d91c0c0b88d3303d831afb3340d3e,0xd18da8d0032c0cb3d062d02929008000,0xdd998d83d983dd97b22d9d91bd9d927e,0x391e909795791b224967a4a8b44c0c7e,0x94041bd51e4134961bd4910bd3496490,0xa29498fa1bfa0c0c497999076d456049,0xb6694046a7c0cfa76d41d668dfa31d26,0x2bd46588d99430d47b44694545699907,0x53d61d9c0c8a0b7198ac2fc2f7998c0c,0xa99a90e99a9999996d9c0c876d41d50a,0x1c0c1c0c19ac0c96d99991598d80d990,0xabc0c2bdfa41d656d6afa01dfa70b8fa,0x6a141d65d6a21d91d6a4c0c4c0c26a26,0xd1f903f0f99ed1f93bd5a6dcc0c6a96d,0xe8dfc0c47ba6d50b6d8dc0cbedf9884b,0x5d05bd9aced0ef3d19edfc0cd6d41188,0x5d09b0000b3bd06bd8f3d8813ff3d397,0x7bd05939dbb0e2f75d059e8d0be2f591,0x3df3d19d4bd38bd59fede2f38f0eed59,0xbdf3d49dba80fd2baf3d75d0ba9af8df,0x3d0c09d50b199661fd0aed51139d59a9,0x6a9670c59da9f6d50fd99a97bd0a913f,0x4d2af6d5e6d12aeed4d0c2a29d110868,0x28afed5d0c8a9a4bbedfaf3d8a14d0cd,0xa96bd20d139139115185d5d0c8a859d5,0x3bb6bab3536d0c85d0b14b52b8bd6d0c,0xb7119b916b1451591949334190b73fb,0xe8d5943533995d776ced7d0c19abd114,0x917143951598bbd3341995dab373bb09,0xfa2b95d7f8d38d0c807d114b5d274d1b,0x12fd19396923f0696b1159b52ba5dd6d,0x8691b3bab389b523ffb0599b5b1ab85b,0xa11986969395f9f9692b5919bb8bf969,0xf919197b19199af96b11ab19dbd1f91d,0xd19197b1e1909a86d86d199a9d0c199b,0x7b0e1993d9a93d0e197b1927d1986d71,0xb77195bd2e7199acd0c1993d1c0d1919,0x9093b775d0771e3b7033f77490b77490,0x2f7090969d19ba7749091b1995dd2f71,0xde0d749e9099a1bc0d496b649528c5dd,0xd0e0c1929d2a461a8b6b66979d0e4937,0x57697957989d0e0c19192a56b137d369,0x9a599d4970b7570b7ded77397e9e97db,0xd1a90b12a9d39dba9391bc5d9a6bd739,0x9894d889d4b594d89e4d2e0c33f94d94,0x95953f09dab97490e2beb355edb90590,0x9b9de0d5974949bb09d2feb339d5049b,0xb3eb3eb3ab3eb33eb3eb3db5694fd0e4,0x2a42a4d0d2a3eb3eb3eb32b5919da48e,0x19fbdda2a45319b9d8b0b1969d3a4eed,0x8f0b90b900e0948f1e09e9090cd5947d,0x49fbddae7d05094e0c49dabbdda49b93,0xfed8a7ea4978a497d2f4970b7778858f,0x1b58f4947d198a75753f4919a5d19497,0xdc5d0e598bd8a9ab749bb2beb355bb08,0xb591cd0e8a9a9590b5fd8a9594fd5900,0x559f2fe4d8ab59aad80ea922da9a959a,0x920d016974d177df2f68f00d0cd8a94b,0xdf9dac3f19863f16970d019e5d20df9f,0x63ffb37baba72a1de5d2cd20dc3f886f,0xa1d83cd7979a1d49cb097b19b5d2b71d,0xe0d5e0d791b499a20d5cda1d88f5dba7,0xdb96e0c79a1d797958a1d6cd8b5b187d,0x937d12a2a6120d1e8616ba1d8883f8a1,0x6fd5117e0c8afd2a517e0c13bf5d30b1,0x2d2b07d0e4b5bbe9091b496939c2d539,0xd4979a964d0bafd4b564d4bd8d3ba8fc,0x9497b1917dc0d97d2b278a8a72a1d7a1,0x17151120d11517cdc6d8a7d8a5c6ddb2,0xb14b55cd0bab279d20d20d1390b139b9,0xb69869bb691974d185f98bf98e0c7cd0,0xdaf9f99bf98b0ef9ab869d8f8bf9869b,0xcff9f919a3fc3f69bb6919dac3f1993f,0xf8f3f5b1e0d5e0dc3fdacfd19e3f698a,0xba7ba9ba1d88dfd8a1d7a1db99ba1d93,0x1d814fa1d719198ba3f19b5d777baba7,0x5b15b19b569a1d7888824f19ba7a1d7a,0x20d15b169ab1954f485b15b15b145b11,0x7e0cda7e0c19dfd42a2a42a42a15b169,0xd119f517e0cdaffd198dcf2a4511924f,0xbd8d5b81bd8f07d0ea9b964d7ecf6920,0x4bd8d888fcfa9a964d3bdcfa9f8f64d4,0x4fa94b5a9d8defd0e4bd8dabd4ea964d,0xaa1da1d7a1d70b77764d64d74fd8d0b5,0x757c6dc6d19c6dcfd1917d78a8a78a78,0x1b0b704f09ae0c7c6dc6d3b1bffd198a,0xd90d7b190fb802910f4cd0900f3cd3b7,0xc9d194b71924ff5d1e1969d0b19e6d90,0x84f12d19d34fcb0919d3092919d8cd19,0xdcb294927dbe0c49db3d036b0929cb29,0x9bd729b79cd6ed12dc9d12d762d44f7f,0x4da0da0dd9a0d7b27b22b7b25cdc5d9a,0x94d9cda0d8cd5b7294d60de4d1ba0d9,0x98ed1196cd8b6969c0d6969199a8edfb,0x9a39b8f4952683fb9d6937d69abb6986,0xd191947dce0c19d4d3b7b4e194fd279d,0xdf0d11f0d3e1acdce0c19eb7619ffda7,0xf0df0d868cd51d0cdde0cf0d10d89df0,0x1d29a21d27cdd5d9a85d729b7de0cacd,0x1d77dee0c21d21d6a21d94d94d221d22,0xbcd077707779a006ee0c21dacd21d179,0xbbcd94f620f4994f00008d0490c90009,0x77d9d7ccd740fea2977a4f7730f1e700,0x707093b7fb1e0a4f39f0230f70269c7d,0x9d496979039f740f72f9d70e9d2e701e,0xd7d70ad51e73b7090f9d26bbcde9d1ad,0x9f00ad52126950f77b4f749f891ad295,0x88c4ff3d3983df0a62c59a69f0f3d185,0xb69698fb09ad7d1396b69fdcdfe0cf3d,0x62c8777699aab8692ad01919c0d69698,0x770e2bfb06df769bb8769fcd877870a,0xdf697df77492e2b69ecd6919093b73df,0x2b1ad5269fcd69694df89dfd2f709098,0xd8879f7a1de9091b498b69c0dadf6939,0x87779f77df07752ad01e757e4f0f0ca1,0xb6b6197bb4f61a8b2e69f4f1f0c7799f,0x5699b57970fab86999f696b189f38dfb,0xfcb7878769cb75df773969e9e9690979,0xd80f399a15f394b9df9adcd69399b705,0xf6994d89d4f00d6df1a9fb94d50f12e2,0xd049825f1e009007007700fb94d88f4,0x2977780dd77ea77c9770a0f4990f0005,0xd2900c97030f0ea070007c973ad755f,0x90070a4f72b0dd7075f50d65f000b0f5,0x781d049055f0ccd085f49029298e92,0xa9f7077077077707297e9297a5f4995f,0xb5f7c0f70777070729729729297b9f7,0xb95f765fcaca3b90f88c9fca4b94f497,0x2d4b20f8e0fc975fc9a0f7701ddca0b0,0xd49c5f7000e0992d2b0b0ba5f792dc99,0x1afbad88f9f09c9ddfea29bad49cdfba,0x29491bc982afe7f7f7dc90f0fc900909,0xba0ea290084ad1e009c9c9e7f8d5f09,0xc5f0f7d003dd50d2dd00006d50dba7ba,0xdf050d50dc985dd2e50d0801f0f0fc90,0xb06d702af4af096adc950d50d8811f0e,0x24d8889b2c24dc97ad24dea2924d4983,0x97ad25d25d706fc90c986dc909cdff5f,0x981d1e09cb0909c9c925d88fdf291bc,0x94b9b2c81d81d4912dedf081d012d009,0x770729ba0821f81d498816f0090981d4,0x3b77b2d4b9ddb2d7b2dd5f0f9f00ba7,0x2941f4926f70bc2c0989adb2d783b16f,0xb0b3be5f1eca7dd90d03d0af3ac9ec2c,0x3af3a8dddca51fca90d80d2c3a36fca2,0x1f90d6af3a0b11dcaca90d7b2ddca11d,0xd294971fc9ba7c907d2c098eddcaca3,0x9c9ab2b21f0ec9f5fc9c96adc93ddc90,0xd83d1af00dc9c991fc981fa0dc98afc,0xb3bcdda0d6c2c3b09e1d92dc992dc98a,0x9a0035f00fb079c0d25f1b2fb092dc95,0xaf701e27001dd2c0499af000c0d00190,0xd0002c0d0a0fdd2c7aaf90ffd2c202a,0xeaffb06919daf52fb0caf0490e2c000c,0x5e2cab869694e2c1939a1de90979869,0xdc0d069adffb069199a006e2c0190fb,0xf9a8f0c0c0d198e2c6956f070d019497,0xfdd49b1f00050d049002bdaf03e909fa,0xc02028d078e9094906b660202eafa1d6,0xd0ed02038d001b4e2c0402066f049ce2,0xf33a76f60f2c669f2d6b649669c1f038,0xd2b2bcaf172d1f8f2d0bce2c2f2db1,0x7220bf220739df0c21b0b66f222fdd0b,0x93b7712790bf45f776f1d0dd120286f0,0x1a86faaf3ad2025f2c772227223925b0,0xad0ea0700ff0c1e08903b770095f2c,0x73001ce1f50da6f00096f50d293e0ab7,0x75703297e9e97090890d7d101c796f59,0x5f49029009e92901ed7f1f705701e7ab,0xd4980b6f492ed00581d0490b1d049f08,0xca4b59b1fd0d0e11dc6f302fcab4f311,0xf89fdde1d578912fca2a0bf1f5a6f2a4,0xda9a992de1d50f5922d0eaba9d6f89e1,0x579c0d24ad125b192d12fa90b1ed592,0xf0c0de6f000f9c0d0019001005ad00fb,0x57a6f1a12dd1f2dbb96ff1d506d739f6,0xd00522bfc0d01f12df1e1f2f6f3dd392,0xc0d17f000503cc0d190104dd0020d20,0x50cb0f69f27f73939f1d25dd32f3922f,0x97950c44d88842f0e44d244d2bf56dd9,0x57f038d47f05042f38d700397005003,0xd62f05052f28d99011f00c4f50790079,0x11a8884b3edf2d7dd60f123bf072f028,0xf2d0b47f5f2d19f2d186f8dda50c65f1,0xf6ad301c75fdcd393922527396bfa50c,0x2f7757939db27f301c24b0b57f51e222,0x1c778bf7739a1de9093b77958b69393,0x7999dd74742f87f806b13c397ada13c4,0xa13c19bf1a3ed1e5f8bf637f15af4960,0x97920282f00220392e909c0dfb062f5f,0x202abf002b13c2579203906f00fb0793,0x419abf182fadd97f6708ad2ad5039736,0x123c69e9094fb00fb0b9faba92a9f11d,0x77e9e97097956b657992f0869fb00398,0xb0b36b649669dbfb40c7cbf7207787f7,0xf1faaaa1cbf33501c3a4cbdbaa623c6c,0x7f39dbfab7039a7f501caaaa1a7aa47f,0x8989601ccba921d92f120a823c66f395,0xc40601cd1da7fd1d27d1dd1d1ed0ad1d,0xf2a2a194192ab7f4a2faabdd99f4923,0xc7f801caaaa1a5aa990ed30d31f801cc]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decSt W_tab 309 [0xc6b8c7e8ae384,0xcd19ae62ce0,0xa4a307609ce,0xc6b90bb91e4f9,0xa4a33f9041b,0xc6b8c7e796f3e,0xf78ffe2c29e04,0xc6b8c7cc8b0e7,0xa4a307499a9,0xc6b8d9999f7c0,0xc6b8c7cc8b0a4,0xa4a32484592,0xc6b8c7cc8b0b5,0x6f5edc313f0eb8,0xc6b8c7cc8b08d,0xcd19923f9e9,0xa4a307609cf,0xc6b8cd121bf7b,0xf78ffe33ff352,0xcd19ad52040,0xcd19b17bd30,0xf7963a7ebab8c,0xa41d993cd16,0xa41b6723aea,0xa41b66e3508,0xa41b4ac0479,0xa45f37538e0,0x296462ae16f,0xa41d993ccd4,0xa41d993cd02,0xc617b9f6635e2,0xa41d993d674,0xc617b9f8ef776,0xc617b9f7632ed,0x441345bd9db952,0x386620ec9f4f,0xc617c5b91ec22,0xa4272924cb7,0xc617c01e2400b,0xa4218e2a0a0,0xc61844025d4fb,0xa41d993ccd7,0xa41d993d2d6,0xc617b9f663242,0xa41d9925ddb,0xa41b6669317,0xa70690bd312,0xc617b9f663245,0x2c0bbc17ba1,0xa421aa4d12d,0x70c3c245fd11,0xa41b6723aa8,0xc61513d200bf9,0x4413459a707f66,0xa41b66de55e,0xc615129cf4866,0xa41b4abb4cf,0xc615129cf4869,0x296462a91c5,0xa4236c7d9fd,0x87fc355ae,0xc61513d200c27,0xa41b66e1ce4,0xc615129cf7fec,0xa41b4abec55,0xa45f37520bc,0x296462ac94b,0x70bd679b243f,0x5d67111bfd,0xa41b6fc9cfe,0xa43064a3afb,0x70c3c245fd14,0x70c3c2460313,0x70c3c2448e18,0x70c3c5c8ef37,0xc616cc3a5fe8b,0xa41cd430da0,0xa41cd4478f1,0x87f6beb52,0xc61515b0548ed,0xc61513d200f90,0x296597b58ec,0xc61841cf89ea6,0xa41b6669682,0xa41b66692e6,0xc615129d39da9,0xa41b4b00a12,0xa45f3793e79,0x296462ee708,0xa41b6723ae7,0xa41cd448299,0x87f6bf4fa,0xa41b6723abb,0xa41b68f61b3,0xa41b6769d2a,0x224be2896,0xa41e09c98a8,0xa41b6723aab,0x87f590460,0xa41b6723aae,0x87f5900c4,0xa41b6723a9f,0x87f633384,0x882e794a3,0x224b9c60e,0xa428eb55587,0xa41b73e2cc3,0x386620f6d21e,0xa41b68f5816,0xa41b68f5e15,0xa41b6669359,0xa41e5e1b1b6,0x29677608eac,0xc61f49cdc87d6,0xa423dd09c31,0x385fc634a01c,0xc61841d089bb1,0xc61513d200bfc,0xa41b676938d,0xa41b676998c,0xa41b6669305,0xa41c7fc7859,0xa4606c5acc0,0x296597b554f,0xa41b666b23a,0x87f592018,0xa42799b0eeb,0x4413459a707f69,0x386620cf7be6,0x386620cf81e5,0x386620ce0cea,0x386624526e09,0xc304573f747,0xaf1e0819e91,0xa41e09c8f0b,0xa41e09c950a,0xc61841cf89b06,0xa41e09b200f,0xa41b6669327,0x2c93953e465,0xa41b6669338,0xa41b66692f9,0xa41b6669319,0xc615129cf4c05,0xa41b4abb86e,0xa45f374ecd5,0xc615129cf4c08,0x296462a9564,0xa41b666a07f,0xa41b666a040,0x87f58face,0xa41b666a060,0xa41b666a01e,0x87f579903,0x882dbfa22,0xa41b666a021,0x224ae2b8d,0xa41b66ddce9,0x87f5ed5ce,0x882e336ed,0xa41b66ddcec,0x224b56858,0xc615129cf3e07,0xa41b6e9ac59,0xa41b66692f1,0xc615129cf3d96,0xa41b66692e4,0xa41b6669302,0xa45f374de59,0x296462a86e8,0xa41b4abaa70,0xa4252e973dc,0xa41b4abaa0c,0xa41b4aba9ff,0xa41b4abaa1d,0x5c449ed3a4f0,0x8812103f6,0xa41b4aba9f5,0x222f33561,0xa45f374e460,0x661bc6fcc,0xa41b666dc79,0xa42090eebab,0x29646836772,0x224f12304,0x2fa0b5dbecc,0xa4a3088fa5e,0xc6b90bb8c67f5,0xc6b8c95574cd5,0xc6b8c957ea300,0xf791b7c9f2942,0xc6b8c9565de77,0xcd1b1c127d3,0xc6b8d193b860c,0xf791ba502f433,0xc61645cf17844,0xc6b8c95574cc8,0xc6b8c95575663,0xc6b8c9555e168,0xc6b8c7e796a56,0xc6bac555e7323,0xf791b7c8f2c36,0xa4a3088fa32,0xc6b8c95d78255,0xc6b8c9578cf1c,0xcd1b1d41878,0xa41c64ea765,0xc6b8ca8c25371,0xa4a3088fa25,0xa4a308903c0,0xc6b8c9555e17f,0xa4a30749e37,0xa4a4ad57668,0xcd1b1b12ac7,0xc6b8c95574cd4,0xa4a30891bde,0xcd1b1b2a358,0xa4a30890759,0xa4a30f6403a,0xa41c64ea892,0xc6b8ca8c2549e,0xa4a3088fb4d,0xa4a3088fa16,0xa4a30760988,0xa4a4ad6e1b9,0xcd1b1b29618,0xa4a3088fa31,0xa4a3089657f,0x87f66284f,0xa4a309911ab,0x8865ee3d6,0xa4a3088fa2d,0x8865ed305,0x88674ad8a,0xa9ed08585,0xc6b8cbdc9a968,0xa4a30aa7c79,0xf78fff6093d54,0xc6b8c7cc2fe72,0xf78ffe2bcebec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelNA s14_T 7 s14_d_7_1 := levelStepA_fast (nl := 1265) (nx := s14_x_6) (decHints s14_P 4228 [0x99a92a92a9d23c9972f99c1f9ada9700,0x1dc7fd1d25d1dd1d80dcdd901cb5ff4f,0xd7f08fb0fb00039396969e92b69690bd,0x494941f0e496491b4954955626f661a6,0x1d7fec2c169f23c491a923c4979cb3bf,0x2f1169eb369c9f8ebf52d36f70f1f23c,0x3c2ad9f0bfbfb2fab19a2f6969194ed0,0xf2b333c6633c4533c62a67af6466943,0x3ca01c3b623c491a5bfbb76f51fa01cd,0x188a33c77f6933c146f733c6ddd16983,0xdd833c1b2f8e33c16bf1d1fedd2ad33c,0xd3ba7f21a52d12f10d52d51d61fb50c1,0x229bf27727e9093b77956b6579b50c52,0x2043c2e0f271f5b12b01c2d33c77b01c,0xbf222d6f89243c00d143c39280f1392e,0xc522a9281fc01ce9f15f39b01c2fb6bd,0x949ab33090991f80f1c01c2f33ca9823,0xbb035a890050d05a000598343c340,0x904032d474434d01c4459543cbb0004,0x59843c43a36b595bab3ca2e38643c404,0x598980b643c4949098443c1bc90e4929,0x909943c59743cbb5909bb5900dc90e,0x88d43c09c9c43c8b949b43cbada43c70,0x888153c09894942d15d000e09053cbad,0x15da43cbb0b915d753c500b90653c098,0x8988b53c50da53c42d953c15d0853cb9,0xb43c5b098463c09953c090988888e53c,0x942d0942d88663c42d042df942d0942d,0xb949bb09490949bb0942d42d888963c0,0x9498d63c498949763cbad093a53c5049,0xc50b9c43cbb09b9863c09b53c09f63c4,0x3ce01c294942d563c09073c09383b753,0xb9b9309093309eab949773c098888817,0x3cb9873cbb09b9173cb9499be53cb900,0xb9273c71ba63c2bd43c40b90503b9897,0xc42d0935d030930938c73cb9b73cbb09,0xb1b873c6b59373ccacb063c4d0d2be43,0xb92bab343c4b89b98bb09b95e93b9881,0x443c494929bad81be73cb9bb098b163c,0xb0b1b1b973c09c97b8b263c7e3d54deb,0x8483c89673c42dcb553c4b8942db9b90,0xc9f63ca922dc3d053c5900d683c8942d,0x49883c49783c5005e0980b1b1ba73c09,0xdc90c9009d83cbad88a83c0989983c29,0xc9c9e7f8f83c09291bc9e83ce7f704,0x90050d0a43c004d0005a8900783c05a0,0x59493c09393c50d293c000193c50d00c,0x2900c909b43c5b09883cea193c593c6b,0x9b2df83c070d43c032d0a83c4ba29029,0x3ab83c349893c09309793cb2d693c000,0xb093c3acaca593a8993c3a33acae43c,0xdbad93c09c93c09b93cca693c3a3a09,0xdd83c598f93cc9e93c89393cc900d0b0,0x992d2b793c00d3b0992dc992d053c00,0x63d294942d1a3c111c4971d50460c02e,0x2d71d0460c0460c04e0988882a3c0989,0x49887a3c0090942d4942d073c111c494,0x9089890a3d9b1a3c63d09ba3c42daa3c,0xda3c000932d00153c703b2a3c04411c8,0xaca3a3a0b3c3a33a253c3a3c30930988,0xb5a3c1e492982bda3c3a3a0943d593a3,0x89b95a0b1bea3c494909a4dc949453c3,0xd3b0900d553cc900d3b6a3cbb595a4b,0x984b3c00048950b90b91e00981bfa3c0,0x5a898b3c59c959c9086b3c0b90b9000b,0xbb095a89cb3cc9bb3c59ab3c09b3c089,0x334db3c89c90932938b3c59453e83cb9,0x49e7fc935a5049b949bb09496b59eb3c,0xbb0909b94b5b095a49498fb3c495b09,0xc3cbb09b949b9db3cb9b0db909b3cb1d,0x3cb9432d0f83c05b9504b89b9b9b1d81,0x4b3c593a093c359b932d83c3cbb3b7fb,0x90b0b1c3c6b590c3c4d0d59d0dbb3c59,0xe3dc9e3dcb3cc95b3cc9494929e7f595,0x56c3c505b00c9c980b2c3c09c9eb3c7,0x9653c0887c3c000f95b05b05b082d2e,0xc3c482dbc3c71d55aac3c0f9bb04adbb,0x2d3c0888ec3cf9dc3c8955f92949f9c,0x2d4d3cf971d05b0f93d3c034d082d5ad,0x9d3c82d87d3c5b06d3c082d5d3c0ef98,0x6db9450cc3c5350bc3cbd3c3ad3c34d,0xc0cf4448cd3c496f4445424d46c3c545,0x81d07bdc3c000fd3c89009050ea505d3,0x898e909880e3c005cd3ce7d0e7d0e7d0,0x5dd3cab00ab0ab00050294903e3c80,0x87e3c36e3c42a59ec3c345080a984e3c,0xc55942aa6fcab1f4b3c2ddd0d43d4598,0xb3ce3d498a50d492950d8ae3c2a2b0e3,0x8a2b1e3c50cf8a78a14d7b6b8c3c72d5,0xb9c3c593dd1b5a4555a8955ab90bae3c,0x81cfa9a92e3c5a9e1fa959c9fdd7b6,0x3c071d59de3cbb0004711cbb000350d0,0x34d88fe3c82dee3cbb06b3c01f15d085,0x3c071d00888884f3c89553f3c50d2f3c,0xcf3c82dbf3c82d07b3c34d082d4dd0af,0x4d304c82d88004c0ff3c082def3c34d8,0x4c000704c50d50d3e08504c1e0404c3,0xdb59ee3cb04c05950da04c03904c50d8,0xd5dde04c035950d59598c04c59450d59,0x9598014c592cfdb5950d590f3c5059a3,0xd6dd193c953c48314c4a3da3d59214c5,0x4ccbd4cbd4cbd704c0bfe3c45514c4cb,0xd50dc90cad3cfcbdb14c4a14c488861,0x88d14c895a2cf50dc95950d50ef3c5a5,0x898124c00024c05989e98905a50dc9,0x324c0614c09b3cb1d00ebd0e53c0b0d0,0x9b4f3c008924c08724c0624c0b0d088,0x24c050b1dd14cb1d5b014cebdc04cebd,0x34c0034cbb08989f24cb1de24cebd88b,0x90088234c0814c3fd09b5f3c3e055001,0x2d03fd11f0f53c05a9ab0734c08534ce,0xc05032de14c32d6b114c3fdd04cab3c3,0x59c34cbb0bb0b34c32da34c3fd8bbb24,0x9443f596f3c59597dd063cab35a89459,0x44c59f34c59e34c593babc24c59b14c5,0x43d43f8dd293cd0d43d43d244c0e5980,0x5b3b8b324c55959f14c43f804cbb3c59,0xc543ce3da4da4d6e50d444c59344c43f,0x4c550dc98bdb9b9bde3ccb3cc9a4d263,0x955a5a644c5a89544cc94b1b5b3b8b42,0x3c59c96ad393c363c591b0e5adb595a8,0x9444c595b3b8b524c589c959c93b9b9f,0x89490949744c093a04c52b49493544cc,0x949ab35b5349bb09944c49b9844cb94b,0x5d598a44c290e4bf925d744c59493344,0xc4981db1d49c04cb904909b934959592,0xd4b2db9444534d44c49c44c4948d3a44,0x94933354309e44cb2d4448d3b44c7432,0x943ca844c3e359493449359493594935,0x5992d944c0e59db59ebca34c44c3ab35,0xca3c593c3314c392d59598d44c3c98a9,0x4cb9bb0963d294942d0934be04cb95e9,0x94cf334354c59254c5947ad8054cb9f4,0xc09b93b4d614cbb090933c9eaea32cf5,0xb11cb1d354c81d495b014ccd3cb90554,0xc11c32d4749ddb91e4534888654cb4d3,0x4c5945afab334933543098a54c44b4d3,0x43e5ff44c2e359c54c34654c359ab3a1,0xd492924d595cf34754c3ebca3b14c594,0xb854c3c94cf8b214c0cf772d054c4924,0xc98a959f5f154c5924d59db1e59880b0,0x95290f95b0508e909e54c59590b954c3,0xb463c8e9005a8f54c00048905b05b008,0x4c59c9598950c907bac3c0890c906f00,0x89464cc9364c59264c0164c0895a8925,0x64c4989894925d25d35a504949bb095a,0x764c316d0bb09963c09b9ab35a494985,0x49b1d7ba44cb9164cb1d04be60c09b98,0x3c0585f94b3f9b1db1d8964c16d8981d,0xd8b64c16dab7564c32d4b44cb908ada6,0x54c59593aadd59ab359d64c595932d32,0xd25d59591b0b964cdb59664c4364c59f,0xcf7464cc9064cc993dc949c63c492925,0x949b93c952b491bc9c90b0ba64c89c94,0x3bbb0925d773cc9b949f64cb9bb09490,0x91bc9c925d88074c89ea291bc91bc950,0xd4981d074c49d14cb90374c494909b92,0xb90e0d0529e0d574c4949474c45d4981,0xcb2d8674c45d49b2d7b2d174c4b2db2d,0xcaf64c3aa74c3974cca274c349349874,0x9c74cca3b0b474c49ebcaf14c4b1fca,0xc491bc91bc9c949492949894949350bb,0x8a9fdd0ec900d5b89295a5ac9492b774,0x93ea29335e9093c9c92b1b574c1bc9c9,0x4c35e909b959d74c3409359ab3093098,0xb09b949024c0bb09bb0e09bb0989b9e7,0xb98b9184c35e9e9bb09b9084c49f74cb,0xbb0909b988284cbb09b98124c0bb0909,0x4ccaf74c3330d584c3a34b873c3a3a33,0x9298684c30d09324c1c3c3a57d5b5928,0xc2c3c49973c4949384c49d74c29291e4,0x89484c89b9bb0909890b684c61d09424,0x59898980d8984cb1d00d89524cb1d00d,0x8784c80d0967d00da73c00dc9084cbb,0x64c624c0bb0909309b1db981d81d0eb9,0x9bb09b1db9e84cb9b9088b84cbb09b97,0x94c49f84cbb09b949724c009bb0e09b,0x3cb985f49b936d294cb9194cb9b9e9b9,0xb981d374c49864c554c81d49b9824cfd,0x9b9b0d0b98594c81d498394cf11cb9ea,0x9b98924c00909bb09bb0981db9794cb,0xc330db1db94c81d49b9009b988894cbb,0x4c754c57dc44cc24c18f46d394c3ab84,0x1a4c57d0a4c18ff94c3a88c94c30d396,0xe3c57d2ed3a894c3a3bf84c330d30d8,0xd30d30dd0d30d0930d57d474c18fd24c,0x1d4981d4981d4981d81d4949883a4c57,0x24c1e3cc20c55d49994c49c84c2961d6,0xbc94c61d61dea490949a64c854cc20ce,0x980d81d498a4c3be7db9b1d009b981b5,0xcb1d954cb1df24cb1d2e3cb1d3b594c8,0xa4c9cfb1d00db1d0b4a4c80d89b1d574,0x94c00dd84c8980d80d67db1daa4cb1d9,0xd0980d67dd44c67db6f9cffad00d4b0,0x4ba4c40457a4c67d6bd94c80d80d22d8,0xcf30d3b64c478f4bddb73c1e4344ca4c,0x2a2a42a432a2a41b4c40b4c4fa4c4486,0xdd0d45478f674c3c3cda3c78f31f693c,0xab2d7b2d7b2db2d777882b4c78f30d30,0x54c4c3cea3cc73c643c8a8a78a7298a8,0x21c032d581b3b6cf61d61dea757c64ca,0xc32dfa3c9ad1ea9eba9732d7b4c4b900,0xb34ca9a90b3b4c80d8932d874c32db54,0x3c1ea9eba9a988f32d9b4c32d8b4c32d,0xd22d4b5a988fe44c88fcdd793cd73c74,0x5e9893c1e3121c6b4c88f4bea4c80d80,0xb59bb4c3094b9ab3ab3ab4c493093ab3,0xf3eb1b48cb4c44050480089029054e96,0x941f49495a894949294955490bb09326,0xbb09eb4c49caba4c0e49d64c493c34c4,0xb4c59fbb94c59ab359ec2c2949db5b50,0x73c843cc9fb4c78bb4c490e0b492959f,0xe59890c4cfbc94c3fb5cfd34c31d56df,0x9f0d5936f083c5959eb4c59db4c59bb1,0xe34c0e3a3593aca3a0c4cfbd94c398f5,0x3c4c3ab34993c343a381c4cfa4c3a83a,0x446e3c402f435d595c4c34584c33ab38,0x4c02f8c4c3a86c4c4f94c449e3c7af43,0xcaa93ccc4cca3bc4c59ac4c974c2a49c,0x3adc4ccaeb0a4c49caa74c144cc6f51f,0xc4ceb1a4c0e59dddab359974c46e3c59,0x34244c5943fc4c33a46fab3cc4c3359e,0xca3593d4c42a4c332d4c31d4cab30d4c,0x4cae3c5c3c1b3c3bec4c31d82b1c4c6e,0xd4c2b4c31d3a4c684ceacad0dca31d34,0xb3cedd59ebca592a459596d4cab35984,0x4d4cdb4a4cdb59c74c59444c591cf592,0x7c4c592c4c98f598d4cf0d597d4c0e59,0xd59d0d59f0d12f98f61fb93c59dc4c59,0x4c4949295d4c98f4b4cf0d5a4c784c22,0xcc9ce3cc93b3c0ec9ad4cc98a7c9c99d,0x9bd4c0ec94d4cdb6a4c89c9e54cc9544,0x92dc992dc992d92dc9dd4cc9cd4c21dc,0xd7a4c884c22dc9eac921d65d383c943c,0x9b9355b9e989b9d93cb95d4c8b6b4c21,0xb095a1b6d4cbb09b9644c5abb09b9294,0xd4c5959db8a4c3592949db595b5071fb,0x4c683c590e5a22df93c483c0e5adb59a,0x59895a892b7d4c8b4c484c984cb9c9ed,0xc589c980ea959c981f0a3c583c595adb,0x3c5959db59cd4cc98d4c8a9a99a4ca84,0x16b1dd4c5959dbaa4c59c98a95991f68,0x4cc0d5b1de3c1e4c1080e4c010fd4c00,0x20d20d1fe3c1a6d69ee3cf96b1e0d22e,0x3c2bfa6d3e4cf9b7d2e4cf974df90f3c,0x2f3c56b1219b7d888884e4c1f3cb7d6c,0xe4cc0d01fba4bd190b7d3f3c5f9fd4c0,0x56e4c0390a95e4c5f3ca9aed65b1ba24,0x7f3cc8d690e4c393962a6f3c120d019b,0x20d13920d8a9e4c8f3c8abed1e4c8e4c,0x90ce4c0c0dbe4c000ae4cc0d1e09f3c1,0xc0ef9dad3f19ae4ccf3c20dbf3cf9191,0x91e0d3f88fe4cf98de4cdf3cd3ff9503,0xd02f4c00de4cc0d9a004dd004bdc0d1,0xed5b1e04f4c61010ef3cf99a5b03f4cc,0x107f4c085f4c000ee4c3d0c0004c000a,0xd11af4c088f4c0005b008fd01000f91,0x84d19be4ccf4cc2d619b0f4c104cc8d2,0xb5f4c02f4cc2db8d204c84d7c3c17fda,0x4d8c3cbedf4df4d0ec0d19ef4c84d3b1,0xdff4cf4d2b1b6f4c01f4c9a93d304cf,0xd9c3c22f20d26d26d9ace4c20df91f92,0x9ac3c15b126d82b1b7f4c03f4c404c26,0x1c196b1005c7b619791170d1bc3c6b1f,0x1b7dcc3c20d1ab85b1142b2114391132,0xb7d8405c1305cb7d8105c3974d70d16b,0x605c193949e91b19869c0d8691b49521,0x105c19c0d1e1904ad72190705c490e19,0x5c1919805c2baba1979791919cb1b19,0xc5b050f9e0d79249205c8b5b1a05c199,0x9955f970d07605cf9305c470d08fd005,0xe15b1695b1169e05c421c88b05c1805c,0x69b05c17b62a1eb3bb6919ec3c6120d1,0x9fc3c6966d399b5e909790e9b5391ab8,0x19f05cab869c05c1869405c6969bb691,0x19505c1919f4d0d3c721978d19197919,0x20d11015cf4d1919d05c128a8a192949,0xbab2705c26d1fb11d3c13920d111391,0xc000fb0100019026d8f05c1e05c1a05c,0xe5d70d04d3c19020d08115c000f913d3,0x9005ad0190415c521c0e19315c1e85b1,0x515c0199a9a019a3f63fc0d0e1909a01,0x20d5d3c5b0815c9ac0d19715c0615c19,0x621c9a9a8915c1199a70d087d8b69e5d,0xef970d08fd315c0f95b0005b0f920d,0xc8fd8b15c20d070d03d0c915c70d515c,0xd1696970d6985b11e15c3d0c421c0d15,0xc869e3f73f6969bb69197d3c69115c20,0x25cc2d69bb69869b8d69f15cab19b15,0x15c19615c84dc2d84dda8d3c84d19e6f,0xd84dda125c19c15cb8d20d69da84d19a,0xd19215c7b19c0dc0d0e19c0d19225cc2,0x9af4d19cfd97d19f4d9ac0d93d9d3cf4,0xd1325c9af4df4d125c19d15c93d20d19,0xdad3c26d9af6f0e20d120d120d20d120,0xb8e15c28f20d19a815c0e26d9a415c26,0x9f425c504c5b6d12fb026d26d325c9a1,0x525c9a0604c000b6d0019020dfb005,0x1704c2e4ce0d425c59f725c0c0d625c0,0x904c2ce4c725c7804cf2d825c]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decSt W_tab 309 [0xc6b8d7d785571,0xa4a31494bab,0xc6b8c7ea22be2,0xc6b8c7ea2357d,0xc6164462392d5,0xf7932d5f1c95d,0xc6b8c7e896759,0xc6b8c7e8970f4,0xc6b90ced88428,0xf7930b68d2f2c,0xcd25fcb69e7,0x2a9627edc31,0xf78fff6093d47,0xcd19ae4b0b5,0xcd19ae4ba50,0xcd19ad4b3c9,0xcd1ac6a991d,0xcd5eb33cd84,0xa41c63bc06d,0xcc7c8adcaa3bd,0xa41c63bb6cb,0xa41c63bc066,0xc6164461395c6,0xa41c63a4b6b,0xa41b6669688,0x2a9626edf25,0xc6b8ca8af62d7,0xc6b8ca8af6c72,0xc6b8ca8adf777,0xa4a30749e47,0xc6b8c7e796a86,0xc6b8c7cc2eec1,0xc6b90bb8c2328,0xf78ffe2bcdc3b,0xc6b8c7e7977ad,0xa4a3074ab8e,0x8865ed315,0xa4a315f2642,0xc6b8c7e7977cd,0xa4a307609b8,0xa4a30762062,0xc6b8c7e797786,0xa4a3074ab67,0xa4a33f90c86,0xcd19ad4c0e5,0xa4a30a793bc,0xc6b8c7e850f9d,0xa4a3080437e,0xa4a3404a49d,0xcd19ae058fc,0xa4a307609ee,0xa4a30761333,0xc6b8c7e796a4c,0xc6b90bb8c110d,0xc6b8c7cc2dd23,0xa4a307499c9,0xa4a30bbf825,0x8865f0e0f,0xc6b8c7cc2dcc0,0xa4a3080412e,0xc6b8c7cc2dcb3,0x5c46be3842c0,0xa4a324271a6,0xcd1991e2605,0xcd5d7e76070,0xa41c63c6827,0xa4a34cf2092,0x13862858ea7d9f4,0x880ade777,0x102cd9ed79706,0x1386230ba3aba7b,0x102cd9eca7a57,0xa4a31d811cc,0x9a17f5b9b,0x9a1824592,0x87f58fb44,0x102cda5d1cc59,0xa42e4e0c24b,0xa4a3076bc17,0x44134e14a74c3c,0x386627d575ea,0xa4a311c2184,0xf790013ee742e,0xa4a311c218a,0xa4a30761131,0xa4a309d66f2,0xcd19afd7c70,0xa4a30760a15,0xc6b8e18391328,0xa4293fbf470,0xc61650b0a4c0a,0xc6c7e79561121,0xcd19ae4b0c1,0x385fd5f9d099,0x386840342354,0x386843c708e4,0xc6164462392da,0xd00264f41322a,0xf6ebc23c6dc49,0xcc7c8adcab0fc,0xc6164c12e54e8,0xd9c90d12fcb4,0xc6164462392d3,0xa41c63bc405,0xa41c63bb6ea,0xa41c64a4876,0xc6164462392e3,0xa41b6769393,0x2a9627edc30,0xc6b8ca8af7011,0xa4a3134e60d,0xc6b90ced881be,0xf78fff6093ad1,0xa4a3134e613,0x1122f18c3d09d,0xa4a307610dd,0xa4a3084a269,0xa4a34090388,0xcd19ae4b7e7,0xa4a30760a59,0xa4a30760a0a,0xa4a33f931f1,0xa4a458edfed,0xcd5eb33ceb7,0xa41c63bb6d7,0xa4a307609d5,0xa4a30762ede,0xa4a3074b9e3,0xa4a33f91b02,0x441345aa45a34b,0x4413c931580303,0x441345aa45a344,0x386620dc99d2,0x386620dc989b,0x441345aa45a354,0x386620cf7bec,0xc6b8d41ade2b5,0xa4a3117c29f,0xa4a3117c168,0x44134e147e883c,0x44134e1802e95b,0x44134e14b18040,0x386627d55b5a,0x386627d84551,0x386627d55429,0x386627d6cdee,0xa41c68ec35e,0xa969a9bb85e,0xd9cf57e8a7fe,0xa41c63bc66f,0xc616446139bcf,0xa41c63a5174,0xc616446139bd2,0x2a9626ee52e,0xa41c63d26dd,0xba20e2cba65,0xd00264f4124e7,0xac54d4e154c,0xd00264f4124ea,0xa16b6b9c6e46,0x87f6702c9,0xa969a9c2c31,0xa41c63c2a9e,0xa41c6c61f23,0x2a962fab2dd,0xa41c63bb77c,0xa969b01b59c,0xb44a8e239f9,0xcc7c8adcaa3bb,0xa969aa8d64d,0xa969aa8d516,0xcc7c8adcaa3bc,0x690dca25ed18,0xba42d915496,0xa41c6a1b409,0xc6164c12e47a5,0xa41c6a1b2d2,0x2a9dd899104,0xa41c63bb70d,0x87f6618f3,0xa41c63ca0e2,0x106e7452ba7dfdb,0xd9cf57f5c5ed,0xd9cf57f5c4b6,0xa41c66d40ff,0x8d03acb41,0xc61644613935c,0xa41c63a4901,0xa41b666941e,0xc61644613935f,0x2a9626edcbb,0xa41c66d4105,0xaa357047373,0x8d03acb47,0x1122cf96c471b,0xa41c63bbdfa,0x87f661eab,0xa41c63bbe0c,0x87f5901fc,0xa41c63bbdfd,0x234834969,0xa41c63bb6d6,0xa590fb931ca,0x892b110c8,0xa41c63bb6e7,0xc616446139104,0xa41b66691b4,0x2a9626eda51,0xa41c63a46b1,0xa41c6d4b0dd,0xa41c63a4759,0xb735b8778fe,0x892afa0a3,0xa41c63a46c2,0x5c449ee230a1,0xa41c63a46a9,0x87f578a99,0xa41c63a469a,0x23481d206,0xc61644613a6af,0x2a9626ef00b,0x87f58fae6,0xa41b666a75f,0x224ae32cb,0xa41c68031a4,0x2a962b1da3b,0x2a9b5173459,0x3f6b2f68f78,0xc6b8ca8e3d6fd,0xa4a30992d6e,0xc6b8ca8af896a,0xc6b8ca8ae146f,0xc6b8ca8b0156e,0xa4a30760a5c,0xc6c3ca894725b,0xa4ac268de6d,0xa4ac268dd36,0xc6b8ca8e0ed0b,0xc6b8ca8adf50d,0xc6b8c7e796825]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelNA s14_T 7 s14_d_7_2 := levelStepA_fast (nl := 1265) (nx := s14_x_6) (decHints s14_P 3930 [0x96b111920d6b179bd3cab5390b04c519,0x4c1b6061721c196b1925c19395e9097,0x205ce0d25ddba2105cba3005c925c40d,0xc8a6b0c305c54390114c1b69b5222cf2,0xa25c13e4c5b7d514c1574d1214c8a505,0xe4cbab5dba821ce25c41188b25c821c4,0xd6ddf25c06df8dc25c7f1d244da1f194,0xb99814c5e4c0b153944d8888035c0e44,0x770cdd3c52f09dd25ca9269535c3ba95,0xc5452e45394770c888635c39035c914c,0x15151921ca35c44635c39135c33d46e4,0x35c39235ca14ca21c437f1baf17e4c39,0x21c43ed14192a12a391e1a21cb35c147,0x44d44d2b21cc35c14835c39335cb14cb,0x93cfc21c0cfd6de25c7199e4c8a17d8a,0x5c002900020d35c29229c21c888935c3,0xcb1b19045c50d0f35c00c90f25c50de3,0x45c490cb090245c8020145c20e35c290,0xd0445c02035c28d2b0011f000fd70793,0x38d4a71e0bb805c0027ba00020545c28,0xd19fb32845c080745c38d0645c02135c,0xdf2d40d3a8888945c319335cf2d7dde6,0xb0b445c2d990df2d8ddf35c2dd1a19f2,0xd292900cb905c00890000929f45cf2d6,0x272055ca4de45c002435cd21c62d0049,0x45c3dd9bd1e260d00dcba05c3f4cd927,0x5c2e14cfb497951286b0b545c2226ad0,0x90c01e120d01f14c2a1a1af2d14a5091,0x4f4c397910155c001011034c000800,0x334c6f4c7155c2234c41255c84d0134c,0xc534c1fd0a970d28da9434c7f4c139a9,0xc00040800455c10f30c70d355c1fd535,0x3e3c3408e6655c0555c01255c0990634,0x1133855c090c755c46633113245c3113,0x55c0955c06b1fb00469e909798fb05b1,0x345c049490795e92b6b679390734c004,0xa55c0755c42e0ab0c55c49498a55c249,0xf6d6b67a06697a08d55c500635c50007,0x19b55c1998f55c684d5f4c69835c834c,0x445c99f0d934c280c4e3c62f4f0d30b,0x555c20a28d28d4979265c280c2bd55c1,0x1da34ce21c5e3c59d71b294919855cfa,0xb997aa999365ce21c1be55c20935c0a2,0x34cf21ca972fa90bab21b955c11655c5,0x940465c439404f21c8265c7a390545cb,0xa4b05c4565c4405765c0665c1565c003,0xd031caa0ed140e2a12a48965c4865c2,0xa38d38d738dc65c031ccbd55c15645c3,0x61d131cebd05c9f4c53d278a8a665c28,0xc5b99457a539d65c131cbbe55c25a35c,0xc80d231c0ac1febe05caf4c990ea9765,0x8e909796920d169231c8c65c7a395745,0x65c1050106391005039396106b10fb01,0xcfa19845cc34c3bf4969390f65c5b10e,0x3c1369869f34c1c35cd34cd4d1b82e65,0x4bf13331cc8f825c1ab19865c169196e,0x1c075c1965c7b945c2e1044c331c7e3c,0x433113a45c35e61138e3c3407f666133,0xc4ed6869e3c68611133175cc8f66a65c,0x5b1431c275cf55c1565cb45c18611431,0x5c1e1c45c144c5bf76f475c614ed375c,0xc4065c3911d45c11244c531c477f1947,0xd631c1b88075cfa190ef2d6b1531c575,0xc631c8b165c216a31d344c631cae3c01,0x1c1cf6bf51d731c10dd1f2e141411675,0x2e27272731c8b8b265c391f45c444c73,0x4c831cce3c85d91d831c325cfbff4c6a,0x7933cb09baba773831c7b8b365c39254,0x7741d2227922875c33ba2223775c2379,0x5c209775c2931cfafa8a522229498a8a,0xcd9ba722095b2e2095b2e20e3b702997,0x9a75cd93ad990d90d3ebd91e20909a75,0xcb09095b89d9d9a31cb75c6b219a31cd,0x62d875cc31c62d0092962d5b89b31ccb,0x12a441a86162d62db31cb75c12d22949,0x6e11ba31c10d2a51a31c113a75c3a10d,0xc10d2a452e110da75c8b1114d0d2a42a,0x2860c492227ea4976a6e211d75c3ac75,0x95b1e09e95b22e75c49c75c6a8a752e,0x90ce7d05091e89e31c490e89b90b900e,0x31dfbfa196a19a31c8989e75c49d75c7,0xb33536a6af31c31d216ac75c6af31c6a,0x9470d4445591949334190b73fb3bb6ba,0x141c99b44c4b3699041c33d4469933d9,0x4457904404649999141c73d996773d99,0x999341cf75c1f75c07b6440394e9092b,0xc0dad44400404544544441c0444e44ca,0x9641c7b464aa997b44499407b1e45085,0x41c085c2e99741c7b464aa99430d6e49,0x99b579841cd1d999914d1d0a9980d998,0x85c776a25c137b6440613406391e9097,0xc33459185cab373bb09b25c594353391,0x17d385ce25cfab5d185c7c25c3598285,0x1c685c1148485c254c941c4b13c11211,0x9785c4422885c33785c2233485c7ad94,0xfa985c39685c4cf2299a41c985c445b9,0x3297b85c29cb09f25c2a85c5b2b41c1b,0xbb85cd85c0ecb5b23cb5b23293c85c29,0x2195c0322a1fd9d9095c2e209f85c21,0x33d4a733d33d02d08295c077135c9dd7,0x93380795c33d88495c333d095c0a785c,0x3495c30e833235c5affb379895c49330,0x1afb3340d3335ce5f90d3e3d9baf995c,0x9cb09a1f3093d9c41ca95c3595c3ebd9,0x41c49435c12d0a1f3ead0929b95ca1f2,0x5cead81b695c3a1f62d885ce41c2929e,0x95c32e21bd9f5fa0dd92a1f2b22b22c9,0xe9092b4539044640a4a4a42c95cd9d97,0xa54c753d2eadd95c7e95c0d95c644054,0x47451e4b54ca99989e95c199770ca35c,0xa5c445b99395c4450a5c0f95c4440540,0x99495c994449944042a5c444599f41c1,0xc46499595c30d47b6e499051c3a5c464,0x251c1a5c251cf95c70e33d799151c4a5,0x1e99635c5a5c251c83a5c240a985c61d,0x999394795c80d990a99351c0a5c9933d,0x6a5c644014651e909790539351c5a5c9,0x211895c3498649497911e90979395013,0xa29492fa76a5cbafbaf4979134962a5c,0xc196a451cfa3a5c266afab35cc54c1bf,0x2601dfac35c5cffb822b2fa19c41cc41,0xe54c21d6a2222b22b2226a551cfa4a5c,0x2cb0971d1903651c6a6a5a5c39291d6a,0x2207a5c00485c22206f001902279792,0x5c99264c0002fd0395e9091b499b5039,0xf95b053900f9fb03907a088a5c039058,0xb1982f1e8617a08aa5c039049950070,0xb0b8a5c397a5c1364c751cf54cabf613,0x93d222949c0d19215c41d222791751c0,0x851c80b9a5c39685c2464c851c064c19,0x708ad86d27da5cd92904bcb09021b2b2,0xa5c2773d2b00a785c73d73d07ea5c86d,0xa5cadd19fb3191b5c19ebd90a0a73d8f,0xccb0909293ebd9191bfa5c20e190b197,0x2d885ca51ca51c62d027d09293f7f3b5,0x5564c50cb2562d62df7f0b0b5c229496,0xa4b5c5b9973d994a70d073d73d4b51c0,0xc3917b6133a664c482f8617ab51c73d0,0x7f6a4aa5cb64c143995b1c51c19194b5,0x99994995b5c5b05457ba5cc64c93d27f,0xd51c6b5c69999d51c993bfa5c994d51c,0x1c0a985c0a7e51c93d73d773d73d9999,0x9d64c97f1e11b0a0ae51c6b5c2990ae5,0xc1e196a1e6b11ab195b5c21111b5cab1,0x290196af51c6b5c2619f51c19ca5ce64,0xb5c797919191e1b0e190909d35c093b7,0x9e35c29009099b5c191b19198b5c5b27,0x90c909db5c29298bb5c0929ab5cea2e2,0x9c9298fb5c091e29eb5cb85c2929f7d2,0xb5c0b2dbb5c02b08b5c0ba2929072902,0x5c0bfb349cb093092c5cb2d01c5c009f,0x5c3af35c40d90dd93a83c5c3a319cacb,0xdcb09ba6c5c095c5cca3a1c5c3a090c,0xa0d9b5cd99c5cc987c5c2c900d045c20,0x9392d00d1b2c5c3b0992ddb5c00d60d,0xbad9292938032923797933cb09037093,0xc07929790ecb09c85cfb32975b229290,0xdc5cfb340d90d80cc5c0bc5c02929ac5,0xe40d809d9ac5c19d0d40d40d90d3198,0xd1bd90e60da0da0d60d22bc5c292fc5c,0x983061c73093b730e60dfc5c0b5b222,0xd9061c70909ba70d5c3749093b70770e,0x5c007d929293092d5c1e309009091d5c,0x35d5c161c04d5c009161c02d5c2b003d,0xd92d9261c3a34d5c09833a0d5c390d3e,0xdd9d95d5c09d91bd900d1d5cd9a0dd9,0x292902b2079790ecb09090093361c0,0x988d5c2ecb090097d5c29296d5c00029,0xecb1b1909329145c70ab5cad5c29cb0,0xbb5c297298dd5c29298bd5c29792979,0xc6b02d7b0d8d5c02d02d02d5c0702d77,0x91e5c19fb3090e5c0e02dfd5cfb0abd5,0xc1b19cd5c1a0e199d5c196d5ccb5c1b1,0x60d2ed5c2ad5c292292e5c191940dfd5,0xc5b260d222d0e1bd960d7d5cdb5c60d2,0x190909d85c19193b701bbb0e60d0b0e5,0xe5c00074e5c19191b193e5c229791979,0x93096e5c461c005e5cfb2b0461c8d5c3,0x40d3a0b3a7e5c3a319561c9d5cfb3490,0xa0d00d2922928e5c561c3a3a5e5c094b,0xfb3200d00d0b6e5c5b2ad5c4e5cd91b,0x9220e29f7d29000f05b279790ecb0909,0x21e29f7d29ae5c0229299e5c002e85c2,0xe29ce5cd9be5c00e292292f85c22e292,0x5c229293cb093797933cb09eb5c73221,0xc2b0ba0a702d70fb5c297292292933de,0x90e0a02dee5c3b7b0d0a2b00ade5c095,0xd10d4b40dd9ce5cd99e5c0c5c3ebd9d,0x9cb1b191e0370d9d910d40dee5c1b19d,0xcb091e29ba700f5c19001902fe5c791,0xe2981f5cba72e29e929da5c195c2e297,0xaabdd90d88d1f5cfb35f5c703783f5c1,0x92bdbaa2f5c40d0b3a7f5c90d6f5c3db,0xaa8f5c790d645caaaa90d31f1c5c90dd,0xcb2949012d70d00af5c0009009299f5c,0x2bf5c61d8f5c7661c12d012d012d00,0x5cd9a0d0a545c20a745c9ad2a0d3f5c7,0x2c5ca0da0d98d2d1d4f5c60da0da0d0f,0xf5c00ba7d1d0b9f5c7d1d0ad1da0dcdd,0xff5cdad00ef5c00df5c7dad00dadbac,0x6c290106c75b02d00006c02d02d0ba07,0x761c7761c077ba7cf5c07306c002d020,0x2970506c7761c7b0dbaea5c295c0406c,0xa06c395c0aba708cbaf5c0761c78606c,0x6caac06c02d00700a2b0b06c272b000,0xc595c1eaa9b4d5c6bef5c90d0ae06c7d,0xcaa416caa88116c90d016caaf06c3fa5,0xaa7b5e5cb06c90daaaa3b206c90d8516,0x2d078916caaaa8716cd0d30db0d30daa,0xd716c0902d002d02d1e002db0db0d000,0x12d002db0d61d61d002d16f00b16c61,0xd661c0b5c695c661c02d661c012d012d,0x6c2b078c16c61d61d7bf06c090b0d002,0xa6e5c0a795c0a0aa0d806c70a02d0e1,0xa0a126c0a026c0af16c0a0a1b916c20e,0xad1d9b5d5c0ad1d4b306ca0dff5ca0d0,0xb3b70d1d0a0b88b016c280db0d0ad1d0,0x9fb31a319226c1901900191e0320790c,0xd9326cc06c19fb3fb326ffb33fb3fb31,0xf49fb3526cd9192b4919791a19426ceb,0xeb5b491b5cfb31e5cfb3d9845ccc5c41,0x5b20b70726cd9626c491a3d06c5f5c79,0x29d919826c19e06c2fb319ec2c7919cb,0xa40d926c092940d40d3a49cb093fb309,0xda8d62d826c29626c49326c12d0301d3,0x6c01df06c32b5ca95c67f40d67f67fc9,0xcdd92726c52dd9d900dd9226c0ed92a2,0x52da26c016c352d10dd9d92e5cd936f8,0xc019b45cdc5c7af1990d3d90e1940d19,0xc33d26c3a390d3390d3c26c19b26c6f5,0x9192bebd9861cf26c390d3383e26c861,0x36c193a216c1b193a0b1940d3036cd91,0x383d0d3d0d3336c3c5c236c40d340d31,0xcd919d0d08f19436ceb8340d40d316c3,0xcec5c51f4c5c636c319236c3fb319536,0x98736c416c7f5c1a31aebd97e5cd9c45,0x6c516c1919ddd830eebd9ebd919936cd,0x36c3b36cd45c46f83636c10d33d919a3,0xdf36c616c33e36c310dfb3d36c33a83c,0x736c40d3a4b40d3301d3a40d3fb3d910,0xc40d3a40d046c01d716c0940d3a40d3a,0xd836c67f2bb26c3a40d301d01d3a146,0xd01d40d67fb75ce45c40d67f3ba36c4,0x90d83198246c01d01d816c8f5c0901dd,0x910dd98e5cd9f45cedd0ed9eb4b40dd9,0x10dd9546cd9446c0ed910d246c916c2d,0xfc5c61f5c5cd9936c52dd9136cd9c26c,0xd10d1b046ca16c9f5c2d9d0dd910d52d,0xd60d62dab262dab260d89cb09092952,0xb60d60d00d60d00d898991d00dd9a0d6,0xe2984f12d00e29e90e2991d046cb16ce,0x6c926caf5c01e293b5cb95c0e2912d00,0x46c2949846c9b12d009298646c292914,0x1c62dc95ca61c62d055c62d60d8991d6,0x2d946c62d00d62d91d246cc16c262da6,0x1d91d00d60d00d746c60d60d62da46c6,0x991da61c60da61c60da61c9cd7ed899,0x2b271f7091d91d346cbbd16cbf5c291d,0xca0d7b1e2846c1919e16c319792cb5b2,0xa0d7b1e260db46c1ba0da0dd9281f8c5,0x9d9026c2221bd9291fa0dd92223b446c,0xc292221bd960d60dc46c9c5c2e2a46cd,0x49499a0791498b6949260d60d546c126,0xd1d46c29a0e498d46c7b194970d08b69,0xf46c0020fb0392e909792c0dfb050a10,0x7a0a73db61c058ed174c507beb251202,0x15b10ab61c0a73d056c1994a70d073d7,0xb6919056c8613ab7b61274c69f46c15b,0x774cd61c5005674c40ed58d10d4241b]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decSt W_tab 309 [0xf7932d5e1c9e7,0xc6b8ca8e0ed11,0xa4bd842d573,0xc6b8ca8af6a06,0xa4a30990807,0xa4a307610ff,0xcd1c50ab365,0xc6b8ca8af62e2,0xa4a307609f0,0xa4a5e2ef7d0,0xc6b8c7e7965bb,0xc6b8ca8adf2bd,0xc6b8ca8adf322,0xa4a307499cb,0xa4a5e2d87ab,0xa4a3074999c,0xcd1c5093c02,0xa4a31d3b412,0xa4a312ab33e,0xa4a311aac8b,0xa4a30a79283,0xa4a6fc4dd4a,0xc6b8cba45484d,0xcd1d6a091a9,0xa4a307610c9,0xc6b8c7e7967e2,0xc6b8c7e796800,0xc6b90bb89271b,0xf78ffe2b9e02e,0xa4a307d573c,0xc6b8c7cbff2c1,0xc6b8c7cbff2df,0xa4a323f87b4,0xc6b8c7cbff2b7,0xcd1991b3c13,0xc6b90bb892d22,0xcd5d7e4767e,0xc6b8cd121bf75,0xf7963a7eba44e,0xa4a312ab344,0xa4a311aac91,0xa4a30a799c1,0xa4a6fc4e488,0xc6b8cba454f8b,0xcd1d6a098e7,0xa4a3076f73c,0xa4a31d52911,0x1122d006508a3,0x1122d0067f29a,0xc6b8c7e82234e,0xa4a307610bc,0xa4a307610da,0xa4a3401b841,0xcd19add6ca0,0xa4a30e92986,0xa4a307d572f,0xa4a307d574d,0x5c44a5daf360,0x886690a96,0xa4a307d5725,0xa9ec4e291,0xa4a3401be48,0xaa24949b4,0xa4a30ba845f,0xcd19af05faf,0xcd1ed7d1010,0xa4a33f919cd,0xcd19ad4ce2c,0xc6b8c7ee246ac,0x87d4e9899d93,0xcd19ad4be7b,0xa4a33f92e52,0xcd5d7e18c8c,0xa4a323cbd24,0xcd199187183,0xa4a310645bc,0x886f1f92b,0x880b98e0e,0xa4aec9ee440,0xc6b8cfb54dc93,0x87d4e9882d6e,0x7088a0564f,0x5c44a5daec2f,0xcd1991861d2,0xa4a323cd1a9,0xa4a3074e1b8,0x8865f202e,0xa4a30d347b1,0x886befb20,0x97e539097,0x5c44a5dc65f4,0xa4a323ca3c9,0xaa0842f35,0xcd1e9f73793,0xa4a86a15473,0xcd628c071fe,0xd399d163834,0xcd19ad59a29,0x224aec742]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelNA s14_T 7 s14_d_7_3 := levelStepA_fast (nl := 1265) (nx := s14_x_6) (decHints s14_P 1723 [0x5e0d040ae0d0e0d04874ca9c1fcb2a9,0xaa056c4356c4256c2b000a156c254a00,0xa99aaaa30de61ce61c156c4556c4456c,0xa70d0990a856c405756ce61caa656c14,0x979977a0af61c0a656c24a1e0af61c70,0xa0a756c394a0a0a071c0a0a99071c0aa,0xb6b1256c26b149e99b19b51b269071c0,0x91356c1b4914964949391393961b491a,0x919974c136945b146910d496b6621494,0x1a171ca74c76f186186861ab19456c16,0xc1910d310d16a410d65b1171c2b556c1,0x110d271c10d656c216a10d10db74c956,0xc39110d10d371cc74c10dd1f1116b16b,0x2f1d269e99b11b24950371c10d10d756,0x394e92b9b579465c447962eb2169856c,0xe5ce9092b49b5394456a56c491944419,0x565c46b659b569c56c471cb56c14419f,0x1941d70e1979d56cab7b6456b1434694,0x95e56ce50c19198a52b56c2949665c8a,0x6ca9991a999955c39a939c56c765c693,0x5446f50ce56c1d56c4b50f5c0bab2a5,0xc3197a5005066c0f56c4650446440404,0xfa7f56c0c0c7ca4c350155f5cba4c923,0x951dd56c199066c1a96cf31d2bd01d1b,0x6f5c44644865c4571c4a2f46ea4cf0d9,0x319466c4a2f366c69266c571c166c644,0xdb1eaa191b4c34865c1697f5c0b4cb7f,0x2b4c13d31d6a31d01d01d0e31d166cfa,0xd51d499280c1566c13d7431db65c31d,0x99266c1f0df0d99265c199c65c3b4c1f,0x4c23df0df0dc7f51d51df0df0d10df0d,0x21d91d70a28d223d566c7a49f5cf0d4b,0x1dd1d0ad1d221d0a365c20ad65c5b4c2,0xcd3d21d21d96d91d91d21d21de56c6ad,0x955c17b4c509b9b5d3d566c7a721d6b4,0xdad444dad99470d4452e459b4ca99989,0xc444771cdf5c70d474451e45666c671c,0x5ef5c99430d47b4445445866c471c766,0xbe50c0e8a7daddad7a66c871c966c49b,0xcab040b66ce50cf56c966cab50a766cc,0xdf50c0a666ca999a9d66c99c66c99866,0x70d471e45f50c9b066ca66c4b5ff5c80,0x4e0de0d00599971ce66c4439a06c9954,0xa71c0a0af66c5b9970d0a54a70d00a8b,0x76c1599760c99f66cb06c2a42a49947a,0x71c0ae66c1a5c8a78a0a70a9999760c0,0x71b05c06c4499aa0a0ab71c076c250ab,0xcfaa5b5c7b47cfaa7a99176c256c70d0,0x56c999905276c7cfaaaa64a356cd06c7,0x99d71c376c99699e06c994d71c70d072,0xe13d966c31d0a376c61d13d76d71eaa7,0x9276c99a91e99476c13d1946b5c4a5c0,0xc14016c23d991bf9923da66c999923d9,0x76c464116c4994e71c4576c44423d476,0x976c99876c456c30d7cf776c499e71c6,0xaa6aaaa556c416c7cfaa7cfaaa76c7b4,0x16cd71c99499d71c99456c994b76c7cf,0x6c42a1e4994a76c499d71cc76c699995,0x1c086c644f76c4f71c4e76c4d76c9961,0xd31d2bc76c13d13d676c31d6e7b499f7,0x3d1aaa4aaa2aaa13d13d076c31d13d13,0x3d999930d99aa99d55c44998186c13d1,0x923d186c1999923d99756c916c99f0d2,0x923d99b76c99f0d23d991bf99386c0e9,0xd7a992a9923da16c0e23df0d1bff0d9,0xd0a486c0ae55c70a723d23d286c1bf1f,0x186c2990ad3d0a5a5c0a21dd3d0e0a61,0xd1d0ad1d0ad3d0a686c0a586c0e0ad3d,0xd7a0a4a0a1ed3d21db66c21dd1dd1d0a,0x9970d070e99081c05d3dd3dcb476c2d1,0x9c66c7a7a9999081c486c999939e16c4,0x6c80d370c0a986cd66c886c99786c0ea,0xa99081cd66c0e99370c0b386c7a7a0f1,0xe1979081c686c99995b99026c80d990,0x81c19f56c7b6e65ccb4c192b219fb0b7,0x26cdb4cf0d10bab2d7f1f0d1139a86c1,0x6c4964949b86c69281ca86c1066c1b62,0x526cab6b15b1149499b5b169b86c6942,0xda9d7f11bafc86c1391ab6b1176c211,0xc26726c381c52d10d1eb4cf23c0beb11,0x919fb4cfb2b20b70e1979381c52d1276,0xc52d52d6a6a20e6a26a481c19376c261,0xd476c11905d6a0c4cacd6a6a05d6aa86,0x6c197b6275c6c4ccb196a1901d1e1905,0x7c4c1151d281c10db2f111d86c181c16,0xa42a41a2e6281cd86c266c1d56c6c26c,0xf86c2a5113e26c3861c113d26c3e86c2,0xa45633113096c31132a342a6e613861c,0x1333d26c31142a3d0d35e611338196c2,0x19861cfa1afa6b11396c7a0c332a4561,0x581cfaeb76fa6afa396c581cfafbfacb,0x9496c69436c596c69c4c533c496c696a,0x876c15b11536cab6b1ac4c633c111bb6,0x1c681c111dabc4c781c19681c6e1ab19,0x411781cda681c19976c466c394e11968,0x76c266611636c310d6475ccc4c733c11,0xc1151d381cf0db2f118696c1861310da,0x1c52db76c152d6936c381c52ddc4c833,0x81cc76c197b6ec4c6a196a196a1e1938,0x30d4c344a33c113fc4c344933c4e66a4,0x113a96c34996c6e613896c4439b36c11,0x1e61133c96c10db96c439633113c36c3,0x6c310d1e13d36c310d1d4c4b33c4933c,0xd4c34d96c5e61310d10dd76c391113e3,0x33f96c10de76c4396331113e96c31132,0x439633113d36c3113fc4c34c33c5e611,0xfafa1afa191910d3b11330a6c10df76c,0x6cfa881cfac96cfa896c575c3d4c6a1b,0x31d6afa1910d1bfa6a881c086c26fa0a,0x216a05d6a675c4d4c0e6a10d10d01d6a,0xd6a10d05d6a1a6c0e6a10d6a05d186c,0xd5d4c05d6a05d6ad86c52d52d10d52d1,0x3c2e105d05d286c566c26a110d1a6a05,0xd3a6c981cf0d10d2a6c8d4c981cf0df3,0x4c76a2279981c1a6cf0df0d391446c51,0x21d4e2a81c1919486c392192949219ad,0x9291d4a6cb81c21d21d6acd4cb81c21d,0x91d6add4c21d6a2e2b81c1a6c21d21d3,0xc00d85a6c13922239a81c6a6a686c392,0x895a89c81c22a6ca97a6c522a9289b46,0x9c9b46c00d8a6c595a1b5a5adb59895a,0xa6cc93a6c8a9a99a6c00d589c980ea95,4]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ s14_d_7_3))
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := (LevelNA_append (LevelNA_append s14_l_7_0 s14_l_7_1) (LevelNA_append s14_l_7_2 s14_l_7_3))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 819 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := decSt W_tab 309 [0xa4a307609b0,0xa4a307609b9,0xa4a308ecf42,0xc6b8c7e796f26,0xa41b66692ea,0xc6b8c7e796a52,0xa41c63bb6cf,0xc6b8ca8af62db,0xa4a307609bd,0xa4a30762536,0xa4a3074b03b,0xa4a33f9115a,0xcd19ad4c5b9,0xa4a308ecf33,0xc6b8c9c6030b5,0xc6b8c9c601c30,0x44134e1498bbb1,0x386627d569d2,0xa4a30b4b075,0x87f7d682e,0xa4a30978d01,0xa9edf186d,0xa41c6547c76,0xc6b8ca8c82882,0xc6b8c9c600eed,0xa4a308ecdfa,0xa4a51dfa3ed,0xc6b8c9c600ef0,0xcd1b8bb584c,0xc6b8c7e796f52,0xc6b8cafb82504,0xa4a309ed5de,0xa41b6669b53,0x87f58fab5,0xc6b8c7e796f2f,0xa4a3076098d,0x1165db7327016e3,0xa41b66692df,0xc6b8c7e796a47,0xa4a30761321,0xc6b8c7e896752,0x44134e147ff5ff,0xc6b8c7e796f37,0xa4a30760995,0xa4a307617ef,0xc6b8c7e796f13,0xa4a3074a2f4,0xc6b8c7e796f16,0xcd19ad4b872,0xa41b6669322,0xa41d993cccc,0xa41b66692e0,0xa41b666930e,0x70c3c245fd09,0xa41b6669677,0x87f590455,0xa41b68f580b,0xa41b6769382,0x386620cf7bdb,0xa41e09c8f00,0xa41b66692e3,0x87f58fab8,0x87f5900b7,0xa41b66692d7,0x87f578bbc,0x882dbecdb,0xa41b66692da,0x224ae1e46,0xc6b8c7e796a87,0xc6b8c95574cbd,0xa4a3088fa1a,0xa4a3088fb47,0x8865ee3d0,0xc6b8c7e796a5b,0xc6b8c7ea22bd7,0xc6b8c7e89674e,0xcd19ae4b0aa,0xa41c63bb6c0,0xc6b8ca8af62cc,0xc6b8c7e796a4e,0xa4a30760980,0xa4a3076131b,0xc6b8c7e796a3f,0xa4a30749e20,0xa4a33f8ff3f,0xcd19ad4b39e,0xa4a3076badc,0x102cd9ed79837,0xa4a31d812fd,0x9a17f5ccc,0x102cda5d05287,0x102cda5d33c7e,0xc6b8ce63c27d7,0xa4a3076bc11,0x386627d575e4,0xc6b8c7ea22bd5,0xa4a30762b3f,0xa4a307609f3,0xa4a309d5fb4,0xcd19afd7532,0xc6b8d43702083,0x38684034234e,0xa41c63bc3ff,0xc6b8ca8af700b,0xc6b8c7e89674c,0xa4a307616ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelNA s14_T 8 s14_d_8_0 := levelStepA_fast (nl := 819) (nx := s14_x_7) (decHints s14_P 4429 [0x311341d34e611372d3406639666e9666,0x666e966679666113341d496653d4663,0x6b0c6603d46633113e2d33e6113b3d34,0xc3dab551e63311354d35e5ae6113383d,0xd00814d7620290797900797906061133,0xe9009355d041d46d500041d02e510336,0xbb008d36d08fad35a59b3d3ea08d72d3,0xd3550bd078d308d66dab308d3565d4e5,0x3939118912139398686a8d5998d08d88,0x1bd1501015565d050558041d07ed106,0x54dbaba2d9e2d379790e41d32900931,0x1d41d0b08341d41d376d30b041d0036d,0x86869edd941d41d3bd0a6d396d02bd34,0xd8018666d501e0d39391129179791122,0xaed656635d661d81c41d4bd103f11141,0x33e611378d34062a6639686e96ab6796,0xb6d551133bed0c0c66c8d456331132bd,0x903d4b0d0e81c44ac2f53d44e5b6d555,0x570d0c2f03f70d96d099470d4c2f47a9,0x5666566f8d99e81c0e8dc2fced4c8d45,0x3113a6d311388d3446d866636661a6e6,0x8d8e41d7941d113309d1c0cced466563,0x1bd18d98d18dc3d8a8a26a83dfa290e1,0xae8d8abed7b51b18d18d6afa18d18d6a,0xd10b1891112ae1391d6d6a18d18d09df,0xb1151f81c9edf81c1e1a9a8df81ca955,0xbf3d885bd61f81cf81cd6d4c0c11f8d0,0xbd15d555ded520d129d115d1f3d115d0,0xd55fed18eed115d17bdf3d39d15d2e56,0x796b17686361466560fd115d15d8bdf3,0xd144665666131946646b149d143e6d34,0x664159d39f6d1431fd3429bd86367629,0xb1b26b865b15b1585d1f91f96113d4d4,0xb3da119ab539571d1693995d1eb3abdb,0xdf920d120d20ddaf9f99bf911ab85b14,0x20df95b120df920d8bf9bb69bbd6b120,0x8bf9f91da120d16b120d19a5d091c1ab,0xded6e57955520d120d1091cda74d9bf9,0xb5d49bbd199bd1949a2d719a2d779ab5,0x5d61c497497a2d4939717d49e9707d09,0x1e5e95558dbd291c49a2d72fd723fab5,0x3f09d2f07d093b1fdd2fe6d5eddb56bd,0x9d391ce58879dd2f37d098c5d55d2f83,0xb9d20d95d1f6d163d1a1d171d53f71da,0x18fbda1d4fd63de963d0963d79a1d17d,0x3d63d5fda1d880cd15563d163d63da1d,0x1d1cd63d63da1d49d8d5df6d6e568f16,0x63d63d97da1d88863f55a1de5d0e63da,0x2d719192cd739dba77ba7baba54dbaba,0xbaba797a2d729707d09babaa5d1959da,0xd78a8fba7f5d19ba77a2d83cd279b4fd,0xda2d83f8b6b67bde0d5e0d1e0d85cda2,0xfbde0d2969d49e0d1b4952517d49fb20,0xfd0ba2db8fe0d9fde0d17a2d3391c398,0x6b86366b6141e686366935d6b655669a,0x6b662a5b1386946b163f1eb3c5d36969,0xf6b1fed2a32a2a42a20d68636692a35d,0x1c118b0cd2a2a33e4d121c2ada1a6923,0x1c3a7d192a692a4563121c19fd3f5d12,0xa8aa2d7a2da2d7a2d77970b777bfd112,0xd8a8a74d19d4d19bb78bd8a78a8ac3d8,0xd198a7576eddb278b5fd8a8a29779d6e,0x5139139120d61551187cd6ed6ed8a7a7,0x9daada92dbd20d1e10fd1a90b1131715,0x7cd0b10b1aad13b5cd3939168f1a9898,0xaad194d1a9a939a9391120d1a90b1aad,0xdaada9a92a927da9aad194d12e0b10b1,0x94da9a9bfd1a94b51aad6cdaadeba999,0xd0084103acf00893f720290aadaadd8f,0x7f3f7cfd491c7893f7e3f049b3f1e041,0xcf29832c07797975dfd077e8f7775797,0xc7756979769814d14f491c7704f7772b,0x69efd69491cbb69a2d0b7824f7ccf491,0xd39698dcfe96954f0944fda799b5734f,0xd7ecf6919f69ffd7da491c7a2d7a2da2,0x29f0cfd7acf01df00df0864f491cdaa2,0x8cd0749810fea749700f0eaea77074f7,0xba36da4f0930f09894fea7889cd784f7,0x9dba39f09eaea8d9d0eeaba840fea04d,0x27029f00f3f0290849f008d7deaea88e,0x9088869f602df04959f1e0c1d002050f,0x260f70d0c1d249200c4f020e0d8e900,0x1fcd2691c0c1d288dcd05df020222c1d,0xf25792796df2772250f278974f791c77,0x4d022791c2d4f77299df20079522287d,0x4d0adf05a7c4f0ccf772d8e9704d090,0xf099f77498bdfea749589f3e579f0ea7,0x24f1793979c1d00815fea7870f55f4,0xf01e50290797900825f003939708940f,0x93979000dd0c1da0f500090fc1d55589,0x845f0396df200ccdff0c00f06be8f07,0x222c1d0283ad70d0c1d2c1d0079c1d2,0x8a9f7660a5f2ff0c0c1d28875f065f02,0x8bbdf245039395b60f3d9d001cebefd6,0x8b5ff1df1d2c0ff1d2907979f1d4983b,0x3923c7d101ceb34f69dfd61dd0bf1d88,0x222c0f225e9f202e4f22f939392e0f20,0xd2977557077979722101c288c5f29079,0x94a70af07f9f77701e70784f07702704,0x3901af7e9e9891c03b758a71a2c0677,0x5bb5f70d04a749765f0799f04a4a777,0x82af891c04a78f0f4a779770d074974a,0x7e9d991c9cd0ffd753d03e5792e57955,0x74a74a05bc9f70d04a74a7a7dcd0b0d,0x606d06984ad991c04a78d5f4a779570d,0xf6904f66b3f201f290793dd492dd5067,0x1e1adb70f1942a46d1ecd3f9d11dcb19,0x1f68884dd11d1a2bf0f1a4bd0f11d11d,0xad11dbcd11d88dd11d11d1a7dd1a2a1,0xa2a7ba0f2a05f11d0e1a14b9b59f311d,0x1d11d1a1a3af2a3bf9f791a11d11d2e1,0xf12927929dd255229b2c723923984af1,0x24b15f2239392fcd22df89d7de1dcb64,0x285af3928b2cb2b2af28b1e21dd22a5f,0xe1d20fe1dcb14f1e3f8b22206f2f5fa9,0xd2d2d2da980f8b2d2d2a955d2be1d1ad,0xd27b3b5ada94b0af7922d2dd2de1de1d,0x32e09fdf09095a0e09ea0e09e1de1dd2,0x16f3add41e6b5949ab3b91c348ad0404,0x96c2c09b921f09fdf09096af593c2c49,0xdbad9adb98bddb9adf5b9e9b9b98fadb,0xdb951f09bad7af5ab9836feab98888cd,0x95a0e0981f0e09887d2cbad61fb988dd,0x9ba9af0ea0ba091f0e09ea090921f0e0,0xdafea4988fd2c01e09ea498dd2ceaea4,0xc05a2e096c2c0909ea0e0984e2c1e098,0x95a495a6e2cd91c495ac4d0411c0411,0x909b991f09bb09fdd5ab1f498856f01e,0x91ce94b8966f5ace2c5ab979fb9595a0,0x1f5a895a5a890ed59db59e7f5b589e9e,0x95a890bfe7fd1f5976fb90f2c09ea89c,0xfb3d0ce2c5a050d40f0bdd8e900905a8,0xde1f2e589f55565d5ea50dc4f088886,0xd6f50d8c6f5502f0b6f05a2ed5a8f1f5,0x5ac4d50dccd9af6b8ade9c4dc4de6f5a,0x42f5a27f5a822f50d17f50d888f6f66f,0xea499ad33bf4909372f5a62f50d88888,0xea5a594ed34cbe1f48435472d3594949,0xa497bf36bf377f45bf49ea494bfab30e,0x6e2c24dd9ddd2ccdd38a13c0938bf59e,0x3ea24d4ed348bb8f1f4bdf4354b3d359,0x3123c397f4882f24d599bf5a87f5924d,0x5a25dc7daaf8bc2c59cbf5992f24dbbf,0xdbf5a895a5af9e4ff9f9595a5b095a89,0x7f5a895a5a87f5925d4bf5b589623c5a,0x895a89c7f25db7f59a2ff98823cea89a,0x66d5a49ea49ea49d23c4909497af495a,0x7fc94ed495acb2edea495e0dc4f49e0d,0x4988ebfe0df23c490eea5a9bfeaea49d,0xe09533c09e9e90909433c1bea49333c,0x2c0e0981d0e0951f2e09733c0e09633c,0xd081d498b82f81d49b942f0b90b900f,0xe33c09d33ce9b0db0d88a33c498833cb,0x5bfe7ddbb6f81df4fe7d0bd09043c098,0xc81d8143cb0db0de90981d4b8babf81d,0xf8b56fb2de9dabdddadd4e5e95588343,0xb2d8643cb0db0de95b2d4b8b97fb2d77,0xc59ea38e43c53d43c4c43c309888843c,0x488d3598e2ccaf9d9b846f16f35a3053,0x94bb7f59bbf3caca7bf34ebc6f470f2a,0x53c2a888253c59153cca643c47b833c5,0xaeb12f2a05f7bfafca0adcaf8753cca6,0xa88953cca743c2a7b933ce9d0dcab2f2,0xb92f8aebd6f8a98d7bb1f7d2c3c2c6ee,0x3c5a098981b6b7b843c8a7ba33ce9ea7,0x1f59ea5a5a89f53c595a89550e5a89e5,0xae6f5aa915fa9595a89fdd5ac9d7d8b7,0xc5a89433c5a5a89cbf59c9595a8972f5,0x95a063c5ac53cc9a53c59943ca97bb33,0x8d92d1ad8b8af6af92d5a263c5a163ca,0xba43ca97bc33ce922d92d8bfa980fa9a,0x1806b0c0363c1089121d53c92d7b6,0xda71d190b363c1010463c10010111f6f,0x63c1f907f71d86f45f55bd53985bd5b0,0x955b63c8902a63c20d88763c70d0c0d6,0x71d0c0dc0d373c0273c71d88888c63c3,0x920d02bf71d5f2c0f955f075d5b071d0,0xc70d773c020d8573c70d0c0d473c20df,0x1d0d73cc0d88a73c0973c070d020d873,0x1d1925f56939f73cf9697ed1e73c20d7,0x3c171d6971d1c0d69083c1171dda96f7,0x559ba9de96909da7969383c1920d1818,0x783c1683cf9171d1583c19483c71d391,0x1df935ff98a83c171dda983c19883c69,0xd9b53f71d71dc0dc83c20d71df9a6f7,0xd88f83cf920dab20de83c71dd83cab2,0x3c008908493c01393c20d71d71d293cc,0xe0693cc1d20503c00013f00c1d20cb56,0xc1663c6a93c1993c661893c0c1d793c1,0x911117ff91ce1fc1d151513491b49083,0xc651566118bc1d118b93cc1d11213918,0x2fa3df1f3ad151513a3d260f283c1863,0x18f93c39a3d398d93c39398912139392,0xc183c0b763c15f6d52a3c139a3d1a3c1,0x4b90f29d413a3c541a3da3df1d44d693,0x3da3d144d1a3d144d1432fa3d1eda3d4,0xc44d9a3c18a3c17a3c485a3ca3d4a3ca,0x1d02900907bbb9bc63ce2d0a3da3daa3,0x2c1d00ccdba3c40f039dba07979c1d2c,0xda3c0222025bd93cc1d2c1dca3c02ba2,0x207bbb873c12b3c2c1d21b3c088ea3c0,0xa1c2ed252507bd294979792279795c1d,0x1c22883b3c3939220e93c221393927f0,0x63c0055089027b3c06b3c1039390390a,0x88b3c005a3c7a037f000eed0028d0abd,0x9079088eb3c0db3c68bb3c397a0ab3c0,0x3ed021c02f0a975f038fab05a9bbe900,0xda3c07a5bf93c70d028db93c7aa97a00,0x1c04c3c28d881c3c05070d07a3b3c70d,0xbe63c03d0397e56c3c5539555c3c7a02,0xd038dc93cb0d01a1c04a38ddcd07baba,0xc05570d07a4b3c70dea3c07a5b0a3c70,0x86bc3c01ac3c7a1a1c09c3c38d84b1c3,0x83c1f63c661393911101dc3c5cc3c086,0x11147f43dc6f85ffed12a1343d19ecd7,0x3c143d5b3b2c3cfa3c19a3c1143d1f2d,0x793c6d3c11143d15d3c18881d3c618fc,0x7f43d12f43d2a7ba0f30e43d1af2d2ad,0x8b3c51143d15b3c43d0b3c43d12a12a5,0xc1d7928d3c143d43d7d3cf2d8c3c2a9b,0x3c83d463c22c1dc1d2c1d2c1dc1d2c1d,0xa4dd6fa4d8bd8a1bd290ea4d7babab17,0x9b3c522a4d27b1a3ca4da4d28a28a62f,0xe39539399d3c2a4da4d7b3b9c3c8a9b,0x2a1c2a1c22fcd3b7babab273c114e395,0x8972f2a1ce6f2a1c27b0dd0fd0b18989,0x3c1ac3ca99bab3c53922b3c2a1c89121,0x661e39e966679666ce52a1c899d3c28d,0x93933bd3c21e6551e393ad3c30e39662,0xb2e2ad3c3e2cd3cd92ba2227baba7d93,0x795553e2880cfd9ba7792e2292dd3c25,0x9e92dd3c5b22393989122122615396e5,0x393a1ccb1e21e3c1552e392223939793,0xe392dd3c0939395b5b2153955e92e539,0x2a42a68e139394e3c093e3c22e3c1551,0x4a1c2e11e3c1114a1c0cf4a1c12a142a,0x21e14a1c4a1c5e3ca31c2a451312e3c1,0x2bd3c222b31c6a28a278a8a76a22797e,0x31cb31c5e3c6a8a7522923e3c2b31c2e,0x6e3c34796b17667986361347b1e61e2b,0x6661134ed3249665666131946646b113,0x1133f1d21e67e3c4331113f1d384e6e9,0x31791e1322186361e134bf5a1c22f986,0xb446ae3c445651e15a1c3228688e3c31,0xc93c477f48d444a4454553d441433442,0xe3c4541cf48d4a444a8e3c747a470d44,0x97e3c4b0d48d48d499448d48d44a444c,0xc42b49948d2e4a9e3c99448d40e4a7a9,0x6560f3c6fe3c9948d48d4a4aee3c4de3,0x661136bf34496639686e96ab61a66796,0x1331a7b66de3c4796331131a381e61a6,0x6636661137bf341a2a5e679666791e61,0x1392e1331a7b66ee3c4796331131a386,0xd1121189111341c8bf341c2d2d110b9e,0x1e6341c341cd2d21e12b1cf7912d2dd2,0x6d1432f3c3421f3c8663936763a3c144,0x39387f32c0f1e6134f3c466413f3c39f,0x8f3c21e67f3c42e3936f3c35e6395f3c,0xdaf3cd9d9f3c59d3ba3f3ce2d3393933,0x37979f1d2f1d329bf3c09325bd93c2f1,0xf3cf1d22ef3c2df3c26f3c2f1d23cf3c,0xf260fe0d1504c2f1d288204c3104c38f,0x39391228629179791179798686e93c9b,0x4c44565396a1c2211604c3939236a1c,0x4d44c9f4454503d44393944334424467,0xc4433dff3c7a470d47445b0a3c4497fb,0x94b4db4d433d444a04c454904cb4d804,0x4d433d4b0db4db4d44a33d7e3c4b04c9,0x9b4d33d99604cb4d004cb4d7a7f3c99b,0x2cf99b4db4de04c33dd04c4c04c43949]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := decSt W_tab 309 [0xa4a3076099f,0xa4a30849b2b,0xa4a3408fc4a,0xcd19ae4b0a9,0xa4a3076098c,0x386620dc99cc,0xa4a3117c299,0x44134e147ff5f9,0x386627d55553,0x386627d5541c,0x386627d83e13,0xa41c63bb6c5,0xac54d4e167d,0xa41c63c2a98,0xa969aa8d647,0xa41c6a1b403,0xd9cf57f5c5e7,0xa41c63bb6be,0x87f6618a4,0xa41c63bb6bc,0x87f66176d,0xa41c63bb6ce,0x87f58fabe,0xa41c63bb6bf,0x23483422b,0xc6b8ca8af62e4,0xc6b8ca8b01568,0xa4ac268de67,0xc6b8ca8af62ca,0xa4a30990200,0xc6b8ca8af62c8,0xa4a309900c9,0xa4a307609c1,0xcd1c50aac27,0xa4a30a793b4,0xc6b8c7e7967d5,0xa4a30749bb6,0xa4a33f8fcd5,0xc6b8c7e7967d8,0xcd19ad4b134,0xa4a30a793ba,0x1122d0065029c,0xa4a307610af,0x8865eda2c,0x88661c423,0xa4a307610b2,0xa9ebd9c1e,0xc6b8c7e796585,0xa4a3076098b,0xc6b8c7e796578,0xa4a3076097e,0xa4a3076099c,0xa4a33f8fa6b,0xcd19ad4aeca,0xa4a30749966,0xa4a310f0392,0xa4a30749959,0xa4a30749977,0x5c44a5daec22,0x886604cc0,0xa4a3074994f,0xa9ebc24bb,0xa4a33f90072,0xaa2408bde,0xa4a30ba8459,0xcd19b17aeb4,0xcd1ed7d08d2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelNA s14_T 8 s14_d_8_1 := levelStepA_fast (nl := 819) (nx := s14_x_7) (decHints s14_P 2874 [0x9f66866e96ab6796114c6396656014c6,0x396331113104c384e618a3c13123c34d,0xa666394e6391e61133214cbaf66c04c4,0x13204c336661a66619a3c13bbf34d0f2,0x92f1d21133314cc41c66d04c43963311,0xa4f3c83d82f1d2f1df1d2f1d2f1df1d7,0xa29eadead827b1a3cead92feadd4dfa8,0xcfa214cfa4b804c3922ead28f3c2eadf,0x9f1d393910e3912e39414c2eadead314,0x89111211189cbf7a1c21dd110b111393,0x89414c21e14b904c39392504c7a1c1e1,0xe95b090792e0f071d71dabf73c517a1c,0x623c8a1cdbf02e9f085df9f913939539,0x4c01e392514c0395f3c39891210e3989,0xdebd939398a1c89914c2814c1714c061,0xf3c2e2ebd922514c2e2b14cc7da14ca5,0x6b13e288e14c1983cf792e22925b1e26,0x3989122122791393989a7f492252e0f2,0x24c18124c2e3922239397939e925b239,0x7a893f9f92f95b86f939399a1ccb1e23,0xf9a2f16df9f9cdf0ef9993939057a539,0x70d073b3cf7a48e3c5995714c7a0997a,0x6d16df973df9624cf9997a7a16d8424c,0x7f3c9916d9973d9e3c997a9957a997a1,0x7a997a4a99224c7a997a16dd14c16d7a,0x916d16d824c73d724c99397ab0d9916d,0x1c19ddf1186618636924c18617a997a9,0x1324c1113e14caa1c11814c1113b7faa,0xe1aa1c3a24c191b424c39633aa1c1311,0x2914c222f7fc7ff7f74d196a22798e21,0x4c191b524c392292f7f1e28f3c2196a2,0x9ba09ba020e09b24c0e5b1e2f7ff7fa2,0x14c9f3cea2949c24c0e09baba3c02900,0xeacb090988e24c009092949d24c0e09a,0x9334c2ecb3b700ecb09ba09ba708134c,0x9434c0e297929e929cb09b14caf3c292,0x4c09ba0e098734c2ecb098534cba7292,0x29309a34c5b20e090b02900e092cd393,0x909c34c30909b34c02949090983ba1c,0x9e34c1e29c24c1b1976dd34cd9ba1ccb,0xc1b19cf3c1ecb09a34c09cd3cca3c292,0x44c2929044c0e2979297929e92929f34,0xe09ba0e093cd08444c2ecb09344c1981,0x3cca1c2949f34c0909644c0e5b202900,0x44c2ca1ccb1e0988744c02922095b2df,0x29c44c29b44c29220e29d24c094cdd9a,0xe29209092929d44c292ef3c21ecb0929,0xa72929220ecb09054cd98e44c7929e91,0x6d020ba77974a7254c29ba03b7154c0b,0xba7ea3c04a74a7ba7e9de24cba0ba79,0x4c08354c74ae44c03cfff3c4a74a144c,0x54cba4a4a8954cba854cba8654c4a755,0xb0d4a4a6b744cd14c004c0e4a5bb34cb,0x31b19ba3264c198064c4a4a888c54ce9,0xd19a6d323564c19793464c1a364c1929,0x4c19c34c3d9fa3c191a534cf9df24cf5,0x191ad9844ce14c19204c30e1a191a334,0xc1ad64c1a8888864cd91a1988b7b354c,0x5b944c0cf0b3c1a1a634c0ad034c8e64,0x9cb098274c1a1a8074c7b4cfe90b1a1a,0xecb0e09a8f00909cb09e9e91e09cb0e0,0xc00ecb0e09f14c304c1ecb0e09fd3c00,0x3dcb09cb09674c298474c29298b6be54,0x9da1c0e3c1b3c29da1c7fd3bd0929e9e,0xb6b8b554ce90929da1c024c404cda1c2,0x2222925b2974c222ba2228774ce3d298,0x44cd9222b3c222734cd7d134c5cd2b79,0xb274cd98b654c3e2a44c222504c1e24,0xd234c6cd9ed22c74c2b74c2a74c2221b,0x8b754ce92d2d2d2d6bd34c2d2d834c1a,0x2494922229498d74c491d2d21b0b9b5b,0x22129149249e0d1249228f74c491e202,0x284c22283f5b11492211184c11234911,0x11e27923921215b122112dad7fea1c52,0xa1ceb1e2584c18384c12391792e925b2,0xe0dcad29e0d491b492205495684c121e,0xf45de0d4a4a5e0d5dcdf74c0e0d03f39,0x784c4a74a70d04a384c4e0d4b3ce0deb,0xd4a4ab84c0a5e0da84ce0d984c45d4a8,0xd0e4a484c0a7e3c184c7ae0d45d45de0,0xc794a7a45d3e8b0d0e45d7a604c45d45,0xc49118f84c7a45d45d4a4ae84c0a8c84,0xfbf4ecd9fd139114979294c498686194,0xc111a358d1158d11a1a11584c10d8686,0x8d1794c1a618594c1494c158d1a5bc84,0xb3c58db2f58d1a1a2a10d2ad084c1115,0xb784c791158d11a10e1a310d58d58d15,0x4c2625222994c158d58d1a1a894c10d4,0x1c333c4922b8f4bd7922e925b23922a9,0x1c49223b3b4b884c799e2d61c492e2d6,0xc1e2fcd2afd13939790e39793e3922fa,0xc79392e20b1c2891221221189433c0b1,0x3e5b6d1e5b6d50b1ccb1e2994c14b984,0xc4e9690947969b94c469469469456c3c,0x94c9b5570d019684c70d154c03969c94,0xc4464655698f94cd01c0e94c1935d69d,0x4194d94c69466443a4c4042a4c5541a4,0x47c3c4643c30d44d5f2a44ced4414334,0x642a45a4c30d4a4c354c424c430d47b4,0x2a41a2a2a448a4c430d47a4c2a46a4c4,0x2a4743c30d0e2a43af2a12a2a4d0d30e,0x5430d30daa784c30d4cf30d2a48c3c2a,0x4a74a74a74a77978aa4c30d30d9a4caa,0x8a8a7e3d290e8a7e94c8a8a74a74a4a7,0x1d8a79c3c8a8a7843c61d0e8a7e8d8a2,0x61d61d3b4a4c5761d61d524c804c61d6,0x7aea4c4557a7a099021c07a55398ca4c,0x9397aa97aa989eba9a92a9f94c170d07,0x97aac3c7aa9a9943c80da9a94ada9993,0xd0baa4c7a80d7a984c654c7a904c7a9,0x7ad1d7afa4c7aa9a97a7a5c3ca9397a8,0x9f8da922deb1ea920ea90a4c0b1a980d,0xe80dd1d1cfa9a9a43c80d1ea95ad0ea,0x48e580d80d6cfd1d4b5a4c57a80d754c,0x4c4b0d0d01c44a00b4c4624c470d4dad,0x42b4c45570d0dada84c70d854c07a01b,0x70d00a997e584b4cd01c03b4cdad1a4c,0xc7a997a70db54c07a06b4c9999b04c99,0xb4c0a8b4c9955b0d01b1c070d04a07b4,0xd30d4a48ab4cc8d4547a07a991b1c09,0x30d30d47b42b4c42a47a4cb4c99b0d43,0x30d724c99d04c40e30d4aaaaee3c4994,0x30d30ddb4caa649930d99c84c30dc54c,0x2aaa2a81c4c30d30daa8fb4c2aeb4c99,0xe30daad84c30d5cf30d8b4c3b30d30d,0xb4c8a6e4a84c4c30d30d3c4caad0d2a5,0x61d824ce04c61d61d9b4c3b61d61d8a3,0x7a59986c4c61d61d4bdb4c794a54a61d,0x9b0d7a7a994a7a7a998c4c997a991c3c,0xd990a997a99a97a80d80d6b0aa94b4c9,0x7a7a99f84c7a0a064c80d7a992cf9980,0xc7a80d80d6c4c0a4c4c99397a7a9980d,0xa9d1da95b4ca980d7ad1d7aac4c7a9c4,0x394b57a80d164c0e80dd1dfe3c80d80d,0x611334692a66980d80d7c4cd1d5beb4c,0xb13194696b86366b6146b1e686366b66,0x6b66391bc3c69e932b692b406d9b52a5,0x94c3264c086366b61cc3c03d43c0402a,0x9cc4c135d3bc4c1935d61a4c45eb8010,0x6e43c2dd6b668631e65b1e1331a66946,0xc06d5b1319ab4c5b1364c36b86366b66,0x3939ec4c1194c69e932b69791a9b5dc4,0x86361a6b661dc3c3f43c49193dd496b6,0x4c79eb3491294c493464c08f1a49924c,0x91151bc3c1fc4c108f31a191a6bb4c2a,0x113053c8cf1901f86e939b1791194c13,0x6cb4c3a4c39131113564c8cf18663686,0xa191a191a191a19796b118cf30d4c6b8,0x1929fa01d198afabc4c191a191a1a191,0x6aec3c01d153c01da7d1909d82fa0d4c,0x4c6196a01da24c19314cfa01d1901dfa,0xc111cc4cae13911d4c6a01d01ddb4c4a,0x151d253c51d52d4ddbfd2e151d111fc4,0xdeb4c5a4c6151d864c51d51d11152d11,0xd3ceb3335d691a46dd6951d51d1d4c52,0x183d3c3553c35d411f68636692a66110,0x6a4c435d6d94ceb335d1494c3964c35d,0x61132a342a4e62a663d4c135d32d4c19,0x5633113a64c36686666d4c31e684d4c6,0x8f692a8d4c6dd5b11337d4c861c662a4,0x4c68631a66669ad4c19d4c1694ceb330,0x64c08f1a1a15d3c3653c08f197dd1abd,0x1a190c4c7a4c1a61aeb308f1794c1a3d,0x861338cf111694c1110d3c1cd4c108f3,0x1113e64c8cf113753c8cf198dd866636,0xbd4c1e6118cf3dd4c191c4c8a4c86113,0x66fd4c6ed4c616d3c13853c346ad82e6,0x662e4c63633661e4c60e4c61113f64c3,0xd3b2d4c6e1a6611333e4c10d2c4c4396,0x1d01dcb7d3c01d953c01d4bdd4c01d01,0x611184e4c01d01d3c4c9a4c791a0b1a0,0x1da53c51d10d4af7e131111a1112a118,0x11151d111994c110d274c51d118d3c15,0xd16e4c11151d51d4e4c10d4c4caa4c39,0x53c51d52d7ad151d1cd4c13d4c51d152,0x52d5c4cba4c391d0d151d374c51d51db,0xe2292227e4c2228a2e279251d51d5e4c,0x14c291d6a229d3c291dc53c91d7cd6a8,0x91d91d4e4c6a6c4cca4c3922291d2224,0xdd2dd2d2d2d2d2d291d29e4c28e4c222,0x8b7c4c6cf3927920e91dd53c91dd8fd6,0x393989f53c3b1c29dd52e191d91d5e4c,0x4c3b1c39139e919b17911139391391e1,0xe393b1c897e4c21e18c4cea4c1e39297,0x4c0e0b1189163c4b1ca9a92f5f0e0b18,0x74c4b1c891218989be4c4b1ca9a922ae,0x2e16e394b1c898e4c26e4c11e4b5392a,0x74c3b1c8911124e189263c3b1c206f0b,0x3b1c899e4c21e1ac4cfa4c39392b]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := (s14_d_8_0 ++ s14_d_8_1)
theorem s14_l_8 : LevelNA s14_T 8 s14_d_8 := (LevelNA_append s14_l_8_0 s14_l_8_1)
def s14_x_8 := toC16 s14_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_8 : 173 = s14_d_8.length := by decide +kernel
def s14_d_9 : List (List Nat) := decSt W_tab 309 [0xa4a30760984,0xa4a308ecf2b,0xa4a30760979,0x87f58faad,0xa4a30760975,0x102cda5d053b8,0xa4a30762b39,0xa4a307616b4,0x386627d5554d,0x87f66189e,0xa4a309901fa,0xa4a30760973,0x8865ed425,0xa4a30760971,0x8865ed2ee,0x88661bce5,0xa4a30760974,0xa9ebd94e0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelNA s14_T 9 s14_d_9 := levelStepA_fast (nl := 173) (nx := s14_x_8) (decHints s14_P 751 [0xc58b3d5539153d6e935b1c67941d72d6,0xb1c1c3d38b5b1c863641d6583d56b5b1,0xd5555d15b1c346d41d36d668d514d635,0x950bd58865d5ed5eda2d56d5fad3e5b3,0x1bda2d7ed5ed55898d55e9588d5ed557,0xa6d5ed5ed96da2d55876d555ed5eda2d,0x988bede904dc8d04daed04d803f72d88,0xd04d04d0e7958f8d5e8d04d0e795e2d3,0x4d04d79798829d5875d04d04d2e798d6,0xbd58e6d5e8d503d88bdeac8d888839d0,0xd53d888a5dea88abd58d4dea881fdea9,0x8f8dfad583de90ec4d79c1db6d888817,0x69dc4d5bc1d33f3955549dc4de6dc4d5,0x8899d5879d39c4d3937dc1de4dc4d398,0x5393989121396e54fd39c4dc4db9dc1d,0x91c539397950cd53939247de91c55fbd,0xd6553939e91c895fd258f155e9548f5e,0x36b1c6133f39bd6b1c797956d6568f72,0x1cd36b1c2e7977d86360e79391d5d6e9,0xd6573f53d66fd16b1c3797987d663f68,0x679f1dd5d639869d31fd7b1cf1dd6d65,0x93cd32cd7b1c3997d3936f1d6e937b1c,0xb1c35cdf1d7fd6a8f684cd397b1cf1d3,0x983f0e3989f6d8b1c25bd866d16cd397,0xb8f0e3929fd8b1c3997d39891277d153,0x1c897cd2bfd18afde9398b1c0e397939,0xa3f8be4d797993fc8dd8feb54d1e398b,0x4f797988888cfd797988b7b2cd0e798,0x3937dcad59dcad797952b6dccfebc3d8,0x2cadcad393cdcadcad0e79f8f2d5d24f,0x9cadcad7979dcf2888efd39cad3e79e9,0x568d539555e9e91e579555ffd55509f3,0xdb0d4a1cd5599d555abdb0d1e529d55,0x4a819fb0db0d4aefdb0dcfdb0d7b4cdb,0xd29f5b0db0d54a51df58fcfb0db0d64f,0xb0d4a34fb0df3fb0d7bf5db0db0d4ae5,0xacd56888c9db0db0d10f4a874fe95b0d,0xb1aded8cb36d639694f1e96d0d37968,0xbfd17fd6d0d3d0d61a1a87d61a9d395d,0xf1d0d320f1a5b19f3d0d144f3e8fd0d,0xb53fd0dbbd0b1a6bd8d9dd0d0b1a8883,0xd39f1a5becfe90e0b1a54fd0ddfdd0d5,0x5bb9de3da5de3ddb46d6e798e9dd0dd0,0xe3d5b6b5b64f879e3de3d6b5cde3de3d,0x1e90e39790e391ad0e3950e3980ade3d,0xd398912139394fd398974d22d239da6d,0xfcf393922d0e3909f39204f22d39396c,0x39d2d39b4f3949f3922d890ad2e9d15b,0x22dd2d6fd22db5d22dd2d7bdeb55d22d,0x2d22dd7dd2d6b5b5b0dfe93922d14f0e,2]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
def s14_x_9 := toC16 s14_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_9 : 18 = s14_d_9.length := by decide +kernel
def s14_d_10 : List (List Nat) := decSt W_tab 309 [0x8865ed41f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelNA s14_T 10 s14_d_10 := levelStepA_fast (nl := 18) (nx := s14_x_9) (decHints s14_P 32 [0x68de98c3de98798803de9e2d8798872d,0x866de9e965d7988846de987936de9]) s14_cfg s14_l_9 s14_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 11 := lowSearchA s14_B s14_l_10 (by decide +kernel)

def s15_T : Nat := 6139212229820743422
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,2,18),(5,9,41)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (1085102592571150095,11,[3,1,0,5,4]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(1085102592571150095,11,[3,1,0,5,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[1,2,4,9,13,17,20,26,31,37,44,47,56,62],[0,16,18,19,40,41,45,63])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16,512,8192,131072,1048576,67108864,2147483648,137438953472,17592186044416,140737488355328,72057594037927936,4611686018427387904]
def s15_QM : List Nat := [1,65536,262144,524288,1099511627776,2199023255552,35184372088832,9223372036854775808]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 255 14 8 256 (ofL [72340172838076673,17661175009296]) (ofL [1152921504606846975,4503599627370495]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_11 : List (List Nat) := decSt W_tab 309 [0x315275ad9e4a3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_11 : LevelNA s15_T 11 s15_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1cfe0]) s15_cfg (LevelNA_nil s15_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 12 := lowSearchA s15_B s15_l_11 (by decide +kernel)

def T_raw : Nat := 6139212229820743422
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s15_B (by change LowNA s15_R s15_T 12; exact s15_L) h hlt

end PEqualNP.Outside.L_lib_25251

theorem PEqualNP.Outside.L_lib_25251 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6139212229820743422 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25251.lower 11 h
  omega
