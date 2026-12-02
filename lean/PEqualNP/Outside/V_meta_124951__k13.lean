import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124951__k13_aux


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 17921982593

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (17921982593 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨7,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨448,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨28672,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨4161,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨8322,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨16644,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 29127 16513 12614 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 29127 16513 12614 0x3ffff 0 0 4 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 4) = true := by decide +kernel
lemma sub_0 : SubRefute 29127 4 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨11,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨704,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨45056,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨4161,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨8322,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨33288,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 45771 32897 12874 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 45771 32897 12874 0x3ffff 0 0 4 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 4) = true := by decide +kernel
lemma sub_1 : SubRefute 45771 4 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨19,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨1216,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨77824,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨4161,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨8322,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨66576,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 79059 65665 13394 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 79059 65665 13394 0x3ffff 0 0 4 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 4) = true := by decide +kernel
lemma sub_2 : SubRefute 79059 4 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨35,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨2240,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨143360,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨4161,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨8322,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨133152,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 145635 131201 14434 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 145635 131201 14434 0x3ffff 0 0 4 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 4) = true := by decide +kernel
lemma sub_3 : SubRefute 145635 4 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨7,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨448,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨1835008,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨262209,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨524418,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨1048836,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 1835463 1572993 262470 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 1835463 1572993 262470 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 1835463 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨7,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨28672,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨1835008,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨266241,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨532482,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨1064964,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 1863687 1589249 274438 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 1863687 1589249 274438 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5) = true := by decide +kernel
lemma sub_5 : SubRefute 1863687 5 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨704,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨2883584,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨262209,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨524418,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨2097672,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 2884299 2621569 262730 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 2884299 2621569 262730 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 2884299 5 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨45056,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨2883584,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨266241,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨532482,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨2129928,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 2928651 2654209 274442 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 2928651 2654209 274442 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 2928651 5 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨21,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨86016,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨5505024,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨1064964,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨4259856,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 5591061 1130497 4460564 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 5591061 1130497 4460564 0xfffff 0 0 5 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 5) = true := by decide +kernel
lemma sub_8 : SubRefute 5591061 5 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := [⟨1408,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨90112,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨5767168,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨532608,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨1065216,0xf00f0,0x11111,0xe00e0,0xe11e1,0,0,0⟩,⟨4260864,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 5858688 1654912 4203776 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 5858688 1654912 4203776 0xfffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 5858688 5 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨102400,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨6553600,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨2129928,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨4259856,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 6656025 2195457 4460568 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 6656025 2195457 4460568 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 6656025 5 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := [⟨1664,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨106496,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨6815744,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨532608,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨2130432,0xf00f0,0x11111,0xe00e0,0xe11e1,0,0,0⟩,⟨4260864,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 6923904 2719872 4204032 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 6923904 2719872 4204032 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5) = true := by decide +kernel
lemma sub_11 : SubRefute 6923904 5 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := [⟨37,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨151552,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨9699328,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨1064964,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨8519712,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 9850917 1196033 8654884 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 9850917 1196033 8654884 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 9850917 5 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨2432,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨155648,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨9961472,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨532608,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨1065216,0xf00f0,0x11111,0xe00e0,0xe11e1,0,0,0⟩,⟨8521728,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 10119552 1720448 8399104 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 10119552 1720448 8399104 0xfffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 10119552 5 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨41,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨167936,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨10747904,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨2129928,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨8519712,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 10915881 2260993 8654888 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 10915881 2260993 8654888 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 10915881 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨2688,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨172032,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨11010048,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨532608,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨2130432,0xf00f0,0x11111,0xe00e0,0xe11e1,0,0,0⟩,⟨8521728,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 11184768 2785408 8399360 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 11184768 2785408 8399360 0xfffff 0 0 5 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 11184768 5 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨7,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨1835008,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨117440512,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039361,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨34078722,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨68157444,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 119275527 68681729 50593798 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 119275527 68681729 50593798 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 119275527 5 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨2883584,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨184549376,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039361,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨34078722,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨136314888,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 187432971 136839169 50593802 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 187432971 136839169 50593802 0xfffff 0 0 5 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5) = true := by decide +kernel
lemma sub_17 : SubRefute 187432971 5 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := [⟨21,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨86016,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨352321536,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16781313,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨67125252,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨268501008,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 352407573 67190785 285216788 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 352407573 67190785 285216788 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5) = true := by decide +kernel
lemma sub_18 : SubRefute 352407573 5 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨1408,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨90112,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨369098752,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨33562752,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨67125504,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨268502016,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 369190272 67190912 301999360 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 369190272 67190912 301999360 0xfffff 0 0 5 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5) = true := by decide +kernel
lemma sub_19 : SubRefute 369190272 5 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨102400,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨419430400,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16781313,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨134250504,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨268501008,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 419532825 134316033 285216792 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 419532825 134316033 285216792 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 419532825 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨1664,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨106496,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨436207616,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨33562752,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨134251008,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨268502016,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 436315776 134316160 301999616 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 436315776 134316160 301999616 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 436315776 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨37,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨9699328,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨620756992,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨17039361,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨68157444,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨545259552,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 630456357 605028353 25428004 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 630456357 605028353 25428004 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5) = true := by decide +kernel
lemma sub_22 : SubRefute 630456357 5 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨2432,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨9961472,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨637534208,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨34078848,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨68157696,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨545261568,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 647498112 605552768 41945344 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 647498112 605552768 41945344 0xfffff 0 0 5 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 5) = true := by decide +kernel
lemma sub_23 : SubRefute 647498112 5 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := [⟨41,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨10747904,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨687865856,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨17039361,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩,⟨136314888,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨545259552,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 698613801 673185793 25428008 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 698613801 673185793 25428008 0xfffff 0 0 5 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 5) = true := by decide +kernel
lemma sub_24 : SubRefute 698613801 5 :=
  prove_submat chk_24 (ball_nil) ok_24
def inpw_25 : List W := [⟨2688,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨11010048,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨704643072,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨34078848,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨136315392,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨545261568,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 715655808 673710208 41945600 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 715655808 673710208 41945600 0xfffff 0 0 5 [] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 5) = true := by decide +kernel
lemma sub_25 : SubRefute 715655808 5 :=
  prove_submat chk_25 (ball_nil) ok_25
def inpw_26 : List W := [⟨49,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨200704,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨822083584,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16781313,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨268501008,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨537002016,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 822284337 537067521 285216816 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 822284337 537067521 285216816 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 822284337 5 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := [⟨3200,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨204800,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨838860800,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨33562752,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨268502016,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨537004032,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 839068800 537067648 302001152 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 839068800 537067648 302001152 0xfffff 0 0 5 [] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 5) = true := by decide +kernel
lemma sub_27 : SubRefute 839068800 5 :=
  prove_submat chk_27 (ball_nil) ok_27
def inpw_28 : List W := [⟨19,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨1216,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨20401094656,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1073741889,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨2147483778,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨17179870224,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 20401095891 17179869313 3221226578 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 20401095891 17179869313 3221226578 0x3ffff 0 0 4 [] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 4) = true := by decide +kernel
lemma sub_28 : SubRefute 20401095891 4 :=
  prove_submat chk_28 (ball_nil) ok_28
def inpw_29 : List W := [⟨19,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨4980736,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨20401094656,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨2148007938,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨17184063504,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 20406075411 17180393473 3225681938 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 20406075411 17180393473 3225681938 0x3ffff 0 0 4 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 4) = true := by decide +kernel
lemma sub_29 : SubRefute 20406075411 4 :=
  prove_submat chk_29 (ball_nil) ok_29
def inpw_30 : List W := [⟨21,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨86016,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨22548578304,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1073745921,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨4294983684,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨17179934736,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 22548664341 17179951105 5368713236 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 22548664341 17179951105 5368713236 0xfffff 0 0 5 [] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 5) = true := by decide +kernel
lemma sub_30 : SubRefute 22548664341 5 :=
  prove_submat chk_30 (ball_nil) ok_30
def inpw_31 : List W := [⟨21,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨5505024,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨22548578304,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨4296015876,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨17184063504,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 22554083349 17180917761 5373165588 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 22554083349 17180917761 5373165588 0x3ffff 0 0 4 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 4) = true := by decide +kernel
lemma sub_31 : SubRefute 22554083349 4 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := [⟨1408,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨90112,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨23622320128,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491968,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨4294983936,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨17179935744,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 23622411648 17179951232 6442460416 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 23622411648 17179951232 6442460416 0xfffff 0 0 5 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 5) = true := by decide +kernel
lemma sub_32 : SubRefute 23622411648 5 :=
  prove_submat chk_32 (ball_nil) ok_32
def inpw_33 : List W := [⟨1408,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨5767168,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨23622320128,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2148008064,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4296016128,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩,⟨17184064512,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 23628088704 17181442176 6446646528 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 23628088704 17181442176 6446646528 0xfffff 0 0 5 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 5) = true := by decide +kernel
lemma sub_33 : SubRefute 23628088704 5 :=
  prove_submat chk_33 (ball_nil) ok_33
def inpw_34 : List W := [⟨90112,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨5767168,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨23622320128,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨2148016128,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨4296032256,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,⟨17184129024,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 23628177408 17181523968 6446653440 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 23628177408 17181523968 6446653440 0xfffff 0 0 5 [] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 5) = true := by decide +kernel
lemma sub_34 : SubRefute 23628177408 5 :=
  prove_submat chk_34 (ball_nil) ok_34
def inpw_35 : List W := [⟨5767168,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨369098752,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨23622320128,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181562368,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨4363124736,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨17452498944,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 23997186048 17248550912 6748635136 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 23997186048 17248550912 6748635136 0xfffff 0 0 5 [] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 5) = true := by decide +kernel
lemma sub_35 : SubRefute 23997186048 5 :=
  prove_submat chk_35 (ball_nil) ok_35
def inpw_36 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨102400,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨26843545600,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1073745921,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨8589967368,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨17179934736,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 26843648025 17179967489 9663680536 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 26843648025 17179967489 9663680536 0xfffff 0 0 5 [] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 5) = true := by decide +kernel
lemma sub_36 : SubRefute 26843648025 5 :=
  prove_submat chk_36 (ball_nil) ok_36
def inpw_37 : List W := [⟨25,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨6553600,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨26843545600,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨8592031752,0xfc0,0x21861,0x780,0x217a1,0,0,0⟩,⟨17184063504,0x3f000,0xa28a,0x35000,0x3528a,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 26850099225 17181966337 9668132888 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 26850099225 17181966337 9668132888 0x3ffff 0 0 4 [] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 4) = true := by decide +kernel
lemma sub_37 : SubRefute 26850099225 4 :=
  prove_submat chk_37 (ball_nil) ok_37
def inpw_38 : List W := [⟨1664,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨106496,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491968,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨8589967872,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨17179935744,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 27917395584 17179967616 10737427968 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 27917395584 17179967616 10737427968 0xfffff 0 0 5 [] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 5) = true := by decide +kernel
lemma sub_38 : SubRefute 27917395584 5 :=
  prove_submat chk_38 (ball_nil) ok_38
def inpw_39 : List W := [⟨1664,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨6815744,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2148008064,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨8592032256,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩,⟨17184064512,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 27924104832 17182490752 10741614080 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 27924104832 17182490752 10741614080 0xfffff 0 0 5 [] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 5) = true := by decide +kernel
lemma sub_39 : SubRefute 27924104832 5 :=
  prove_submat chk_39 (ball_nil) ok_39
def inpw_40 : List W := [⟨106496,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨6815744,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨27917287424,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨2148016128,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨8592064512,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,⟨17184129024,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 27924209664 17182588928 10741620736 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 27924209664 17182588928 10741620736 0xfffff 0 0 5 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 5) = true := by decide +kernel
lemma sub_40 : SubRefute 27924209664 5 :=
  prove_submat chk_40 (ball_nil) ok_40
def inpw_41 : List W := [⟨6815744,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨436207616,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181562368,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨8726249472,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨17452498944,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 28360310784 17316708352 11043602432 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 28360310784 17316708352 11043602432 0xfffff 0 0 5 [] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 5) = true := by decide +kernel
lemma sub_41 : SubRefute 28360310784 5 :=
  prove_submat chk_41 (ball_nil) ok_41
def inpw_42 : List W := [⟨23,0xff,0x7070707,0xf8,0x70707f8,0,0,0⟩,⟨1472,0xff00,0x38383838,0xc700,0x3838c738,0,0,0⟩,⟨94208,0xffff0000,0xc0c0c0c0,0x3f3f0000,0x3f3fc0c0,0,0,0⟩,⟨4161,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨8322,0xff00,0x81818181,0x7e00,0x81817e81,0,0,0⟩,⟨16644,0xff0000,0x12121212,0xed0000,0x12ed1212,0,0,0⟩,⟨66576,0xff000000,0x24242424,0xdb000000,0xdb242424,1,0,1⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 95703 82049 13654 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 95703 82049 13654 0xffffffff 32 32 5 [(29127,5)] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 5) = true := by decide +kernel
lemma sub_42 : SubRefute 95703 5 :=
  prove_submat chk_42 (ball_cons sub_0 (ball_nil)) ok_42
def inpw_43 : List W := [⟨27,0xff,0x7070707,0xf8,0x70707f8,0,0,0⟩,⟨1728,0xff00,0x38383838,0xc700,0x3838c738,0,0,0⟩,⟨110592,0xffff0000,0xc0c0c0c0,0x3f3f0000,0x3f3fc0c0,0,0,0⟩,⟨4161,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨8322,0xff00,0x81818181,0x7e00,0x81817e81,0,0,0⟩,⟨33288,0xff0000,0x12121212,0xed0000,0x12ed1212,0,0,0⟩,⟨66576,0xff000000,0x24242424,0xdb000000,0xdb242424,1,0,1⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 112347 98433 13914 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 112347 98433 13914 0xffffffff 32 32 5 [(45771,5)] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 5) = true := by decide +kernel
lemma sub_43 : SubRefute 112347 5 :=
  prove_submat chk_43 (ball_cons sub_1 (ball_nil)) ok_43
def inpw_44 : List W := [⟨51,0xff,0x7070707,0xf8,0x70707f8,0,0,0⟩,⟨3264,0xff00,0x38383838,0xc700,0x3838c738,0,0,0⟩,⟨208896,0xffff0000,0xc0c0c0c0,0x3f3f0000,0x3f3fc0c0,0,0,0⟩,⟨4161,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨8322,0xff00,0x81818181,0x7e00,0x81817e81,0,0,0⟩,⟨66576,0xff0000,0x12121212,0xed0000,0x12ed1212,0,0,0⟩,⟨133152,0xff000000,0x24242424,0xdb000000,0xdb242424,1,0,1⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 212211 196737 15474 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 212211 196737 15474 0xffffffff 32 32 5 [(79059,5)] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 5) = true := by decide +kernel
lemma sub_44 : SubRefute 212211 5 :=
  prove_submat chk_44 (ball_cons sub_2 (ball_nil)) ok_44
def inpw_45 : List W := [⟨7,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨448,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨28672,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨1835008,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨266305,0x7f,0x54a952a54,0x2b,0x54a952a2b,0,0,0⟩,⟨532610,0xfe03f80,0x2142850a1,0xbc02f00,0x21bc86f21,0,0,0⟩,⟨1065220,0x7f01fc000,0xa142850a,0x7501d4000,0x7515d450a,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 1864135 1589377 274758 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 1864135 1589377 274758 0x7ffffffff 32 32 6 [(1835463,6)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 6) = true := by decide +kernel
lemma sub_45 : SubRefute 1864135 6 :=
  prove_submat chk_45 (ball_cons sub_4 (ball_nil)) ok_45
def inpw_46 : List W := [⟨11,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨704,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨45056,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨2883584,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨266305,0x7f,0x54a952a54,0x2b,0x54a952a2b,0,0,0⟩,⟨532610,0xfe03f80,0x2142850a1,0xbc02f00,0x21bc86f21,0,0,0⟩,⟨2130440,0x7f01fc000,0xa142850a,0x7501d4000,0x7515d450a,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 2929355 2654337 275018 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 2929355 2654337 275018 0x7ffffffff 32 32 6 [(2884299,6)] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 2929355 6 :=
  prove_submat chk_46 (ball_cons sub_6 (ball_nil)) ok_46
def inpw_47 : List W := [⟨22,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨1408,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨90112,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨5767168,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨532610,0xfe0007f,0x2142850a1,0xbc0005e,0x21bc850de,0,0,0⟩,⟨1065220,0x7f0003f80,0xa142850a,0x750003a80,0x75142ba8a,0,0,0⟩,⟨4260880,0x1fc000,0x54a952a54,0xac000,0x54a8aea54,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 5858710 1654912 4203798 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 5858710 1654912 4203798 0x7ffffffff 32 32 6 [(5858688,6)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 6) = true := by decide +kernel
lemma sub_47 : SubRefute 5858710 6 :=
  prove_submat chk_47 (ball_cons sub_9 (ball_nil)) ok_47
def inpw_48 : List W := [⟨23,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨94208,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨6029312,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266241,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨532482,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0,0,0⟩,⟨1064964,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨4259856,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 6123543 1654785 4468758 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 6123543 1654785 4468758 0x7ffffffff 32 32 6 [(1863687,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 6) = true := by decide +kernel
lemma sub_48 : SubRefute 6123543 6 :=
  prove_submat chk_48 (ball_cons sub_5 (ball_nil)) ok_48
def inpw_49 : List W := [⟨1472,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨94208,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨6029312,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266304,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨532608,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨1065216,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨4260864,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 6124992 1654912 4470080 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 6124992 1654912 4470080 0x7ffffffff 32 32 6 [(5858688,6)] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 6) = true := by decide +kernel
lemma sub_49 : SubRefute 6124992 6 :=
  prove_submat chk_49 (ball_cons sub_9 (ball_nil)) ok_49
def inpw_50 : List W := [⟨26,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨1664,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨106496,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨6815744,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨532610,0xfe0007f,0x2142850a1,0xbc0005e,0x21bc850de,0,0,0⟩,⟨2130440,0x7f0003f80,0xa142850a,0x750003a80,0x75142ba8a,0,0,0⟩,⟨4260880,0x1fc000,0x54a952a54,0xac000,0x54a8aea54,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 6923930 2719872 4204058 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 6923930 2719872 4204058 0x7ffffffff 32 32 6 [(6923904,6)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 6) = true := by decide +kernel
lemma sub_50 : SubRefute 6923930 6 :=
  prove_submat chk_50 (ball_cons sub_11 (ball_nil)) ok_50
def inpw_51 : List W := [⟨27,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨110592,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨7077888,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266241,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨532482,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0,0,0⟩,⟨2129928,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨4259856,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 7188507 2719745 4468762 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 7188507 2719745 4468762 0x7ffffffff 32 32 6 [(2928651,6)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 6) = true := by decide +kernel
lemma sub_51 : SubRefute 7188507 6 :=
  prove_submat chk_51 (ball_cons sub_7 (ball_nil)) ok_51
def inpw_52 : List W := [⟨1728,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨110592,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨7077888,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266304,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨532608,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨2130432,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨4260864,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 7190208 2719872 4470336 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 7190208 2719872 4470336 0x7ffffffff 32 32 6 [(6923904,6)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 6) = true := by decide +kernel
lemma sub_52 : SubRefute 7190208 6 :=
  prove_submat chk_52 (ball_cons sub_11 (ball_nil)) ok_52
def inpw_53 : List W := [⟨38,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨2432,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨155648,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨9961472,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨532610,0xfe0007f,0x2142850a1,0xbc0005e,0x21bc850de,0,0,0⟩,⟨1065220,0x7f0003f80,0xa142850a,0x750003a80,0x75142ba8a,0,0,0⟩,⟨8521760,0x1fc000,0x54a952a54,0xac000,0x54a8aea54,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 10119590 1720448 8399142 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 10119590 1720448 8399142 0x7ffffffff 32 32 6 [(10119552,6)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 10119590 6 :=
  prove_submat chk_53 (ball_cons sub_13 (ball_nil)) ok_53
def inpw_54 : List W := [⟨39,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨159744,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨10223616,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266241,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨532482,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0,0,0⟩,⟨1064964,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨8519712,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 10383399 1720321 8663078 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 10383399 1720321 8663078 0x7ffffffff 32 32 6 [(1863687,6)] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 10383399 6 :=
  prove_submat chk_54 (ball_cons sub_5 (ball_nil)) ok_54
def inpw_55 : List W := [⟨2496,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨159744,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨10223616,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266304,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨532608,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨1065216,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨8521728,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 10385856 1720448 8665408 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 10385856 1720448 8665408 0x7ffffffff 32 32 6 [(10119552,6)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 10385856 6 :=
  prove_submat chk_55 (ball_cons sub_13 (ball_nil)) ok_55
def inpw_56 : List W := [⟨42,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨2688,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨172032,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨11010048,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨532610,0xfe0007f,0x2142850a1,0xbc0005e,0x21bc850de,0,0,0⟩,⟨2130440,0x7f0003f80,0xa142850a,0x750003a80,0x75142ba8a,0,0,0⟩,⟨8521760,0x1fc000,0x54a952a54,0xac000,0x54a8aea54,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 11184810 2785408 8399402 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 11184810 2785408 8399402 0x7ffffffff 32 32 6 [(11184768,6)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 11184810 6 :=
  prove_submat chk_56 (ball_cons sub_15 (ball_nil)) ok_56
def inpw_57 : List W := [⟨43,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨176128,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨11272192,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266241,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨532482,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0,0,0⟩,⟨2129928,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨8519712,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 11448363 2785281 8663082 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 11448363 2785281 8663082 0x7ffffffff 32 32 6 [(2928651,6)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 6) = true := by decide +kernel
lemma sub_57 : SubRefute 11448363 6 :=
  prove_submat chk_57 (ball_cons sub_7 (ball_nil)) ok_57
def inpw_58 : List W := [⟨2752,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨176128,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨11272192,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266304,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨532608,0xfe0007f,0x102040810,0xde0006f,0x10de4086f,0,0,0⟩,⟨2130432,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨8521728,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 11451072 2785408 8665664 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 11451072 2785408 8665664 0x7ffffffff 32 32 6 [(11184768,6)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 6) = true := by decide +kernel
lemma sub_58 : SubRefute 11451072 6 :=
  prove_submat chk_58 (ball_cons sub_15 (ball_nil)) ok_58
def inpw_59 : List W := [⟨7,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨448,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨28672,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨117440512,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,1,0,1⟩,⟨16781377,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨33562754,0xff00,0xa1a1a1a1,0x5e00,0xa1a15ea1,0,0,0⟩,⟨67125508,0xffff0000,0xa0a0a0a,0xf5f50000,0xf5f50a0a,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 117469639 67125377 50344262 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 117469639 67125377 50344262 0xffffffff 32 32 5 [(29127,5)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 5) = true := by decide +kernel
lemma sub_59 : SubRefute 117469639 5 :=
  prove_submat chk_59 (ball_cons sub_0 (ball_nil)) ok_59
def inpw_60 : List W := [⟨7,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨448,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨1835008,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨117440512,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨17039425,0x7f,0x3468d1a34,0x4b,0x3468d1a4b,0,0,0⟩,⟨34078850,0x1fff80,0x4183060c1,0xf9f00,0x4182f9f41,0,0,0⟩,⟨68157700,0x7ffe00000,0xa142850a,0x75ea00000,0x75ea2850a,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 119275975 68681857 50594118 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 119275975 68681857 50594118 0x7ffffffff 32 32 6 [(1835463,6)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 6) = true := by decide +kernel
lemma sub_60 : SubRefute 119275975 6 :=
  prove_submat chk_60 (ball_cons sub_4 (ball_nil)) ok_60
def inpw_61 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨704,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨45056,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨184549376,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,1,0,1⟩,⟨16781377,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨33562754,0xff00,0xa1a1a1a1,0x5e00,0xa1a15ea1,0,0,0⟩,⟨134251016,0xffff0000,0xa0a0a0a,0xf5f50000,0xf5f50a0a,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 184595147 134250625 50344522 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 184595147 134250625 50344522 0xffffffff 32 32 5 [(45771,5)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 5) = true := by decide +kernel
lemma sub_61 : SubRefute 184595147 5 :=
  prove_submat chk_61 (ball_cons sub_1 (ball_nil)) ok_61
def inpw_62 : List W := [⟨11,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨704,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨2883584,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨184549376,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨17039425,0x7f,0x3468d1a34,0x4b,0x3468d1a4b,0,0,0⟩,⟨34078850,0x1fff80,0x4183060c1,0xf9f00,0x4182f9f41,0,0,0⟩,⟨136315400,0x7ffe00000,0xa142850a,0x75ea00000,0x75ea2850a,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 187433675 136839297 50594378 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 187433675 136839297 50594378 0x7ffffffff 32 32 6 [(2884299,6)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 6) = true := by decide +kernel
lemma sub_62 : SubRefute 187433675 6 :=
  prove_submat chk_62 (ball_cons sub_6 (ball_nil)) ok_62
def inpw_63 : List W := [⟨1408,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨90112,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨5767168,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨369098752,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨34087040,0xfc003f,0x514514514,0xac002b,0x514ad452b,0,0,0⟩,⟨68174080,0xfff000fc0,0x41041041,0xfbe000f80,0xfbe041f81,0,0,0⟩,⟨272696320,0x3f000,0xaaaaaaaaa,0x15000,0xaaaa95aaa,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 374957440 68763776 306193664 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 374957440 68763776 306193664 0xfffffffff 32 32 6 [(5858688,6)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 6) = true := by decide +kernel
lemma sub_63 : SubRefute 374957440 6 :=
  prove_submat chk_63 (ball_cons sub_9 (ball_nil)) ok_63
def inpw_64 : List W := [⟨1664,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨106496,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨6815744,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨436207616,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨34087040,0xfc003f,0x514514514,0xac002b,0x514ad452b,0,0,0⟩,⟨136348160,0xfff000fc0,0x41041041,0xfbe000f80,0xfbe041f81,0,0,0⟩,⟨272696320,0x3f000,0xaaaaaaaaa,0x15000,0xaaaa95aaa,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 443131520 136937600 306193920 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 443131520 136937600 306193920 0xfffffffff 32 32 6 [(6923904,6)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 6) = true := by decide +kernel
lemma sub_64 : SubRefute 443131520 6 :=
  prove_submat chk_64 (ball_cons sub_11 (ball_nil)) ok_64
def inpw_65 : List W := [⟨35,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨2240,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨143360,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨587202560,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,1,0,1⟩,⟨16781377,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨33562754,0xff00,0xa1a1a1a1,0x5e00,0xa1a15ea1,0,0,0⟩,⟨537004064,0xffff0000,0xa0a0a0a,0xf5f50000,0xf5f50a0a,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 587348195 537002113 50346082 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 587348195 537002113 50346082 0xffffffff 32 32 5 [(145635,5)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 5) = true := by decide +kernel
lemma sub_65 : SubRefute 587348195 5 :=
  prove_submat chk_65 (ball_cons sub_3 (ball_nil)) ok_65
def inpw_66 : List W := [⟨38,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨2432,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨9961472,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨637534208,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨34078850,0x3fff,0x4183060c1,0x1f3e,0x418305f3e,0,0,0⟩,⟨68157700,0xfffc000,0xa142850a,0xebd4000,0xaebd450a,0,0,0⟩,⟨545261600,0x7f0000000,0x3468d1a34,0x4b0000000,0x4b68d1a34,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 647498150 605552768 41945382 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 647498150 605552768 41945382 0x7ffffffff 32 32 6 [(647498112,6)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 6) = true := by decide +kernel
lemma sub_66 : SubRefute 647498150 6 :=
  prove_submat chk_66 (ball_cons sub_23 (ball_nil)) ok_66
def inpw_67 : List W := [⟨2432,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨155648,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨9961472,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0,0,0⟩,⟨637534208,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨34087040,0xf801f,0x5294a5294,0x5800b,0x52945d28b,0,0,0⟩,⟨68174080,0x3ff003e0,0x42108421,0x3de003c0,0x7de087c1,0,0,0⟩,⟨545392640,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0,0,0⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 647653760 605700224 41953536 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 647653760 605700224 41953536 0x7ffffffff 32 32 6 [(10119552,6)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 6) = true := by decide +kernel
lemma sub_67 : SubRefute 647653760 6 :=
  prove_submat chk_67 (ball_cons sub_13 (ball_nil)) ok_67
def inpw_68 : List W := [⟨39,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨10223616,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨654311424,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039361,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨34078722,0x3f80,0x4183060c1,0x1f00,0x418305f41,0,0,0⟩,⟨68157444,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨545259552,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,1,0,1⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 664535079 605552641 58982438 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 664535079 605552641 58982438 0x7ffffffff 32 32 6 [(119275527,6)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 6) = true := by decide +kernel
lemma sub_68 : SubRefute 664535079 6 :=
  prove_submat chk_68 (ball_cons sub_16 (ball_nil)) ok_68
def inpw_69 : List W := [⟨2496,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨10223616,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨654311424,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039424,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨34078848,0x3fff,0x408102040,0x1fbf,0x408101fbf,0,0,0⟩,⟨68157696,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨545261568,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 664537536 605552768 58984768 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 664537536 605552768 58984768 0x7ffffffff 32 32 6 [(647498112,6)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 6) = true := by decide +kernel
lemma sub_69 : SubRefute 664537536 6 :=
  prove_submat chk_69 (ball_cons sub_23 (ball_nil)) ok_69
def inpw_70 : List W := [⟨42,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨2688,0x7f,0x183060c18,0x67,0x183060c67,0,0,0⟩,⟨11010048,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨704643072,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨34078850,0x3fff,0x4183060c1,0x1f3e,0x418305f3e,0,0,0⟩,⟨136315400,0xfffc000,0xa142850a,0xebd4000,0xaebd450a,0,0,0⟩,⟨545261600,0x7f0000000,0x3468d1a34,0x4b0000000,0x4b68d1a34,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 715655850 673710208 41945642 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 715655850 673710208 41945642 0x7ffffffff 32 32 6 [(715655808,6)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 6) = true := by decide +kernel
lemma sub_70 : SubRefute 715655850 6 :=
  prove_submat chk_70 (ball_cons sub_25 (ball_nil)) ok_70
def inpw_71 : List W := [⟨2688,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨172032,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨11010048,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0,0,0⟩,⟨704643072,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨34087040,0xf801f,0x5294a5294,0x5800b,0x52945d28b,0,0,0⟩,⟨136348160,0x3ff003e0,0x42108421,0x3de003c0,0x7de087c1,0,0,0⟩,⟨545392640,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 715827840 673874048 41953792 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 715827840 673874048 41953792 0x7ffffffff 32 32 6 [(11184768,6)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 6) = true := by decide +kernel
lemma sub_71 : SubRefute 715827840 6 :=
  prove_submat chk_71 (ball_cons sub_15 (ball_nil)) ok_71
def inpw_72 : List W := [⟨43,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨11272192,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨721420288,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039361,0x7f,0x2850a1428,0x57,0x2850a1457,0,0,0⟩,⟨34078722,0x3f80,0x4183060c1,0x1f00,0x418305f41,0,0,0⟩,⟨136314888,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨545259552,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,1,0,1⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 732692523 673710081 58982442 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 732692523 673710081 58982442 0x7ffffffff 32 32 6 [(187432971,6)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 6) = true := by decide +kernel
lemma sub_72 : SubRefute 732692523 6 :=
  prove_submat chk_72 (ball_cons sub_17 (ball_nil)) ok_72
def inpw_73 : List W := [⟨2752,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨11272192,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨721420288,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039424,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨34078848,0x3fff,0x408102040,0x1fbf,0x408101fbf,0,0,0⟩,⟨136315392,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨545261568,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 732695232 673710208 58985024 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 732695232 673710208 58985024 0x7ffffffff 32 32 6 [(715655808,6)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 6) = true := by decide +kernel
lemma sub_73 : SubRefute 732695232 6 :=
  prove_submat chk_73 (ball_cons sub_25 (ball_nil)) ok_73
def inpw_74 : List W := [⟨3200,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨204800,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨13107200,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨838860800,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨34087040,0xfe0007f,0x244891224,0xb60005b,0x24b69125b,0,0,0⟩,⟨272696320,0x3f80,0x4993264c9,0x1b00,0x499325b49,0,0,0⟩,⟨545392640,0x7f01fc000,0x122448912,0x6d01b4000,0x6d25b4912,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 852176000 537591936 314584064 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 852176000 537591936 314584064 0x7ffffffff 32 32 6 [(839068800,6)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 6) = true := by decide +kernel
lemma sub_74 : SubRefute 852176000 6 :=
  prove_submat chk_74 (ball_cons sub_27 (ball_nil)) ok_74
def inpw_75 : List W := [⟨3456,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨14155776,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨905969664,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨34078848,0x3fff,0x204081020,0x2fdf,0x204082fdf,0,0,0⟩,⟨68157696,0xfffc000,0x10204081,0xfdf8000,0x1fdf8081,0,0,0⟩,⟨272630784,0x0,0x4a952a54a,0x0,0x4a952a54a,1,0,1⟩,⟨545261568,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 920128896 605552768 314576128 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 920128896 605552768 314576128 0x7ffffffff 32 32 6 [(647498112,6)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 6) = true := by decide +kernel
lemma sub_75 : SubRefute 920128896 6 :=
  prove_submat chk_75 (ball_cons sub_23 (ball_nil)) ok_75
def inpw_76 : List W := [⟨3712,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨15204352,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨973078528,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨34078848,0x3fff,0x204081020,0x2fdf,0x204082fdf,0,0,0⟩,⟨136315392,0xfffc000,0x10204081,0xfdf8000,0x1fdf8081,0,0,0⟩,⟨272630784,0x0,0x4a952a54a,0x0,0x4a952a54a,1,0,1⟩,⟨545261568,0x7f0000000,0x142850a14,0x6b0000000,0x6b2850a14,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 988286592 673710208 314576384 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 988286592 673710208 314576384 0x7ffffffff 32 32 6 [(715655808,6)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 6) = true := by decide +kernel
lemma sub_76 : SubRefute 988286592 6 :=
  prove_submat chk_76 (ball_cons sub_25 (ball_nil)) ok_76
def inpw_77 : List W := [⟨19,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨1216,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨77824,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨20401094656,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,1,0,1⟩,⟨1073745985,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨2147491970,0xff00,0xa1a1a1a1,0x5e00,0xa1a15ea1,0,0,0⟩,⟨17179935760,0xffff0000,0xa0a0a0a,0xf5f50000,0xf5f50a0a,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 20401173715 17179934849 3221238866 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 20401173715 17179934849 3221238866 0xffffffff 32 32 5 [(79059,5)] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 5) = true := by decide +kernel
lemma sub_77 : SubRefute 20401173715 5 :=
  prove_submat chk_77 (ball_cons sub_2 (ball_nil)) ok_77
def inpw_78 : List W := [⟨19,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨1216,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨4980736,0xff0000,0x30303030,0xcf0000,0x30cf3030,1,0,1⟩,⟨20401094656,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1074004033,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨2148008066,0xffff00,0x81818181,0x7e7e00,0x817e7e81,0,0,0⟩,⟨17184064528,0xff000000,0x2a2a2a2a,0xd5000000,0xd52a2a2a,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 20406076627 17180393601 3225683026 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 20406076627 17180393601 3225683026 0xffffffff 32 32 5 [(20401095891,5)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 5) = true := by decide +kernel
lemma sub_78 : SubRefute 20406076627 5 :=
  prove_submat chk_78 (ball_cons sub_28 (ball_nil)) ok_78
def inpw_79 : List W := [⟨21,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨86016,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨5505024,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨22548578304,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074008065,0x7f,0x2c58b162c,0x53,0x2c58b1653,0,0,0⟩,⟨4296032260,0xfe03f80,0x4183060c1,0x7c01f00,0x417d05f41,0,0,0⟩,⟨17184129040,0x7f01fc000,0x122448912,0x6d01b4000,0x6d25b4912,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 22554169365 17180999681 5373169684 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 22554169365 17180999681 5373169684 0x7ffffffff 32 32 6 [(5591061,6)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 6) = true := by decide +kernel
lemma sub_79 : SubRefute 22554169365 6 :=
  prove_submat chk_79 (ball_cons sub_8 (ball_nil)) ok_79
def inpw_80 : List W := [⟨21,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨5505024,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨352321536,0xff0000,0x30303030,0xcf0000,0x30cf3030,1,0,1⟩,⟨22548578304,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1090781185,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨4363124740,0xffff00,0x81818181,0x7e7e00,0x817e7e81,0,0,0⟩,⟨17452498960,0xff000000,0x2a2a2a2a,0xd5000000,0xd52a2a2a,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 22906404885 17248026625 5658378260 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 22906404885 17248026625 5658378260 0xffffffff 32 32 5 [(22554083349,5)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 5) = true := by decide +kernel
lemma sub_80 : SubRefute 22906404885 5 :=
  prove_submat chk_80 (ball_cons sub_31 (ball_nil)) ok_80
def inpw_81 : List W := [⟨22,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨90112,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨5767168,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨23622320128,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2148016130,0x1fc000,0x2952a54a9,0x158000,0x2953594a9,0,0,0⟩,⟨4296032260,0xfe0007f,0x42850a142,0x7a0003d,0x427b0a13d,0,0,0⟩,⟨17184129040,0x7f0003f80,0x142850a14,0x6b0003580,0x6b2853594,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 23628177430 17181523968 6446653462 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 23628177430 17181523968 6446653462 0x7ffffffff 32 32 6 [(23628177408,6)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 6) = true := by decide +kernel
lemma sub_81 : SubRefute 23628177430 6 :=
  prove_submat chk_81 (ball_cons sub_34 (ball_nil)) ok_81
def inpw_82 : List W := [⟨1408,0x3f,0xc30c30c3,0x3c,0xc30c30fc,262144,0,262144⟩,⟨90112,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,4096,0,4096⟩,⟨5767168,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,64,0,64⟩,⟨23622320128,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨2148016256,0xfc003f,0x514514514,0xac002b,0x514ad452b,0,0,0⟩,⟨4296032512,0x3f000fc0,0x861861861,0x1e000780,0x85e8617a1,0,0,0⟩,⟨17184130048,0xfc003f000,0x28a28a28a,0xd40035000,0xd4a2b528a,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 23628178816 17181524096 6446654720 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 23628178816 17181524096 6446654720 0xfffffffff 8521760 8788065 7 [(5858688,6),(23622411648,6),(23628088704,6),(23628177408,6)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 7) = true := by decide +kernel
lemma sub_82 : SubRefute 23628178816 7 :=
  prove_submat chk_82 (ball_cons sub_9 (ball_cons sub_32 (ball_cons sub_33 (ball_cons sub_34 (ball_nil))))) ok_82
def inpw_83 : List W := [⟨1408,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨5767168,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨369098752,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨23622320128,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181562496,0x3fff,0x2850a1428,0x2bd7,0x2850a2bd7,0,0,0⟩,⟨4363124992,0xfffc000,0x4183060c1,0x7cf8000,0x417cfa0c1,0,0,0⟩,⟨17452499968,0x7f0000000,0x162c58b16,0x690000000,0x692c58b16,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 23997187456 17248551040 6748636416 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 23997187456 17248551040 6748636416 0x7ffffffff 32 32 6 [(23628088704,6)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 6) = true := by decide +kernel
lemma sub_83 : SubRefute 23997187456 6 :=
  prove_submat chk_83 (ball_cons sub_33 (ball_nil)) ok_83
def inpw_84 : List W := [⟨23,0xff,0x7070707,0xf8,0x70707f8,0,0,0⟩,⟨6029312,0xffff00,0x18181818,0xe7e700,0x18e7e718,0,0,0⟩,⟨24696061952,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨1074003969,0xff,0x28282828,0xd7,0x282828d7,0,0,0⟩,⟨2148007938,0xff00,0x41414141,0xbe00,0x4141be41,0,0,0⟩,⟨4296015876,0xff0000,0x82828282,0x7d0000,0x827d8282,1,0,1⟩,⟨17184063504,0xff000000,0x14141414,0xeb000000,0xeb141414,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 24702091287 17181442049 7520649238 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 24702091287 17181442049 7520649238 0xffffffff 32 32 5 [(20406075411,5)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 5) = true := by decide +kernel
lemma sub_84 : SubRefute 24702091287 5 :=
  prove_submat chk_84 (ball_cons sub_29 (ball_nil)) ok_84
def inpw_85 : List W := [⟨94208,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨6029312,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨24696061952,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨1074008064,0x0,0x152a54a95,0x0,0x152a54a95,1,0,1⟩,⟨2148016128,0x1fc000,0x224489122,0x174000,0x224575122,0,0,0⟩,⟨4296032256,0xfe0007f,0x408102040,0x7e0003f,0x407f0203f,0,0,0⟩,⟨17184129024,0x7f0003f80,0x81020408,0x770003b80,0x771023b88,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 24702185472 17181523968 7520661504 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 24702185472 17181523968 7520661504 0x7ffffffff 32 32 6 [(23628177408,6)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 6) = true := by decide +kernel
lemma sub_85 : SubRefute 24702185472 6 :=
  prove_submat chk_85 (ball_cons sub_34 (ball_nil)) ok_85
def inpw_86 : List W := [⟨25,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨102400,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨6553600,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨26843545600,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074008065,0x7f,0x2c58b162c,0x53,0x2c58b1653,0,0,0⟩,⟨8592064520,0xfe03f80,0x4183060c1,0x7c01f00,0x417d05f41,0,0,0⟩,⟨17184129040,0x7f01fc000,0x122448912,0x6d01b4000,0x6d25b4912,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 26850201625 17182064641 9668136984 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 26850201625 17182064641 9668136984 0x7ffffffff 32 32 6 [(6656025,6)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 6) = true := by decide +kernel
lemma sub_86 : SubRefute 26850201625 6 :=
  prove_submat chk_86 (ball_cons sub_10 (ball_nil)) ok_86
def inpw_87 : List W := [⟨25,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨6553600,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨419430400,0xff0000,0x30303030,0xcf0000,0x30cf3030,1,0,1⟩,⟨26843545600,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1090781185,0xff,0x54545454,0xab,0x545454ab,0,0,0⟩,⟨8726249480,0xffff00,0x81818181,0x7e7e00,0x817e7e81,0,0,0⟩,⟨17452498960,0xff000000,0x2a2a2a2a,0xd5000000,0xd52a2a2a,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 27269529625 17316184065 9953345560 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 27269529625 17316184065 9953345560 0xffffffff 32 32 5 [(26850099225,5)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 5) = true := by decide +kernel
lemma sub_87 : SubRefute 27269529625 5 :=
  prove_submat chk_87 (ball_cons sub_37 (ball_nil)) ok_87
def inpw_88 : List W := [⟨26,0x0,0x70e1c387,0x0,0x70e1c387,1,0,1⟩,⟨106496,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨6815744,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨27917287424,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2148016130,0x1fc000,0x2952a54a9,0x158000,0x2953594a9,0,0,0⟩,⟨8592064520,0xfe0007f,0x42850a142,0x7a0003d,0x427b0a13d,0,0,0⟩,⟨17184129040,0x7f0003f80,0x142850a14,0x6b0003580,0x6b2853594,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 27924209690 17182588928 10741620762 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 27924209690 17182588928 10741620762 0x7ffffffff 32 32 6 [(27924209664,6)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 6) = true := by decide +kernel
lemma sub_88 : SubRefute 27924209690 6 :=
  prove_submat chk_88 (ball_cons sub_40 (ball_nil)) ok_88
def inpw_89 : List W := [⟨1664,0x3f,0xc30c30c3,0x3c,0xc30c30fc,262144,0,262144⟩,⟨106496,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,4096,0,4096⟩,⟨6815744,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,64,0,64⟩,⟨27917287424,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨2148016256,0xfc003f,0x514514514,0xac002b,0x514ad452b,0,0,0⟩,⟨8592065024,0x3f000fc0,0x861861861,0x1e000780,0x85e8617a1,0,0,0⟩,⟨17184130048,0xfc003f000,0x28a28a28a,0xd40035000,0xd4a2b528a,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 27924211328 17182589056 10741622272 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 27924211328 17182589056 10741622272 0xfffffffff 8521760 8788065 7 [(6923904,6),(27917395584,6),(27924104832,6),(27924209664,6)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 7) = true := by decide +kernel
lemma sub_89 : SubRefute 27924211328 7 :=
  prove_submat chk_89 (ball_cons sub_11 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_40 (ball_nil))))) ok_89
def inpw_90 : List W := [⟨1664,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨6815744,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨436207616,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨27917287424,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181562496,0x3fff,0x2850a1428,0x2bd7,0x2850a2bd7,0,0,0⟩,⟨8726249984,0xfffc000,0x4183060c1,0x7cf8000,0x417cfa0c1,0,0,0⟩,⟨17452499968,0x7f0000000,0x162c58b16,0x690000000,0x692c58b16,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 28360312448 17316708480 11043603968 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 28360312448 17316708480 11043603968 0x7ffffffff 32 32 6 [(27924104832,6)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 6) = true := by decide +kernel
lemma sub_90 : SubRefute 28360312448 6 :=
  prove_submat chk_90 (ball_cons sub_39 (ball_nil)) ok_90
def inpw_91 : List W := [⟨27,0xff,0x7070707,0xf8,0x70707f8,0,0,0⟩,⟨7077888,0xffff00,0x18181818,0xe7e700,0x18e7e718,0,0,0⟩,⟨28991029248,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨1074003969,0xff,0x28282828,0xd7,0x282828d7,0,0,0⟩,⟨2148007938,0xff00,0x41414141,0xbe00,0x4141be41,0,0,0⟩,⟨8592031752,0xff0000,0x82828282,0x7d0000,0x827d8282,1,0,1⟩,⟨17184063504,0xff000000,0x14141414,0xeb000000,0xeb141414,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 28998107163 17182490625 11815616538 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 28998107163 17182490625 11815616538 0xffffffff 32 32 5 [(20406075411,5)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 5) = true := by decide +kernel
lemma sub_91 : SubRefute 28998107163 5 :=
  prove_submat chk_91 (ball_cons sub_29 (ball_nil)) ok_91
def inpw_92 : List W := [⟨110592,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨7077888,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨28991029248,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨1074008064,0x0,0x152a54a95,0x0,0x152a54a95,1,0,1⟩,⟨2148016128,0x1fc000,0x224489122,0x174000,0x224575122,0,0,0⟩,⟨8592064512,0xfe0007f,0x408102040,0x7e0003f,0x407f0203f,0,0,0⟩,⟨17184129024,0x7f0003f80,0x81020408,0x770003b80,0x771023b88,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 28998217728 17182588928 11815628800 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 28998217728 17182588928 11815628800 0x7ffffffff 32 32 6 [(27924209664,6)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 6) = true := by decide +kernel
lemma sub_92 : SubRefute 28998217728 6 :=
  prove_submat chk_92 (ball_cons sub_40 (ball_nil)) ok_92
def inpw_93 : List W := [⟨2432,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨9961472,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨637534208,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0,0,0⟩,⟨40802189312,0x0,0x70e1c3870,0x0,0x70e1c3870,1,0,1⟩,⟨2181562496,0x3fff,0x183060c18,0x33e7,0x1830633e7,0,0,0⟩,⟨4363124992,0xfffc000,0x2142850a1,0xbd78000,0x21bd790a1,0,0,0⟩,⟨34904999936,0x7f0000000,0x468d1a346,0x390000000,0x398d1a346,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 41449687424 605552768 40844134656 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 41449687424 605552768 40844134656 0x7ffffffff 32 32 6 [(647498112,6)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 6) = true := by decide +kernel
lemma sub_93 : SubRefute 41449687424 6 :=
  prove_submat chk_93 (ball_cons sub_23 (ball_nil)) ok_93
def inpw_94 : List W := [⟨2688,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨11010048,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨704643072,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0,0,0⟩,⟨45097156608,0x0,0x70e1c3870,0x0,0x70e1c3870,1,0,1⟩,⟨2181562496,0x3fff,0x183060c18,0x33e7,0x1830633e7,0,0,0⟩,⟨8726249984,0xfffc000,0x2142850a1,0xbd78000,0x21bd790a1,0,0,0⟩,⟨34904999936,0x7f0000000,0x468d1a346,0x390000000,0x398d1a346,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 45812812416 673710208 45139102208 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 45812812416 673710208 45139102208 0x7ffffffff 32 32 6 [(715655808,6)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 6) = true := by decide +kernel
lemma sub_94 : SubRefute 45812812416 6 :=
  prove_submat chk_94 (ball_cons sub_25 (ball_nil)) ok_94
def inpw_95 : List W := [⟨14155776,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨905969664,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨57982058496,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2181562368,0x7f,0x142850a14,0x6b,0x142850a6b,0,0,0⟩,⟨4363124736,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨17452498944,0x7f0000000,0x91224489,0x760000000,0x761224489,0,0,0⟩,⟨34904997888,0xfe00000,0x42850a142,0x7a00000,0x427b0a142,1,0,1⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 58902183936 17785421824 41116762112 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 58902183936 17785421824 41116762112 0x7ffffffff 32 32 6 [(23997186048,6)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 6) = true := by decide +kernel
lemma sub_95 : SubRefute 58902183936 6 :=
  prove_submat chk_95 (ball_cons sub_35 (ball_nil)) ok_95
def inpw_96 : List W := [⟨15204352,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨973078528,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨62277025792,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨2181562368,0x7f,0x142850a14,0x6b,0x142850a6b,0,0,0⟩,⟨8726249472,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨17452498944,0x7f0000000,0x91224489,0x760000000,0x761224489,0,0,0⟩,⟨34904997888,0xfe00000,0x42850a142,0x7a00000,0x427b0a142,1,0,1⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 63265308672 17853579264 45411729408 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 63265308672 17853579264 45411729408 0x7ffffffff 32 32 6 [(28360310784,6)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 6) = true := by decide +kernel
lemma sub_96 : SubRefute 63265308672 6 :=
  prove_submat chk_96 (ball_cons sub_41 (ball_nil)) ok_96
def inpw_97 : List W := [⟨31,0x3ff,0xf03c0f03c0f,0x3f0,0xf03c0f03ff0,0,0,0⟩,⟨1984,0xffc00,0xf03c0f03c0f0,0xc3c00,0xf03c0f0c3cf0,0,0,0⟩,⟨8126464,0x3fffffff00000,0x300c0300c0300,0xff3fcff00000,0xff3fcffc0300,0,0,0⟩,⟨262209,0x3ff,0x1104411044110,0x2ef,0x11044110442ef,0,0,0⟩,⟨524418,0x3ffffc00,0x10040100401,0x3feff800,0x1007feff801,0,0,0⟩,⟨1048836,0xffc0000000,0x220882208822,0xf740000000,0x22f742208822,0,0,0⟩,⟨2097672,0x3ff0000000000,0x441104411044,0x3bb0000000000,0x3bb1104411044,1,0,1⟩,⟨4195344,0x0,0x288a2288a2288,0x0,0x288a2288a2288,1,0,1⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 8128479 3670145 4458334 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 8128479 3670145 4458334 0x3ffffffffffff 32 32 6 [(1835463,6)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 6) = true := by decide +kernel
lemma sub_97 : SubRefute 8128479 6 :=
  prove_submat chk_97 (ball_cons sub_4 (ball_nil)) ok_97
def inpw_98 : List W := [⟨31,0xff,0xf0f0f0f0f0f0f,0xf0,0xf0f0f0f0f0ff0,0,0,0⟩,⟨126976,0xffffff00,0x30303030303030,0xcfcfcf00,0x303030cfcfcf30,0,0,0⟩,⟨8126464,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨266241,0xff,0x50505050505050,0xaf,0x505050505050af,0,0,0⟩,⟨532482,0xff00000000,0x21212121212121,0xde00000000,0x2121de21212121,0,0,0⟩,⟨1064964,0xff000000ff00,0x2020202020202,0xfd000000fd00,0x2fd020202fd02,0,0,0⟩,⟨2129928,0xff000000ff0000,0x4040404040404,0xfb000000fb0000,0xfb040404fb0404,1,0,1⟩,⟨4259856,0xff000000,0x88888888888888,0x77000000,0x88888877888888,0,0,0⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 8253471 3784705 4468766 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 8253471 3784705 4468766 0xffffffffffffff 32 32 7 [(6123543,7)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 7) = true := by decide +kernel
lemma sub_98 : SubRefute 8253471 7 :=
  prove_submat chk_98 (ball_cons sub_48 (ball_nil)) ok_98
def inpw_99 : List W := [⟨47,0xff,0xf0f0f0f0f0f0f,0xf0,0xf0f0f0f0f0ff0,0,0,0⟩,⟨192512,0xffffff00,0x30303030303030,0xcfcfcf00,0x303030cfcfcf30,0,0,0⟩,⟨12320768,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨266241,0xff,0x50505050505050,0xaf,0x505050505050af,0,0,0⟩,⟨532482,0xff00000000,0x21212121212121,0xde00000000,0x2121de21212121,0,0,0⟩,⟨1064964,0xff000000ff00,0x2020202020202,0xfd000000fd00,0x2fd020202fd02,0,0,0⟩,⟨2129928,0xff000000ff0000,0x4040404040404,0xfb000000fb0000,0xfb040404fb0404,1,0,1⟩,⟨8519712,0xff000000,0x88888888888888,0x77000000,0x88888877888888,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 12513327 3850241 8663086 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 12513327 3850241 8663086 0xffffffffffffff 32 32 7 [(10383399,7)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 7) = true := by decide +kernel
lemma sub_99 : SubRefute 12513327 7 :=
  prove_submat chk_99 (ball_cons sub_54 (ball_nil)) ok_99
def inpw_100 : List W := [⟨22,0x0,0xe070381c0e07,0x0,0xe070381c0e07,0,0,0⟩,⟨1408,0x1ff,0x30180c0603018,0x1e7,0x30180c06031e7,0,0,0⟩,⟨90112,0x7fffe00,0x4020100804020,0x77fbe00,0x40201077fbe20,0,0,0⟩,⟨5767168,0x1ffff8000000,0x8040201008040,0x1bfdf8000000,0x81bfdf9008040,0,0,0⟩,⟨369098752,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,1,0,1⟩,⟨34087042,0xff80001ff,0x142a150a8542a1,0xaf000015e,0x142a1af285435e,0,0,0⟩,⟨68174084,0x3ffff00003fe00,0x140a05028140a,0x3ebf500003ea00,0x3ebf50502bea0a,0,0,0⟩,⟨272696336,0x7fc0000,0x2a954aa552a954,0x2ac0000,0x2a954aa2aea954,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 374957462 68763776 306193686 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 374957462 68763776 306193686 0x3fffffffffffff 32 32 7 [(5858710,7)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 7) = true := by decide +kernel
lemma sub_100 : SubRefute 374957462 7 :=
  prove_submat chk_100 (ball_cons sub_47 (ball_nil)) ok_100
def inpw_101 : List W := [⟨26,0x0,0xe070381c0e07,0x0,0xe070381c0e07,0,0,0⟩,⟨1664,0x1ff,0x30180c0603018,0x1e7,0x30180c06031e7,0,0,0⟩,⟨106496,0x7fffe00,0x4020100804020,0x77fbe00,0x40201077fbe20,0,0,0⟩,⟨6815744,0x1ffff8000000,0x8040201008040,0x1bfdf8000000,0x81bfdf9008040,0,0,0⟩,⟨436207616,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,1,0,1⟩,⟨34087042,0xff80001ff,0x142a150a8542a1,0xaf000015e,0x142a1af285435e,0,0,0⟩,⟨136348168,0x3ffff00003fe00,0x140a05028140a,0x3ebf500003ea00,0x3ebf50502bea0a,0,0,0⟩,⟨272696336,0x7fc0000,0x2a954aa552a954,0x2ac0000,0x2a954aa2aea954,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 443131546 136937600 306193946 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 443131546 136937600 306193946 0x3fffffffffffff 32 32 7 [(6923930,7)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 7) = true := by decide +kernel
lemma sub_101 : SubRefute 443131546 7 :=
  prove_submat chk_101 (ball_cons sub_50 (ball_nil)) ok_101
def inpw_102 : List W := [⟨38,0x0,0x7070707070707,0x0,0x7070707070707,0,0,0⟩,⟨2432,0xff,0x18181818181818,0xe7,0x181818181818e7,0,0,0⟩,⟨155648,0xffff00,0x20202020202020,0xdfdf00,0x20202020dfdf20,0,0,0⟩,⟨9961472,0xffff000000,0x40404040404040,0xbfbf000000,0x4040bfbf404040,0,0,0⟩,⟨637534208,0xffff0000000000,0x80808080808080,0x7f7f0000000000,0x7f7f8080808080,1,0,1⟩,⟨34087042,0xff0000ff,0xa1a1a1a1a1a1a1,0x5e00005e,0xa1a1a15ea1a15e,0,0,0⟩,⟨68174084,0xffff0000ff00,0xa0a0a0a0a0a0a,0xf5f50000f500,0xaf5f50a0af50a,0,0,0⟩,⟨545392672,0xff000000ff0000,0x54545454545454,0xab000000ab0000,0xab545454ab5454,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 647653798 605700224 41953574 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 647653798 605700224 41953574 0xffffffffffffff 32 32 7 [(10119590,7)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 7) = true := by decide +kernel
lemma sub_102 : SubRefute 647653798 7 :=
  prove_submat chk_102 (ball_cons sub_53 (ball_nil)) ok_102
def inpw_103 : List W := [⟨42,0x0,0x7070707070707,0x0,0x7070707070707,0,0,0⟩,⟨2688,0xff,0x18181818181818,0xe7,0x181818181818e7,0,0,0⟩,⟨172032,0xffff00,0x20202020202020,0xdfdf00,0x20202020dfdf20,0,0,0⟩,⟨11010048,0xffff000000,0x40404040404040,0xbfbf000000,0x4040bfbf404040,0,0,0⟩,⟨704643072,0xffff0000000000,0x80808080808080,0x7f7f0000000000,0x7f7f8080808080,1,0,1⟩,⟨34087042,0xff0000ff,0xa1a1a1a1a1a1a1,0x5e00005e,0xa1a1a15ea1a15e,0,0,0⟩,⟨136348168,0xffff0000ff00,0xa0a0a0a0a0a0a,0xf5f50000f500,0xaf5f50a0af50a,0,0,0⟩,⟨545392672,0xff000000ff0000,0x54545454545454,0xab000000ab0000,0xab545454ab5454,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 715827882 673874048 41953834 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 715827882 673874048 41953834 0xffffffffffffff 32 32 7 [(11184810,7)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 7) = true := by decide +kernel
lemma sub_103 : SubRefute 715827882 7 :=
  prove_submat chk_103 (ball_cons sub_56 (ball_nil)) ok_103
def inpw_104 : List W := [⟨47,0xff,0xf0f0f0f0f0f0f,0xf0,0xf0f0f0f0f0ff0,0,0,0⟩,⟨12320768,0xffffff00,0x30303030303030,0xcfcfcf00,0x303030cfcfcf30,0,0,0⟩,⟨788529152,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨17039361,0xff,0x50505050505050,0xaf,0x505050505050af,0,0,0⟩,⟨34078722,0xff00,0x81818181818181,0x7e00,0x81818181817e81,0,0,0⟩,⟨68157444,0xff00ff0000,0x2020202020202,0xfd00fd0000,0x202fd02fd0202,0,0,0⟩,⟨136314888,0xff00ff000000,0x4040404040404,0xfb00fb000000,0x4fb04fb040404,1,0,1⟩,⟨545259552,0xff000000000000,0x28282828282828,0xd7000000000000,0xd7282828282828,0,0,0⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 800849967 741867521 58982446 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 800849967 741867521 58982446 0xffffffffffffff 32 32 7 [(664535079,7)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 7) = true := by decide +kernel
lemma sub_104 : SubRefute 800849967 7 :=
  prove_submat chk_104 (ball_cons sub_68 (ball_nil)) ok_104
def inpw_105 : List W := [⟨22,0x0,0xe070381c0e07,0x0,0xe070381c0e07,0,0,0⟩,⟨90112,0x3ffff,0x1008040201008,0x3eff7,0x100804023eff7,0,0,0⟩,⟨5767168,0xffffc0000,0x2010080402010,0xf7fbc0000,0x2010f7fbc2010,0,0,0⟩,⟨369098752,0x1ff000000000,0xc06030180c060,0x19f000000000,0xc19f30180c060,1,0,1⟩,⟨23622320128,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,0,0,0⟩,⟨2181570562,0x7fc0000,0x152a954aa552a9,0x5580000,0x152a954d5952a9,0,0,0⟩,⟨4363141124,0x1ffff80001ff,0x205028140a0502,0xfd7e80000fd,0x204fd7ec0a04fd,0,0,0⟩,⟨17452564496,0x3fe0000003fe00,0xa8542a150a854,0x35600000035600,0x356542a1535654,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 23997276182 17248632832 6748643350 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 23997276182 17248632832 6748643350 0x3fffffffffffff 32 32 7 [(23628177430,7)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 7) = true := by decide +kernel
lemma sub_105 : SubRefute 23997276182 7 :=
  prove_submat chk_105 (ball_cons sub_81 (ball_nil)) ok_105
def inpw_106 : List W := [⟨26,0x0,0xe070381c0e07,0x0,0xe070381c0e07,0,0,0⟩,⟨106496,0x3ffff,0x1008040201008,0x3eff7,0x100804023eff7,0,0,0⟩,⟨6815744,0xffffc0000,0x2010080402010,0xf7fbc0000,0x2010f7fbc2010,0,0,0⟩,⟨436207616,0x1ff000000000,0xc06030180c060,0x19f000000000,0xc19f30180c060,1,0,1⟩,⟨27917287424,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,0,0,0⟩,⟨2181570562,0x7fc0000,0x152a954aa552a9,0x5580000,0x152a954d5952a9,0,0,0⟩,⟨8726282248,0x1ffff80001ff,0x205028140a0502,0xfd7e80000fd,0x204fd7ec0a04fd,0,0,0⟩,⟨17452564496,0x3fe0000003fe00,0xa8542a150a854,0x35600000035600,0x356542a1535654,0,0,0⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 28360417306 17316806656 11043610650 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 28360417306 17316806656 11043610650 0x3fffffffffffff 32 32 7 [(27924209690,7)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 7) = true := by decide +kernel
lemma sub_106 : SubRefute 28360417306 7 :=
  prove_submat chk_106 (ball_cons sub_88 (ball_nil)) ok_106
def inpw_107 : List W := [⟨23,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨1472,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨94208,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨6029312,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨266305,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨532610,0x3ff00000ffc00,0x204812048120481,0x37e00000df800,0x2077e20481df881,0,0,0⟩,⟨1065220,0xffc00003ff00000,0x48120481204812,0xfb400003ed00000,0xfb41204bed04812,0,0,0⟩,⟨4260880,0xffc0000000,0x892248922489224,0x76c0000000,0x8922476e2489224,1,0,1⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 6125015 1654913 4470102 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 6125015 1654913 4470102 0xfffffffffffffff 8521760 8788065 8 [(1864135,7),(5858710,7),(6123543,7),(6124992,7)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 8) = true := by decide +kernel
lemma sub_107 : SubRefute 6125015 8 :=
  prove_submat chk_107 (ball_cons sub_45 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_49 (ball_nil))))) ok_107
def inpw_108 : List W := [⟨27,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨1728,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨110592,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨7077888,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨266305,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨532610,0x3ff00000ffc00,0x204812048120481,0x37e00000df800,0x2077e20481df881,0,0,0⟩,⟨2130440,0xffc00003ff00000,0x48120481204812,0xfb400003ed00000,0xfb41204bed04812,0,0,0⟩,⟨4260880,0xffc0000000,0x892248922489224,0x76c0000000,0x8922476e2489224,1,0,1⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 7190235 2719873 4470362 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 7190235 2719873 4470362 0xfffffffffffffff 8521760 8788065 8 [(2929355,7),(6923930,7),(7188507,7),(7190208,7)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 8) = true := by decide +kernel
lemma sub_108 : SubRefute 7190235 8 :=
  prove_submat chk_108 (ball_cons sub_46 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_52 (ball_nil))))) ok_108
def inpw_109 : List W := [⟨39,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨2496,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨159744,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨10223616,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨266305,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨532610,0x3ff00000ffc00,0x204812048120481,0x37e00000df800,0x2077e20481df881,0,0,0⟩,⟨1065220,0xffc00003ff00000,0x48120481204812,0xfb400003ed00000,0xfb41204bed04812,0,0,0⟩,⟨8521760,0xffc0000000,0x892248922489224,0x76c0000000,0x8922476e2489224,1,0,1⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 10385895 1720449 8665446 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 10385895 1720449 8665446 0xfffffffffffffff 8521760 8788065 8 [(1864135,7),(10119590,7),(10383399,7),(10385856,7)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 8) = true := by decide +kernel
lemma sub_109 : SubRefute 10385895 8 :=
  prove_submat chk_109 (ball_cons sub_45 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_55 (ball_nil))))) ok_109
def inpw_110 : List W := [⟨43,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨2752,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨176128,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨11272192,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨266305,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨532610,0x3ff00000ffc00,0x204812048120481,0x37e00000df800,0x2077e20481df881,0,0,0⟩,⟨2130440,0xffc00003ff00000,0x48120481204812,0xfb400003ed00000,0xfb41204bed04812,0,0,0⟩,⟨8521760,0xffc0000000,0x892248922489224,0x76c0000000,0x8922476e2489224,1,0,1⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 11451115 2785409 8665706 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 11451115 2785409 8665706 0xfffffffffffffff 8521760 8788065 8 [(2929355,7),(11184810,7),(11448363,7),(11451072,7)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 8) = true := by decide +kernel
lemma sub_110 : SubRefute 11451115 8 :=
  prove_submat chk_110 (ball_cons sub_46 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_58 (ball_nil))))) ok_110
def inpw_111 : List W := [⟨23,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1472,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,1,0,1⟩,⟨94208,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨385875968,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,4096,0,4096⟩,⟨16781377,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨33562754,0x3ff800,0x281502a0540a81,0x2bf000,0x281502a06bf281,1,0,1⟩,⟨67125508,0x7ff001ffc00000,0x1202404809012,0x7ed001fb400000,0x7ed025fb409012,0,0,0⟩,⟨268502032,0xffe00000000,0x42484909212424,0x7b600000000,0x4247b709212424,262144,0,262144⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 385971671 67190913 318780758 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 385971671 67190913 318780758 0x7fffffffffffff 8521760 8788065 7 [(352407573,6),(369190272,6),(95703,6),(117469639,6)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 7) = true := by decide +kernel
lemma sub_111 : SubRefute 385971671 7 :=
  prove_submat chk_111 (ball_cons sub_18 (ball_cons sub_19 (ball_cons sub_42 (ball_cons sub_59 (ball_nil))))) ok_111
def inpw_112 : List W := [⟨23,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨94208,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨6029312,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨385875968,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨17043457,0x3ff,0x2a0a82a0a82a0a8,0x357,0x2a0a82a0a82a357,0,0,0⟩,⟨34086914,0xffc0000000,0x445114451144511,0xbb80000000,0x44511bb91144511,0,0,0⟩,⟨68173828,0xfffff00000ffc00,0x8020080200802,0xff7fd00000ff400,0xff7fd00802ff402,0,0,0⟩,⟨272695312,0x3ff00000,0x912449124491244,0x1bb00000,0x91244911bb91244,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 391999511 68763649 323235862 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 391999511 68763649 323235862 0xfffffffffffffff 32 32 7 [(6123543,7)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 7) = true := by decide +kernel
lemma sub_112 : SubRefute 391999511 7 :=
  prove_submat chk_112 (ball_cons sub_48 (ball_nil)) ok_112
def inpw_113 : List W := [⟨27,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1728,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,1,0,1⟩,⟨110592,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨452984832,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,4096,0,4096⟩,⟨16781377,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨33562754,0x3ff800,0x281502a0540a81,0x2bf000,0x281502a06bf281,1,0,1⟩,⟨134251016,0x7ff001ffc00000,0x1202404809012,0x7ed001fb400000,0x7ed025fb409012,0,0,0⟩,⟨268502032,0xffe00000000,0x42484909212424,0x7b600000000,0x4247b709212424,262144,0,262144⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 453097179 134316161 318781018 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 453097179 134316161 318781018 0x7fffffffffffff 8521760 8788065 7 [(419532825,6),(436315776,6),(112347,6),(184595147,6)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 7) = true := by decide +kernel
lemma sub_113 : SubRefute 453097179 7 :=
  prove_submat chk_113 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_43 (ball_cons sub_61 (ball_nil))))) ok_113
def inpw_114 : List W := [⟨27,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨110592,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨7077888,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨452984832,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨17043457,0x3ff,0x2a0a82a0a82a0a8,0x357,0x2a0a82a0a82a357,0,0,0⟩,⟨34086914,0xffc0000000,0x445114451144511,0xbb80000000,0x44511bb91144511,0,0,0⟩,⟨136347656,0xfffff00000ffc00,0x8020080200802,0xff7fd00000ff400,0xff7fd00802ff402,0,0,0⟩,⟨272695312,0x3ff00000,0x912449124491244,0x1bb00000,0x91244911bb91244,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 460173339 136937473 323235866 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 460173339 136937473 323235866 0xfffffffffffffff 32 32 7 [(7188507,7)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 7) = true := by decide +kernel
lemma sub_114 : SubRefute 460173339 7 :=
  prove_submat chk_114 (ball_cons sub_51 (ball_nil)) ok_114
def inpw_115 : List W := [⟨39,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨2496,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨10223616,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨654311424,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨17039425,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨34078850,0x3ffffc00,0x806018060180601,0x1fe7f800,0x80601805fe7fa01,0,0,0⟩,⟨68157700,0x3ffffc0000000,0x48120481204812,0x3edfb40000000,0x4bedfb41204812,0,0,0⟩,⟨545261600,0xffc000000000000,0x290a4290a4290a4,0xd6c000000000000,0xd6ca4290a4290a4,1,0,1⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 664537575 605552769 58984806 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 664537575 605552769 58984806 0xfffffffffffffff 8521760 8788065 8 [(119275975,7),(647498150,7),(664535079,7),(664537536,7)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 8) = true := by decide +kernel
lemma sub_115 : SubRefute 664537575 8 :=
  prove_submat chk_115 (ball_cons sub_60 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_69 (ball_nil))))) ok_115
def inpw_116 : List W := [⟨43,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨2752,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,4096,0,4096⟩,⟨11272192,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨721420288,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨17039425,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,64,0,64⟩,⟨34078850,0x3ffffc00,0x806018060180601,0x1fe7f800,0x80601805fe7fa01,0,0,0⟩,⟨136315400,0x3ffffc0000000,0x48120481204812,0x3edfb40000000,0x4bedfb41204812,0,0,0⟩,⟨545261600,0xffc000000000000,0x290a4290a4290a4,0xd6c000000000000,0xd6ca4290a4290a4,1,0,1⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 732695275 673710209 58985066 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 732695275 673710209 58985066 0xfffffffffffffff 8521760 8788065 8 [(187433675,7),(715655850,7),(732692523,7),(732695232,7)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 8) = true := by decide +kernel
lemma sub_116 : SubRefute 732695275 8 :=
  prove_submat chk_116 (ball_cons sub_62 (ball_cons sub_70 (ball_cons sub_72 (ball_cons sub_73 (ball_nil))))) ok_116
def inpw_117 : List W := [⟨51,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨3264,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,1,0,1⟩,⟨208896,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨855638016,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,4096,0,4096⟩,⟨16781377,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨33562754,0x3ff800,0x281502a0540a81,0x2bf000,0x281502a06bf281,1,0,1⟩,⟨268502032,0x1ffc00000,0x41282504a09412,0xfb400000,0x412824fb609412,262144,0,262144⟩,⟨537004064,0x7ffffe00000000,0x2404809012024,0x7dbfb600000000,0x7dbfb609012024,0,0,0⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 855850227 537067649 318782578 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 855850227 537067649 318782578 0x7fffffffffffff 8521760 8788065 7 [(822284337,6),(839068800,6),(212211,6),(587348195,6)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 7) = true := by decide +kernel
lemma sub_117 : SubRefute 855850227 7 :=
  prove_submat chk_117 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_44 (ball_cons sub_65 (ball_nil))))) ok_117
def inpw_118 : List W := [⟨53,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨217088,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,262144,0,262144⟩,⟨13893632,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,4096,0,4096⟩,⟨889192448,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,65,0,65⟩,⟨17043457,0x1ff,0x26130984c2613098,0x167,0x26130984c2613167,0,0,0⟩,⟨68173828,0x3ffff00003fe00,0x40201008040201,0x3fdfe00003fc00,0x7fdfe00807fc01,0,0,0⟩,⟨272695312,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,262208,0,262208⟩,⟨545390624,0x7fc0000ff8000000,0x1108844221108844,0x6ec0000dd8000000,0x6ec8844dd9108844,4097,0,4097⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 903303221 605241345 298061876 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 903303221 605241345 298061876 0x7fffffffffffffff 8521760 8788065 7 [(5591061,6),(9850917,6),(352407573,6),(630456357,6)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 7) = true := by decide +kernel
lemma sub_118 : SubRefute 903303221 7 :=
  prove_submat chk_118 (ball_cons sub_8 (ball_cons sub_12 (ball_cons sub_18 (ball_cons sub_22 (ball_nil))))) ok_118
def inpw_119 : List W := [⟨3456,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨221184,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,262144,0,262144⟩,⟨14155776,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨905969664,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨34087040,0xff000000ff,0x4848484848484848,0xb7000000b7,0x484848b7484848b7,0,0,0⟩,⟨68174080,0xffff000000ff00,0x101010101010101,0xfefe000000fe00,0x1fefe010101fe01,4096,0,4096⟩,⟨272696320,0xff0000,0x9292929292929292,0x6d0000,0x92929292926d9292,64,0,64⟩,⟨545392640,0xff000000ff000000,0x2424242424242424,0xdb000000db000000,0xdb242424db242424,1,0,1⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 920350080 605765760 314584320 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0xffffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 920350080 605765760 314584320 0xffffffffffffffff 8521760 8788065 8 [(374957440,7),(647653760,7),(852176000,7),(920128896,7)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 8) = true := by decide +kernel
lemma sub_119 : SubRefute 920350080 8 :=
  prove_submat chk_119 (ball_cons sub_63 (ball_cons sub_67 (ball_cons sub_74 (ball_cons sub_75 (ball_nil))))) ok_119
def inpw_120 : List W := [⟨57,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨233472,0xffffffe00,0x201008040201008,0xfbfdfee00,0x201008fbfdfee08,262144,0,262144⟩,⟨14942208,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,4096,0,4096⟩,⟨956301312,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,65,0,65⟩,⟨17043457,0x1ff,0x26130984c2613098,0x167,0x26130984c2613167,0,0,0⟩,⟨136347656,0x3ffff00003fe00,0x40201008040201,0x3fdfe00003fc00,0x7fdfe00807fc01,0,0,0⟩,⟨272695312,0x7fc0000,0x48a45229148a4522,0x3740000,0x48a4522913764522,262208,0,262208⟩,⟨545390624,0x7fc0000ff8000000,0x1108844221108844,0x6ec0000dd8000000,0x6ec8844dd9108844,4097,0,4097⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 971477049 673415169 298061880 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 971477049 673415169 298061880 0x7fffffffffffffff 8521760 8788065 7 [(6656025,6),(10915881,6),(419532825,6),(698613801,6)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 7) = true := by decide +kernel
lemma sub_120 : SubRefute 971477049 7 :=
  prove_submat chk_120 (ball_cons sub_10 (ball_cons sub_14 (ball_cons sub_20 (ball_cons sub_24 (ball_nil))))) ok_120
def inpw_121 : List W := [⟨3712,0xff,0x707070707070707,0xf8,0x7070707070707f8,0,0,0⟩,⟨237568,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,262144,0,262144⟩,⟨15204352,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨973078528,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨34087040,0xff000000ff,0x4848484848484848,0xb7000000b7,0x484848b7484848b7,0,0,0⟩,⟨136348160,0xffff000000ff00,0x101010101010101,0xfefe000000fe00,0x1fefe010101fe01,4096,0,4096⟩,⟨272696320,0xff0000,0x9292929292929292,0x6d0000,0x92929292926d9292,64,0,64⟩,⟨545392640,0xff000000ff000000,0x2424242424242424,0xdb000000db000000,0xdb242424db242424,1,0,1⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 988524160 673939584 314584576 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0xffffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 988524160 673939584 314584576 0xffffffffffffffff 8521760 8788065 8 [(443131520,7),(715827840,7),(852176000,7),(988286592,7)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 8) = true := by decide +kernel
lemma sub_121 : SubRefute 988524160 8 :=
  prove_submat chk_121 (ball_cons sub_64 (ball_cons sub_71 (ball_cons sub_74 (ball_cons sub_76 (ball_nil))))) ok_121
def inpw_122 : List W := [⟨23,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1472,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,1,0,1⟩,⟨94208,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨24696061952,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,4096,0,4096⟩,⟨1073745985,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨2147491970,0x3ff800,0x281502a0540a81,0x2bf000,0x281502a06bf281,1,0,1⟩,⟨4294983940,0x1ffc00000,0x41282504a09412,0xfb400000,0x412824fb609412,262144,0,262144⟩,⟨17179935760,0x7ffffe00000000,0x2404809012024,0x7dbfb600000000,0x7dbfb609012024,0,0,0⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 24696157655 17179951233 7516206422 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 24696157655 17179951233 7516206422 0x7fffffffffffff 8521760 8788065 7 [(22548664341,6),(23622411648,6),(95703,6),(20401173715,6)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 7) = true := by decide +kernel
lemma sub_122 : SubRefute 24696157655 7 :=
  prove_submat chk_122 (ball_cons sub_30 (ball_cons sub_32 (ball_cons sub_42 (ball_cons sub_77 (ball_nil))))) ok_122
def inpw_123 : List W := [⟨23,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1472,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,262144,0,262144⟩,⟨6029312,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨24696061952,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨1074004033,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨2148008066,0x1fffff800,0x20140280500a01,0x17faff000,0x2014037faff201,0,0,0⟩,⟨4296016132,0xffe00000000,0x41282504a09412,0x7da00000000,0x4127db04a09412,4096,0,4096⟩,⟨17184064528,0x7ff00000000000,0xa4148290520a4,0x75b00000000000,0x75b148290520a4,1,0,1⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 24702092759 17181442177 7520650582 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 24702092759 17181442177 7520650582 0x7fffffffffffff 8521760 8788065 7 [(1835463,6),(23628088704,6),(20406076627,6),(24702091287,6)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 7) = true := by decide +kernel
lemma sub_123 : SubRefute 24702092759 7 :=
  prove_submat chk_123 (ball_cons sub_4 (ball_cons sub_33 (ball_cons sub_78 (ball_cons sub_84 (ball_nil))))) ok_123
def inpw_124 : List W := [⟨23,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨94208,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨6029312,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨24696061952,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨1074008065,0x3ff,0x2a0a82a0a82a0a8,0x357,0x2a0a82a0a82a357,4096,0,4096⟩,⟨2148016130,0xffc0000000,0x445114451144511,0xbb80000000,0x44511bb91144511,64,0,64⟩,⟨4296032260,0x3ff00000ffc00,0x80a0280a0280a02,0x1fd000007f400,0x809fd80a027f602,0,0,0⟩,⟨17184129040,0xffc00003ff00000,0x110441104411044,0xeec00003bb00000,0xeec44113bb11044,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 24702185495 17181523969 7520661526 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 24702185495 17181523969 7520661526 0xfffffffffffffff 8521760 8788065 8 [(6123543,7),(22554169365,7),(23628177430,7),(24702185472,7)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 8) = true := by decide +kernel
lemma sub_124 : SubRefute 24702185495 8 :=
  prove_submat chk_124 (ball_cons sub_48 (ball_cons sub_79 (ball_cons sub_81 (ball_cons sub_85 (ball_nil))))) ok_124
def inpw_125 : List W := [⟨23,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨6029312,0x1fffff800,0x180300600c018,0x1f9ff3800,0x18031f9ff3818,0,0,0⟩,⟨385875968,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,262144,0,262144⟩,⟨24696061952,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨1090781185,0x7ff,0x1282504a094128,0x6d7,0x1282504a0946d7,64,0,64⟩,⟨2181562370,0x3ff800,0x24148290520a41,0x2df000,0x241482906df241,4096,0,4096⟩,⟨4363124740,0xfffffc00000,0x40280500a01402,0x7faff400000,0x4027faff601402,0,0,0⟩,⟨17452498960,0x7ff00000000000,0x941282504a094,0x76b00000000000,0x76b1282504a094,1,0,1⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 25087967255 17248550913 7839416342 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 25087967255 17248550913 7839416342 0x7fffffffffffff 8521760 8788065 7 [(119275527,6),(23997186048,6),(22906404885,6),(24702091287,6)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 7) = true := by decide +kernel
lemma sub_125 : SubRefute 25087967255 7 :=
  prove_submat chk_125 (ball_cons sub_16 (ball_cons sub_35 (ball_cons sub_80 (ball_cons sub_84 (ball_nil))))) ok_125
def inpw_126 : List W := [⟨27,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1728,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,1,0,1⟩,⟨110592,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,4096,0,4096⟩,⟨1073745985,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨2147491970,0x3ff800,0x281502a0540a81,0x2bf000,0x281502a06bf281,1,0,1⟩,⟨8589967880,0x1ffc00000,0x41282504a09412,0xfb400000,0x412824fb609412,262144,0,262144⟩,⟨17179935760,0x7ffffe00000000,0x2404809012024,0x7dbfb600000000,0x7dbfb609012024,0,0,0⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 28991141595 17179967617 11811173978 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 28991141595 17179967617 11811173978 0x7fffffffffffff 8521760 8788065 7 [(26843648025,6),(27917395584,6),(112347,6),(20401173715,6)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 7) = true := by decide +kernel
lemma sub_126 : SubRefute 28991141595 7 :=
  prove_submat chk_126 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_43 (ball_cons sub_77 (ball_nil))))) ok_126
def inpw_127 : List W := [⟨27,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨1728,0x3ff800,0x380700e01c038,0x3e3800,0x380700e3e3838,262144,0,262144⟩,⟨7077888,0xfffffc00000,0xc0180300600c0,0xe7fcfc00000,0xc0e7fcfc600c0,0,0,0⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨1074004033,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,64,0,64⟩,⟨2148008066,0x1fffff800,0x20140280500a01,0x17faff000,0x2014037faff201,0,0,0⟩,⟨8592032264,0xffe00000000,0x41282504a09412,0x7da00000000,0x4127db04a09412,4096,0,4096⟩,⟨17184064528,0x7ff00000000000,0xa4148290520a4,0x75b00000000000,0x75b148290520a4,1,0,1⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 28998108891 17182490753 11815618138 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 28998108891 17182490753 11815618138 0x7fffffffffffff 8521760 8788065 7 [(2884299,6),(27924104832,6),(20406076627,6),(28998107163,6)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 7) = true := by decide +kernel
lemma sub_127 : SubRefute 28998108891 7 :=
  prove_submat chk_127 (ball_cons sub_6 (ball_cons sub_39 (ball_cons sub_78 (ball_cons sub_91 (ball_nil))))) ok_127
def inpw_128 : List W := [⟨27,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨110592,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨7077888,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨28991029248,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨1074008065,0x3ff,0x2a0a82a0a82a0a8,0x357,0x2a0a82a0a82a357,4096,0,4096⟩,⟨2148016130,0xffc0000000,0x445114451144511,0xbb80000000,0x44511bb91144511,64,0,64⟩,⟨8592064520,0x3ff00000ffc00,0x80a0280a0280a02,0x1fd000007f400,0x809fd80a027f602,0,0,0⟩,⟨17184129040,0xffc00003ff00000,0x110441104411044,0xeec00003bb00000,0xeec44113bb11044,0,0,0⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 28998217755 17182588929 11815628826 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 28998217755 17182588929 11815628826 0xfffffffffffffff 8521760 8788065 8 [(7188507,7),(26850201625,7),(27924209690,7),(28998217728,7)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 8) = true := by decide +kernel
lemma sub_128 : SubRefute 28998217755 8 :=
  prove_submat chk_128 (ball_cons sub_51 (ball_cons sub_86 (ball_cons sub_88 (ball_cons sub_92 (ball_nil))))) ok_128
def inpw_129 : List W := [⟨27,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,64,0,64⟩,⟨7077888,0x1fffff800,0x180300600c018,0x1f9ff3800,0x18031f9ff3818,0,0,0⟩,⟨452984832,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,262144,0,262144⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨1090781185,0x7ff,0x1282504a094128,0x6d7,0x1282504a0946d7,64,0,64⟩,⟨2181562370,0x3ff800,0x24148290520a41,0x2df000,0x241482906df241,4096,0,4096⟩,⟨8726249480,0xfffffc00000,0x40280500a01402,0x7faff400000,0x4027faff601402,0,0,0⟩,⟨17452498960,0x7ff00000000000,0x941282504a094,0x76b00000000000,0x76b1282504a094,1,0,1⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 29451091995 17316708353 12134383642 0x7fffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0x7fffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 29451091995 17316708353 12134383642 0x7fffffffffffff 8521760 8788065 7 [(187432971,6),(28360310784,6),(27269529625,6),(28998107163,6)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 7) = true := by decide +kernel
lemma sub_129 : SubRefute 29451091995 7 :=
  prove_submat chk_129 (ball_cons sub_17 (ball_cons sub_41 (ball_cons sub_87 (ball_cons sub_91 (ball_nil))))) ok_129
def inpw_130 : List W := [⟨3456,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨14155776,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨905969664,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨57982058496,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨2181562496,0xfffff,0x280a0280a0280a0,0xd7f5f,0x280a0280a0d7f5f,0,0,0⟩,⟨4363124992,0xfffff00000,0x405014050140501,0xbfafe00000,0x40501bfafe40501,0,0,0⟩,⟨17452499968,0xffc000000000000,0x1284a1284a1284a,0xed4000000000000,0xed44a1284a1284a,4096,0,4096⟩,⟨34904999936,0x3ff0000000000,0x852148521485214,0x1eb0000000000,0x851eb8521485214,64,0,64⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 58902187392 17785421952 41116765440 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 58902187392 17785421952 41116765440 0xfffffffffffffff 8521760 8788065 8 [(920128896,7),(23997187456,7),(41449687424,7),(58902183936,7)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 8) = true := by decide +kernel
lemma sub_130 : SubRefute 58902187392 8 :=
  prove_submat chk_130 (ball_cons sub_75 (ball_cons sub_83 (ball_cons sub_93 (ball_cons sub_95 (ball_nil))))) ok_130
def inpw_131 : List W := [⟨3712,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,262144,0,262144⟩,⟨15204352,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨973078528,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨62277025792,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨2181562496,0xfffff,0x280a0280a0280a0,0xd7f5f,0x280a0280a0d7f5f,0,0,0⟩,⟨8726249984,0xfffff00000,0x405014050140501,0xbfafe00000,0x40501bfafe40501,0,0,0⟩,⟨17452499968,0xffc000000000000,0x1284a1284a1284a,0xed4000000000000,0xed44a1284a1284a,4096,0,4096⟩,⟨34904999936,0x3ff0000000000,0x852148521485214,0x1eb0000000000,0x851eb8521485214,64,0,64⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 63265312384 17853579392 45411732992 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xfffffffffffffff 8521760 8788065 8)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 63265312384 17853579392 45411732992 0xfffffffffffffff 8521760 8788065 8 [(988286592,7),(28360312448,7),(45812812416,7),(63265308672,7)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 8) = true := by decide +kernel
lemma sub_131 : SubRefute 63265312384 8 :=
  prove_submat chk_131 (ball_cons sub_76 (ball_cons sub_90 (ball_cons sub_94 (ball_cons sub_96 (ball_nil))))) ok_131
def inpw_132 : List W := [⟨22,0x0,0x1c0380700e01c03807,0x0,0x1c0380700e01c03807,1,0,1⟩,⟨1408,0x7ff,0x600c0180300600c018,0x7e7,0x600c0180300600c7e7,0,0,0⟩,⟨90112,0x1fffff800,0x801002004008010020,0x1f7fef800,0x8010020041f7fef820,0,0,0⟩,⟨5767168,0x7ffffe00000000,0x1002004008010020040,0x7bff7e00000000,0x100207bff7e10020040,0,0,0⟩,⟨369098752,0x3ff80000000000000,0x600c0180300600c0180,0x33f80000000000000,0x6033f980300600c0180,1,0,1⟩,⟨23622320128,0x1ffc0000000000000000,0x180300600c0180300600,0x7fc0000000000000000,0x7ff00600c0180300600,0,0,0⟩,⟨2181570690,0xffe000007ff,0xa8550aa1542a8550aa1,0xabc0000055e,0xa8550aa1abca8550d5e,0,0,0⟩,⟨4363141380,0x3fffff000003ff800,0x102a0540a81502a0540a,0x1fabf5000001fa800,0x1029fabf5815029fac0a,0,0,0⟩,⟨17452565520,0x1ffc00000001ffc00000,0x550aa1542a8550aa154,0x1aac00000001aac00000,0x1aacaa1542a9aacaa154,0,0,0⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 23997277590 17248632960 6748644630 0x1fffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0x1fffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 23997277590 17248632960 6748644630 0x1fffffffffffffffffff 32 32 8 [(23628178816,8)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 8) = true := by decide +kernel
lemma sub_132 : SubRefute 23997277590 8 :=
  prove_submat chk_132 (ball_cons sub_82 (ball_nil)) ok_132
def inpw_133 : List W := [⟨26,0x0,0x1c0380700e01c03807,0x0,0x1c0380700e01c03807,1,0,1⟩,⟨1664,0x7ff,0x600c0180300600c018,0x7e7,0x600c0180300600c7e7,0,0,0⟩,⟨106496,0x1fffff800,0x801002004008010020,0x1f7fef800,0x8010020041f7fef820,0,0,0⟩,⟨6815744,0x7ffffe00000000,0x1002004008010020040,0x7bff7e00000000,0x100207bff7e10020040,0,0,0⟩,⟨436207616,0x3ff80000000000000,0x600c0180300600c0180,0x33f80000000000000,0x6033f980300600c0180,1,0,1⟩,⟨27917287424,0x1ffc0000000000000000,0x180300600c0180300600,0x7fc0000000000000000,0x7ff00600c0180300600,0,0,0⟩,⟨2181570690,0xffe000007ff,0xa8550aa1542a8550aa1,0xabc0000055e,0xa8550aa1abca8550d5e,0,0,0⟩,⟨8726282760,0x3fffff000003ff800,0x102a0540a81502a0540a,0x1fabf5000001fa800,0x1029fabf5815029fac0a,0,0,0⟩,⟨17452565520,0x1ffc00000001ffc00000,0x550aa1542a8550aa154,0x1aac00000001aac00000,0x1aacaa1542a9aacaa154,0,0,0⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 28360418970 17316806784 11043612186 0x1fffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0x1fffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 28360418970 17316806784 11043612186 0x1fffffffffffffffffff 32 32 8 [(27924211328,8)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 8) = true := by decide +kernel
lemma sub_133 : SubRefute 28360418970 8 :=
  prove_submat chk_133 (ball_cons sub_89 (ball_nil)) ok_133
def inpw_134 : List W := [⟨31,0x7ff,0xf01e03c0780f01e03c0780f,0x7f0,0xf01e03c0780f01e03c07ff0,0,0,0⟩,⟨126976,0xffffffff800,0x300600c0180300600c018030,0xf9ff3fe7800,0x300600c018030f9ff3fe7830,0,0,0⟩,⟨8126464,0x1ffffffff00000000000,0xc0180300600c0180300600c0,0x1cff9ff3f00000000000,0xc0181cff9ff3f180300600c0,0,0,0⟩,⟨520093696,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,1,0,1⟩,⟨17043457,0x7ff,0x1502a0540a81502a0540a8150,0x6af,0x1502a0540a81502a0540a86af,0,0,0⟩,⟨34086914,0x7ff00000000000,0x22144288510a2144288510a21,0x5de00000000000,0x22144288510dde44288510a21,0,0,0⟩,⟨68173828,0xffe003ff800000003ff800,0x20040080100200400801002,0xffa003fe800000003fe800,0x2ffa00bfe80200400bfe802,0,0,0⟩,⟨136347656,0x7ff001ffc00000001ffc00000,0x40080100200400801002004,0x7fb001fec00000001fec00000,0x7fb009fec02004009fec02004,0,0,0⟩,⟨272695312,0xffe00000000,0x4889112224448891122244488,0x6ee00000000,0x488911222444886ef22244488,0,0,0⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 528347167 205111297 323235870 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 528347167 205111297 323235870 0x7ffffffffffffffffffffffff 32 32 8 [(8253471,8)] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 8) = true := by decide +kernel
lemma sub_134 : SubRefute 528347167 8 :=
  prove_submat chk_134 (ball_cons sub_98 (ball_nil)) ok_134
def inpw_135 : List W := [⟨51,0x3fff,0x1c007001c007001c007,0x3ff8,0x1c007001c007001fff8,0,0,0⟩,⟨3264,0xfffc000,0xe003800e003800e0038,0xff1c000,0xe003800e0038ff1c038,0,0,0⟩,⟨208896,0xfffffff0000000,0x3000c003000c003000c0,0xfcfff3f0000000,0x3000c0fcfff3f03000c0,0,0,0⟩,⟨13369344,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,1,0,1⟩,⟨855638016,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨17043521,0x3fff,0x252094825209482520948,0x36b7,0x2520948252094825236b7,0,0,0⟩,⟨34087042,0x3fff0000000fffc000,0x420508142050814205081,0x2f7e0000000bdf8000,0x4206f7e4205081bdf9081,0,0,0⟩,⟨272696336,0x3fff0000000,0x884a212884a212884a212,0x1ded0000000,0x884a2128849ded884a212,0,0,0⟩,⟨545392672,0xfffc000fffc0000000000,0x109042410904241090424,0xef6c000ef6c0000000000,0xef6c424ef6c4241090424,0,0,0⟩]
abbrev fn_135 (k : ℕ) (s : St) : Bool := !noptF 869219571 537591937 331627634 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_135 : checkNode 869219571 537591937 331627634 0xfffffffffffffffffffff 32 32 8 [(855850227,8)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 8) = true := by decide +kernel
lemma sub_135 : SubRefute 869219571 8 :=
  prove_submat chk_135 (ball_cons sub_117 (ball_nil)) ok_135
def inpw_136 : List W := [⟨53,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨3392,0x0,0x1e00f007803c01e00f0078,0x0,0x1e00f007803c01e00f0078,1,0,1⟩,⟨217088,0xfffffffffe000,0x2001000800400200100080,0xfbffdffefe000,0x200100080fbffdffefe080,0,0,0⟩,⟨13893632,0x1fff0000000000000,0x1c00e007003801c00e00700,0x18ff0000000000000,0x1c00e018ff3801c00e00700,0,0,0⟩,⟨889192448,0x7fffffe0000000000000000,0x6003001800c006003001800,0x1ffcffe0000000000000000,0x1ffcfff800c006003001800,0,0,0⟩,⟨17043521,0x1fff,0x26213109884c42621310988,0x1677,0x26213109884c42621311677,0,0,0⟩,⟨68174084,0x3ffffff0000003ffe000,0x440220110088044022011,0x3fddfee0000003fdc000,0x47fddfee0088047fdc011,0,0,0⟩,⟨272696336,0x7ffc000000,0x488a445222911488a445222,0x3774000000,0x488a4452229113776445222,0,0,0⟩,⟨545392672,0x7ffc000000fff8000000000,0x11108884442221110888444,0x6eec000000ddd8000000000,0x6eec888444ddd9110888444,0,0,0⟩]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 903306613 605241345 298065268 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 903306613 605241345 298065268 0x7ffffffffffffffffffffff 32 32 8 [(903303221,8)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 8) = true := by decide +kernel
lemma sub_136 : SubRefute 903306613 8 :=
  prove_submat chk_136 (ball_cons sub_118 (ball_nil)) ok_136
def inpw_137 : List W := [⟨55,0xfff,0xf00f00f00f00f00f00f00f,0xff0,0xf00f00f00f00f00f00fff0,0,0,0⟩,⟨225280,0xfffffffff000,0x30030030030030030030030,0xfcffcffcf000,0x30030030030fcffcffcf030,0,0,0⟩,⟨14417920,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0,0,0⟩,⟨922746880,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0,0,0⟩,⟨17043457,0xfff,0x250250250250250250250250,0xdaf,0x250250250250250250250daf,0,0,0⟩,⟨34086914,0xfff000000000000,0x421421421421421421421421,0xbde000000000000,0x421421421bde421421421421,0,0,0⟩,⟨68173828,0xffffff000000000fff000,0x2002002002002002002002,0xffdffd000000000ffd000,0x2ffdffd002002002ffd002,0,0,0⟩,⟨272695312,0xfff000000,0x884884884884884884884884,0x77b000000,0x88488488488488477b884884,0,0,0⟩,⟨545390624,0xfff000000000fff000000000,0x108108108108108108108108,0xef7000000000ef7000000000,0xef7108108108ef7108108108,1,0,1⟩]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 937390135 605765633 331624502 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 937390135 605765633 331624502 0xffffffffffffffffffffffff 32 32 8 [(391999511,8)] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 8) = true := by decide +kernel
lemma sub_137 : SubRefute 937390135 8 :=
  prove_submat chk_137 (ball_cons sub_112 (ball_nil)) ok_137
def inpw_138 : List W := [⟨57,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨3648,0x0,0x1e00f007803c01e00f0078,0x0,0x1e00f007803c01e00f0078,1,0,1⟩,⟨233472,0xfffffffffe000,0x2001000800400200100080,0xfbffdffefe000,0x200100080fbffdffefe080,0,0,0⟩,⟨14942208,0x1fff0000000000000,0x1c00e007003801c00e00700,0x18ff0000000000000,0x1c00e018ff3801c00e00700,0,0,0⟩,⟨956301312,0x7fffffe0000000000000000,0x6003001800c006003001800,0x1ffcffe0000000000000000,0x1ffcfff800c006003001800,0,0,0⟩,⟨17043521,0x1fff,0x26213109884c42621310988,0x1677,0x26213109884c42621311677,0,0,0⟩,⟨136348168,0x3ffffff0000003ffe000,0x440220110088044022011,0x3fddfee0000003fdc000,0x47fddfee0088047fdc011,0,0,0⟩,⟨272696336,0x7ffc000000,0x488a445222911488a445222,0x3774000000,0x488a4452229113776445222,0,0,0⟩,⟨545392672,0x7ffc000000fff8000000000,0x11108884442221110888444,0x6eec000000ddd8000000000,0x6eec888444ddd9110888444,0,0,0⟩]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 971480697 673415169 298065528 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 971480697 673415169 298065528 0x7ffffffffffffffffffffff 32 32 8 [(971477049,8)] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 8) = true := by decide +kernel
lemma sub_138 : SubRefute 971480697 8 :=
  prove_submat chk_138 (ball_cons sub_120 (ball_nil)) ok_138
def inpw_139 : List W := [⟨59,0xfff,0xf00f00f00f00f00f00f00f,0xff0,0xf00f00f00f00f00f00fff0,0,0,0⟩,⟨241664,0xfffffffff000,0x30030030030030030030030,0xfcffcffcf000,0x30030030030fcffcffcf030,0,0,0⟩,⟨15466496,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0,0,0⟩,⟨989855744,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0,0,0⟩,⟨17043457,0xfff,0x250250250250250250250250,0xdaf,0x250250250250250250250daf,0,0,0⟩,⟨34086914,0xfff000000000000,0x421421421421421421421421,0xbde000000000000,0x421421421bde421421421421,0,0,0⟩,⟨136347656,0xffffff000000000fff000,0x2002002002002002002002,0xffdffd000000000ffd000,0x2ffdffd002002002ffd002,0,0,0⟩,⟨272695312,0xfff000000,0x884884884884884884884884,0x77b000000,0x88488488488488477b884884,0,0,0⟩,⟨545390624,0xfff000000000fff000000000,0x108108108108108108108108,0xef7000000000ef7000000000,0xef7108108108ef7108108108,1,0,1⟩]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 1005563963 673939457 331624506 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 1005563963 673939457 331624506 0xffffffffffffffffffffffff 32 32 8 [(460173339,8)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 8) = true := by decide +kernel
lemma sub_139 : SubRefute 1005563963 8 :=
  prove_submat chk_139 (ball_cons sub_114 (ball_nil)) ok_139
def inpw_140 : List W := [⟨15,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨960,0x3ffe000,0xe007003801c00e0070038,0x3f8e000,0xe007003801c00e3f8e038,0,0,0⟩,⟨61440,0xffffffc000000,0x3001800c006003001800c0,0xf9ffcfc000000,0x3001800c0f9ffcfc1800c0,0,0,0⟩,⟨3932160,0x7fffffffff0000000000000,0x4002001000800400200100,0x7bffdffeff0000000000000,0x7bffdffeff0800400200100,0,0,0⟩,⟨16106127360,0x0,0x7803c01e00f007803c01e00,0x0,0x7803c01e00f007803c01e00,1,0,1⟩,⟨1074008129,0x1fff,0xd206903481a40d20690348,0x1cb7,0xd206903481a40d20691cb7,0,0,0⟩,⟨2148016258,0x1fff0000003ffe000,0x12049024812409204902481,0x1b7e00000036fc000,0x1204903b7e24092076fc481,0,0,0⟩,⟨4296032516,0x3ffe0000007ffc000000,0x20490248124092049024812,0x2fda0000005fb4000000,0x204afda8124095fb5024812,0,0,0⟩,⟨8592065032,0x7ffc000000fff8000000000,0x40920490248124092049024,0x3f6c0000007ed8000000000,0x3f6e0490247edc092049024,1,0,1⟩]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 16110121935 3719297 16106402638 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 16110121935 3719297 16106402638 0x7ffffffffffffffffffffff 32 32 7 [(1864135,7)] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : (rs_140).all (fn_140 7) = true := by decide +kernel
lemma sub_140 : SubRefute 16110121935 7 :=
  prove_submat chk_140 (ball_cons sub_45 (ball_nil)) ok_140
def inpw_141 : List W := [⟨23,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨1472,0x3ffe000,0xe007003801c00e0070038,0x3f8e000,0xe007003801c00e3f8e038,0,0,0⟩,⟨94208,0xffffffc000000,0x3001800c006003001800c0,0xf9ffcfc000000,0x3001800c0f9ffcfc1800c0,0,0,0⟩,⟨6029312,0x3ffffff0000000000000,0xc006003001800c00600300,0x39ffcff0000000000000,0xc039ffcff1800c00600300,0,0,0⟩,⟨24696061952,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,1,0,1⟩,⟨1074008129,0x1fff,0x1520a905482a41520a90548,0x1ab7,0x1520a905482a41520a91ab7,0,0,0⟩,⟨2148016258,0x1fff0000003ffe000,0x2205102881440a205102881,0x177e0000002efc000,0x220510377e440a206efc881,0,0,0⟩,⟨4296032516,0x3ffe0000007ffc000000,0x404a025012809404a025012,0x1fda0000003fb4000000,0x4049fdb0128093fb6025012,0,0,0⟩,⟨17184130064,0x7ffc000000fff8000000000,0x8904482241120890448224,0x776c000000eed8000000000,0x776c448224eed8890448224,0,0,0⟩]
abbrev fn_141 (k : ℕ) (s : St) : Bool := !noptF 24702186967 17181524097 7520662870 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_141 : List St := (inpw_141.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_141 : checkNode 24702186967 17181524097 7520662870 0x7ffffffffffffffffffffff 32 32 9 [(6125015,9)] inpw_141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_141 : (rs_141).all (fn_141 9) = true := by decide +kernel
lemma sub_141 : SubRefute 24702186967 9 :=
  prove_submat chk_141 (ball_cons sub_107 (ball_nil)) ok_141
def inpw_142 : List W := [⟨23,0x3fff,0x1c007001c007001c007,0x3ff8,0x1c007001c007001fff8,0,0,0⟩,⟨1472,0xfffc000,0xe003800e003800e0038,0xff1c000,0xe003800e0038ff1c038,0,0,0⟩,⟨94208,0xfffffff0000000,0x3000c003000c003000c0,0xfcfff3f0000000,0x3000c0fcfff3f03000c0,0,0,0⟩,⟨385875968,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,0,0,0⟩,⟨24696061952,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,1,0,1⟩,⟨1090523201,0x3fff,0x252094825209482520948,0x36b7,0x2520948252094825236b7,0,0,0⟩,⟨2181046402,0xfffc000,0x4a052814a052814a05281,0xb5f8000,0x4a052814a05281b5f9281,0,0,0⟩,⟨4362092804,0x3fff0003fff0000000,0x804a012804a012804a012,0x1fed0001fed0000000,0x8049fed8049fed804a012,0,0,0⟩,⟨17448371216,0xfffc000fffc0000000000,0x109042410904241090424,0xef6c000ef6c0000000000,0xef6c424ef6c4241090424,0,0,0⟩]
abbrev fn_142 (k : ℕ) (s : St) : Bool := !noptF 25082033623 17247060097 7834973526 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_142 : List St := (inpw_142.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_142 : checkNode 25082033623 17247060097 7834973526 0xfffffffffffffffffffff 32 32 8 [(385971671,8)] inpw_142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_142 : (rs_142).all (fn_142 8) = true := by decide +kernel
lemma sub_142 : SubRefute 25082033623 8 :=
  prove_submat chk_142 (ball_cons sub_111 (ball_nil)) ok_142
def inpw_143 : List W := [⟨23,0x3fff,0x1c007001c007001c007,0x3ff8,0x1c007001c007001fff8,0,0,0⟩,⟨1472,0xfffc000,0xe003800e003800e0038,0xff1c000,0xe003800e0038ff1c038,0,0,0⟩,⟨6029312,0xfffffff0000000,0x3000c003000c003000c0,0xfcfff3f0000000,0x3000c0fcfff3f03000c0,0,0,0⟩,⟨385875968,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,1,0,1⟩,⟨24696061952,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨1090781249,0x3fff,0x252094825209482520948,0x36b7,0x2520948252094825236b7,0,0,0⟩,⟨2181562498,0x3ffffffc000,0x480520148052014805201,0x2dfeb7f8000,0x48052014806dfeb7f9201,0,0,0⟩,⟨4363124996,0x3ffffffc0000000000,0x804a012804a012804a012,0x1fed7fb40000000000,0x8049fed7fb6012804a012,0,0,0⟩,⟨17452499984,0xfffc00000000000000000,0x12904a412904a412904a4,0xed6c00000000000000000,0xed6c4a412904a412904a4,0,0,0⟩]
abbrev fn_143 (k : ℕ) (s : St) : Bool := !noptF 25087968727 17248551041 7839417686 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_143 : List St := (inpw_143.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_143 : checkNode 25087968727 17248551041 7839417686 0xfffffffffffffffffffff 32 32 8 [(24702092759,8)] inpw_143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_143 : (rs_143).all (fn_143 8) = true := by decide +kernel
lemma sub_143 : SubRefute 25087968727 8 :=
  prove_submat chk_143 (ball_cons sub_123 (ball_nil)) ok_143
def inpw_144 : List W := [⟨1472,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨94208,0x7fffffe000,0x6003001800c0060030018,0x7f9ffce000,0x6003001800c7f9ffce018,0,0,0⟩,⟨6029312,0x1ffffff8000000000,0x1800c006003001800c0060,0x1f9ffcf8000000000,0x1800c1f9ffcf81800c0060,0,0,0⟩,⟨385875968,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,1,0,1⟩,⟨24696061952,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0,0,0⟩,⟨1090785344,0x0,0x12a49524a925492a49524a9,0x0,0x12a49524a925492a49524a9,1,0,1⟩,⟨2181570688,0xfff8000001fff,0x24412209104882441220910,0xb7780000016ef,0x2441220910b77a4412216ef,0,0,0⟩,⟨4363141376,0x3ffffff0000003ffe000,0x400a005002801400a005002,0x1ffaffd0000001ffa000,0x4009ffaffd8014009ffb002,0,0,0⟩,⟨17452565504,0x7ffc0000000007ffc000000,0x9104882441220910488244,0x76ec00000000076ec000000,0x76ec48824412276ec488244,0,0,0⟩]
abbrev fn_144 (k : ℕ) (s : St) : Bool := !noptF 25088062912 17248632960 7839429952 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_144 : List St := (inpw_144.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_144 : checkNode 25088062912 17248632960 7839429952 0x7ffffffffffffffffffffff 32 32 8 [(23628178816,8)] inpw_144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_144 : (rs_144).all (fn_144 8) = true := by decide +kernel
lemma sub_144 : SubRefute 25088062912 8 :=
  prove_submat chk_144 (ball_cons sub_82 (ball_nil)) ok_144
def inpw_145 : List W := [⟨27,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨1728,0x3ffe000,0xe007003801c00e0070038,0x3f8e000,0xe007003801c00e3f8e038,0,0,0⟩,⟨110592,0xffffffc000000,0x3001800c006003001800c0,0xf9ffcfc000000,0x3001800c0f9ffcfc1800c0,0,0,0⟩,⟨7077888,0x3ffffff0000000000000,0xc006003001800c00600300,0x39ffcff0000000000000,0xc039ffcff1800c00600300,0,0,0⟩,⟨28991029248,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,1,0,1⟩,⟨1074008129,0x1fff,0x1520a905482a41520a90548,0x1ab7,0x1520a905482a41520a91ab7,0,0,0⟩,⟨2148016258,0x1fff0000003ffe000,0x2205102881440a205102881,0x177e0000002efc000,0x220510377e440a206efc881,0,0,0⟩,⟨8592065032,0x3ffe0000007ffc000000,0x404a025012809404a025012,0x1fda0000003fb4000000,0x4049fdb0128093fb6025012,0,0,0⟩,⟨17184130064,0x7ffc000000fff8000000000,0x8904482241120890448224,0x776c000000eed8000000000,0x776c448224eed8890448224,0,0,0⟩]
abbrev fn_145 (k : ℕ) (s : St) : Bool := !noptF 28998219483 17182589057 11815630426 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_145 : checkNode 28998219483 17182589057 11815630426 0x7ffffffffffffffffffffff 32 32 9 [(7190235,9)] inpw_145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : (rs_145).all (fn_145 9) = true := by decide +kernel
lemma sub_145 : SubRefute 28998219483 9 :=
  prove_submat chk_145 (ball_cons sub_108 (ball_nil)) ok_145
def inpw_146 : List W := [⟨27,0x3fff,0x1c007001c007001c007,0x3ff8,0x1c007001c007001fff8,0,0,0⟩,⟨1728,0xfffc000,0xe003800e003800e0038,0xff1c000,0xe003800e0038ff1c038,0,0,0⟩,⟨110592,0xfffffff0000000,0x3000c003000c003000c0,0xfcfff3f0000000,0x3000c0fcfff3f03000c0,0,0,0⟩,⟨452984832,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,0,0,0⟩,⟨28991029248,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,1,0,1⟩,⟨1090523201,0x3fff,0x252094825209482520948,0x36b7,0x2520948252094825236b7,0,0,0⟩,⟨2181046402,0xfffc000,0x4a052814a052814a05281,0xb5f8000,0x4a052814a05281b5f9281,0,0,0⟩,⟨8724185608,0x3fff0003fff0000000,0x804a012804a012804a012,0x1fed0001fed0000000,0x8049fed8049fed804a012,0,0,0⟩,⟨17448371216,0xfffc000fffc0000000000,0x109042410904241090424,0xef6c000ef6c0000000000,0xef6c424ef6c4241090424,0,0,0⟩]
abbrev fn_146 (k : ℕ) (s : St) : Bool := !noptF 29444126427 17314185345 12129941082 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_146 : checkNode 29444126427 17314185345 12129941082 0xfffffffffffffffffffff 32 32 8 [(453097179,8)] inpw_146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : (rs_146).all (fn_146 8) = true := by decide +kernel
lemma sub_146 : SubRefute 29444126427 8 :=
  prove_submat chk_146 (ball_cons sub_113 (ball_nil)) ok_146
def inpw_147 : List W := [⟨27,0x3fff,0x1c007001c007001c007,0x3ff8,0x1c007001c007001fff8,0,0,0⟩,⟨1728,0xfffc000,0xe003800e003800e0038,0xff1c000,0xe003800e0038ff1c038,0,0,0⟩,⟨7077888,0xfffffff0000000,0x3000c003000c003000c0,0xfcfff3f0000000,0x3000c0fcfff3f03000c0,0,0,0⟩,⟨452984832,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,1,0,1⟩,⟨28991029248,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨1090781249,0x3fff,0x252094825209482520948,0x36b7,0x2520948252094825236b7,0,0,0⟩,⟨2181562498,0x3ffffffc000,0x480520148052014805201,0x2dfeb7f8000,0x48052014806dfeb7f9201,0,0,0⟩,⟨8726249992,0x3ffffffc0000000000,0x804a012804a012804a012,0x1fed7fb40000000000,0x8049fed7fb6012804a012,0,0,0⟩,⟨17452499984,0xfffc00000000000000000,0x12904a412904a412904a4,0xed6c00000000000000000,0xed6c4a412904a412904a4,0,0,0⟩]
abbrev fn_147 (k : ℕ) (s : St) : Bool := !noptF 29451093723 17316708481 12134385242 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_147 : List St := (inpw_147.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_147 : checkNode 29451093723 17316708481 12134385242 0xfffffffffffffffffffff 32 32 8 [(28998108891,8)] inpw_147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_147 : (rs_147).all (fn_147 8) = true := by decide +kernel
lemma sub_147 : SubRefute 29451093723 8 :=
  prove_submat chk_147 (ball_cons sub_127 (ball_nil)) ok_147
def inpw_148 : List W := [⟨1728,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨110592,0x7fffffe000,0x6003001800c0060030018,0x7f9ffce000,0x6003001800c7f9ffce018,0,0,0⟩,⟨7077888,0x1ffffff8000000000,0x1800c006003001800c0060,0x1f9ffcf8000000000,0x1800c1f9ffcf81800c0060,0,0,0⟩,⟨452984832,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,1,0,1⟩,⟨28991029248,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0,0,0⟩,⟨1090785344,0x0,0x12a49524a925492a49524a9,0x0,0x12a49524a925492a49524a9,1,0,1⟩,⟨2181570688,0xfff8000001fff,0x24412209104882441220910,0xb7780000016ef,0x2441220910b77a4412216ef,0,0,0⟩,⟨8726282752,0x3ffffff0000003ffe000,0x400a005002801400a005002,0x1ffaffd0000001ffa000,0x4009ffaffd8014009ffb002,0,0,0⟩,⟨17452565504,0x7ffc0000000007ffc000000,0x9104882441220910488244,0x76ec00000000076ec000000,0x76ec48824412276ec488244,0,0,0⟩]
abbrev fn_148 (k : ℕ) (s : St) : Bool := !noptF 29451204288 17316806784 12134397504 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_148 : List St := (inpw_148.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_148 : checkNode 29451204288 17316806784 12134397504 0x7ffffffffffffffffffffff 32 32 8 [(27924211328,8)] inpw_148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_148 : (rs_148).all (fn_148 8) = true := by decide +kernel
lemma sub_148 : SubRefute 29451204288 8 :=
  prove_submat chk_148 (ball_cons sub_89 (ball_nil)) ok_148
def inpw_149 : List W := [⟨29,0x1fff,0x1c00e007003801c00e007,0x1ff8,0x1c00e007003801c00fff8,0,0,0⟩,⟨1856,0x0,0x1e00f007803c01e00f0078,0x0,0x1e00f007803c01e00f0078,1,0,1⟩,⟨118784,0xfffffffffe000,0x2001000800400200100080,0xfbffdffefe000,0x200100080fbffdffefe080,0,0,0⟩,⟨7602176,0x3ffffff0000000000000,0xc006003001800c00600300,0x39ffcff0000000000000,0xc039ffcff1800c00600300,0,0,0⟩,⟨31138512896,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0,0,0⟩,⟨1074008129,0x1fff,0x1620b105882c41620b10588,0x1a77,0x1620b105882c41620b11a77,0,0,0⟩,⟨4296032516,0x1fff0000003ffe000,0x2045022811408a045022811,0x17ee0000002fdc000,0x20450237ee408a046fdc811,0,0,0⟩,⟨8592065032,0x3ffe0000007ffc000000,0x408a045022811408a045022,0x1fba0000003f74000000,0x4089fbb0228113f76045022,1,0,1⟩,⟨17184130064,0x7ffc000000fff8000000000,0x9104882441220910488244,0x76ec000000edd8000000000,0x76ec488244edd8910488244,0,0,0⟩]
abbrev fn_149 (k : ℕ) (s : St) : Bool := !noptF 31146235741 17183129601 13963106140 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_149 : checkNode 31146235741 17183129601 13963106140 0x7ffffffffffffffffffffff 32 32 7 [(22554169365,7)] inpw_149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : (rs_149).all (fn_149 7) = true := by decide +kernel
lemma sub_149 : SubRefute 31146235741 7 :=
  prove_submat chk_149 (ball_cons sub_79 (ball_nil)) ok_149
def inpw_150 : List W := [⟨30,0x0,0xf00f00f00f00f00f00f00f,0x0,0xf00f00f00f00f00f00f00f,1,0,1⟩,⟨1920,0xfff,0x70070070070070070070070,0xf8f,0x70070070070070070070f8f,0,0,0⟩,⟨122880,0xfffffffff000,0x80080080080080080080080,0xf7ff7ff7f000,0x80080080080f7ff7ff7f080,0,0,0⟩,⟨7864320,0xfffffffff000000000000,0x100100100100100100100100,0xeffeffeff000000000000,0x100effeffeff100100100100,0,0,0⟩,⟨32212254720,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0,0,0⟩,⟨2148016258,0xfff000000000fff,0x281281281281281281281281,0xd7e000000000d7e,0x281281281d7e281281281d7e,0,0,0⟩,⟨4296032516,0xfff000000000fff000,0x412412412412412412412412,0xbed000000000bed000,0x412412bed412412412bed412,0,0,0⟩,⟨8592065032,0xfff000000000fff000000,0x824824824824824824824824,0x7db0000000007db000000,0x8247db8248248247db824824,1,0,1⟩,⟨17184130064,0xfff000000000fff000000000,0x148148148148148148148148,0xeb7000000000eb7000000000,0xeb7148148148eb7148148148,0,0,0⟩]
abbrev fn_150 (k : ℕ) (s : St) : Bool := !noptF 32220243870 17183654016 15036589854 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_150 : List St := (inpw_150.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_150 : checkNode 32220243870 17183654016 15036589854 0xffffffffffffffffffffffff 32 32 8 [(23628178816,8)] inpw_150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_150 : (rs_150).all (fn_150 8) = true := by decide +kernel
lemma sub_150 : SubRefute 32220243870 8 :=
  prove_submat chk_150 (ball_cons sub_82 (ball_nil)) ok_150
def inpw_151 : List W := [⟨1984,0xfff,0xf00f00f00f00f00f00f00f,0xff0,0xf00f00f00f00f00f00fff0,0,0,0⟩,⟨126976,0xfffffffff000,0x30030030030030030030030,0xfcffcffcf000,0x30030030030fcffcffcf030,0,0,0⟩,⟨8126464,0xfffffffff000000000000,0xc00c00c00c00c00c00c00c0,0xf3ff3ff3f000000000000,0xc0f3ff3ff3f0c00c00c00c0,0,0,0⟩,⟨33285996544,0xfff000000000000000000000,0xf00f00f00f00f00f00f00f00,0xff000000000000000000000,0xfff00f00f00f00f00f00f00,0,0,0⟩,⟨1074008128,0x0,0x151151151151151151151151,0x0,0x151151151151151151151151,1,0,1⟩,⟨2148016256,0xfff000000000fff,0x220220220220220220220220,0xddf000000000ddf,0x220220220ddf220220220ddf,0,0,0⟩,⟨4296032512,0xfff000000000fff000,0x402402402402402402402402,0xbfd000000000bfd000,0x402402bfd402402402bfd402,0,0,0⟩,⟨8592065024,0xfff000000000fff000000,0x804804804804804804804804,0x7fb0000000007fb000000,0x8047fb8048048047fb804804,1,0,1⟩,⟨17184130048,0xfff000000000fff000000000,0x88088088088088088088088,0xf77000000000f77000000000,0xf77088088088f77088088088,0,0,0⟩]
abbrev fn_151 (k : ℕ) (s : St) : Bool := !noptF 33294251968 17183654016 16110597952 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_151 : List St := (inpw_151.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_151 : checkNode 33294251968 17183654016 16110597952 0xffffffffffffffffffffffff 32 32 8 [(23628178816,8)] inpw_151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_151 : (rs_151).all (fn_151 8) = true := by decide +kernel
lemma sub_151 : SubRefute 33294251968 8 :=
  prove_submat chk_151 (ball_cons sub_82 (ball_nil)) ok_151
def inpw_152 : List W := [⟨55,0x3fff,0x3c00f003c00f003c00f,0x3ff0,0x3c00f003c00f003fff0,0,0,0⟩,⟨14417920,0x3ffffffc000,0x1c007001c007001c0070,0x3f8ffe3c000,0x1c007001c3f8ffe3c070,0,0,0⟩,⟨922746880,0x3ffffffc0000000000,0xe003800e003800e00380,0x3c7ff1fc0000000000,0xe03c7ff1fc3800e00380,0,0,0⟩,⟨59055800320,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨1090781185,0x3fff,0x124049012404901240490,0x3b6f,0x124049012404901243b6f,0,0,0⟩,⟨2181562370,0xfffc000,0x240490124049012404901,0xdbf8000,0x24049012404901dbf8901,0,0,0⟩,⟨4363124740,0xfffffff0000000,0x400900240090024009002,0xbff6ffd0000000,0x4009002bff6ffd4009002,0,0,0⟩,⟨17452498960,0xfffc00000000000000000,0x89022408902240890224,0xf76c00000000000000000,0xf76c22408902240890224,0,0,0⟩,⟨34904997920,0x3fff00000000000000,0x812204881220488122048,0x1fb700000000000000,0x8121fb781220488122048,1,0,1⟩]
abbrev fn_152 (k : ℕ) (s : St) : Bool := !noptF 59992965175 17785421825 42207543350 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_152 : List St := (inpw_152.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_152 : checkNode 59992965175 17785421825 42207543350 0xfffffffffffffffffffff 32 32 8 [(25087967255,8)] inpw_152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_152 : (rs_152).all (fn_152 8) = true := by decide +kernel
lemma sub_152 : SubRefute 59992965175 8 :=
  prove_submat chk_152 (ball_cons sub_125 (ball_nil)) ok_152
def inpw_153 : List W := [⟨59,0x3fff,0x3c00f003c00f003c00f,0x3ff0,0x3c00f003c00f003fff0,0,0,0⟩,⟨15466496,0x3ffffffc000,0x1c007001c007001c0070,0x3f8ffe3c000,0x1c007001c3f8ffe3c070,0,0,0⟩,⟨989855744,0x3ffffffc0000000000,0xe003800e003800e00380,0x3c7ff1fc0000000000,0xe03c7ff1fc3800e00380,0,0,0⟩,⟨63350767616,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨1090781185,0x3fff,0x124049012404901240490,0x3b6f,0x124049012404901243b6f,0,0,0⟩,⟨2181562370,0xfffc000,0x240490124049012404901,0xdbf8000,0x24049012404901dbf8901,0,0,0⟩,⟨8726249480,0xfffffff0000000,0x400900240090024009002,0xbff6ffd0000000,0x4009002bff6ffd4009002,0,0,0⟩,⟨17452498960,0xfffc00000000000000000,0x89022408902240890224,0xf76c00000000000000000,0xf76c22408902240890224,0,0,0⟩,⟨34904997920,0x3fff00000000000000,0x812204881220488122048,0x1fb700000000000000,0x8121fb781220488122048,1,0,1⟩]
abbrev fn_153 (k : ℕ) (s : St) : Bool := !noptF 64356089915 17853579265 46502510650 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_153 : List St := (inpw_153.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_153 : checkNode 64356089915 17853579265 46502510650 0xfffffffffffffffffffff 32 32 8 [(29451091995,8)] inpw_153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_153 : (rs_153).all (fn_153 8) = true := by decide +kernel
lemma sub_153 : SubRefute 64356089915 8 :=
  prove_submat chk_153 (ball_cons sub_129 (ball_nil)) ok_153
def inpw_154 : List W := [⟨63,0x7fff,0x1f003e007c00f801f003e007c00f801f,0x7fe0,0x1f003e007c00f801f003e007c00fffe0,0,0,0⟩,⟨4032,0x3fff8000,0x3e007c00f801f003e007c00f801f003e0,0x3e0f8000,0x3e007c00f801f003e007c00f83e0f83e0,0,0,0⟩,⟨258048,0x3ffffffffffffffc0000000,0xc00180030006000c00180030006000c00,0x39fff3ffe7ffcffc0000000,0xc00180030039fff3ffe7ffcffc6000c00,0,0,0⟩,⟨16515072,0x7ffffffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000,0xfff1ffe3ffc0000000000000000000000,0xfff1ffe3fff8007000e001c0038007000,0,0,0⟩,⟨266305,0x7fff,0x142028405080a10142028405080a101420,0x6bdf,0x142028405080a10142028405080a106bdf,0,0,0⟩,⟨532610,0x1fffc000000000000003fff8000,0x801100220044008801100220044008801,0x1dff8000000000000003bff0000,0x8011003dff8400880110022007bff0801,0,0,0⟩,⟨1065220,0xfffe000000000000001fffc0000000,0x42008401080210042008401080210042,0xff7a000000000000001fef40000000,0x42ff7a010802100420085fef40210042,0,0,0⟩,⟨2130440,0x7fff000000000000000fffe00000000000,0x84010802100420084010802100420084,0x7f7b000000000000000fef600000000000,0x7f7b010802100420084fef602100420084,1,0,1⟩,⟨4260880,0x7fff000000000000000,0x2108421084210842108421084210842108,0x5ef7000000000000000,0x2108421084210845ef7421084210842108,0,0,0⟩,⟨8521760,0x3fff8000000000000000000,0x4210842108421084210842108421084210,0x1ef78000000000000000000,0x421084210841ef7c210842108421084210,1,0,1⟩]
abbrev fn_154 (k : ℕ) (s : St) : Bool := !noptF 16777215 3915905 12861310 0x7fffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_154 : List St := (inpw_154.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_154 : checkNode 16777215 3915905 12861310 0x7fffffffffffffffffffffffffffffffff 32 32 9 [(6125015,9)] inpw_154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_154 : (rs_154).all (fn_154 9) = true := by decide +kernel
lemma sub_154 : SubRefute 16777215 9 :=
  prove_submat chk_154 (ball_cons sub_107 (ball_nil)) ok_154
def inpw_155 : List W := [⟨63,0xffff,0x1f001f001f001f001f001f001f001f,0xffe0,0x1f001f001f001f001f001f001fffe0,0,0,0⟩,⟨4032,0xffff0000,0x3e003e003e003e003e003e003e003e0,0xfc1f0000,0x3e003e003e003e003e003e0fc1f03e0,0,0,0⟩,⟨16515072,0xffffffffffff00000000,0x1c001c001c001c001c001c001c001c00,0xe3ffe3ffe3ff00000000,0x1c001c001c00e3ffe3ffe3ff1c001c00,0,0,0⟩,⟨1056964608,0xffffffffffff00000000000000000000,0xe000e000e000e000e000e000e000e000,0x1fff1fff1fff00000000000000000000,0x1fff1fff1fffe000e000e000e000e000,0,0,0⟩,⟨17039425,0xffff,0x24202420242024202420242024202420,0xdbdf,0x2420242024202420242024202420dbdf,0,0,0⟩,⟨34078850,0xffffffff0000,0x40014001400140014001400140014001,0xbffebffe0000,0x40014001400140014001bffebffe4001,0,0,0⟩,⟨68157700,0xffff0000ffff000000000000,0x420042004200420042004200420042,0xffbd0000ffbd000000000000,0x420042ffbd0042ffbd004200420042,0,0,0⟩,⟨136315400,0xffff0000ffff0000000000000000,0x840084008400840084008400840084,0xff7b0000ff7b0000000000000000,0x84ff7b0084ff7b0084008400840084,1,0,1⟩,⟨272630800,0x0,0x89088908890889088908890889088908,0x0,0x89088908890889088908890889088908,1,0,1⟩,⟨545261600,0xffff0000000000000000000000000000,0x12101210121012101210121012101210,0xedef0000000000000000000000000000,0xedef1210121012101210121012101210,0,0,0⟩]
abbrev fn_155 (k : ℕ) (s : St) : Bool := !noptF 1073483775 741867649 331616126 0xffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_155 : List St := (inpw_155.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_155 : checkNode 1073483775 741867649 331616126 0xffffffffffffffffffffffffffffffff 32 32 9 [(664537575,9)] inpw_155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_155 : (rs_155).all (fn_155 9) = true := by decide +kernel
lemma sub_155 : SubRefute 1073483775 9 :=
  prove_submat chk_155 (ball_cons sub_115 (ball_nil)) ok_155
def inpw_156 : List W := [⟨63,0x1fff,0x7c03e01f00f807c03e01f00f807c03e01f,0x1fe0,0x7c03e01f00f807c03e01f00f807c03ffe0,0,0,0⟩,⟨258048,0x1ffffffffffffe000,0x1800c006003001800c006003001800c0060,0x1f9ffcffe7ff3e000,0x1800c006003001800c1f9ffcffe7ff3e060,0,0,0⟩,⟨16515072,0xfffffffffe0000000000000000,0xe007003801c00e007003801c00e00700380,0xe3ff1ff8fe0000000000000000,0xe00700380e3ff1ff8fe3801c00e00700380,0,0,0⟩,⟨1056964608,0x7fffffffff00000000000000000000000000,0x7003801c00e007003801c00e007003801c00,0xffc7fe3ff00000000000000000000000000,0xffc7fe3ffe007003801c00e007003801c00,0,0,0⟩,⟨17043457,0x1fff,0x12809404a025012809404a025012809404a0,0x1b5f,0x12809404a025012809404a02501280941b5f,0,0,0⟩,⟨34086914,0x3ffe0000000000000000,0x2105082841420a105082841420a105082841,0x2f7c0000000000000000,0x2105082841420a106f7c841420a105082841,0,0,0⟩,⟨68173828,0x1fff0007ffc0000000000003ffe000,0x800400200100080040020010008004002,0x1ffd0007ff40000000000003ffa000,0x8005ffd0017ff4004002001000bffa002,0,0,0⟩,⟨136347656,0x3ffe000fff80000000000007ffc000000,0x1000800400200100080040020010008004,0x3ff6000ffd80000000000007fec000000,0x13ff6004ffd80100080040027fec008004,0,0,0⟩,⟨272695312,0xfff8000000000,0x442221110888444222111088844422211108,0x77b8000000000,0x4422211108884442221110877bc422211108,0,0,0⟩,⟨545390624,0x7ffc0000000000000001fff0000000000000,0x84042021010808404202101080840420210,0x77bc0000000000000001def0000000000000,0x77bc4202101080840421def1080840420210,1,0,1⟩]
abbrev fn_156 (k : ℕ) (s : St) : Bool := !noptF 1073737791 742113281 331624510 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_156 : List St := (inpw_156.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_156 : checkNode 1073737791 742113281 331624510 0x7fffffffffffffffffffffffffffffffffff 32 32 9 [(528347167,9)] inpw_156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_156 : (rs_156).all (fn_156 9) = true := by decide +kernel
lemma sub_156 : SubRefute 1073737791 9 :=
  prove_submat chk_156 (ball_cons sub_134 (ball_nil)) ok_156
def inpw_157 : List W := [⟨4032,0x1fff,0x7c03e01f00f807c03e01f00f807c03e01f,0x1fe0,0x7c03e01f00f807c03e01f00f807c03ffe0,0,0,0⟩,⟨258048,0x1ffffffffffffe000,0x1800c006003001800c006003001800c0060,0x1f9ffcffe7ff3e000,0x1800c006003001800c1f9ffcffe7ff3e060,0,0,0⟩,⟨16515072,0xfffffffffe0000000000000000,0xe007003801c00e007003801c00e00700380,0xe3ff1ff8fe0000000000000000,0xe00700380e3ff1ff8fe3801c00e00700380,0,0,0⟩,⟨1056964608,0x7fffffffff00000000000000000000000000,0x7003801c00e007003801c00e007003801c00,0xffc7fe3ff00000000000000000000000000,0xffc7fe3ffe007003801c00e007003801c00,0,0,0⟩,⟨17043520,0x0,0x12849424a125092849424a125092849424a1,0x0,0x12849424a125092849424a125092849424a1,1,0,1⟩,⟨34087040,0x3ffe0000000000001fff,0x210108084042021010808404202101080840,0x2f7e00000000000017bf,0x21010808404202102f7e84042021010817bf,0,0,0⟩,⟨68174080,0x1fff0007ffc0000000000003ffe000,0x800400200100080040020010008004002,0x1ffd0007ff40000000000003ffa000,0x8005ffd0017ff4004002001000bffa002,0,0,0⟩,⟨136348160,0x3ffe000fff80000000000007ffc000000,0x1000800400200100080040020010008004,0x3ff6000ffd80000000000007fec000000,0x13ff6004ffd80100080040027fec008004,1,0,1⟩,⟨272696320,0xfff8000000000,0x442221110888444222111088844422211108,0x77b8000000000,0x4422211108884442221110877bc422211108,0,0,0⟩,⟨545392640,0x7ffc0000000000000001fff0000000000000,0x84042021010808404202101080840420210,0x77bc0000000000000001def0000000000000,0x77bc4202101080840421def1080840420210,0,0,0⟩]
abbrev fn_157 (k : ℕ) (s : St) : Bool := !noptF 1073741760 742113408 331628352 0x7fffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_157 : List St := (inpw_157.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_157 : checkNode 1073741760 742113408 331628352 0x7fffffffffffffffffffffffffffffffffff 32 32 9 [(920350080,9)] inpw_157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_157 : (rs_157).all (fn_157 9) = true := by decide +kernel
lemma sub_157 : SubRefute 1073741760 9 :=
  prove_submat chk_157 (ball_cons sub_119 (ball_nil)) ok_157
def inpw_158 : List W := [⟨23,0xffff,0x70007000700070007000700070007,0xfff8,0x7000700070007000700070007fff8,0,0,0⟩,⟨1472,0xffff0000,0x380038003800380038003800380038,0xffc70000,0x3800380038003800380038ffc70038,0,0,0⟩,⟨94208,0xffffffff00000000,0xc000c000c000c000c000c000c000c0,0xff3fff3f00000000,0xc000c000c000c0ff3fff3f00c000c0,0,0,0⟩,⟨6029312,0xffffffff0000000000000000,0x3000300030003000300030003000300,0xfcfffcff0000000000000000,0x3000300fcfffcff0300030003000300,0,0,0⟩,⟨385875968,0xffff000000000000000000000000,0x1c001c001c001c001c001c001c001c00,0xe3ff000000000000000000000000,0x1c00e3ff1c001c001c001c001c001c00,1,0,1⟩,⟨24696061952,0xffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000,0x1fff0000000000000000000000000000,0x1fffe000e000e000e000e000e000e000,0,0,0⟩,⟨1090785345,0xffff,0x25482548254825482548254825482548,0xdab7,0x2548254825482548254825482548dab7,0,0,0⟩,⟨2181570690,0xffff00000000ffff0000,0x48814881488148814881488148814881,0xb77e00000000b77e0000,0x488148814881b77e48814881b77e4881,0,0,0⟩,⟨4363141380,0xffffffff00000000ffff00000000,0x80128012801280128012801280128012,0x7fed7fed000000007fed00000000,0x80127fed7fed801280127fed80128012,0,0,0⟩,⟨17452565520,0xffff000000000000ffff000000000000,0x12241224122412241224122412241224,0xeddb000000000000eddb000000000000,0xeddb122412241224eddb122412241224,0,0,0⟩]
abbrev fn_158 (k : ℕ) (s : St) : Bool := !noptF 25088062935 17248632961 7839429974 0xffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_158 : List St := (inpw_158.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_158 : checkNode 25088062935 17248632961 7839429974 0xffffffffffffffffffffffffffffffff 32 32 10 [(24702186967,10)] inpw_158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_158 : (rs_158).all (fn_158 10) = true := by decide +kernel
lemma sub_158 : SubRefute 25088062935 10 :=
  prove_submat chk_158 (ball_cons sub_141 (ball_nil)) ok_158
def inpw_159 : List W := [⟨27,0xffff,0x70007000700070007000700070007,0xfff8,0x7000700070007000700070007fff8,0,0,0⟩,⟨1728,0xffff0000,0x380038003800380038003800380038,0xffc70000,0x3800380038003800380038ffc70038,0,0,0⟩,⟨110592,0xffffffff00000000,0xc000c000c000c000c000c000c000c0,0xff3fff3f00000000,0xc000c000c000c0ff3fff3f00c000c0,0,0,0⟩,⟨7077888,0xffffffff0000000000000000,0x3000300030003000300030003000300,0xfcfffcff0000000000000000,0x3000300fcfffcff0300030003000300,0,0,0⟩,⟨452984832,0xffff000000000000000000000000,0x1c001c001c001c001c001c001c001c00,0xe3ff000000000000000000000000,0x1c00e3ff1c001c001c001c001c001c00,1,0,1⟩,⟨28991029248,0xffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000,0x1fff0000000000000000000000000000,0x1fffe000e000e000e000e000e000e000,0,0,0⟩,⟨1090785345,0xffff,0x25482548254825482548254825482548,0xdab7,0x2548254825482548254825482548dab7,0,0,0⟩,⟨2181570690,0xffff00000000ffff0000,0x48814881488148814881488148814881,0xb77e00000000b77e0000,0x488148814881b77e48814881b77e4881,0,0,0⟩,⟨8726282760,0xffffffff00000000ffff00000000,0x80128012801280128012801280128012,0x7fed7fed000000007fed00000000,0x80127fed7fed801280127fed80128012,0,0,0⟩,⟨17452565520,0xffff000000000000ffff000000000000,0x12241224122412241224122412241224,0xeddb000000000000eddb000000000000,0xeddb122412241224eddb122412241224,0,0,0⟩]
abbrev fn_159 (k : ℕ) (s : St) : Bool := !noptF 29451204315 17316806785 12134397530 0xffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_159 : List St := (inpw_159.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_159 : checkNode 29451204315 17316806785 12134397530 0xffffffffffffffffffffffffffffffff 32 32 10 [(28998219483,10)] inpw_159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_159 : (rs_159).all (fn_159 10) = true := by decide +kernel
lemma sub_159 : SubRefute 29451204315 10 :=
  prove_submat chk_159 (ball_cons sub_145 (ball_nil)) ok_159
def inpw_160 : List W := [⟨31,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,0,0,0⟩,⟨1984,0x3fff8000,0x7800f001e003c007800f001e003c007800f0,0x3f878000,0x7800f001e003c007800f001e003c3f8780f0,0,0,0⟩,⟨126976,0x7ffffffffffc0000000,0x180030006000c00180030006000c001800300,0x7cfff9fff3fc0000000,0x180030006000c001807cfff9fff3fc1800300,0,0,0⟩,⟨8126464,0xfffffffffff8000000000000000000,0x6000c00180030006000c00180030006000c00,0xe7ffcfff9ff8000000000000000000,0x6000c00e7ffcfff9ff8c00180030006000c00,0,0,0⟩,⟨520093696,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,1,0,1⟩,⟨17043521,0x7fff,0xa8815102a205440a8815102a205440a881510,0x6aef,0xa8815102a205440a8815102a205440a886aef,0,0,0⟩,⟨34087042,0x3fff800000000003fff8000,0x1100a20144028805100a20144028805100a201,0x2eff000000000002eff0000,0x1100a20144028806eff220144028806eff2201,0,0,0⟩,⟨68174084,0x7fff0001fffc00000000001fffc0000000,0x110022004400880110022004400880110022,0x7fdd0001ff7400000000001ff740000000,0x117fdd0045ff7401100220045ff740110022,0,0,0⟩,⟨136348168,0x3fff8000fffe00000000000fffe00000000000,0x220044008801100220044008801100220044,0x3fdd8000ff7600000000000ff7600000000000,0x3fdd8044ff7601100220044ff7601100220044,1,0,1⟩,⟨272696336,0x7fff000000000000000,0x24444888911122224444888911122224444888,0x3777000000000000000,0x24444888911122224443777911122224444888,0,0,0⟩]
abbrev fn_160 (k : ℕ) (s : St) : Bool := !noptF 528349151 205111425 323237726 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_160 : List St := (inpw_160.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_160 : checkNode 528349151 205111425 323237726 0x3fffffffffffffffffffffffffffffffffffff 32 32 9 [(6125015,9)] inpw_160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_160 : (rs_160).all (fn_160 9) = true := by decide +kernel
lemma sub_160 : SubRefute 528349151 9 :=
  prove_submat chk_160 (ball_cons sub_107 (ball_nil)) ok_160
def inpw_161 : List W := [⟨55,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,262144,0,262144⟩,⟨3520,0xffff0000,0xf000f000f000f000f000f000f000f000f0,0xff0f0000,0xf000f000f000f000f000f000f0ff0f00f0,0,0,0⟩,⟨225280,0xffffffffffff00000000,0x30003000300030003000300030003000300,0xfcfffcfffcff00000000,0x300030003000300fcfffcfffcff03000300,4096,0,4096⟩,⟨14417920,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,0,0,0⟩,⟨922746880,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,65,0,65⟩,⟨17043521,0xffff,0x251025102510251025102510251025102510,0xdaef,0x25102510251025102510251025102510daef,262144,0,262144⟩,⟨34087042,0xffff000000000000ffff0000,0x420142014201420142014201420142014201,0xbdfe000000000000bdfe0000,0x420142014201bdfe420142014201bdfe4201,0,0,0⟩,⟨68174084,0xffffffff000000000000ffff00000000,0x2200220022002200220022002200220022,0xffddffdd000000000000ffdd00000000,0x22ffddffdd002200220022ffdd00220022,0,0,0⟩,⟨272696336,0xffff000000000000,0x884488448844884488448844884488448844,0x77bb000000000000,0x8844884488448844884477bb884488448844,4160,0,4160⟩,⟨545392672,0xffff000000000000ffff0000000000000000,0x108810881088108810881088108810881088,0xef77000000000000ef770000000000000000,0xef77108810881088ef771088108810881088,1,0,1⟩]
abbrev fn_161 (k : ℕ) (s : St) : Bool := !noptF 937393655 605765761 331627894 0xffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_161 : List St := (inpw_161.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_161 : checkNode 937393655 605765761 331627894 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10 [(6125015,9),(10385895,9),(664537575,9),(920350080,9)] inpw_161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_161 : (rs_161).all (fn_161 10) = true := by decide +kernel
lemma sub_161 : SubRefute 937393655 10 :=
  prove_submat chk_161 (ball_cons sub_107 (ball_cons sub_109 (ball_cons sub_115 (ball_cons sub_119 (ball_nil))))) ok_161
def inpw_162 : List W := [⟨59,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,262144,0,262144⟩,⟨3776,0xffff0000,0xf000f000f000f000f000f000f000f000f0,0xff0f0000,0xf000f000f000f000f000f000f0ff0f00f0,0,0,0⟩,⟨241664,0xffffffffffff00000000,0x30003000300030003000300030003000300,0xfcfffcfffcff00000000,0x300030003000300fcfffcfffcff03000300,4096,0,4096⟩,⟨15466496,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,0,0,0⟩,⟨989855744,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,65,0,65⟩,⟨17043521,0xffff,0x251025102510251025102510251025102510,0xdaef,0x25102510251025102510251025102510daef,262144,0,262144⟩,⟨34087042,0xffff000000000000ffff0000,0x420142014201420142014201420142014201,0xbdfe000000000000bdfe0000,0x420142014201bdfe420142014201bdfe4201,0,0,0⟩,⟨136348168,0xffffffff000000000000ffff00000000,0x2200220022002200220022002200220022,0xffddffdd000000000000ffdd00000000,0x22ffddffdd002200220022ffdd00220022,0,0,0⟩,⟨272696336,0xffff000000000000,0x884488448844884488448844884488448844,0x77bb000000000000,0x8844884488448844884477bb884488448844,4160,0,4160⟩,⟨545392672,0xffff000000000000ffff0000000000000000,0x108810881088108810881088108810881088,0xef77000000000000ef770000000000000000,0xef77108810881088ef771088108810881088,1,0,1⟩]
abbrev fn_162 (k : ℕ) (s : St) : Bool := !noptF 1005567739 673939585 331628154 0xffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_162 : List St := (inpw_162.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_162 : checkNode 1005567739 673939585 331628154 0xffffffffffffffffffffffffffffffffffff 8521760 8788065 10 [(7190235,9),(11451115,9),(732695275,9),(988524160,9)] inpw_162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_162 : (rs_162).all (fn_162 10) = true := by decide +kernel
lemma sub_162 : SubRefute 1005567739 10 :=
  prove_submat chk_162 (ball_cons sub_108 (ball_cons sub_110 (ball_cons sub_116 (ball_cons sub_121 (ball_nil))))) ok_162
def inpw_163 : List W := [⟨62,0x0,0x1f007c01f007c01f007c01f007c01f007c01f,0x0,0x1f007c01f007c01f007c01f007c01f007c01f,1,0,1⟩,⟨3968,0x3fff,0x1e007801e007801e007801e007801e007801e0,0x3e1f,0x1e007801e007801e007801e007801e00783e1f,0,0,0⟩,⟨253952,0x3fffffffffffffc000,0x20008002000800200080020008002000800200,0x3dfff7ffdfff7fc000,0x200080020008002000803dfff7ffdfff7fc200,0,0,0⟩,⟨16252928,0xffffffffffc00000000000000000,0xc003000c003000c003000c003000c003000c00,0xcfff3ffcffc00000000000000000,0xc003000c00cfff3ffcffcc003000c003000c00,0,0,0⟩,⟨1040187392,0x3ffffffffff0000000000000000000000000000,0x3000c003000c003000c003000c003000c003000,0xfff3ffcfff0000000000000000000000000000,0xfff3ffcfffc003000c003000c003000c003000,0,0,0⟩,⟨34087042,0xfffc00000000000003fff,0x120148052014805201480520148052014805201,0xb7f800000000000002dfe,0x120148052014805201b7f920148052014806dfe,0,0,0⟩,⟨68174084,0x3fff0003fff00000000000000fffc000,0x2200880220088022008802200880220088022,0x3fdd0003fdd00000000000000ff74000,0x22008bfdd008bfdd00880220088022ff74022,0,0,0⟩,⟨136348168,0xfffc000fffc00000000000003fff0000000,0x4401100440110044011004401100440110044,0xfeec000feec00000000000003fbb0000000,0x44feec044feec04401100440113fbb0110044,1,0,1⟩,⟨272696336,0xfffc0000000000,0x248892224889222488922248892224889222488,0x6ddc0000000000,0x24889222488922248892224886dde4889222488,0,0,0⟩,⟨545392672,0x3fff000000000000000003fff00000000000000,0x91024409102440910244091024409102440910,0x36ef0000000000000000036ef00000000000000,0x36ef2440910244091024436ef24409102440910,0,0,0⟩]
abbrev fn_163 (k : ℕ) (s : St) : Bool := !noptF 1056698302 742113408 314584894 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_163 : List St := (inpw_163.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_163 : checkNode 1056698302 742113408 314584894 0x3ffffffffffffffffffffffffffffffffffffff 32 32 9 [(920350080,9)] inpw_163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_163 : (rs_163).all (fn_163 9) = true := by decide +kernel
lemma sub_163 : SubRefute 1056698302 9 :=
  prove_submat chk_163 (ball_cons sub_119 (ball_nil)) ok_163
def inpw_164 : List W := [⟨31,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,1532501386894739012239142195265791632885418236894511104,0,1532501386894739012239142195265791632885418236894511104⟩,⟨1984,0xffff0000,0xf000f000f000f000f000f000f000f000f0,0xff0f0000,0xf000f000f000f000f000f000f0ff0f00f0,1556820866889072882889276463066129382069815024933666816,0,1556820866889072882889276463066129382069815024933666816⟩,⟨126976,0xffffffffffff00000000,0x30003000300030003000300030003000300,0xfcfffcfffcff00000000,0x300030003000300fcfffcfffcff03000300,98079714615416886934934209737639135287079620756191051776,0,98079714615416886934934209737639135287079620756191051776⟩,⟨8126464,0xffffffffffff00000000000000000000,0xc000c000c000c000c000c000c000c000c00,0xf3fff3fff3ff00000000000000000000,0xc00f3fff3fff3ff0c000c000c000c000c00,302305241879952131883008,0,302305241879952131883008⟩,⟨33285996544,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,98079714615439541660215256639373055769522572771176222720,0,98079714615439541660215256639373055769522572771176222720⟩,⟨1074008129,0xffff,0x151015101510151015101510151015101510,0xeaef,0x15101510151015101510151015101510eaef,23945334169887291131921482479080350287868363093835776,0,23945334169887291131921482479080350287868363093835776⟩,⟨2148016258,0xffff000000000000ffff0000,0x220122012201220122012201220122012201,0xddfe000000000000ddfe0000,0x220122012201ddfe220122012201ddfe2201,374145846404403853020103603623852166864648657698816,0,374145846404403853020103603623852166864648657698816⟩,⟨4296032516,0xffff000000000000ffff00000000,0x402240224022402240224022402240224022,0xbfdd000000000000bfdd00000000,0x40224022bfdd402240224022bfdd40224022,1556814928133729721777709260483549232243726519837655104,0,1556814928133729721777709260483549232243726519837655104⟩,⟨8592065032,0xffff000000000000ffff000000000000,0x804480448044804480448044804480448044,0x7fbb0000000000007fbb000000000000,0x80447fbb8044804480447fbb804480448044,5938777649435919659067583995637682190018437713921,0,5938777649435919659067583995637682190018437713921⟩,⟨17184130064,0xffff000000000000ffff0000000000000000,0x88808880888088808880888088808880888,0xf777000000000000f7770000000000000000,0xf777088808880888f7770888088808880888,329590393999378929769417732521984,0,329590393999378929769417732521984⟩]
abbrev fn_164 (k : ℕ) (s : St) : Bool := !noptF 33294251999 17183654017 16110597982 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_164 : List St := (inpw_164.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235034884478772532105853641562144 10)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235034884478772532105853641562144 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_164 : checkNode 33294251999 17183654017 16110597982 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235034884478772532105853641562144 10 [(24702186967,10),(28998219483,10),(6125015,9),(7190235,9),(24702185495,9),(28998217755,9),(32220243870,9),(33294251968,9),(23628178816,8),(27924211328,8),(8253471,8),(24696157655,8),(24702092759,8),(28991141595,8),(28998108891,8),(16110121935,8),(31146235741,8),(1864135,7),(2929355,7),(5858710,7),(6123543,7),(6124992,7),(6923930,7),(7188507,7),(7190208,7),(22554169365,7),(23628177430,7),(24702185472,7),(26850201625,7),(27924209690,7),(28998217728,7),(8128479,7)] inpw_164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_164_p0 : ((rs_164).take 4).all (fn_164 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_164_p1 : ((rs_164).drop 4).all (fn_164 10) = true := by decide +kernel
lemma ok_164 : (rs_164).all (fn_164 10) = true :=
  all_first rs_164 (fn_164 10) 4 ok_164_p0 (ok_164_p1)
lemma sub_164 : SubRefute 33294251999 10 :=
  prove_submat chk_164 (ball_cons sub_141 (ball_cons sub_145 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_124 (ball_cons sub_128 (ball_cons sub_150 (ball_cons sub_151 (ball_cons sub_82 (ball_cons sub_89 (ball_cons sub_98 (ball_cons sub_122 (ball_cons sub_123 (ball_cons sub_126 (ball_cons sub_127 (ball_cons sub_140 (ball_cons sub_149 (ball_cons sub_45 (ball_cons sub_46 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_49 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_52 (ball_cons sub_79 (ball_cons sub_81 (ball_cons sub_85 (ball_cons sub_86 (ball_cons sub_88 (ball_cons sub_92 (ball_cons sub_97 (ball_nil))))))))))))))))))))))))))))))))) ok_164
def inpw_165 : List W := [⟨31,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨1984,0x3fffe0000,0x78003c001e000f00078003c001e000f0,0x3fe1e0000,0x78003c001e000f00078003c3fe1e00f0,0,0,0⟩,⟨126976,0x1ffffffffffffc00000000,0x18000c0006000300018000c0006000300,0x1fcfffe7fff3fc00000000,0x18000c000601fcfffe7fff3fc06000300,0,0,0⟩,⟨520093696,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨33285996544,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0,0,0⟩,⟨1090523201,0x1ffff,0x1288094404a2025101288094404a202510,0x1daef,0x1288094404a2025101288094404a21daef,0,0,0⟩,⟨2181046402,0x3fffe0000,0x25009280494024a0125009280494024a01,0x36bfc0000,0x25009280494024a012500928076bfc4a01,0,0,0⟩,⟨4362092804,0x3fffe000000007fffc00000000,0x4011200890044802240112008900448022,0x2ffba000000005ff7400000000,0x40112008affba802240115ff7500448022,0,0,0⟩,⟨8724185608,0x7fffc00000000ffff8000000000000,0x8022401120089004480224011200890044,0x3feec000000007fdd8000000000000,0x80223feee008900447fddc011200890044,1,0,1⟩,⟨17448371216,0xffff800000001ffff00000000000000000,0x844042202110108808440422021101088,0xf7bb800000001ef7700000000000000000,0xf7bb842202111ef7708440422021101088,0,0,0⟩]
abbrev fn_165 (k : ℕ) (s : St) : Bool := !noptF 33806219231 17381310593 16424908638 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_165 : List St := (inpw_165.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_165 : checkNode 33806219231 17381310593 16424908638 0xffffffffffffffffffffffffffffffffff 32 32 9 [(25082033623,9)] inpw_165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_165 : (rs_165).all (fn_165 9) = true := by decide +kernel
lemma sub_165 : SubRefute 33806219231 9 :=
  prove_submat chk_165 (ball_cons sub_142 (ball_nil)) ok_165
def inpw_166 : List W := [⟨31,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨1984,0x3fffe0000,0x78003c001e000f00078003c001e000f0,0x3fe1e0000,0x78003c001e000f00078003c3fe1e00f0,0,0,0⟩,⟨8126464,0x1ffffffffffffc00000000,0x18000c0006000300018000c0006000300,0x1fcfffe7fff3fc00000000,0x18000c000601fcfffe7fff3fc06000300,0,0,0⟩,⟨520093696,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨33285996544,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0,0,0⟩,⟨1090781249,0x1ffff,0x1288094404a2025101288094404a202510,0x1daef,0x1288094404a2025101288094404a21daef,0,0,0⟩,⟨2181562498,0x7fffffffe0000,0x2400920049002480124009200490024801,0x6dffb6ffc0000,0x240092004900248012400edffb6ffc4801,0,0,0⟩,⟨4363124996,0x3fffe0000ffff8000000000000,0x4011200890044802240112008900448022,0x2ffba0000bfee8000000000000,0x40112008affba8022bfeea008900448022,0,0,0⟩,⟨8726249992,0x7fffc0001ffff00000000000000000,0x8022401120089004480224011200890044,0x3feec0000ffbb00000000000000000,0x80223feee0088ffbb80224011200890044,1,0,1⟩,⟨17452499984,0xffff800000000000000000000000000000,0x94404a2025101288094404a2025101288,0xf6bb800000000000000000000000000000,0xf6bb84a2025101288094404a2025101288,0,0,0⟩]
abbrev fn_166 (k : ℕ) (s : St) : Bool := !noptF 33814218719 17384865921 16429352798 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_166 : List St := (inpw_166.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_166 : checkNode 33814218719 17384865921 16429352798 0xffffffffffffffffffffffffffffffffff 32 32 9 [(25087968727,9)] inpw_166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_166 : (rs_166).all (fn_166 9) = true := by decide +kernel
lemma sub_166 : SubRefute 33814218719 9 :=
  prove_submat chk_166 (ball_cons sub_143 (ball_nil)) ok_166
def inpw_167 : List W := [⟨31,0x7fff,0x7800f001e003c007800f001e003c007800f,0x7ff0,0x7800f001e003c007800f001e003c007fff0,0,0,0⟩,⟨126976,0xfffffffffff8000,0x180030006000c00180030006000c00180030,0xff9fff3ffe78000,0x180030006000c00180030ff9fff3ffe78030,0,0,0⟩,⟨8126464,0x1fffffffffff000000000000000,0x6000c00180030006000c00180030006000c0,0x1fcfff9fff3f000000000000000,0x6000c00181fcfff9fff3f0180030006000c0,0,0,0⟩,⟨520093696,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,1,0,1⟩,⟨33285996544,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,0,0,0⟩,⟨1090785281,0x7fff,0x4a8095012a025404a8095012a025404a80950,0x76af,0x4a8095012a025404a8095012a025404a876af,0,0,0⟩,⟨2181570562,0x7fff000000000000000,0x9109221244248849109221244248849109221,0x6dde000000000000000,0x910922124424884910edde244248849109221,0,0,0⟩,⟨4363141124,0xfffe0003fff800000000003fff8000,0x10012002400480090012002400480090012002,0xbffa0002ffe800000000002ffe8000,0x10012002bffa800affea0024004800affea002,0,0,0⟩,⟨8726282248,0x7fff0001fffc00000000001fffc0000000,0x20024004800900120024004800900120024004,0x3ffb0000ffec00000000000ffec0000000,0x20023ffb8008ffee00240048008ffee0024004,1,0,1⟩,⟨17452564496,0x3fff8000000000000000000fffe00000000000,0x2440488091012202440488091012202440488,0x3dbb8000000000000000000f6ee00000000000,0x3dbb8488091012202440488f6ee12202440488,0,0,0⟩]
abbrev fn_167 (k : ℕ) (s : St) : Bool := !noptF 33814343711 17384980481 16429363230 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_167 : List St := (inpw_167.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_167 : checkNode 33814343711 17384980481 16429363230 0x3fffffffffffffffffffffffffffffffffffff 32 32 9 [(24702185495,9)] inpw_167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_167 : (rs_167).all (fn_167 9) = true := by decide +kernel
lemma sub_167 : SubRefute 33814343711 9 :=
  prove_submat chk_167 (ball_cons sub_124 (ball_nil)) ok_167
def inpw_168 : List W := [⟨55,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨3520,0x3fffe0000,0x78003c001e000f00078003c001e000f0,0x3fe1e0000,0x78003c001e000f00078003c3fe1e00f0,262144,0,262144⟩,⟨225280,0x1ffffffffffffc00000000,0x18000c0006000300018000c0006000300,0x1fcfffe7fff3fc00000000,0x18000c000601fcfffe7fff3fc06000300,0,0,0⟩,⟨14417920,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨59055800320,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,4160,0,4160⟩,⟨1074008129,0x1ffff,0x1288094404a2025101288094404a202510,0x1daef,0x1288094404a2025101288094404a21daef,0,0,0⟩,⟨2148016258,0x3fffe0000000000003fffe0000,0x2100908048402420121009080484024201,0x37bfc00000000000037bfc0000,0x2100908077bfc42012100908077bfc4201,0,0,0⟩,⟨4296032516,0x7fffc0000000000007fffc00000000,0x4011200890044802240112008900448022,0x5ff740000000000005ff7400000000,0x40115ff750044802240115ff7500448022,0,0,0⟩,⟨17184130064,0xffff8000000000000ffff8000000000000,0x422021101088084404220211010880844,0xfbdd8000000000000fbdd8000000000000,0xfbdd8211010880844fbdd8211010880844,4096,0,4096⟩,⟨34368260128,0x1ffff00000000000000000,0x8844442222111108888444422221111088,0xef7700000000000000000,0x8844442222110ef7788444422221111088,262209,0,262209⟩]
abbrev fn_168 (k : ℕ) (s : St) : Bool := !noptF 59070447095 17181655169 41888791926 0xffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_168 : List St := (inpw_168.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 8521760 8788064 10)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_168 : checkNode 59070447095 17181655169 41888791926 0xffffffffffffffffffffffffffffffffff 8521760 8788064 10 [(24702186967,10),(6125015,9),(10385895,9),(24702185495,9)] inpw_168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_168 : (rs_168).all (fn_168 10) = true := by decide +kernel
lemma sub_168 : SubRefute 59070447095 10 :=
  prove_submat chk_168 (ball_cons sub_141 (ball_cons sub_107 (ball_cons sub_109 (ball_cons sub_124 (ball_nil))))) ok_168
def inpw_169 : List W := [⟨55,0x3ffff,0xf0003c000f0003c000f0003c000f,0x3fff0,0xf0003c000f0003c000f0003ffff0,64,0,64⟩,⟨3520,0xffffc0000,0xf0003c000f0003c000f0003c000f0,0xffc3c0000,0xf0003c000f0003c000f0ffc3c00f0,262144,0,262144⟩,⟨14417920,0xfffffffff000000000,0x70001c00070001c00070001c000700,0xfe3fff8ff000000000,0x70001c000700fe3fff8ff01c000700,0,0,0⟩,⟨922746880,0xfffffffff000000000000000000,0x38000e00038000e00038000e0003800,0xf1fffc7ff000000000000000000,0x3800f1fffc7ff0e00038000e0003800,0,0,0⟩,⟨59055800320,0x3ffff000000000000000000000000000,0x3c000f0003c000f0003c000f0003c000,0x3fff000000000000000000000000000,0x3ffff0003c000f0003c000f0003c000,1,0,1⟩,⟨1090781249,0x3ffff,0x4910124404910124404910124404910,0x3b6ef,0x491012440491012440491012443b6ef,64,0,64⟩,⟨2181562498,0x3ffffffffc0000,0x9001240049001240049001240049001,0x36ffedbff80000,0x9001240049001240076ffedbff89001,0,0,0⟩,⟨4363124996,0x3ffffffffc0000000000000,0x10022400890022400890022400890022,0x2ffddbff740000000000000,0x100224008affddbff750022400890022,0,0,0⟩,⟨17452499984,0x3ffff000000000000000000000000000,0x2244089102244089102244089102244,0x3ddbb000000000000000000000000000,0x3ddbb089102244089102244089102244,1,0,1⟩,⟨34904999968,0xffffc0000000000000000000000,0x20488812220488812220488812220488,0x7eddc0000000000000000000000,0x204887edde0488812220488812220488,4096,0,4096⟩]
abbrev fn_169 (k : ℕ) (s : St) : Bool := !noptF 59992968695 17785421953 42207546742 0x3fffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_169 : List St := (inpw_169.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_169 : checkNode 59992968695 17785421953 42207546742 0x3fffffffffffffffffffffffffffffff 8521760 8788065 10 [(664537575,9),(58902187392,9),(25087968727,9),(59992965175,9)] inpw_169 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_169 : (rs_169).all (fn_169 10) = true := by decide +kernel
lemma sub_169 : SubRefute 59992968695 10 :=
  prove_submat chk_169 (ball_cons sub_115 (ball_cons sub_130 (ball_cons sub_143 (ball_cons sub_152 (ball_nil))))) ok_169
def inpw_170 : List W := [⟨59,0x1ffff,0x78003c001e000f00078003c001e000f,0x1fff0,0x78003c001e000f00078003c001ffff0,0,0,0⟩,⟨3776,0x3fffe0000,0x78003c001e000f00078003c001e000f0,0x3fe1e0000,0x78003c001e000f00078003c3fe1e00f0,262144,0,262144⟩,⟨241664,0x1ffffffffffffc00000000,0x18000c0006000300018000c0006000300,0x1fcfffe7fff3fc00000000,0x18000c000601fcfffe7fff3fc06000300,0,0,0⟩,⟨15466496,0x7fffffffe000000000000000000000,0xe000700038001c000e000700038001c00,0x78fffc7fe000000000000000000000,0xe0078fffc7fe1c000e000700038001c00,0,0,0⟩,⟨63350767616,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,4160,0,4160⟩,⟨1074008129,0x1ffff,0x1288094404a2025101288094404a202510,0x1daef,0x1288094404a2025101288094404a21daef,0,0,0⟩,⟨2148016258,0x3fffe0000000000003fffe0000,0x2100908048402420121009080484024201,0x37bfc00000000000037bfc0000,0x2100908077bfc42012100908077bfc4201,0,0,0⟩,⟨8592065032,0x7fffc0000000000007fffc00000000,0x4011200890044802240112008900448022,0x5ff740000000000005ff7400000000,0x40115ff750044802240115ff7500448022,0,0,0⟩,⟨17184130064,0xffff8000000000000ffff8000000000000,0x422021101088084404220211010880844,0xfbdd8000000000000fbdd8000000000000,0xfbdd8211010880844fbdd8211010880844,4096,0,4096⟩,⟨34368260128,0x1ffff00000000000000000,0x8844442222111108888444422221111088,0xef7700000000000000000,0x8844442222110ef7788444422221111088,262209,0,262209⟩]
abbrev fn_170 (k : ℕ) (s : St) : Bool := !noptF 63366479611 17182720129 46183759482 0xffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_170 : List St := (inpw_170.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 8521760 8788064 10)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_170 : checkNode 63366479611 17182720129 46183759482 0xffffffffffffffffffffffffffffffffff 8521760 8788064 10 [(28998219483,10),(7190235,9),(11451115,9),(28998217755,9)] inpw_170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_170 : (rs_170).all (fn_170 10) = true := by decide +kernel
lemma sub_170 : SubRefute 63366479611 10 :=
  prove_submat chk_170 (ball_cons sub_145 (ball_cons sub_108 (ball_cons sub_110 (ball_cons sub_128 (ball_nil))))) ok_170
def inpw_171 : List W := [⟨59,0x3ffff,0xf0003c000f0003c000f0003c000f,0x3fff0,0xf0003c000f0003c000f0003ffff0,64,0,64⟩,⟨3776,0xffffc0000,0xf0003c000f0003c000f0003c000f0,0xffc3c0000,0xf0003c000f0003c000f0ffc3c00f0,262144,0,262144⟩,⟨15466496,0xfffffffff000000000,0x70001c00070001c00070001c000700,0xfe3fff8ff000000000,0x70001c000700fe3fff8ff01c000700,0,0,0⟩,⟨989855744,0xfffffffff000000000000000000,0x38000e00038000e00038000e0003800,0xf1fffc7ff000000000000000000,0x3800f1fffc7ff0e00038000e0003800,0,0,0⟩,⟨63350767616,0x3ffff000000000000000000000000000,0x3c000f0003c000f0003c000f0003c000,0x3fff000000000000000000000000000,0x3ffff0003c000f0003c000f0003c000,1,0,1⟩,⟨1090781249,0x3ffff,0x4910124404910124404910124404910,0x3b6ef,0x491012440491012440491012443b6ef,64,0,64⟩,⟨2181562498,0x3ffffffffc0000,0x9001240049001240049001240049001,0x36ffedbff80000,0x9001240049001240076ffedbff89001,0,0,0⟩,⟨8726249992,0x3ffffffffc0000000000000,0x10022400890022400890022400890022,0x2ffddbff740000000000000,0x100224008affddbff750022400890022,0,0,0⟩,⟨17452499984,0x3ffff000000000000000000000000000,0x2244089102244089102244089102244,0x3ddbb000000000000000000000000000,0x3ddbb089102244089102244089102244,1,0,1⟩,⟨34904999968,0xffffc0000000000000000000000,0x20488812220488812220488812220488,0x7eddc0000000000000000000000,0x204887edde0488812220488812220488,4096,0,4096⟩]
abbrev fn_171 (k : ℕ) (s : St) : Bool := !noptF 64356093691 17853579393 46502514298 0x3fffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_171 : List St := (inpw_171.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 8521760 8788065 10)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_171 : checkNode 64356093691 17853579393 46502514298 0x3fffffffffffffffffffffffffffffff 8521760 8788065 10 [(732695275,9),(63265312384,9),(29451093723,9),(64356089915,9)] inpw_171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_171 : (rs_171).all (fn_171 10) = true := by decide +kernel
lemma sub_171 : SubRefute 64356093691 10 :=
  prove_submat chk_171 (ball_cons sub_116 (ball_cons sub_131 (ball_cons sub_147 (ball_cons sub_153 (ball_nil))))) ok_171
def inpw_172 : List W := [⟨63,0x3ffff,0x7c001f0007c001f0007c001f0007c001f0007c001f0007c001f,0x3ffe0,0x7c001f0007c001f0007c001f0007c001f0007c001f0007fffe0,1257282852399214342768164864,0,1257282852399214342768164864⟩,⟨4032,0xffffc0000,0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e0,0xff07c0000,0xf8003e000f8003e000f8003e000f8003e000f8003e0ff07c03e0,1532869685285399548258365943366404152285611516674179072,0,1532869685285399548258365943366404152285611516674179072⟩,⟨258048,0xffffffffffffffffff000000000,0x30000c00030000c00030000c00030000c00030000c00030000c00,0xfcffff3fffcffff3ff000000000,0x30000c00030000c00030000c00fcffff3fffcffff3ff030000c00,374144419156711147060143317482322274418445670154240,0,374144419156711147060143317482322274418445670154240⟩,⟨16515072,0x3fffffffffffff000000000000000000000000000,0x1c00070001c00070001c00070001c00070001c00070001c0007000,0x38fffe3fff8fff000000000000000000000000000,0x1c00070001c0038fffe3fff8fff1c00070001c00070001c0007000,98103659858242916448346058909919011332593346618534658048,0,98103659858242916448346058909919011332593346618534658048⟩,⟨1056964608,0xfffffffffffffc0000000000000000000000000000000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038000,0x1fffc7fff1fffc0000000000000000000000000000000000000000,0x1fffc7fff1ffff8000e00038000e00038000e00038000e00038000,353893661597776002001984549922711871164416,0,353893661597776002001984549922711871164416⟩,⟨17043521,0x3ffff,0x250809420250809420250809420250809420250809420250809420,0x36bdf,0x250809420250809420250809420250809420250809420250836bdf,5938799950094697595707926737450021129589855617024,0,5938799950094697595707926737450021129589855617024⟩,⟨34087042,0x3ffff000000000000000000ffffc0000,0x420050801420050801420050801420050801420050801420050801,0x2f7fe000000000000000000bdff80000,0x42005080142005080142006f7fe420050801420050801bdff90801,1329552514338574299630590216300920832,0,1329552514338574299630590216300920832⟩,⟨68174084,0xffffc0000ffffc000000000000000003ffff000000000,0x1080042001080042001080042001080042001080042001080042,0xffef40000ffef4000000000000000003ffbd000000000,0x1080042ffef40042ffef400420010800420010bffbd001080042,98079720462850684037651667231277579582391217110439166016,0,98079720462850684037651667231277579582391217110439166016⟩,⟨136348168,0x3ffff00003ffff000000000000000000ffffc0000000000000,0x2100084002100084002100084002100084002100084002100084,0x3ff7b00003ff7b000000000000000000ffdec0000000000000,0x213ff7b00213ff7b002100084002100084ffdec0084002100084,1556440875058071450171257986930916714445150055143833601,0,1556440875058071450171257986930916714445150055143833601⟩,⟨272696336,0x3ffff000000000000000000,0x884222108884222108884222108884222108884222108884222108,0x1def7000000000000000000,0x88422210888422210888422210888421def7884222108884222108,380081769906817083892386773701802712093727989432320,0,380081769906817083892386773701802712093727989432320⟩,⟨545392672,0xffffc0000000000000000000000ffffc0000000000000000000000,0x108404210108404210108404210108404210108404210108404210,0xef7bc0000000000000000000000ef7bc0000000000000000000000,0xef7bc4210108404210108404210ef7bc4210108404210108404210,99636155400558359189126767255512720132210581682647990272,0,99636155400558359189126767255512720132210581682647990272⟩]
abbrev fn_172 (k : ℕ) (s : St) : Bool := !noptF 1073741823 742113409 331628414 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_172 : List St := (inpw_172.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313155684316532274748383626135807268886560 11)).map (fun l => ⟨0, Nat.sub 3487278741881489313155684316532274748383626135807268886560 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_172 : checkNode 1073741823 742113409 331628414 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313155684316532274748383626135807268886560 11 [(937393655,11),(1005567739,11),(16777215,10),(1073483775,10),(1073737791,10),(1073741760,10),(528349151,10),(1056698302,10),(6125015,9),(7190235,9),(10385895,9),(11451115,9),(664537575,9),(732695275,9),(920350080,9),(988524160,9),(528347167,9),(869219571,9),(903306613,9),(937390135,9),(971480697,9),(1005563963,9),(8253471,8),(12513327,8),(374957462,8),(443131546,8),(647653798,8),(715827882,8),(800849967,8),(385971671,8),(391999511,8),(453097179,8)] inpw_172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_172_p0 : ((rs_172).take 5).all (fn_172 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_172_p1 : ((rs_172).drop 5).all (fn_172 11) = true := by decide +kernel
lemma ok_172 : (rs_172).all (fn_172 11) = true :=
  all_first rs_172 (fn_172 11) 5 ok_172_p0 (ok_172_p1)
lemma sub_172 : SubRefute 1073741823 11 :=
  prove_submat chk_172 (ball_cons sub_161 (ball_cons sub_162 (ball_cons sub_154 (ball_cons sub_155 (ball_cons sub_156 (ball_cons sub_157 (ball_cons sub_160 (ball_cons sub_163 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_109 (ball_cons sub_110 (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_119 (ball_cons sub_121 (ball_cons sub_134 (ball_cons sub_135 (ball_cons sub_136 (ball_cons sub_137 (ball_cons sub_138 (ball_cons sub_139 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_103 (ball_cons sub_104 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_113 (ball_nil))))))))))))))))))))))))))))))))) ok_172
def inpw_173 : List W := [⟨31,0x7ffff,0x3c00078000f0001e0003c00078000f0001e0003c00078000f,0x7fff0,0x3c00078000f0001e0003c00078000f0001e0003c0007ffff0,1449896972119133793974682475890588642499887104,0,1449896972119133793974682475890588642499887104⟩,⟨1984,0x3ffff80000,0x3c00078000f0001e0003c00078000f0001e0003c00078000f0,0x3ff8780000,0x3c00078000f0001e0003c00078000f0001e0003c3ff87800f0,1556440875035770704951628588417779644819591563822759936,0,1556440875035770704951628588417779644819591563822759936⟩,⟨126976,0x7fffffffffffffc000000000,0xc000180003000060000c000180003000060000c00018000300,0x7fcffff9ffff3fc000000000,0xc000180003000060000c0001807fcffff9ffff3fc018000300,1329233066387316785821417445139677184,0,1329233066387316785821417445139677184⟩,⟨8126464,0xffffffffffffff800000000000000000000000,0x3000060000c000180003000060000c000180003000060000c00,0xfe7fffcffff9ff800000000000000000000000,0x3000060000c00fe7fffcffff9ff80c000180003000060000c00,98079714615416886934954979004282089576377763467330846720,0,98079714615416886934954979004282089576377763467330846720⟩,⟨520093696,0x3fffffffff00000000000000000000000000000000000000,0x1c0003800070000e0001c0003800070000e0001c000380007000,0x3c7fff8fff00000000000000000000000000000000000000,0x1c003c7fff8fff0e0001c0003800070000e0001c000380007000,92793754664747520667932130439405956332941217792,0,92793754664747520667932130439405956332941217792⟩,⟨33285996544,0x1ffffc00000000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1fffc00000000000000000000000000000000000000000000000,0x1ffffc00078000f0001e0003c00078000f0001e0003c00078000,98080094697186445302874375084644536070408419269796691968,0,98080094697186445302874375084644536070408419269796691968⟩,⟨1090785345,0x7ffff,0x254404a880951012a20254404a880951012a20254404a8809510,0x76aef,0x254404a880951012a20254404a880951012a20254404a8876aef,1556820775567178288951290396740921144482492593697980416,0,1556820775567178288951290396740921144482492593697980416⟩,⟨2181570690,0x3ffff800000000000003ffff80000,0x4880491009220124402488049100922012440248804910092201,0x36eff0000000000000036eff00000,0x4880491009220124402488076eff1220124402488076eff12201,0,0,0⟩,⟨4363141380,0x7ffff00001ffffc00000000000001ffffc000000000,0x8008900112002240044800890011200224004480089001120022,0x5ffdd000017ff74000000000000017ff74000000000,0x8008900115ffdd400457ff75001120022400457ff75001120022,1532869686712293348631955964998789107416085521900765248,0,1532869686712293348631955964998789107416085521900765248⟩,⟨8726282760,0x3ffff80000ffffe00000000000000ffffe00000000000000,0x10011200224004480089001120022400448008900112002240044,0x1ffdd800007ff76000000000000007ff7600000000000000,0x100111ffddc00447ff77001120022400447ff7700112002240044,98103665704271766517156592016184402075166694690789785601,0,98103665704271766517156592016184402075166694690789785601⟩,⟨17452565520,0x1ffffc000000000000000000000007ffff0000000000000000000,0x1222024440488809110122202444048880911012220244404888,0x1edddc000000000000000000000007b7770000000000000000000,0x1edddc244404888091101222024447b7770911012220244404888,0,0,0⟩]
abbrev fn_173 (k : ℕ) (s : St) : Bool := !noptF 33814345695 17384980609 16429365086 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_173 : List St := (inpw_173.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881488959262022718756272746474034125293352257568 11)).map (fun l => ⟨0, Nat.sub 3487278741881488959262022718756272746474034125293352257568 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_173 : checkNode 33814345695 17384980609 16429365086 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881488959262022718756272746474034125293352257568 11 [(25088062935,11),(29451204315,11),(33294251999,11),(24702186967,10),(28998219483,10),(528349151,10),(33806219231,10),(33814218719,10),(33814343711,10),(6125015,9),(7190235,9),(24702185495,9),(28998217755,9),(23997277590,9),(28360418970,9),(528347167,9),(25082033623,9),(25087968727,9),(25088062912,9),(29444126427,9),(29451093723,9),(29451204288,9),(32220243870,9),(33294251968,9),(23628178816,8),(27924211328,8),(8253471,8),(374957462,8),(443131546,8),(23997276182,8),(28360417306,8),(385971671,8)] inpw_173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_173 : (rs_173).all (fn_173 11) = true := by decide +kernel
lemma sub_173 : SubRefute 33814345695 11 :=
  prove_submat chk_173 (ball_cons sub_158 (ball_cons sub_159 (ball_cons sub_164 (ball_cons sub_141 (ball_cons sub_145 (ball_cons sub_160 (ball_cons sub_165 (ball_cons sub_166 (ball_cons sub_167 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_124 (ball_cons sub_128 (ball_cons sub_132 (ball_cons sub_133 (ball_cons sub_134 (ball_cons sub_142 (ball_cons sub_143 (ball_cons sub_144 (ball_cons sub_146 (ball_cons sub_147 (ball_cons sub_148 (ball_cons sub_150 (ball_cons sub_151 (ball_cons sub_82 (ball_cons sub_89 (ball_cons sub_98 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_111 (ball_nil))))))))))))))))))))))))))))))))) ok_173
def inpw_174 : List W := [⟨55,0xfffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f,0xffff0,0xf0000f0000f0000f0000f0000f0000f0000f0000fffff0,0,0,0⟩,⟨3520,0xfffff00000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0,0xfff0f00000,0xf0000f0000f0000f0000f0000f0000f0000f0fff0f000f0,0,0,0⟩,⟨225280,0xfffffffffffffff0000000000,0x300003000030000300003000030000300003000030000300,0xffcffffcffffcff0000000000,0x30000300003000030000300ffcffffcffffcff0030000300,262144,0,262144⟩,⟨14417920,0xffffffffff0000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c00,0xfe3fffe3ff0000000000000000000000000,0x1c0001c0001c00fe3fffe3ff01c0001c0001c0001c0001c00,0,0,0⟩,⟨922746880,0xffffffffff00000000000000000000000000000000000,0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e000,0xf1ffff1fff00000000000000000000000000000000000,0xe000f1ffff1fff0e0000e0000e0000e0000e0000e0000e000,4096,0,4096⟩,⟨59055800320,0xfffff000000000000000000000000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000,0xffff000000000000000000000000000000000000000000000,0xfffff0000f0000f0000f0000f0000f0000f0000f0000f0000,64,0,64⟩,⟨1090785345,0xfffff,0x12510125101251012510125101251012510125101251012510,0xedaef,0x125101251012510125101251012510125101251012510edaef,0,0,0⟩,⟨2181570690,0xfffff000000000000000fffff00000,0x24201242012420124201242012420124201242012420124201,0xdbdfe000000000000000dbdfe00000,0x24201242012420124201dbdfe242012420124201dbdfe24201,0,0,0⟩,⟨4363141380,0xffffffffff000000000000000fffff0000000000,0x40022400224002240022400224002240022400224002240022,0xbffddbffdd000000000000000bffdd0000000000,0x4002240022bffddbffdd400224002240022bffdd4002240022,0,0,0⟩,⟨17452565520,0xfffff0000000000000000000000000fffff000000000000000,0x8844088440884408844088440884408844088440884408844,0xf77bb0000000000000000000000000f77bb000000000000000,0xf77bb0884408844088440884408844f77bb088440884408844,0,0,0⟩,⟨34905131040,0xfffff000000000000000fffff00000000000000000000,0x81088810888108881088810888108881088810888108881088,0x7ef770000000000000007ef7700000000000000000000,0x810887ef778108881088810887ef7781088810888108881088,1,0,1⟩]
abbrev fn_174 (k : ℕ) (s : St) : Bool := !noptF 59993193975 17785634945 42207559030 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_174 : List St := (inpw_174.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_174 : checkNode 59993193975 17785634945 42207559030 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11 [(25088062935,11),(937393655,11),(59070447095,11),(59992968695,11)] inpw_174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_174 : (rs_174).all (fn_174 11) = true := by decide +kernel
lemma sub_174 : SubRefute 59993193975 11 :=
  prove_submat chk_174 (ball_cons sub_158 (ball_cons sub_161 (ball_cons sub_168 (ball_cons sub_169 (ball_nil))))) ok_174
def inpw_175 : List W := [⟨59,0xfffff,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f,0xffff0,0xf0000f0000f0000f0000f0000f0000f0000f0000fffff0,0,0,0⟩,⟨3776,0xfffff00000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0,0xfff0f00000,0xf0000f0000f0000f0000f0000f0000f0000f0fff0f000f0,0,0,0⟩,⟨241664,0xfffffffffffffff0000000000,0x300003000030000300003000030000300003000030000300,0xffcffffcffffcff0000000000,0x30000300003000030000300ffcffffcffffcff0030000300,262144,0,262144⟩,⟨15466496,0xffffffffff0000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c00,0xfe3fffe3ff0000000000000000000000000,0x1c0001c0001c00fe3fffe3ff01c0001c0001c0001c0001c00,0,0,0⟩,⟨989855744,0xffffffffff00000000000000000000000000000000000,0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e000,0xf1ffff1fff00000000000000000000000000000000000,0xe000f1ffff1fff0e0000e0000e0000e0000e0000e0000e000,4096,0,4096⟩,⟨63350767616,0xfffff000000000000000000000000000000000000000000000,0xf0000f0000f0000f0000f0000f0000f0000f0000f0000f0000,0xffff000000000000000000000000000000000000000000000,0xfffff0000f0000f0000f0000f0000f0000f0000f0000f0000,64,0,64⟩,⟨1090785345,0xfffff,0x12510125101251012510125101251012510125101251012510,0xedaef,0x125101251012510125101251012510125101251012510edaef,0,0,0⟩,⟨2181570690,0xfffff000000000000000fffff00000,0x24201242012420124201242012420124201242012420124201,0xdbdfe000000000000000dbdfe00000,0x24201242012420124201dbdfe242012420124201dbdfe24201,0,0,0⟩,⟨8726282760,0xffffffffff000000000000000fffff0000000000,0x40022400224002240022400224002240022400224002240022,0xbffddbffdd000000000000000bffdd0000000000,0x4002240022bffddbffdd400224002240022bffdd4002240022,0,0,0⟩,⟨17452565520,0xfffff0000000000000000000000000fffff000000000000000,0x8844088440884408844088440884408844088440884408844,0xf77bb0000000000000000000000000f77bb000000000000000,0xf77bb0884408844088440884408844f77bb088440884408844,0,0,0⟩,⟨34905131040,0xfffff000000000000000fffff00000000000000000000,0x81088810888108881088810888108881088810888108881088,0x7ef770000000000000007ef7700000000000000000000,0x810887ef778108881088810887ef7781088810888108881088,1,0,1⟩]
abbrev fn_175 (k : ℕ) (s : St) : Bool := !noptF 64356335355 17853808769 46502526586 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_175 : List St := (inpw_175.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_175 : checkNode 64356335355 17853808769 46502526586 0xffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11 [(29451204315,11),(1005567739,11),(63366479611,11),(64356093691,11)] inpw_175 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_175 : (rs_175).all (fn_175 11) = true := by decide +kernel
lemma sub_175 : SubRefute 64356335355 11 :=
  prove_submat chk_175 (ball_cons sub_159 (ball_cons sub_162 (ball_cons sub_170 (ball_cons sub_171 (ball_nil))))) ok_175
def inpw_176 : List W := [⟨63,0x7fffff,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f,0x7fffe0,0x1f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000fffffe0,0,0,0⟩,⟨4032,0x3fffff800000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0x3ffe0f800000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f83ffe0f8003e0,0,0,0⟩,⟨258048,0x3ffffffffffffffffffffffc00000000000,0xc0000180000300000600000c0000180000300000600000c0000180000300000600000c00,0x3ff9fffff3ffffe7ffffcffc00000000000,0xc0000180000300000600000c00001800003003ff9fffff3ffffe7ffffcffc00600000c00,0,0,0⟩,⟨16515072,0x7ffffffffffffffffc0000000000000000000000000000000000,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007000,0x7f8fffff1ffffe3ffc0000000000000000000000000000000000,0x700000e00001c000038007f8fffff1ffffe3ffc0380000700000e00001c00003800007000,0,0,0⟩,⟨1056964608,0xfffffffffffffffff8000000000000000000000000000000000000000000000000000,0x380000700000e00001c0000380000700000e00001c0000380000700000e00001c000038000,0xf8fffff1ffffe3fff8000000000000000000000000000000000000000000000000000,0x38000f8fffff1ffffe3fff8380000700000e00001c0000380000700000e00001c000038000,0,0,0⟩,⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,1,0,1⟩,⟨1090785345,0x7fffff,0x4942009284012508024a1004942009284012508024a1004942009284012508024a10049420,0x7b6bdf,0x4942009284012508024a1004942009284012508024a1004942009284012508024a107b6bdf,0,0,0⟩,⟨2181570690,0x1fffffc00000000000000000000003fffff800000,0x90801121002242004484008908011210022420044840089080112100224200448400890801,0x1dbdff800000000000000000000003b7bff000000,0x9080112100224200448400890801121003dbdff848400890801121002242007b7bff090801,0,0,0⟩,⟨4363141380,0x3fffff800000fffffe00000000000000000000001fffffc00000000000,0x100042200084400108800211000422000844001088002110004220008440010880021100042,0x37ffde800000dfff7a00000000000000000000001bffef400000000000,0x10004220008440010b7ffde900042dfff7a40010880021100042200085bffef480021100042,262144,0,262144⟩,⟨8726282760,0x1fffffc000007fffff00000000000000000000000fffffe00000000000000000,0x200084400108800211000422000844001088002110004220008440010880021100042200084,0x17ffdec000005fff7b00000000000000000000000bffef600000000000000000,0x2000844001097ffded000425fff7b40010880021100042200084bffef680021100042200084,4096,0,4096⟩,⟨17452565520,0x7fffff00000000000000000000000000000000000000007fffff00000000000000000000000,0x22108044210088420110840221080442100884201108402210804421008842011084022108,0x7ddef700000000000000000000000000000000000000007ddef700000000000000000000000,0x7ddef704421008842011084022108044210088420110847ddef704421008842011084022108,0,0,0⟩,⟨34905131040,0xfffffe00000000000000000000000000003fffff80000000000000000000000000000,0x404210808421010842021084042108084210108420210840421080842101084202108404210,0x7f7bde00000000000000000000000000001fdef780000000000000000000000000000,0x4042107f7bdf01084202108404210808421010841fdef7c0421080842101084202108404210,64,0,64⟩]
abbrev fn_176 (k : ℕ) (s : St) : Bool := !noptF 68719476735 17921982593 50797494142 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_176 : List St := (inpw_176.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 12)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_176 : checkNode 68719476735 17921982593 50797494142 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 12 [(1073741823,12),(33814345695,12),(59993193975,12),(64356335355,12)] inpw_176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_176 : (rs_176).all (fn_176 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_176 (ball_cons sub_172 (ball_cons sub_173 (ball_cons sub_174 (ball_cons sub_175 (ball_nil))))) ok_176

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (17921982593 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124951__k13_aux

namespace PEqualNP.Outside.V_meta_124951__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.or, [1, 11]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.or, [4, 14]⟩,
      ⟨GateOp.or, [14, 5]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [18, 13]⟩,
      ⟨GateOp.and, [16, 19]⟩,
      ⟨GateOp.or, [12, 20]⟩,
      ⟨GateOp.or, [18, 17]⟩,
      ⟨GateOp.and, [15, 22]⟩,
      ⟨GateOp.or, [21, 23]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_124951__k13.Wit

open PEqualNP.Outside.V_meta_124951__k13.Wit in
theorem PEqualNP.Outside.V_meta_124951__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17921982593 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17921982593 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124951__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
