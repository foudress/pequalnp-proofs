import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146072_aux

theorem PEqualNP.Outside.L_meta_146072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446673709260325056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146072_aux.witness, PEqualNP.Outside.L_meta_146072_aux.basis, by decide, ?_⟩
  decide +kernel
