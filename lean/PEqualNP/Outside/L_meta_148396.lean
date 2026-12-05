import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148396_aux

theorem PEqualNP.Outside.L_meta_148396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659019456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148396_aux.witness, PEqualNP.Outside.L_meta_148396_aux.basis, by decide, ?_⟩
  decide +kernel
