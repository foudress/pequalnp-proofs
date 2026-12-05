import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168936_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168936_aux

theorem PEqualNP.Outside.L_meta_168936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009283928032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168936_aux.witness, PEqualNP.Outside.L_meta_168936_aux.basis, by decide, ?_⟩
  decide +kernel
