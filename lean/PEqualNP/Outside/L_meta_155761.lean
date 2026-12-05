import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155761_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155761_aux

theorem PEqualNP.Outside.L_meta_155761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003542893916320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155761_aux.witness, PEqualNP.Outside.L_meta_155761_aux.basis, by decide, ?_⟩
  decide +kernel
