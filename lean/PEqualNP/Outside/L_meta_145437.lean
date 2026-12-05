import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145437_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145437_aux

theorem PEqualNP.Outside.L_meta_145437 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438692158876330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145437_aux.witness, PEqualNP.Outside.L_meta_145437_aux.basis, by decide, ?_⟩
  decide +kernel
