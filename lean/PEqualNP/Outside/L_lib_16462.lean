import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [16, 9]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16462_aux

theorem PEqualNP.Outside.L_lib_16462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085517781929863697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16462_aux.witness, PEqualNP.Outside.L_lib_16462_aux.basis, by decide, ?_⟩
  decide +kernel
