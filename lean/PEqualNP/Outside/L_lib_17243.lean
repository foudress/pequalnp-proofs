import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17243_aux

theorem PEqualNP.Outside.L_lib_17243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16919156079194864330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17243_aux.witness, PEqualNP.Outside.L_lib_17243_aux.basis, by decide, ?_⟩
  decide +kernel
