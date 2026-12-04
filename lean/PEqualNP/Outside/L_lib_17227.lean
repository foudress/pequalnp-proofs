import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17227_aux

theorem PEqualNP.Outside.L_lib_17227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1382884159656099280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17227_aux.witness, PEqualNP.Outside.L_lib_17227_aux.basis, by decide, ?_⟩
  decide +kernel
