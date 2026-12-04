import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17167_aux

theorem PEqualNP.Outside.L_lib_17167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12586134522804035379 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17167_aux.witness, PEqualNP.Outside.L_lib_17167_aux.basis, by decide, ?_⟩
  decide +kernel
