import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17309_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17309_aux

theorem PEqualNP.Outside.L_lib_17309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305595542324838946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17309_aux.witness, PEqualNP.Outside.L_lib_17309_aux.basis, by decide, ?_⟩
  decide +kernel
