import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17317_aux

theorem PEqualNP.Outside.L_lib_17317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689293554733074432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17317_aux.witness, PEqualNP.Outside.L_lib_17317_aux.basis, by decide, ?_⟩
  decide +kernel
