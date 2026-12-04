import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16976_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16976_aux

theorem PEqualNP.Outside.L_lib_16976 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6912164235799429360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16976_aux.witness, PEqualNP.Outside.L_lib_16976_aux.basis, by decide, ?_⟩
  decide +kernel
