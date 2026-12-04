import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16768_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16768_aux

theorem PEqualNP.Outside.L_lib_16768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14935963275576685431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16768_aux.witness, PEqualNP.Outside.L_lib_16768_aux.basis, by decide, ?_⟩
  decide +kernel
