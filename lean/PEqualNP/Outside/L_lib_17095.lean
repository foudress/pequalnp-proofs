import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17095_aux

theorem PEqualNP.Outside.L_lib_17095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370554243055375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17095_aux.witness, PEqualNP.Outside.L_lib_17095_aux.basis, by decide, ?_⟩
  decide +kernel
