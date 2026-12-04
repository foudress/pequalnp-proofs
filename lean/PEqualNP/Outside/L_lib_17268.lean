import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17268_aux

theorem PEqualNP.Outside.L_lib_17268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1106495038439476428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17268_aux.witness, PEqualNP.Outside.L_lib_17268_aux.basis, by decide, ?_⟩
  decide +kernel
