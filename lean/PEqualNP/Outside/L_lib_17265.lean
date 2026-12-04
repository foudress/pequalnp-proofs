import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17265_aux

theorem PEqualNP.Outside.L_lib_17265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149708488827076879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17265_aux.witness, PEqualNP.Outside.L_lib_17265_aux.basis, by decide, ?_⟩
  decide +kernel
