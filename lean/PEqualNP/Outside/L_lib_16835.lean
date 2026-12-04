import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [14, 9]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16835_aux

theorem PEqualNP.Outside.L_lib_16835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159540485026410469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16835_aux.witness, PEqualNP.Outside.L_lib_16835_aux.basis, by decide, ?_⟩
  decide +kernel
