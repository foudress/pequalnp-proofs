import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 10]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17210_aux

theorem PEqualNP.Outside.L_lib_17210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17579168668808383488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17210_aux.witness, PEqualNP.Outside.L_lib_17210_aux.basis, by decide, ?_⟩
  decide +kernel
