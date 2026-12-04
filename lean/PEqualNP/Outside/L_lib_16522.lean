import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16522_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 9]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16522_aux

theorem PEqualNP.Outside.L_lib_16522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15991965541576237040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16522_aux.witness, PEqualNP.Outside.L_lib_16522_aux.basis, by decide, ?_⟩
  decide +kernel
