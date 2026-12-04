import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16567_aux

theorem PEqualNP.Outside.L_lib_16567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344629479187386803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16567_aux.witness, PEqualNP.Outside.L_lib_16567_aux.basis, by decide, ?_⟩
  decide +kernel
