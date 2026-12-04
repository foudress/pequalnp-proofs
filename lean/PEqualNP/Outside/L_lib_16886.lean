import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16886_aux

theorem PEqualNP.Outside.L_lib_16886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15857403333684744287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16886_aux.witness, PEqualNP.Outside.L_lib_16886_aux.basis, by decide, ?_⟩
  decide +kernel
