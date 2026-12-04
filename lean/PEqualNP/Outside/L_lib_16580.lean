import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16580_aux

theorem PEqualNP.Outside.L_lib_16580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18411214203739293125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16580_aux.witness, PEqualNP.Outside.L_lib_16580_aux.basis, by decide, ?_⟩
  decide +kernel
