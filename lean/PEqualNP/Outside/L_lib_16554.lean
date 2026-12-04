import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16554_aux

theorem PEqualNP.Outside.L_lib_16554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070869977871002250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16554_aux.witness, PEqualNP.Outside.L_lib_16554_aux.basis, by decide, ?_⟩
  decide +kernel
