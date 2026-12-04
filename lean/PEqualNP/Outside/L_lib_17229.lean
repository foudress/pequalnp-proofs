import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17229_aux

theorem PEqualNP.Outside.L_lib_17229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11592442327838204074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17229_aux.witness, PEqualNP.Outside.L_lib_17229_aux.basis, by decide, ?_⟩
  decide +kernel
