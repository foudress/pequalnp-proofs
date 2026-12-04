import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17176_aux

theorem PEqualNP.Outside.L_lib_17176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6085296558116698874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17176_aux.witness, PEqualNP.Outside.L_lib_17176_aux.basis, by decide, ?_⟩
  decide +kernel
