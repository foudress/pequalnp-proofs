import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156292_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.and, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156292_aux

theorem PEqualNP.Outside.L_meta_156292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176609055252608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_156292_aux.witness, PEqualNP.Outside.L_meta_156292_aux.basis, by decide, ?_⟩
  decide +kernel
