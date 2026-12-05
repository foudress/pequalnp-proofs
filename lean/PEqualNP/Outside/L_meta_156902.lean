import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156902_aux

theorem PEqualNP.Outside.L_meta_156902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022688849068031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_156902_aux.witness, PEqualNP.Outside.L_meta_156902_aux.basis, by decide, ?_⟩
  decide +kernel
