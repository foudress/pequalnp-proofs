import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146251_aux

theorem PEqualNP.Outside.L_meta_146251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102341086248959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146251_aux.witness, PEqualNP.Outside.L_meta_146251_aux.basis, by decide, ?_⟩
  decide +kernel
