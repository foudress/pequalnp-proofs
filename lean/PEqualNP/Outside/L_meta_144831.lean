import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144831_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144831_aux

theorem PEqualNP.Outside.L_meta_144831 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401728380111360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144831_aux.witness, PEqualNP.Outside.L_meta_144831_aux.basis, by decide, ?_⟩
  decide +kernel
