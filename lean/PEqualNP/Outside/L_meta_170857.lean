import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170857_aux

theorem PEqualNP.Outside.L_meta_170857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586168669047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170857_aux.witness, PEqualNP.Outside.L_meta_170857_aux.basis, by decide, ?_⟩
  decide +kernel
