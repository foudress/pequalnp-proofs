import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140735_aux

theorem PEqualNP.Outside.L_meta_140735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455119820247806000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140735_aux.witness, PEqualNP.Outside.L_meta_140735_aux.basis, by decide, ?_⟩
  decide +kernel
