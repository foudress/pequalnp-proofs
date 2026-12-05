import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140908_aux

theorem PEqualNP.Outside.L_meta_140908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263503687813256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140908_aux.witness, PEqualNP.Outside.L_meta_140908_aux.basis, by decide, ?_⟩
  decide +kernel
