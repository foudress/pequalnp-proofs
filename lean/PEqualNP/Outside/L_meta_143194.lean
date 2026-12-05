import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143194_aux

theorem PEqualNP.Outside.L_meta_143194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521883774602432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143194_aux.witness, PEqualNP.Outside.L_meta_143194_aux.basis, by decide, ?_⟩
  decide +kernel
