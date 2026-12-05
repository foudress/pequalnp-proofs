import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140869_aux

theorem PEqualNP.Outside.L_meta_140869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189091881215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140869_aux.witness, PEqualNP.Outside.L_meta_140869_aux.basis, by decide, ?_⟩
  decide +kernel
