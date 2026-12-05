import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140466_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140466_aux

theorem PEqualNP.Outside.L_meta_140466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971768376805246207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140466_aux.witness, PEqualNP.Outside.L_meta_140466_aux.basis, by decide, ?_⟩
  decide +kernel
