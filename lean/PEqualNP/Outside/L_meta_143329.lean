import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143329_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143329_aux

theorem PEqualNP.Outside.L_meta_143329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524137635248640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143329_aux.witness, PEqualNP.Outside.L_meta_143329_aux.basis, by decide, ?_⟩
  decide +kernel
