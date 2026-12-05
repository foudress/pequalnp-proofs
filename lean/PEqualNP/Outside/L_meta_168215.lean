import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168215_aux

theorem PEqualNP.Outside.L_meta_168215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369699329406533632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168215_aux.witness, PEqualNP.Outside.L_meta_168215_aux.basis, by decide, ?_⟩
  decide +kernel
