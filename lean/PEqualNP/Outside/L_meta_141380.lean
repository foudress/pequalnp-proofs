import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141380_aux

theorem PEqualNP.Outside.L_meta_141380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317251452223335151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141380_aux.witness, PEqualNP.Outside.L_meta_141380_aux.basis, by decide, ?_⟩
  decide +kernel
