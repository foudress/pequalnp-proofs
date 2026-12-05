import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160391_aux

theorem PEqualNP.Outside.L_meta_160391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5696858980816473871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160391_aux.witness, PEqualNP.Outside.L_meta_160391_aux.basis, by decide, ?_⟩
  decide +kernel
