import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159417_aux

theorem PEqualNP.Outside.L_meta_159417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216886076613765887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159417_aux.witness, PEqualNP.Outside.L_meta_159417_aux.basis, by decide, ?_⟩
  decide +kernel
