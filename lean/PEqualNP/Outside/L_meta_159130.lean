import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159130_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159130_aux

theorem PEqualNP.Outside.L_meta_159130 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707385019891711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159130_aux.witness, PEqualNP.Outside.L_meta_159130_aux.basis, by decide, ?_⟩
  decide +kernel
