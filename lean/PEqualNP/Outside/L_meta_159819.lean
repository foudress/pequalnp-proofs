import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159819_aux

theorem PEqualNP.Outside.L_meta_159819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924971278746779647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159819_aux.witness, PEqualNP.Outside.L_meta_159819_aux.basis, by decide, ?_⟩
  decide +kernel
