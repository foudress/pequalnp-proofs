import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149169_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149169_aux

theorem PEqualNP.Outside.L_meta_149169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987163845438558288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149169_aux.witness, PEqualNP.Outside.L_meta_149169_aux.basis, by decide, ?_⟩
  decide +kernel
