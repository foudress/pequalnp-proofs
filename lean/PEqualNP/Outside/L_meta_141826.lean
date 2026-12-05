import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141826_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141826_aux

theorem PEqualNP.Outside.L_meta_141826 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521880339480320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141826_aux.witness, PEqualNP.Outside.L_meta_141826_aux.basis, by decide, ?_⟩
  decide +kernel
