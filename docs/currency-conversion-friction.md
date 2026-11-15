# Currency conversion friction

The calculator deducts an internal 2% estimate from an explicit conversion between different currency bases. The factor is the exact rational 49/50. A compound conversion applies the factor to the total once before splitting. Ordinary currency arithmetic and conversions of other dimensions, such as currency per hour, have no fee. Negative and symbolic amounts use the same factor.

The calculator uses the retained unit basis as an approximation of the source currency. A present source basis whose scale matches every requested target scale waives the fee. A missing source basis is unknown and incurs the fee. The check visits each target once, in addition to the cost of simplifying each scale ratio.

The retained basis is a display preference rather than transaction history. Addition keeps the left operand basis, so reversing a mixed-currency sum can change the fee on a later explicit conversion. Two currencies with equal rates have equal scales and are treated as the same basis. Operations that discard the basis, including square root, make the source unknown. For example, `sqrt(4 eur^2) : eur` incurs the fee even though the original expression names euros. These limits avoid maintaining currency provenance through every arithmetic operation.
